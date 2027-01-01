/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Fourier type of a Banach space

Let `V` be a finite-dimensional real inner product space with its Lebesgue measure, `X` a complex
Banach space and `1 ≤ p, q ≤ ∞`. The Fourier integral `𝓕 f ξ = ∫ 𝐞(-⟪x, ξ⟫) • f x` of an
integrable `f : V → X` is defined pointwise. We say that a constant `A` is a *Fourier bound* for
`X` at the exponents `(p, q)` (`TauCeti.FourierBound X V p q A`) if some bounded operator
`U : Lᵖ(V; X) → L^q(V; X)` of norm at most `A` agrees almost everywhere with the Fourier integral
on every function of `L¹ ∩ Lᵖ`. With `q = p'` the conjugate exponent and `1 ≤ p ≤ 2`, this says
that `X` has *Fourier type* `p` with constant at most `A`. The definition is phrased with the
operator, rather than with the inequality on `L¹ ∩ Lᵖ`, so that it can be used directly on all of
`Lᵖ(V; X)`.

For `p < ∞` the two phrasings agree: a bound `‖𝓕 f‖_q ≤ A ‖f‖_p` on `L¹ ∩ Lᵖ` extends by density
to an operator (`TauCeti.fourierBound_iff_forall_eLpNorm_fourier_le`), and this operator is unique
(`TauCeti.eq_of_forall_ae_eq_fourier`), because `L¹ ∩ Lᵖ` is dense in `Lᵖ`. This operator turns
the translation `f ↦ f (· + v)` into multiplication by `ξ ↦ 𝐞 ⟪v, ξ⟫`
(`TauCeti.apply_ae_eq_fourierChar_smul_of_forall_ae_eq_fourier`), and by Fourier inversion a
Fourier bound at the swapped exponents `(q, p)` bounds it from below
(`TauCeti.FourierBound.norm_le_mul_norm_apply`). The Fourier integral commutes with linear
isometries of the domain, so a Fourier bound only depends on `V` up to linear isometry
(`LinearIsometryEquiv.fourierBound_domain_iff`), that is, only on the dimension of `V`
(`TauCeti.fourierBound_congr_of_finrank_eq`).

Under a Fourier bound, the Fourier integrals of integrable functions converging in `Lᵖ` converge in
`L^q` (`TauCeti.FourierBound.exists_tendsto_eLpNorm_fourier`), to the value of the operator
(`TauCeti.tendsto_eLpNorm_fourier_sub_of_forall_ae_eq_fourier`). This applies to the truncations of
a function that is not itself integrable.

The basic examples are:

* every complex Banach space at `(1, ∞)` with constant `1`, from `‖𝓕 f‖_∞ ≤ ‖f‖₁`
  (`TauCeti.fourierBound_one_top`);
* every complex Hilbert space at `(2, 2)` with constant `1`, by Plancherel's theorem
  (`TauCeti.fourierBound_two_two`), and hence every complex normed space with an isomorphism `e`
  to a Hilbert space, with constant `‖e⁻¹‖ ‖e‖` (`ContinuousLinearEquiv.fourierBound_two_two`);
* the scalar field at `(p, p')` for `1 ≤ p ≤ 2` with constant `1`, by the Hausdorff–Young
  inequality (`TauCeti.fourierBound_complex`);
* every complex Banach space on a zero-dimensional space at all exponents `(p, q)` with
  constant `1`, where the Fourier integral is the identity
  (`TauCeti.fourierBound_of_finrank_eq_zero`).

A Fourier bound for a nonzero `X` restricts to scalar functions `φ ⊗ x`, `‖x‖ = 1`, so for `p < ∞`
it is a Fourier bound for the scalar field (`TauCeti.FourierBound.complex`). At `q = ∞`, again for
`p < ∞`, the converse holds: a Fourier bound for the scalar field is one for every complex Banach
space (`TauCeti.FourierBound.of_complex_top`). On a nonzero `V` a nonzero space can have a Fourier
bound at `(p, q)` only if `1 / p + 1 / q = 1`, by dilation
(`TauCeti.FourierBound.inv_add_inv_eq_one`), and only if `p ≤ 2`, by the failure of the
Hausdorff–Young inequality for `p > 2` (`TauCeti.FourierBound.le_two`). This is why Fourier type is
only considered at the exponents `(p, p')` with `1 ≤ p ≤ 2`. It also
shows that under any Fourier bound at `(p, q)` the space `L¹ ∩ Lᵖ` is dense in `Lᵖ(V; X)`, even for
`p = ∞`, since then `X` or `V` is trivial (`TauCeti.FourierBound.dense_setOf_integrable`).
Hence, on a nonzero `V`, a nonzero space with no Fourier bound at finite conjugate exponents has a
Fourier bound at `(p, p')` exactly when `p = 1`
(`TauCeti.exists_fourierBound_iff_eq_top_of_forall_not_fourierBound`).

For `p < ∞`, Fourier type is a property of the scalar Fourier operator `T : Lᵖ(V) → L^q(V)` acting
on the fibre. A bounded operator on `Lᵖ(V; X)` which sends each elementary tensor `φ ⊗ x` to
`T φ ⊗ x` agrees with the Fourier integral on all of `L¹ ∩ Lᵖ(V; X)`
(`TauCeti.apply_ae_eq_fourier_of_forall_toSpanSingleton_compLp`): approximate in `L¹` and in
`Lᵖ` at once by simple functions. Hence `A` is a Fourier bound for `X` exactly when `T` has a
tensor extension to `X` of norm at most `A` (`TauCeti.fourierBound_iff_hasTensorExtension`).
Since tensor extensions pass to subspaces, so do Fourier bounds for `p < ∞`: a Fourier bound for `Y`
is one for every complex Banach space that embeds into `Y` by a linear isometry
(`TauCeti.FourierBound.of_linearIsometry`), and it gives one, with a larger constant, for every
complex Banach space `X` with a bounded operator `X → Y` that is bounded below
(`TauCeti.FourierBound.of_antilipschitz`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Section 2.4, on Fourier type.
* J. Peetre, *Sur la transformation de Fourier des fonctions à valeurs vectorielles*, Rend. Sem.
  Mat. Univ. Padova 42 (1969).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace TauCeti

/-- `A` is a *Fourier bound* for the complex normed space `X` at the exponents `(p, q)` on `V`:
some bounded operator `U : Lᵖ(V; X) → L^q(V; X)` with `‖U‖ ≤ A` agrees almost everywhere with the
Fourier integral `𝓕 f` on every integrable `f ∈ Lᵖ(V; X)`. For `1 ≤ p ≤ 2` and `q = p'` the
conjugate exponent this says that `X` has Fourier type `p` with constant at most `A`.

The notion is meant for Banach spaces. For an incomplete `X` the Bochner integral vanishes, so
`𝓕 f = 0` and every `A` (even `0`) is a Fourier bound. The predicate itself does not assume
`[CompleteSpace X]` because its body does not use it; the results below that need the Fourier
integral to be meaningful assume it. -/
def FourierBound (X V : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (A : ℝ≥0) : Prop :=
  ∃ U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V), ‖U‖ ≤ A ∧
    ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X)

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A B : ℝ≥0}

/-- A bounded operator of norm at most `A` agreeing with the Fourier integral on `L¹ ∩ Lᵖ`
witnesses the Fourier bound `A`. -/
theorem FourierBound.intro (U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V))
    (hUA : ‖U‖ ≤ A)
    (hU : ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X)) :
    FourierBound X V p q A :=
  ⟨U, hUA, hU⟩

/-- Unfolding `FourierBound`: `A` is a Fourier bound exactly when some bounded operator of norm at
most `A` agrees with the Fourier integral on `L¹ ∩ Lᵖ`. -/
theorem fourierBound_iff : FourierBound X V p q A ↔
    ∃ U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V), ‖U‖ ≤ A ∧
      ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
        (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X) :=
  Iff.rfl

/-- A larger constant is again a Fourier bound. -/
theorem FourierBound.mono (h : FourierBound X V p q A) (hAB : A ≤ B) : FourierBound X V p q B :=
  let ⟨U, hUA, hU⟩ := h
  ⟨U, hUA.trans hAB, hU⟩

/-- A Fourier bound bounds the Fourier integral on `L¹ ∩ Lᵖ`: `‖𝓕 f‖_q ≤ A ‖f‖_p`. -/
theorem FourierBound.eLpNorm_fourier_le (h : FourierBound X V p q A) {f : V → X}
    (hf : Integrable f) (hfp : MemLp f p) :
    eLpNorm (𝓕 f) q volume ≤ A * eLpNorm f p volume := by
  obtain ⟨U, hUA, hU⟩ := h
  have hf' : Integrable (hfp.toLp f : V → X) := hf.congr hfp.coeFn_toLp.symm
  have hFf : 𝓕 (hfp.toLp f : V → X) = 𝓕 f := funext (Real.fourier_congr_ae hfp.coeFn_toLp)
  calc eLpNorm (𝓕 f) q volume = eLpNorm (U (hfp.toLp f)) q volume :=
        eLpNorm_congr_ae (hFf ▸ hU _ hf').symm
    _ ≤ A * eLpNorm (hfp.toLp f) p volume := U.eLpNorm_apply_le_of_norm_le hUA _
    _ = A * eLpNorm f p volume := by rw [eLpNorm_congr_ae hfp.coeFn_toLp]

/-- If a bounded operator `U : Lᵖ(V; X) → L^q(V; X)` agrees with the Fourier integral on `L¹ ∩ Lᵖ`
and integrable functions `F i` converge to `f` in the `Lᵖ` norm, then their Fourier integrals
converge to `U f` in the `L^q` norm. -/
theorem tendsto_eLpNorm_fourier_sub_of_forall_ae_eq_fourier
    {U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V)}
    (hU : ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X)) {ι : Type*} {l : Filter ι} {F : ι → V → X}
    (f : Lp X p (volume : Measure V)) (hF : ∀ᶠ i in l, Integrable (F i))
    (hlim : Tendsto (fun i ↦ eLpNorm (F i - ⇑f) p volume) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (𝓕 (F i) - ⇑(U f)) q volume) l (𝓝 0) := by
  have hlim' := ENNReal.Tendsto.const_mul (a := (‖U‖₊ : ℝ≥0∞)) hlim (.inr ENNReal.coe_ne_top)
  rw [mul_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hF, hlim.eventually_lt_const ENNReal.zero_lt_top] with i hi hlt
  -- `F i - f` is in `Lᵖ`, since it has finite norm; its class `d` satisfies `U (f + d) = 𝓕 (F i)`.
  have hd : MemLp (F i - ⇑f) p volume :=
    (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).2 hlt
  have hFi : ⇑(f + hd.toLp (F i - ⇑f)) =ᵐ[volume] F i := by
    filter_upwards [Lp.coeFn_add f (hd.toLp _), hd.coeFn_toLp] with x h₁ h₂
    rw [h₁, Pi.add_apply, h₂, Pi.sub_apply, add_sub_cancel]
  have hUd : 𝓕 (F i) - ⇑(U f) =ᵐ[volume] U (hd.toLp (F i - ⇑f)) := by
    have h := hU _ (hi.congr hFi.symm)
    rw [map_add, funext (Real.fourier_congr_ae hFi)] at h
    filter_upwards [h, Lp.coeFn_add (U f) (U (hd.toLp _))] with ξ h₁ h₂
    rw [Pi.sub_apply, ← h₁, h₂, Pi.add_apply, add_sub_cancel_left]
  calc eLpNorm (𝓕 (F i) - ⇑(U f)) q volume = eLpNorm (U (hd.toLp (F i - ⇑f))) q volume :=
        eLpNorm_congr_ae hUd
    _ ≤ ‖U‖₊ * eLpNorm (hd.toLp (F i - ⇑f)) p volume := U.eLpNorm_apply_le_of_norm_le le_rfl _
    _ = ‖U‖₊ * eLpNorm (F i - ⇑f) p volume := by rw [eLpNorm_congr_ae hd.coeFn_toLp]

/-- **A Fourier bound gives limits of Fourier integrals.** If integrable functions `F i` converge
to `f ∈ Lᵖ(V; X)` in the `Lᵖ` norm, then under a Fourier bound `A` at `(p, q)` their Fourier
integrals converge in `L^q` to some `g` with `‖g‖_q ≤ A ‖f‖_p`. If `f` is integrable, then `g` is
its Fourier integral. -/
theorem FourierBound.exists_tendsto_eLpNorm_fourier (h : FourierBound X V p q A) {ι : Type*}
    {l : Filter ι} {F : ι → V → X} {f : V → X} (hf : MemLp f p volume)
    (hF : ∀ᶠ i in l, Integrable (F i))
    (hlim : Tendsto (fun i ↦ eLpNorm (F i - f) p volume) l (𝓝 0)) :
    ∃ g : Lp X q (volume : Measure V), eLpNorm g q volume ≤ A * eLpNorm f p volume ∧
      Tendsto (fun i ↦ eLpNorm (𝓕 (F i) - (g : V → X)) q volume) l (𝓝 0) ∧
      (Integrable f → g =ᵐ[volume] 𝓕 f) := by
  obtain ⟨U, hUA, hU⟩ := fourierBound_iff.1 h
  refine ⟨U (hf.toLp f), ?_, tendsto_eLpNorm_fourier_sub_of_forall_ae_eq_fourier hU _ hF ?_,
    fun hi ↦ (hU _ (hi.congr hf.coeFn_toLp.symm)).trans
      (.of_forall (Real.fourier_congr_ae hf.coeFn_toLp))⟩
  · rw [← eLpNorm_congr_ae hf.coeFn_toLp]
    exact U.eLpNorm_apply_le_of_norm_le hUA _
  · exact hlim.congr fun i ↦ eLpNorm_congr_ae (.sub .rfl hf.coeFn_toLp.symm)

/-- **Uniqueness on the dense core.** For `p < ∞`, two bounded operators `Lᵖ(V; X) → L^q(V; X)`
which agree with the Fourier integral on `L¹ ∩ Lᵖ` are equal. -/
theorem eq_of_forall_ae_eq_fourier (hp : p ≠ ∞)
    {U U' : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V)}
    (hU : ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X))
    (hU' : ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U' f : V → X) =ᵐ[volume] 𝓕 (f : V → X)) :
    U = U' :=
  Lp.continuousLinearMap_ext_of_memLp (absurd · hp) (r := 1) fun f hf =>
    Lp.ext ((hU f (memLp_one_iff_integrable.1 hf)).trans
      (hU' f (memLp_one_iff_integrable.1 hf)).symm)

/-! ### Translations and Fourier inversion -/

section Extension

variable {U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V)}

/-- **Translation is modulation on the Fourier side.** Let `p < ∞` and let `U` be a bounded operator
`Lᵖ(V; X) → L^q(V; X)` agreeing with the Fourier integral on `L¹ ∩ Lᵖ`. If `T` is the translation
`f ↦ f (· + v)` of `Lᵖ(V; X)`, then `U (T f)` is almost everywhere `ξ ↦ 𝐞 ⟪v, ξ⟫ • U f ξ`. -/
theorem apply_ae_eq_fourierChar_smul_of_forall_ae_eq_fourier (hp : p ≠ ∞)
    (hU : ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X))
    {T : Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V)} {v : V}
    (hT : ∀ f, T f =ᵐ[volume] fun s ↦ f (s + v)) (f : Lp X p (volume : Measure V)) :
    U (T f) =ᵐ[volume] fun ξ ↦ (Real.fourierChar ⟪v, ξ⟫ : ℂ) • U f ξ := by
  let m : BoundedContinuousFunction V ℂ := .ofNormedAddCommGroup
    (fun ξ ↦ (Real.fourierChar ⟪v, ξ⟫ : ℂ)) (by fun_prop) 1 fun ξ ↦ by simp
  -- Both sides are bounded in `f`, and they agree for integrable `f`.
  have key : U.comp T = (m.mulLpL volume q).comp U := by
    refine Lp.continuousLinearMap_ext_of_memLp (absurd · hp) (r := 1) fun f hf ↦ Lp.ext ?_
    have hf₁ : Integrable f := memLp_one_iff_integrable.1 hf
    filter_upwards [hU _ ((hf₁.comp_add_right v).congr (hT f).symm), hU _ hf₁,
      m.coeFn_mulLpL volume q (U f)] with ξ h₁ h₂ h₃
    have h := fourier_comp_sub_const (f : V → X) (-v) ξ
    simp only [sub_neg_eq_add, inner_neg_left, neg_neg, Circle.smul_def] at h
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h₁, h₃, h₂,
      Real.fourier_congr_ae (hT f)]
    exact h
  exact congr($key f) ▸ m.coeFn_mulLpL volume q (U f)

/-- **Fourier bounds are two-sided.** Let `p < ∞` and let `U` be a bounded operator
`Lᵖ(V; X) → L^q(V; X)` agreeing with the Fourier integral on `L¹ ∩ Lᵖ`. If `B` is a Fourier bound
for the complex Banach space `X` at the swapped exponents `(q, p)`, then `‖f‖_p ≤ B ‖U f‖_q`: by
Fourier inversion, `f` is up to a reflection the Fourier transform of `U f`. -/
theorem FourierBound.norm_le_mul_norm_apply [CompleteSpace X] (h : FourierBound X V q p B)
    (hp : p ≠ ∞) (hU : ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X)) (f : Lp X p (volume : Measure V)) :
    ‖f‖ ≤ B * ‖U f‖ := by
  -- Both sides are continuous in `f`, so it is enough to consider Schwartz functions.
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM hp) f
    (isClosed_le continuous_norm (U.continuous.norm.const_mul _)) fun φ ↦ ?_
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hφ := φ.coeFn_toLp hp₀ volume
  -- `ψ` is the Fourier transform of `φ` as a Schwartz function.
  set ψ : SchwartzMap V X := 𝓕 φ with hψ
  have hUφ : U (φ.toLp p) =ᵐ[volume] ψ := by
    rw [hψ, SchwartzMap.fourier_coe]
    exact (hU _ (φ.integrable.congr hφ.symm)).trans (.of_forall (Real.fourier_congr_ae hφ))
  have hinv : (φ : V → X) = (𝓕 ψ : SchwartzMap V X) ∘ Neg.neg := funext fun x ↦ by
    rw [Function.comp_apply, hψ, SchwartzMap.fourier_fourier_apply, neg_neg]
  rw [SchwartzMap.toLpCLM_apply]
  refine Lp.norm_le_mul_norm_of_eLpNorm_le hφ hUφ ?_
  rw [hinv, eLpNorm_comp_measurePreserving (𝓕 ψ).continuous.aestronglyMeasurable
    (Measure.measurePreserving_neg volume), SchwartzMap.fourier_coe]
  exact h.eLpNorm_fourier_le ψ.integrable (ψ.memLp q hq₀ volume)

end Extension

section Cutoff

variable [CompleteSpace X] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- Given a bounded Fourier extension on `Lᵖ` with finite `p`, the Fourier integrals of
finite-measure cutoffs converge in measure to the extension, also after mapping the fibre
into a common Banach space by `J`. The sets need only eventually contain almost every point. -/
theorem _root_.ContinuousLinearMap.tendstoInMeasure_fourier_indicator_compLp
    (U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V))
    (hU : ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X))
    (hp : p ≠ ∞) (J : X →L[ℂ] Y) (f : Lp X p (volume : Measure V))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {s : ι → Set V}
    (hs : ∀ i, MeasurableSet (s i)) (hfin : ∀ i, volume (s i) ≠ ∞)
    (hex : ∀ᵐ x, ∀ᶠ i in l, x ∈ s i) :
    TendstoInMeasure volume (fun i ↦ 𝓕 ((s i).indicator (J.compLp f : V → Y))) l
      (J.compLp (U f)) := by
  have hm (i : ι) := (Lp.memLp f).indicator (hs i).nullMeasurableSet
  have ht := TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le (v := f) (l := l) hp hm
    EventuallyEq.rfl (fun i ↦ .of_forall fun x ↦ norm_indicator_le_norm_self _ _)
    (hex.mono fun x hx ↦ tendsto_const_nhds.congr' (hx.mono fun i hi ↦
      (indicator_of_mem hi _).symm))
  have h := tendstoInMeasure_of_tendsto_Lp ((U.continuous.tendsto f).comp ht)
  refine (h.uniformContinuous_comp J.uniformContinuous).congr (fun i ↦ ?_)
    (J.coeFn_compLp' (U f)).symm
  have hi := (integrableOn_Lp_of_measure_ne_top f Fact.out (hfin i)).integrable_indicator (hs i)
  have he := (hm i).coeFn_toLp
  have hJ : (fun x ↦ J (((hm i).toLp _ : V → X) x)) =ᵐ[volume]
      (s i).indicator (J.compLp f : V → Y) := by
    filter_upwards [he, J.coeFn_compLp f] with x hx hJx
    rw [hx]
    by_cases hxi : x ∈ s i <;> simp [hxi, hJx]
  have hint := hi.congr he.symm
  filter_upwards [hU _ hint] with ξ hξ
  exact (congrArg J hξ).trans ((J.fourier_comp hint ξ).symm.trans (Real.fourier_congr_ae hJ ξ))

end Cutoff

section Compatibility

variable {X₀ X₁ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  {p₀ p₁ q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
  {U₀ : Lp X₀ p₀ (volume : Measure V) →L[ℂ] Lp X₀ q₀ (volume : Measure V)}
  {U₁ : Lp X₁ p₁ (volume : Measure V) →L[ℂ] Lp X₁ q₁ (volume : Measure V)}
  (hU₀ : ∀ f : Lp X₀ p₀ (volume : Measure V), Integrable (f : V → X₀) →
    (U₀ f : V → X₀) =ᵐ[volume] 𝓕 (f : V → X₀))
  (hU₁ : ∀ f : Lp X₁ p₁ (volume : Measure V), Integrable (f : V → X₁) →
    (U₁ f : V → X₁) =ᵐ[volume] 𝓕 (f : V → X₁))
  (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (J₀ : X₀ →L[ℂ] Y) (J₁ : X₁ →L[ℂ] Y)
  {f₀ : Lp X₀ p₀ (volume : Measure V)} {f₁ : Lp X₁ p₁ (volume : Measure V)}

include hU₀ hU₁ hp₀ hp₁

/-- If the sum in a common Banach space is integrable, the sum of the two Fourier
extensions represents its Fourier integral, even for nonintegrable summands. -/
theorem compLp_fourier_add_ae_eq_fourier {g : V → Y} (hg : Integrable g)
    (he : ⇑(J₀.compLp f₀) + ⇑(J₁.compLp f₁) =ᵐ[volume] g) :
    ⇑(J₀.compLp (U₀ f₀)) + ⇑(J₁.compLp (U₁ f₁)) =ᵐ[volume] 𝓕 g := by
  have hex : ∀ᵐ x : V, ∀ᶠ n in atTop, x ∈ spanningSets volume n :=
    .of_forall (eventually_mem_spanningSets volume)
  have hs := measurableSet_spanningSets (volume : Measure V)
  have hfin (n : ℕ) := (measure_spanningSets_lt_top (volume : Measure V) n).ne
  have ht := (U₀.tendstoInMeasure_fourier_indicator_compLp hU₀ hp₀ J₀ f₀ hs hfin hex).add
    (U₁.tendstoInMeasure_fourier_indicator_compLp hU₁ hp₁ J₁ f₁ hs hfin hex)
  have heq (n : ℕ) : 𝓕 ((spanningSets volume n).indicator g) =
      𝓕 ((spanningSets volume n).indicator ⇑(J₀.compLp f₀)) +
      𝓕 ((spanningSets volume n).indicator ⇑(J₁.compLp f₁)) := by
    rw [funext (Real.fourier_congr_ae
      ((ae_eq_restrict_iff_indicator_ae_eq (hs n)).1 (ae_restrict_of_ae he.symm))),
      Set.indicator_add']
    exact Integrable.fourier_add
      ((integrableOn_Lp_of_measure_ne_top _ Fact.out (hfin n)).integrable_indicator (hs n))
      ((integrableOn_Lp_of_measure_ne_top _ Fact.out (hfin n)).integrable_indicator (hs n))
  obtain ⟨k, hk, hlim⟩ := ht.exists_seq_tendsto_ae
  have hu := hg.tendstoUniformly_fourier_indicator hs hex
  filter_upwards [hlim] with ξ hξ
  exact tendsto_nhds_unique hξ (((hu.tendsto_at ξ).comp hk.tendsto_atTop).congr
    fun n ↦ congrFun (heq (k n)) ξ)

/-- **Compatibility of Fourier extensions.** When two functions agree in a common Banach
space, their Fourier extensions agree there too. Neither function has to be integrable. -/
theorem compLp_fourier_ae_eq_of_compLp_ae_eq
    (he : ⇑(J₀.compLp f₀) =ᵐ[volume] ⇑(J₁.compLp f₁)) :
    ⇑(J₀.compLp (U₀ f₀)) =ᵐ[volume] ⇑(J₁.compLp (U₁ f₁)) := by
  have hzero : ⇑(J₀.compLp f₀) + ⇑(J₁.compLp (-f₁)) =ᵐ[volume] (0 : V → Y) := by
    rw [← J₁.compLpₗ_apply, map_neg, compLpₗ_apply]
    filter_upwards [he, Lp.coeFn_neg (J₁.compLp f₁)] with x hx hneg
    rw [Pi.add_apply, hx, hneg, Pi.neg_apply, add_neg_cancel, Pi.zero_apply]
  have h := compLp_fourier_add_ae_eq_fourier hU₀ hU₁ hp₀ hp₁ J₀ J₁ (integrable_zero _ _ _) hzero
  rw [map_neg, ← J₁.compLpₗ_apply, map_neg, compLpₗ_apply] at h
  filter_upwards [h, Lp.coeFn_neg (J₁.compLp (U₁ f₁))] with x hx hneg
  rw [Pi.add_apply, hneg, Pi.neg_apply, ← sub_eq_add_neg] at hx
  exact sub_eq_zero.mp (hx.trans (by simp [Real.fourier_eq]))

end Compatibility

/-- For `p < ∞`, a bound `‖𝓕 f‖_q ≤ A ‖f‖_p` on `L¹ ∩ Lᵖ(V; X)` extends to a bounded operator, so
it is a Fourier bound. -/
theorem fourierBound_of_forall_eLpNorm_fourier_le [CompleteSpace X] (hp : p ≠ ∞)
    (h : ∀ f : V → X, Integrable f → MemLp f p →
      eLpNorm (𝓕 f) q volume ≤ A * eLpNorm f p volume) :
    FourierBound X V p q A := by
  -- The Fourier transform `L¹ → L^∞`, which takes the class of `f` to the class of `𝓕 f`.
  let T : Lp X 1 (volume : Measure V) →L[ℂ] Lp X ∞ (volume : Measure V) :=
    (BoundedContinuousFunction.toLpTop volume ℂ).comp (Real.Lp.fourierTransformCLM V X)
  have hT (f : Lp X 1 (volume : Measure V)) : (T f : V → X) =ᵐ[volume] 𝓕 (f : V → X) :=
    BoundedContinuousFunction.coeFn_toLpTop volume _
  have hbound (f : Lp X 1 (volume : Measure V)) (hf : MemLp f p volume) :
      eLpNorm (T.toLinearMap f) q volume ≤ A * eLpNorm f p volume := by
    rw [coe_coe, eLpNorm_congr_ae (hT f)]
    exact h f (L1.integrable_coeFn f) hf
  -- Extend `T` from the dense subspace `L¹ ∩ Lᵖ` of `Lᵖ`.
  refine ⟨LinearMap.strongTypeExtension T.toLinearMap A hbound,
    LinearMap.norm_strongTypeExtension_le _ _ _, fun g hg => ?_⟩
  have hgp : MemLp (hg.toL1 g : V → X) p volume := (Lp.memLp g).ae_eq hg.coeFn_toL1.symm
  have hgg : hgp.toLp (hg.toL1 g : V → X) = g := Lp.ext (hgp.coeFn_toLp.trans hg.coeFn_toL1)
  have hFg : 𝓕 (hg.toL1 g : V → X) = 𝓕 (g : V → X) := funext (Real.fourier_congr_ae hg.coeFn_toL1)
  have hext := LinearMap.strongTypeExtension_apply_of_memLp T.toLinearMap A hbound hp _ hgp
  rw [hgg] at hext
  exact hFg ▸ hext.trans (hT _)

/-- **Fourier bounds as inequalities.** For `p < ∞`, `A` is a Fourier bound for `X` at `(p, q)`
exactly when `‖𝓕 f‖_q ≤ A ‖f‖_p` for every `f ∈ L¹ ∩ Lᵖ(V; X)`. -/
theorem fourierBound_iff_forall_eLpNorm_fourier_le [CompleteSpace X] (hp : p ≠ ∞) :
    FourierBound X V p q A ↔ ∀ f : V → X, Integrable f → MemLp f p →
      eLpNorm (𝓕 f) q volume ≤ A * eLpNorm f p volume :=
  ⟨fun h _ hf hfp => h.eLpNorm_fourier_le hf hfp, fourierBound_of_forall_eLpNorm_fourier_le hp⟩

/-! ### Invariance under isometries of the domain -/

/-- A Fourier bound on `V` is a Fourier bound on every space `W` linearly isometric to `V`: the
Fourier integral commutes with the isometry. -/
theorem _root_.LinearIsometryEquiv.fourierBound_domain {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (L : V ≃ₗᵢ[ℝ] W) (h : FourierBound X V p q A) : FourierBound X W p q A := by
  obtain ⟨U, hUA, hU⟩ := fourierBound_iff.1 h
  have hL : MeasurePreserving L volume volume := L.measurePreserving
  have hL' : MeasurePreserving L.symm volume volume := L.symm.measurePreserving
  have hLL : L ∘ L.symm =ᵐ[volume] id := ae_of_all _ L.apply_symm_apply
  -- Conjugate `U` by the isometric isomorphisms `g ↦ g ∘ L` of `Lᵖ` and of `L^q`.
  let C : Lp X p (volume : Measure W) ≃ₗᵢ[ℂ] Lp X p (volume : Measure V) :=
    Lp.compMeasurePreservingₗᵢEquiv ℂ hL hL' hLL
  let D : Lp X q (volume : Measure W) ≃ₗᵢ[ℂ] Lp X q (volume : Measure V) :=
    Lp.compMeasurePreservingₗᵢEquiv ℂ hL hL' hLL
  refine .intro (((D.symm : _ →L[ℂ] _).comp U).comp (C : _ →L[ℂ] _)) ?_ fun f hf ↦ ?_
  · rwa [opNorm_comp_linearIsometryEquiv, opNorm_linearIsometryEquiv_comp]
  -- `C f = f ∘ L`, whose Fourier transform is `𝓕 f ∘ L`.
  have hCf : (C f : V → X) =ᵐ[volume] f ∘ L := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ f
  have hCf₁ : Integrable (C f : V → X) := (hL.integrable_comp_of_integrable hf).congr hCf.symm
  have hF (v : V) : 𝓕 (C f : V → X) v = 𝓕 (f : W → X) (L v) := by
    rw [Real.fourier_congr_ae hCf, Real.fourier_comp_linearIsometry]
  have hUC : (U (C f) : V → X) ∘ L.symm =ᵐ[volume] 𝓕 (C f : V → X) ∘ L.symm :=
    hL'.quasiMeasurePreserving.ae_eq_comp (hU _ hCf₁)
  -- `D⁻¹ (U (C f))` is `U (C f) ∘ L⁻¹`.
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ hL hL' hLL (U (C f)), hUC]
    with w h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  exact h₁.trans (h₂.trans (by rw [hF, LinearIsometryEquiv.apply_symm_apply]))

/-- **Fourier bounds are invariant under linear isometries** of the underlying space `V`. -/
theorem _root_.LinearIsometryEquiv.fourierBound_domain_iff {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (L : V ≃ₗᵢ[ℝ] W) : FourierBound X V p q A ↔ FourierBound X W p q A :=
  ⟨L.fourierBound_domain, L.symm.fourierBound_domain⟩

/-- **Fourier bounds only depend on the dimension.** Two finite-dimensional real inner product
spaces of the same dimension have the same Fourier bounds. -/
theorem fourierBound_congr_of_finrank_eq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (h : Module.finrank ℝ V = Module.finrank ℝ W) :
    FourierBound X V p q A ↔ FourierBound X W p q A :=
  ((stdOrthonormalBasis ℝ V).equiv (stdOrthonormalBasis ℝ W) (finCongr h)).fourierBound_domain_iff

/-! ### Examples -/

/-- Every complex Banach space has the Fourier bound `1` at `(1, ∞)`: `‖𝓕 f‖_∞ ≤ ‖f‖₁`. -/
theorem fourierBound_one_top [CompleteSpace X] : FourierBound X V 1 ∞ 1 :=
  fourierBound_of_forall_eLpNorm_fourier_le ENNReal.one_ne_top fun f _ _ => by
    simpa using eLpNorm_fourier_top_le f

/-- On a zero-dimensional space the Fourier integral is the identity, so every complex Banach space
has the Fourier bound `1` there at all exponents `(p, q)`. -/
theorem fourierBound_of_finrank_eq_zero [CompleteSpace X] (hV : Module.finrank ℝ V = 0) :
    FourierBound X V p q 1 := by
  refine (fourierBound_congr_of_finrank_eq (V := EuclideanSpace ℝ (Fin 0)) (by simp [hV])).1 ?_
  -- The volume of `ℝ⁰` is the Dirac mass at `0`, so every `Lʳ` seminorm, `r ≠ 0`, is the norm of
  -- the value at `0`, and the Fourier integral is the identity.
  have hnorm (g : EuclideanSpace ℝ (Fin 0) → X) {r : ℝ≥0∞} (hr : r ≠ 0) :
      eLpNorm g r volume = ‖g 0‖ₑ := by
    rw [volume_euclideanSpace_eq_dirac, eLpNorm_dirac _ _ hr]
  have hF (g : EuclideanSpace ℝ (Fin 0) → X) : 𝓕 g = g := by
    ext w
    rw [Real.fourier_eq, volume_euclideanSpace_eq_dirac, integral_dirac, Subsingleton.elim w 0]
    simp
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  -- Hence every `f ∈ Lᵖ` lies in `L^q`, and `f ↦ f` is an isometry `Lᵖ → L^q`.
  have hmem (f : Lp X p (volume : Measure (EuclideanSpace ℝ (Fin 0)))) : MemLp f q volume :=
    (memLp_iff_eLpNorm_of_ne_zero hq₀).2 (by rw [hnorm _ hq₀]; exact eNorm_lt_top)
  let U : Lp X p (volume : Measure (EuclideanSpace ℝ (Fin 0))) →L[ℂ] Lp X q volume :=
    LinearMap.mkContinuous
      { toFun f := (hmem f).toLp f
        map_add' f g := by
          rw [← MemLp.toLp_add]
          exact MemLp.toLp_congr _ _ (Lp.coeFn_add f g)
        map_smul' c f := by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c f) }
      1 fun f ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, one_mul, Lp.norm_def, hnorm _ hp₀,
          hnorm _ hq₀]
  refine .intro U (LinearMap.mkContinuous_norm_le _ zero_le_one _) fun f _ ↦ ?_
  rw [hF, LinearMap.mkContinuous_apply]
  exact (hmem f).coeFn_toLp

/-- Every complex Hilbert space has the Fourier bound `1` at `(2, 2)`, by Plancherel's theorem
`‖𝓕 f‖₂ = ‖f‖₂` on `L¹ ∩ L²`. -/
theorem fourierBound_two_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : FourierBound H V 2 2 1 :=
  fourierBound_of_forall_eLpNorm_fourier_le ENNReal.ofNat_ne_top fun _ hf hf₂ => by
    simp [hf.eLpNorm_fourier_two_eq hf₂]

/-- The scalar field has the Fourier bound `1` at `(p, p')` for `1 ≤ p ≤ 2`: this is the
Hausdorff–Young inequality `‖𝓕 f‖_{p'} ≤ ‖f‖_p`. -/
theorem fourierBound_complex (hp₂ : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) : FourierBound ℂ V p q 1 := by
  have : p.HolderConjugate q := ENNReal.holderTriple_iff p q 1 |>.2 (by rwa [inv_one])
  refine fourierBound_of_forall_eLpNorm_fourier_le (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
    fun f hf _ => ?_
  have h := hf.eLpNorm_fourier_le (Fact.out : 1 ≤ p) hp₂
  rw [ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)] at h
  simpa using h

/-! ### Necessity of conjugate exponents and of `p ≤ 2` -/

/-- A Fourier bound for a nonzero space bounds the scalar Fourier integral: test on `φ ⊗ x` for a
unit vector `x`. -/
theorem FourierBound.eLpNorm_fourier_complex_le [CompleteSpace X] [Nontrivial X]
    (h : FourierBound X V p q A) {φ : V → ℂ} (hφ : Integrable φ) (hφp : MemLp φ p) :
    eLpNorm (𝓕 φ) q volume ≤ A * eLpNorm φ p volume := by
  obtain ⟨x, hx⟩ := exists_norm_eq X zero_le_one
  have hnorm {r : ℝ≥0∞} {ψ : V → ℂ} :
      eLpNorm (fun y => ψ y • x) r volume = eLpNorm ψ r volume := by
    rw [eLpNorm_smul_const, ← ofReal_norm, hx, ENNReal.ofReal_one, mul_one]
  have h' := h.eLpNorm_fourier_le (hφ.smul_const x)
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
      (hnorm.trans_lt hφp.eLpNorm_lt_top))
  rwa [hnorm, funext (fourier_smul_const φ x), hnorm] at h'

/-- For `p < ∞`, a Fourier bound for a nonzero space is a Fourier bound for the scalar field. -/
theorem FourierBound.complex [CompleteSpace X] [Nontrivial X] (hp : p ≠ ∞)
    (h : FourierBound X V p q A) : FourierBound ℂ V p q A :=
  fourierBound_of_forall_eLpNorm_fourier_le hp fun _ hφ hφp => h.eLpNorm_fourier_complex_le hφ hφp

/-- **At `q = ∞` a scalar Fourier bound is a Fourier bound for every fibre.** For `p < ∞`, a Fourier
bound for `ℂ` at `(p, ∞)` is a Fourier bound for every complex Banach space `X`, since
`‖𝓕 f ξ‖ ≤ ∫ ‖f‖ = 𝓕 ‖f‖ 0`. -/
theorem FourierBound.of_complex_top [CompleteSpace X] (hp : p ≠ ∞) (h : FourierBound ℂ V p ∞ A) :
    FourierBound X V p ∞ A := by
  refine fourierBound_of_forall_eLpNorm_fourier_le hp fun f hf hfp => ?_
  -- The scalar function `φ = ‖f‖` satisfies `𝓕 φ 0 = ‖f‖₁` and `‖φ‖_p = ‖f‖_p`.
  set φ : V → ℂ := fun x => (‖f x‖ : ℂ)
  have hφ : Integrable φ := hf.norm.ofReal
  have hφp : eLpNorm φ p volume = eLpNorm f p volume :=
    eLpNorm_congr_norm_ae hφ.aestronglyMeasurable hf.aestronglyMeasurable
      (.of_forall fun x => by simp [φ])
  calc eLpNorm (𝓕 f) ∞ volume ≤ eLpNorm f 1 volume := eLpNorm_fourier_top_le f
    _ = ‖𝓕 φ 0‖ₑ := by
        rw [Real.fourier_apply_zero, integral_complex_ofReal, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), ofReal_integral_norm_eq_lintegral_eNorm hf,
          eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    _ ≤ eLpNorm (𝓕 φ) ∞ volume := hφ.continuous_fourier.continuousAt.eNorm_le_eLpNorm_top
    _ ≤ A * eLpNorm φ p volume := h.eLpNorm_fourier_le hφ
        ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
          (hφp.trans_lt hfp.eLpNorm_lt_top))
    _ = A * eLpNorm f p volume := by rw [hφp]

/-- **Fourier bounds only exist at conjugate exponents.** On a nontrivial space `V`, a nonzero
complex Banach space with a Fourier bound at `(p, q)` has `p⁻¹ + q⁻¹ = 1`: dilating a function by
`R` multiplies its `Lᵖ` norm by `R ^ (n / p)` and the `L^q` norm of its Fourier transform by
`R ^ (n - n / q)`, where `n` is the dimension of `V`. -/
theorem FourierBound.inv_add_inv_eq_one [CompleteSpace X] [Nontrivial X] [Nontrivial V]
    (h : FourierBound X V p q A) : p⁻¹ + q⁻¹ = 1 := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  -- Test the bound on the dilations `x ↦ g (R⁻¹ • x)` of the Gaussian `g`, its own transform.
  let g : SchwartzMap V ℂ := .gaussian (b := Real.pi) (by simpa using Real.pi_pos)
  have hgF : 𝓕 (g : V → ℂ) = g := by
    rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_gaussian_pi]
  have hnorm (r : ℝ≥0∞) (hr : r ≠ 0) : ∃ c : ℝ, 0 < c ∧ eLpNorm g r volume = ENNReal.ofReal c :=
    ⟨_, Real.rpow_pos_of_pos (ENNReal.toReal_rpow_inv_toReal_pos hr) _,
      SchwartzMap.eLpNorm_gaussian_pi hr⟩
  obtain ⟨a, ha, hga⟩ := hnorm p hp₀
  obtain ⟨b, hb, hgb⟩ := hnorm q hq₀
  have hexp : (Module.finrank ℝ V : ℝ) - Module.finrank ℝ V / q.toReal -
      Module.finrank ℝ V / p.toReal = 0 := by
    refine Real.eq_zero_of_forall_rpow_le (K := A * a / b) fun R hR ↦ ?_
    have hR' := inv_ne_zero hR.ne'
    have hle := h.eLpNorm_fourier_complex_le
      ((integrable_comp_smul_iff volume (g : V → ℂ) hR').2 g.integrable)
      ((memLp_iff_eLpNorm_of_ne_zero hp₀).2 (by
        rw [Measure.eLpNorm_comp_inv_smul volume _ hR.ne', hga]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
    rw [eLpNorm_fourier_comp_inv_smul _ hR, Measure.eLpNorm_comp_inv_smul volume _ hR.ne', hgF,
      hga, hgb, abs_of_pos hR] at hle
    -- Both sides are now products of nonnegative reals, so this is an inequality in `ℝ`.
    simp (disch := positivity) only [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul,
      ENNReal.ofReal_le_ofReal_iff] at hle
    rw [Real.rpow_sub hR, div_le_div_iff₀ (by positivity) hb]
    linarith
  have hn : (Module.finrank ℝ V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hreal : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
    have h₀ : (Module.finrank ℝ V : ℝ) * (1 - p.toReal⁻¹ - q.toReal⁻¹) = 0 := by
      linear_combination hexp
    linarith [(mul_eq_zero.1 h₀).resolve_left hn]
  rw [← ENNReal.toReal_eq_one_iff, ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp₀)
    (ENNReal.inv_ne_top.2 hq₀), ENNReal.toReal_inv, ENNReal.toReal_inv, hreal]

/-- **Fourier type needs `p ≤ 2`.** On a nontrivial space `V`, a nonzero complex Banach space with
a Fourier bound at `(p, q)` has `p ≤ 2`. -/
theorem FourierBound.le_two [CompleteSpace X] [Nontrivial X] [Nontrivial V]
    (h : FourierBound X V p q A) : p ≤ 2 := by
  have : p.HolderConjugate q := ENNReal.holderConjugate_iff.2 h.inv_add_inv_eq_one
  refine (exists_forall_eLpNorm_fourier_le_mul_iff (E := V) Fact.out).1
    ⟨A + 1, by simp, fun φ hφ => ?_⟩
  rw [ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)]
  by_cases hφp : MemLp φ p
  · exact (h.eLpNorm_fourier_complex_le hφ hφp).trans (by gcongr; exact le_self_add)
  · rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne', not_lt,
      top_le_iff] at hφp
    simp [hφp]

/-- If `X` has a Fourier bound at `(p, q)`, then the integrable functions are dense in `Lᵖ(V; X)`.
For `p = ∞` this holds because `X` or `V` is trivial. -/
theorem FourierBound.dense_setOf_integrable [CompleteSpace X] (h : FourierBound X V p q A) :
    Dense {f : Lp X p (volume : Measure V) | Integrable (f : V → X)} := by
  rcases eq_or_ne p ∞ with rfl | hp
  · refine dense_univ.mono fun f _ ↦ ?_
    rcases subsingleton_or_nontrivial X with _ | _
    · exact (integrable_zero V X volume).congr (.of_forall fun _ ↦ Subsingleton.elim _ _)
    rcases subsingleton_or_nontrivial V with _ | _
    · exact (Lp.memLp f).integrable le_top
    · exact absurd h.le_two (by simp)
  · simpa only [memLp_one_iff_integrable] using Lp.dense_setOf_memLp (E := X) (μ := volume) hp 1

/-- **Fourier type `1` only.** Let `p, q` be conjugate exponents and `V` a nonzero space. If a
nonzero complex Banach space `X` has no Fourier bound at `(p, q)` whenever `p, q < ∞`, then it has a
Fourier bound at `(p, q)` if and only if `q = ∞`, that is, `p = 1`. -/
theorem exists_fourierBound_iff_eq_top_of_forall_not_fourierBound [CompleteSpace X]
    [Nontrivial X] [Nontrivial V] (hpq : p⁻¹ + q⁻¹ = 1)
    (h : ∀ A, p ≠ ∞ → q ≠ ∞ → ¬ FourierBound X V p q A) :
    (∃ A, FourierBound X V p q A) ↔ q = ∞ := by
  refine ⟨fun ⟨A, hA⟩ ↦ by_contra fun hq ↦
    h A (hA.le_two.trans_lt ENNReal.ofNat_lt_top).ne hq hA, ?_⟩
  rintro rfl
  obtain rfl : p = 1 := by simpa using hpq
  exact ⟨1, fourierBound_one_top⟩

/-! ### Fourier bounds and tensor extensions -/

section Tensor

variable [CompleteSpace X] {T : Lp ℂ p (volume : Measure V) →L[ℂ] Lp ℂ q (volume : Measure V)}
  {U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V)}

/-- If `T` agrees with the scalar Fourier integral on `L¹ ∩ Lᵖ`, then for integrable `φ` the
elementary tensor `T φ ⊗ x` is the `X`-valued Fourier integral of `φ ⊗ x` almost everywhere. -/
theorem toSpanSingleton_compLp_ae_eq_fourier
    (hT : ∀ φ : Lp ℂ p (volume : Measure V), Integrable (φ : V → ℂ) →
      (T φ : V → ℂ) =ᵐ[volume] 𝓕 (φ : V → ℂ))
    (x : X) {φ : Lp ℂ p (volume : Measure V)} (hφ : Integrable (φ : V → ℂ)) :
    ((toSpanSingleton ℂ x).compLp (T φ) : V → X) =ᵐ[volume]
      𝓕 ((toSpanSingleton ℂ x).compLp φ : V → X) := by
  filter_upwards [(toSpanSingleton ℂ x).coeFn_compLp (T φ), hT φ hφ] with ξ h₁ h₂
  rw [h₁, toSpanSingleton_apply, h₂, Real.fourier_congr_ae ((toSpanSingleton ℂ x).coeFn_compLp φ),
    ← fourier_smul_const]
  simp only [toSpanSingleton_apply]

/-- On the simple functions of `Lᵖ(V; X)`, an operator acting on elementary tensors through an
extension `T` of the scalar Fourier integral is the `X`-valued Fourier integral. -/
private theorem apply_ae_eq_fourier_simpleFunc (hp : p ≠ ∞)
    (hT : ∀ φ : Lp ℂ p (volume : Measure V), Integrable (φ : V → ℂ) →
      (T φ : V → ℂ) =ᵐ[volume] 𝓕 (φ : V → ℂ))
    (hU : ∀ (φ : Lp ℂ p (volume : Measure V)) (x : X),
      U ((toSpanSingleton ℂ x).compLp φ) = (toSpanSingleton ℂ x).compLp (T φ))
    (F : Lp.simpleFunc X p (volume : Measure V)) :
    (U F : V → X) =ᵐ[volume] 𝓕 ((F : Lp X p (volume : Measure V)) : V → X) := by
  induction F using Lp.simpleFunc.induction hp with
  | indicatorConst c hs hμs =>
    -- The indicator of `s` with value `c` is the elementary tensor `𝟙_s ⊗ c`.
    set φ : Lp ℂ p (volume : Measure V) := indicatorConstLp p hs hμs.ne (1 : ℂ)
    have hφ : Integrable (φ : V → ℂ) := integrable_indicatorConstLp hs hμs.ne (1 : ℂ)
    have hc : (toSpanSingleton ℂ c).compLp φ = indicatorConstLp p hs hμs.ne c := by
      rw [compLp_indicatorConstLp, toSpanSingleton_apply, one_smul]
    rw [Lp.simpleFunc.coe_indicatorConst, ← hc, hU]
    exact toSpanSingleton_compLp_ae_eq_fourier hT c hφ
  | add hf hg _ hF hG =>
    have hi₁ : Integrable (hf.toLp _ : V → X) := SimpleFunc.integrable_toLp hp hf
    have hi₂ : Integrable (hg.toLp _ : V → X) := SimpleFunc.integrable_toLp hp hg
    rw [AddSubgroup.coe_add, map_add]
    filter_upwards [Lp.coeFn_add (U (SimpleFunc.toLp _ hf)) (U (SimpleFunc.toLp _ hg)), hF,
      hG] with ξ h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃, ← Pi.add_apply (𝓕 _), ← hi₁.fourier_add hi₂]
    exact (Real.fourier_congr_ae (Lp.coeFn_add _ _) ξ).symm

/-- **Tensor extensions of the Fourier integral.** Let `p < ∞` and let `T : Lᵖ(V) → L^q(V)` agree
with the scalar Fourier integral on `L¹ ∩ Lᵖ`. A bounded operator `U : Lᵖ(V; X) → L^q(V; X)` sending
each elementary tensor `φ ⊗ x` to `T φ ⊗ x` agrees with the `X`-valued Fourier integral on every
integrable `f ∈ Lᵖ(V; X)`. -/
theorem apply_ae_eq_fourier_of_forall_toSpanSingleton_compLp (hp : p ≠ ∞)
    (hT : ∀ φ : Lp ℂ p (volume : Measure V), Integrable (φ : V → ℂ) →
      (T φ : V → ℂ) =ᵐ[volume] 𝓕 (φ : V → ℂ))
    (hU : ∀ (φ : Lp ℂ p (volume : Measure V)) (x : X),
      U ((toSpanSingleton ℂ x).compLp φ) = (toSpanSingleton ℂ x).compLp (T φ))
    {f : Lp X p (volume : Measure V)} (hf : Integrable (f : V → X)) :
    (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X) := by
  -- The simple approximants `gₙ` of `f` converge to `f` both in `Lᵖ` and in `L¹`.
  borelize X
  have hfm : Measurable (f : V → X) := (Lp.stronglyMeasurable f).measurable
  have := (Lp.stronglyMeasurable f).separableSpace_range_union_singleton (b := (0 : X))
  set g : ℕ → SimpleFunc V X :=
    fun n => SimpleFunc.approxOn (f : V → X) hfm (range (f : V → X) ∪ {0}) 0 (by simp) n
  have hf₁ : MemLp (f : V → X) 1 volume := memLp_one_iff_integrable.2 hf
  have hgp (n : ℕ) : MemLp (g n) p volume := SimpleFunc.memLp_approxOn_range hfm (Lp.memLp f) n
  have hg₁ (n : ℕ) : Integrable (g n) :=
    memLp_one_iff_integrable.1 (SimpleFunc.memLp_approxOn_range hfm hf₁ n)
  -- Along a subsequence, `U gₙ → U f` almost everywhere, since `gₙ → f` in `Lᵖ`.
  have hLp : Tendsto (fun n => (hgp n).toLp (g n)) atTop (𝓝 f) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    exact (SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm hp hfm (Lp.memLp f).eLpNorm_lt_top).congr
      fun n => eLpNorm_congr_ae ((hgp n).coeFn_toLp.sub EventuallyEq.rfl).symm
  obtain ⟨ns, hns, hU_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((U.continuous.tendsto f).comp hLp)).exists_seq_tendsto_ae
  -- The Fourier integrals `𝓕 gₙ → 𝓕 f` uniformly, since `gₙ → f` in `L¹`.
  have hunif := hf.tendstoUniformly_fourier hg₁
    (SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm ENNReal.one_ne_top hfm hf₁.eLpNorm_lt_top)
  -- On each simple function, `U gₙ = 𝓕 gₙ` almost everywhere.
  have hsimple (n : ℕ) : (U ((hgp n).toLp (g n)) : V → X) =ᵐ[volume] 𝓕 ⇑(g n) := by
    have h := apply_ae_eq_fourier_simpleFunc hp hT hU (SimpleFunc.toLp (g n) (hgp n))
    rwa [Lp.simpleFunc.toLp_eq_toLp, funext (Real.fourier_congr_ae (hgp n).coeFn_toLp)] at h
  filter_upwards [hU_ae, ae_all_iff.2 hsimple] with ξ h₁ h₂
  exact tendsto_nhds_unique (Tendsto.congr (fun i => h₂ (ns i)) h₁)
    ((hunif.tendsto_at ξ).comp hns.tendsto_atTop)

/-- **Fourier bounds are tensor extensions of the scalar Fourier operator.** Let `p < ∞` and let
`T : Lᵖ(V) → L^q(V)` agree with the scalar Fourier integral on `L¹ ∩ Lᵖ`. Then `A` is a Fourier
bound for `X` at `(p, q)` exactly when `T` has a tensor extension `T_X` to `X` with `‖T_X‖ ≤ A`. -/
theorem fourierBound_iff_hasTensorExtension (hp : p ≠ ∞)
    (hT : ∀ φ : Lp ℂ p (volume : Measure V), Integrable (φ : V → ℂ) →
      (T φ : V → ℂ) =ᵐ[volume] 𝓕 (φ : V → ℂ)) :
    FourierBound X V p q A ↔ T.HasTensorExtension X ∧ ‖T.tensorExtension X‖ ≤ A := by
  refine ⟨fun ⟨U, hUA, hU⟩ => ?_, fun ⟨h, hA⟩ => ⟨_, hA, fun f hf =>
    apply_ae_eq_fourier_of_forall_toSpanSingleton_compLp hp hT
      h.tensorExtension_toSpanSingleton_compLp hf⟩⟩
  -- Both sides of the tensor identity are bounded in `φ` and agree for integrable `φ`.
  have htensor (x : X) : U.comp ((toSpanSingleton ℂ x).compLpL p volume) =
      ((toSpanSingleton ℂ x).compLpL q volume).comp T := by
    refine Lp.continuousLinearMap_ext_of_memLp (absurd · hp) (r := 1) fun φ hφ => Lp.ext ?_
    have hφ₁ : Integrable (φ : V → ℂ) := memLp_one_iff_integrable.1 hφ
    have hi : Integrable ((toSpanSingleton ℂ x).compLp φ : V → X) :=
      ((toSpanSingleton ℂ x).integrable_comp hφ₁).congr
        (EventuallyEq.symm ((toSpanSingleton ℂ x).coeFn_compLp φ))
    simp only [comp_apply, compLpL_apply]
    exact (hU _ hi).trans (toSpanSingleton_compLp_ae_eq_fourier hT x hφ₁).symm
  have hUT (φ : Lp ℂ p (volume : Measure V)) (x : X) :
      U ((toSpanSingleton ℂ x).compLp φ) = (toSpanSingleton ℂ x).compLp (T φ) :=
    congr($(htensor x) φ)
  have h : T.HasTensorExtension X := .intro U hUT
  exact ⟨h, (h.eq_tensorExtension_iff hp U).2 hUT ▸ hUA⟩

/-- **Fourier bounds pass to isomorphic copies of subspaces.** Let `p < ∞` and let `J : X → Y` be a
bounded operator between complex Banach spaces with `‖x‖ ≤ K ‖J x‖` for all `x`. A Fourier bound
`A` for `Y` gives the Fourier bound `K A ‖J‖` for `X`: the tensor extension of the scalar Fourier
operator passes from `Y` to `X`. -/
theorem FourierBound.of_antilipschitz {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] {J : X →L[ℂ] Y} {K : ℝ≥0} (hJ : AntilipschitzWith K J) (hp : p ≠ ∞)
    (h : FourierBound Y V p q A) : FourierBound X V p q (K * A * ‖J‖₊) := by
  cases subsingleton_or_nontrivial X with
  | inl _ => exact .intro 0 (by simp) fun f _ ↦ .of_forall fun _ ↦ Subsingleton.elim _ _
  | inr _ =>
    have : Nontrivial Y := hJ.injective.nontrivial
    obtain ⟨T, -, hT⟩ := h.complex hp
    obtain ⟨hTY, hA⟩ := (fourierBound_iff_hasTensorExtension hp hT).1 h
    refine (fourierBound_iff_hasTensorExtension hp hT).2 ⟨hTY.of_antilipschitz hp hJ, ?_⟩
    calc ‖T.tensorExtension X‖ ≤ K * ‖J‖ * ‖T.tensorExtension Y‖ :=
          hTY.norm_tensorExtension_le_of_antilipschitz hp hJ
      _ ≤ K * ‖J‖ * A := by gcongr
      _ = ↑(K * A * ‖J‖₊) := by
          rw [NNReal.coe_mul, NNReal.coe_mul, coe_nnNorm, mul_right_comm]

/-- **Fourier bounds pass to subspaces.** For `p < ∞`, a Fourier bound for a complex Banach space
`Y` is a Fourier bound for every complex Banach space `X` that embeds into `Y` by a linear
isometry `J : X →ₗᵢ[ℂ] Y`. -/
theorem FourierBound.of_linearIsometry {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (J : X →ₗᵢ[ℂ] Y) (hp : p ≠ ∞) (h : FourierBound Y V p q A) :
    FourierBound X V p q A := by
  have hJ : ‖J.toContinuousLinearMap‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact J.norm_toContinuousLinearMap_le
  refine (h.of_antilipschitz (J := J.toContinuousLinearMap) J.antilipschitzWith hp).mono ?_
  rw [one_mul]
  exact mul_le_of_le_one_right zero_le hJ

omit [CompleteSpace X] in
/-- A complex normed space with an isomorphism `e` to a Hilbert space has the Fourier bound
`‖e⁻¹‖ ‖e‖` at `(2, 2)`, by Plancherel's theorem in the Hilbert space. -/
theorem _root_.ContinuousLinearEquiv.fourierBound_two_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : X ≃L[ℂ] H) :
    FourierBound X V 2 2 (‖e.symm.toContinuousLinearMap‖₊ * ‖e.toContinuousLinearMap‖₊) := by
  have : CompleteSpace X := (e.isUniformEmbedding.completeSpace_congr e.surjective).2 inferInstance
  simpa using (TauCeti.fourierBound_two_two (V := V) (H := H)).of_antilipschitz
    (J := e.toContinuousLinearMap) e.antilipschitzWith ENNReal.ofNat_ne_top

end Tensor

end TauCeti
