/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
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
(`TauCeti.eq_of_forall_ae_eq_fourier`), because `L¹ ∩ Lᵖ` is dense in `Lᵖ`. In the inequality
form a Fourier bound for `Y` passes to every space that embeds into `Y` by a linear isometry
(`TauCeti.FourierBound.of_linearIsometry`), since the Fourier integral commutes with it. The
Fourier integral also commutes with linear isometries of the domain, so a Fourier bound only
depends on `V` up to linear isometry (`LinearIsometryEquiv.fourierBound_domain_iff`), that is, only
on the dimension of `V` (`TauCeti.fourierBound_congr_of_finrank_eq`).

The basic examples are:

* every complex Banach space at `(1, ∞)` with constant `1`, from `‖𝓕 f‖_∞ ≤ ‖f‖₁`
  (`TauCeti.fourierBound_one_top`);
* every complex Hilbert space at `(2, 2)` with constant `1`, by Plancherel's theorem
  (`TauCeti.fourierBound_two_two`);
* the scalar field at `(p, p')` for `1 ≤ p ≤ 2` with constant `1`, by the Hausdorff–Young
  inequality (`TauCeti.fourierBound_complex`);
* every complex Banach space on a zero-dimensional space at all exponents `(p, q)` with
  constant `1`, where the Fourier integral is the identity
  (`TauCeti.fourierBound_of_finrank_eq_zero`).

A Fourier bound for a nonzero `X` restricts to scalar functions `φ ⊗ x`, `‖x‖ = 1`, so it is a
Fourier bound for the scalar field (`TauCeti.FourierBound.complex`). By the failure of the
Hausdorff–Young inequality for `p > 2`, a nonzero space can therefore have a Fourier bound at the
conjugate exponents `(p, p')` only for `p ≤ 2` (`TauCeti.FourierBound.le_two`), which is why
Fourier type is only considered for `1 ≤ p ≤ 2`. Nor has a nonzero space a Fourier bound with
`p = ∞` on a nonzero `V`, whatever `q` (`TauCeti.FourierBound.ne_top`): the Gaussians
`exp (-b ‖x‖²)` with `0 < Re b` are bounded by `1`, while their Fourier transforms are unbounded
in `L^q`. Hence a nonzero space with no Fourier bound at
finite conjugate exponents has a Fourier bound at `(p, p')` exactly when `p = 1`
(`TauCeti.exists_fourierBound_iff_eq_top_of_forall_not_fourierBound`).

Fourier type is a property of the scalar Fourier operator `T : Lᵖ(V) → L^q(V)` acting on the
fibre. A bounded operator on `Lᵖ(V; X)` which sends each elementary tensor `φ ⊗ x` to `T φ ⊗ x`
agrees with the Fourier integral on all of `L¹ ∩ Lᵖ(V; X)`
(`TauCeti.apply_ae_eq_fourier_of_forall_toSpanSingleton_compLp`): approximate in `L¹` and in
`Lᵖ` at once by simple functions. Hence `A` is a Fourier bound for `X` exactly when `T` has a
tensor extension to `X` of norm at most `A` (`TauCeti.fourierBound_iff_hasTensorExtension`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Section 2.4, on Fourier type.
* J. Peetre, *Sur la transformation de Fourier des fonctions à valeurs vectorielles*, Rend. Sem.
  Mat. Univ. Padova 42 (1969).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

/-- `A` is a *Fourier bound* for the complex normed space `X` at the exponents `(p, q)` on `V`:
some bounded operator `U : Lᵖ(V; X) → L^q(V; X)` with `‖U‖ ≤ A` agrees almost everywhere with the
Fourier integral `𝓕 f` on every integrable `f ∈ Lᵖ(V; X)`. For `q = p'` the conjugate exponent this
says that `X` has Fourier type `p` with constant at most `A`.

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

/-- **Uniqueness on the dense core.** For `p < ∞`, two bounded operators `Lᵖ(V; X) → L^q(V; X)`
which agree with the Fourier integral on `L¹ ∩ Lᵖ` are equal. -/
theorem eq_of_forall_ae_eq_fourier (hp : p ≠ ∞)
    {U U' : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V)}
    (hU : ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X))
    (hU' : ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U' f : V → X) =ᵐ[volume] 𝓕 (f : V → X)) :
    U = U' :=
  Lp.continuousLinearMap_ext_of_memLp hp (r := 1) fun f hf =>
    Lp.ext ((hU f (memLp_one_iff_integrable.1 hf)).trans
      (hU' f (memLp_one_iff_integrable.1 hf)).symm)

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

/-- **Fourier bounds pass to subspaces.** For `p < ∞`, a Fourier bound for a complex Banach space
`Y` is a Fourier bound for every complex Banach space `X` that embeds into `Y` by a linear
isometry `J : X →ₗᵢ[ℂ] Y`. -/
theorem FourierBound.of_linearIsometry [CompleteSpace X] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] (J : X →ₗᵢ[ℂ] Y) (hp : p ≠ ∞)
    (h : FourierBound Y V p q A) : FourierBound X V p q A := by
  refine fourierBound_of_forall_eLpNorm_fourier_le hp fun f hf hfp => ?_
  have hJf : 𝓕 (fun x => J (f x)) = fun ξ => J (𝓕 f ξ) :=
    funext (J.toContinuousLinearMap.fourier_comp hf)
  have key := h.eLpNorm_fourier_le (f := fun x => J (f x))
    (J.toContinuousLinearMap.integrable_comp hf)
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
      ((J.eLpNorm_comp f p volume).trans_lt hfp.eLpNorm_lt_top))
  rwa [hJf, J.eLpNorm_comp, J.eLpNorm_comp] at key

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

/-! ### Necessity of `p ≤ 2` -/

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

/-- **Fourier type needs `p ≤ 2`.** On a nontrivial space `V`, a nonzero complex Banach space with
a Fourier bound at the conjugate exponents `(p, p')` has `p ≤ 2`. -/
theorem FourierBound.le_two [CompleteSpace X] [Nontrivial X] [Nontrivial V] (hpq : p⁻¹ + q⁻¹ = 1)
    (h : FourierBound X V p q A) : p ≤ 2 := by
  have : p.HolderConjugate q := ENNReal.holderTriple_iff p q 1 |>.2 (by rwa [inv_one])
  refine (exists_forall_eLpNorm_fourier_le_mul_iff (E := V) Fact.out).1
    ⟨A + 1, by simp, fun φ hφ => ?_⟩
  rw [ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)]
  by_cases hφp : MemLp φ p
  · exact (h.eLpNorm_fourier_complex_le hφ hφp).trans (by gcongr; exact le_self_add)
  · rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne', not_lt,
      top_le_iff] at hφp
    simp [hφp]

section Gaussian

open SchwartzMap

/-- The Fourier transforms of the Gaussians `exp (-b ‖x‖²)` with `0 < Re b` are unbounded in
`L^∞`: at `b = 1 / r` the value at `0` is `(π r) ^ (n / 2)`. -/
private theorem exists_lt_eLpNorm_fourier_gaussian_top [Nontrivial V] (A : ℝ≥0) :
    ∃ (b : ℂ) (hb : 0 < b.re), (A : ℝ≥0∞) < eLpNorm (𝓕 ⇑(gaussian hb : 𝓢(V, ℂ))) ∞ volume := by
  set n : ℝ := (Module.finrank ℝ V : ℝ)
  have hn : 0 < n := by simpa [n] using Module.finrank_pos (R := ℝ) (M := V)
  have hlim : Tendsto (fun r : ℝ ↦ (Real.pi * r) ^ (n / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hn)).comp (tendsto_id.const_mul_atTop Real.pi_pos)
  obtain ⟨r, hr, hr0⟩ := ((hlim.eventually_gt_atTop (A : ℝ)).and (eventually_gt_atTop 0)).exists
  have hb : 0 < ((r⁻¹ : ℝ) : ℂ).re := by simpa using hr0
  refine ⟨_, hb, lt_of_not_ge fun hle ↦ ?_⟩
  -- The transform is continuous, so its value at `0` is bounded by its essential supremum.
  have hc : Continuous (𝓕 ⇑(gaussian hb : 𝓢(V, ℂ))) := (integrable _).continuous_fourier
  rw [eLpNorm_exponent_top hc.aestronglyMeasurable] at hle
  have hae : ∀ᵐ x ∂(volume : Measure V), ‖𝓕 ⇑(gaussian hb : 𝓢(V, ℂ)) x‖ₑ ≤ A :=
    ae_le_eLpNormEssSup.mono fun x hx ↦ hx.trans hle
  have h0 : ‖𝓕 ⇑(gaussian hb : 𝓢(V, ℂ)) 0‖ₑ ≤ A :=
    (isClosed_le hc.eNorm continuous_const).closure_subset_iff.2 subset_rfl
      (Measure.dense_of_ae hae 0)
  have hpow : ((Real.pi : ℂ) / ((r⁻¹ : ℝ) : ℂ)) ^ ((Module.finrank ℝ V : ℂ) / 2) =
      (((Real.pi * r) ^ (n / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_inv, div_inv_eq_mul]
    push_cast
    rfl
  rw [coe_gaussian, fourier_gaussian_innerProductSpace hb, hpow, norm_zero] at h0
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_div, Complex.exp_zero, mul_one] at h0
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal] at h0
  exact h0.not_gt hr

omit [Fact (1 ≤ q)] in
/-- The Fourier transforms of the Gaussians `exp (-b ‖x‖²)` with `0 < Re b` are unbounded in
`L^q`, `0 < q < ∞`: for `b = 1 / r + i` and `r → ∞` the `L^q` norm grows like `r ^ (n / (2 q))`. -/
private theorem exists_lt_eLpNorm_fourier_gaussian [Nontrivial V] (hq0 : q ≠ 0) (hq : q ≠ ∞)
    (A : ℝ≥0) :
    ∃ (b : ℂ) (hb : 0 < b.re), (A : ℝ≥0∞) < eLpNorm (𝓕 ⇑(gaussian hb : 𝓢(V, ℂ))) q volume := by
  set n : ℝ := (Module.finrank ℝ V : ℝ)
  have hn : 0 < n := by simpa [n] using Module.finrank_pos (R := ℝ) (M := V)
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have h₁ : Tendsto (fun r : ℝ ↦ Real.pi ^ (n / 2) /
      (Real.pi * r⁻¹ * q.toReal) ^ (n / (2 * q.toReal))) atTop atTop := by
    have hc : 0 < Real.pi ^ (n / 2) / (Real.pi * q.toReal) ^ (n / (2 * q.toReal)) := by
      positivity
    refine ((tendsto_rpow_atTop (by positivity : 0 < n / (2 * q.toReal))).const_mul_atTop
      hc).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [show Real.pi * r⁻¹ * q.toReal = Real.pi * q.toReal * r⁻¹ by ring,
      Real.mul_rpow (x := Real.pi * q.toReal) (by positivity) (by positivity),
      Real.inv_rpow hr.le]
    field_simp
  -- The modulus `‖1 / r + i‖` tends to `1`.
  have h₂ : Tendsto (fun r : ℝ ↦ ‖((r⁻¹ : ℝ) : ℂ) + Complex.I‖) atTop (𝓝 1) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
      |>.add_const Complex.I).norm
  obtain ⟨r, hr, hr0⟩ := (((h₁.atTop_mul_pos one_pos (by
    simpa using h₂.rpow_const (p := n / q.toReal - n / 2) (.inl one_ne_zero))).eventually_gt_atTop
      (A : ℝ)).and (eventually_gt_atTop 0)).exists
  have hb : 0 < (((r⁻¹ : ℝ) : ℂ) + Complex.I).re := by simpa using hr0
  refine ⟨_, hb, ?_⟩
  rw [eLpNorm_fourier_gaussian hb hq0 hq, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top]
  simpa [n] using hr

/-- **No Fourier bound at `p = ∞`.** On a nontrivial space `V`, a nonzero complex Banach space has
no Fourier bound with source exponent `p = ∞`, whatever the target exponent `q`. -/
theorem FourierBound.ne_top [CompleteSpace X] [Nontrivial X] [Nontrivial V]
    (h : FourierBound X V p q A) : p ≠ ∞ := by
  rintro rfl
  -- The Gaussians are bounded by `1`, so their Fourier transforms are bounded by `A` in `L^q`.
  have hle {b : ℂ} (hb : 0 < b.re) : eLpNorm (𝓕 ⇑(gaussian hb : 𝓢(V, ℂ))) q volume ≤ A := by
    refine (h.eLpNorm_fourier_complex_le (integrable _)
      ((gaussian hb : 𝓢(V, ℂ)).memLp ∞ ENNReal.top_ne_zero volume)).trans
      (mul_le_of_le_one_right' ?_)
    rw [← ENNReal.ofReal_one,
      eLpNorm_exponent_top (gaussian hb : 𝓢(V, ℂ)).continuous.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ ?_)
    rw [norm_gaussian_apply, Real.exp_le_one_iff]
    nlinarith [sq_nonneg ‖x‖]
  obtain ⟨b, hb, hA⟩ := if hq : q = ∞ then
      hq ▸ exists_lt_eLpNorm_fourier_gaussian_top (V := V) A
    else
      exists_lt_eLpNorm_fourier_gaussian (V := V) (zero_lt_one.trans_le Fact.out).ne' hq A
  exact (hle hb).not_gt hA

end Gaussian

/-- **Fourier type `1` only.** Let `p, q` be conjugate exponents and `V` a nonzero space. If a
nonzero complex Banach space `X` has no Fourier bound at `(p, q)` whenever `p, q < ∞`, then it has a
Fourier bound at `(p, q)` if and only if `q = ∞`, that is, `p = 1`. -/
theorem exists_fourierBound_iff_eq_top_of_forall_not_fourierBound [CompleteSpace X]
    [Nontrivial X] [Nontrivial V] (hpq : p⁻¹ + q⁻¹ = 1)
    (h : ∀ A, p ≠ ∞ → q ≠ ∞ → ¬ FourierBound X V p q A) :
    (∃ A, FourierBound X V p q A) ↔ q = ∞ := by
  refine ⟨fun ⟨A, hA⟩ ↦ by_contra fun hq ↦
    h A ((hA.le_two hpq).trans_lt ENNReal.ofNat_lt_top).ne hq hA, ?_⟩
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
    refine Lp.continuousLinearMap_ext_of_memLp hp (r := 1) fun φ hφ => Lp.ext ?_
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

end Tensor

end TauCeti
