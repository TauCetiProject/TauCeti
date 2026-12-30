/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Torus
public import TauCeti.Analysis.Normed.Module.TypeCotype.Kwapien
public import TauCeti.Analysis.Normed.Operator.RBounded.Translation
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.FourierType.Norm
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.Probability.RandomSums.Bochner
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Fourier type two characterizes Hilbert spaces

For a complex Hilbert space `H`, Plancherel's theorem makes the Fourier transform an isometry of
`L²(ℝᵈ; H)`, and Parseval's identity makes taking Fourier coefficients an isometry from
`L²(𝕋ᵈ; H)` to `ℓ²(ℤᵈ; H)`. If a complex Banach space `X` satisfies any one of these statements as
an inequality with some constant, in one direction only, then `X` is isomorphic to a Hilbert
space. For a nonzero finite-dimensional real inner product space `V` and a nonempty finite index
type `d`, the space `X` is isomorphic to a Hilbert space if and only if one of the following holds
with some constant `A`:

* `‖𝓕 f‖₂ ≤ A ‖f‖₂` on `L¹ ∩ L²(V; X)`, that is, `X` has Fourier type two
  (`TauCeti.exists_fourierBound_two_two_iff_exists_hilbert_equiv`);
* `‖∑ₙ eₙ • c n‖₂ ≤ A ‖c‖₂` for finitely supported `c : ℤᵈ →₀ X`
  (`TauCeti.exists_latticeBound_two_two_iff_exists_hilbert_equiv`);
* `‖f̂‖₂ ≤ A ‖f‖₂` for `f ∈ L²(𝕋ᵈ; X)`
  (`TauCeti.exists_torusBound_two_two_iff_exists_hilbert_equiv`);
* `‖c‖₂ ≤ A ‖∑ₙ eₙ • c n‖₂` for finitely supported `c : ℤᵈ →₀ X`
  (`TauCeti.exists_forall_eLpNorm_finsupp_two_le_iff_exists_hilbert_equiv`).

The isomorphism can be chosen with distortion at most the product of the Gaussian type-two and
cotype-two constants of `X` (`TauCeti.FourierBound.exists_hilbert_equiv`).

## The argument

On `V = ℝᵈ` the first three conditions hold with the same constants, and the last is the third one
tested on a dense set, so it is enough to consider the first. Let `U` be the bounded extension of
the Fourier transform to `L²(V; X)`. By Fourier inversion `U` is also bounded below,
`‖f‖₂ ≤ A ‖U f‖₂` (`TauCeti.FourierBound.norm_le_mul_norm_apply`), and it turns the translation
`f ↦ f (· + v)` into multiplication by the function `ξ ↦ 𝐞 ⟪v, ξ⟫` of modulus one
(`TauCeti.apply_ae_eq_fourierChar_smul_of_forall_ae_eq_fourier`). By Fubini's theorem such
multiplications preserve the random norms `(𝔼 ‖∑ᵢ γᵢ gᵢ‖²)^{1/2}` of finite families in
`L²(V; X)`, when the law of the coefficients `γᵢ` is invariant under scalars of modulus one. Hence
the family of all translations of `L²(V; X)` is R-bounded, with bound `A²`
(`TauCeti.FourierBound.familyBound_translations_le`). R-boundedness of the translations bounds the
Gaussian type-two and cotype-two constants of `X`
(`MeasureTheory.MemLp.tau_le_familyBound_translations_mul`,
`MeasureTheory.MemLp.cot_le_familyBound_translations_div`), and Kwapień's theorem gives the
isomorphism. Conversely, an isomorphism to a Hilbert space transports Plancherel's theorem
(`ContinuousLinearEquiv.fourierBound_two_two`).

## References

* S. Kwapień, *Isomorphic characterizations of inner product spaces by orthogonal series with
  vector valued coefficients*, Studia Math. 44 (1972), 583–595.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.3.5, pp. 94–95; Volume I, 2016, Section 2.1.
-/

public section

open MeasureTheory MeasureTheory.Measure UnitAddTorus
open TauCeti.RBounded TauCeti.TypeCotype
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

universe u

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

section Extension

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (1 ≤ q)] {A B : ℝ≥0}
  {U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V)}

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
  have hinv : (φ : V → X) = 𝓕 (𝓕 (φ : V → X)) ∘ Neg.neg := funext fun x ↦
    (congrFun (φ.continuous.fourierInv_fourier_eq φ.integrable (𝓕 φ).integrable) x).symm.trans
      (Real.fourierInv_eq_fourier_neg _ x)
  have key : eLpNorm φ p volume ≤ B * eLpNorm (𝓕 (φ : V → X)) q volume := by
    conv_lhs => rw [hinv]
    rw [eLpNorm_comp_measurePreserving (𝓕 (𝓕 φ)).continuous.aestronglyMeasurable
      (measurePreserving_neg volume)]
    exact h.eLpNorm_fourier_le (𝓕 φ).integrable ((𝓕 φ).memLp q hq₀ volume)
  rw [SchwartzMap.toLpCLM_apply, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hφ,
    eLpNorm_congr_ae (hU _ (φ.integrable.congr hφ.symm)), funext (Real.fourier_congr_ae hφ)]
  simpa using ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ((𝓕 φ).memLp q hq₀ volume).eLpNorm_ne_top) key

/-- **Fourier type two makes translations R-bounded.** If `A` is a Fourier bound for a complex
Banach space `X` at `(2, 2)` on `V`, then the family of all translations of `L²(V; X)` has family
bound at most `A²`, for every probability law on `ℂ` invariant under multiplication by scalars of
modulus one. -/
theorem FourierBound.familyBound_translations_le [CompleteSpace X] {ν : Measure ℂ}
    [IsProbabilityMeasure ν] (hν : SymmetricLaw ℂ id ν) (h : FourierBound X V 2 2 A) :
    familyBound ν 2 2 (translations ℂ X 2 (volume : Measure V)) ≤ A ^ 2 := by
  obtain ⟨U, hUA, hU⟩ := fourierBound_iff.1 h
  refine familyBound_le_of_forall fun k T hT x ↦ ?_
  choose v hv using fun i ↦ mem_translations_iff.1 (hT i)
  calc lawNorm ν 2 (fun i ↦ T i (x i))
      ≤ ENNReal.ofReal A * lawNorm ν 2 (fun i ↦ U (T i (x i))) :=
        U.toLinearMap.lawNorm_le_mul_comp (h.norm_le_mul_norm_apply ENNReal.ofNat_ne_top hU) _
    _ = ENNReal.ofReal A * lawNorm ν 2 (fun i ↦ U (x i)) := by
        rw [lawNorm_Lp_eq_eLpNorm_lawNorm (s := 2) ENNReal.ofNat_ne_top,
          lawNorm_Lp_eq_eLpNorm_lawNorm (s := 2) ENNReal.ofNat_ne_top]
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_all_iff.2 fun i ↦ apply_ae_eq_fourierChar_smul_of_forall_ae_eq_fourier
          ENNReal.ofNat_ne_top hU (hv i) (x i)] with ξ hξ
        rw [funext hξ]
        exact lawNorm_smul_of_forall_norm_eq_one hν (fun i ↦ Circle.norm_coe _) _
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal A * lawNorm ν 2 x) := by
        gcongr
        exact U.toLinearMap.lawNorm_comp_le (fun f ↦ U.le_of_opNorm_le hUA f) x
    _ = A ^ 2 * lawNorm ν 2 x := by
        rw [ENNReal.ofReal_coe_nnreal, sq, mul_assoc]

end Extension

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {A : ℝ≥0}

/-- A Fourier bound `A` at `(2, 2)` on a nonzero space bounds the Gaussian type-two and
cotype-two constants by `A²`. -/
private theorem FourierBound.gaussian_tau_cot_two_le [Nontrivial V] (h : FourierBound X V 2 2 A)
    {g : Measure ℂ} (hg : IsStandardGaussianLaw g) :
    tau X g 2 2 ≤ A ^ 2 ∧ cot X g 2 2 ≤ A ^ 2 := by
  have := hg.isProbabilityMeasure
  have := Module.Free.infinite ℝ V
  have hF := h.familyBound_translations_le hg.symmetricLaw
  have hg₂ : MemLp id 2 g := hg.memLp_id (by simp)
  have hτ := hg₂.tau_le_familyBound_translations_mul (X := X) (μ := (volume : Measure V))
  have hc := hg₂.cot_le_familyBound_translations_div (X := X) (μ := (volume : Measure V)) le_rfl
    (by simp [hg.eLpNorm_id_two])
  rw [hg.eLpNorm_id_two, mul_one] at hτ
  rw [hg.eLpNorm_id_two, div_one] at hc
  exact ⟨hτ.trans hF, hc.trans hF⟩

/-- **Fourier type two gives a Hilbert isomorphism.** A complex Banach space `X` with a Fourier
bound at `(2, 2)` on a nonzero finite-dimensional space is isomorphic to a Hilbert space, by an
isomorphism of distortion at most the product of the Gaussian type-two and cotype-two constants
of `X`. -/
theorem FourierBound.exists_hilbert_equiv [Nontrivial V] (h : FourierBound X V 2 2 A)
    {g : Measure ℂ} (hg : IsStandardGaussianLaw g) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (e : X ≃L[ℂ] H), ‖e.toContinuousLinearMap‖ₑ * ‖e.symm.toContinuousLinearMap‖ₑ ≤
        tau X g 2 2 * cot X g 2 2 := by
  obtain ⟨hτ, hc⟩ := h.gaussian_tau_cot_two_le hg
  exact exists_hilbert_equiv_of_gaussian_type_two_of_cotype_two hg
    (ne_top_of_le_ne_top (by finiteness) hτ) (ne_top_of_le_ne_top (by finiteness) hc)

/-- **Fourier type two characterizes Hilbert spaces.** A complex Banach space has a Fourier bound at
`(2, 2)` on a nonzero finite-dimensional space, that is, Fourier type two, if and only if it is
isomorphic to a Hilbert space. -/
theorem exists_fourierBound_two_two_iff_exists_hilbert_equiv [Nontrivial V] :
    (∃ A : ℝ≥0, FourierBound X V 2 2 A) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
        Nonempty (X ≃L[ℂ] H) := by
  refine ⟨fun ⟨A, h⟩ ↦ ?_, fun ⟨H, _, _, _, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := exists_isStandardGaussianLaw (𝕜 := ℂ)
    obtain ⟨H, _, _, _, e, -⟩ := h.exists_hilbert_equiv hg
    exact ⟨H, _, _, ‹_›, ⟨e⟩⟩
  · exact ⟨_, e.fourierBound_two_two⟩

variable {d : Type*} [Fintype d]

/-- **The upper polynomial bound characterizes Hilbert spaces.** For a nonempty finite `d`, a
complex Banach space `X` satisfies `‖∑ₙ eₙ • c n‖_{L²(𝕋ᵈ; X)} ≤ A ‖c‖_{ℓ²(ℤᵈ; X)}` for some `A` and
all finitely supported `c : ℤᵈ →₀ X` if and only if it is isomorphic to a Hilbert space. -/
theorem exists_latticeBound_two_two_iff_exists_hilbert_equiv [Nonempty d] :
    (∃ A : ℝ≥0, LatticeBound X d 2 2 A) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
        Nonempty (X ≃L[ℂ] H) := by
  simp only [latticeBound_two_two_iff_fourierBound,
    exists_fourierBound_two_two_iff_exists_hilbert_equiv]

/-- **Bessel's inequality characterizes Hilbert spaces.** For a nonempty finite `d`, a complex
Banach space `X` satisfies `‖f̂‖_{ℓ²(ℤᵈ; X)} ≤ A ‖f‖_{L²(𝕋ᵈ; X)}` for some `A` and all
`f ∈ L²(𝕋ᵈ; X)` if and only if it is isomorphic to a Hilbert space. -/
theorem exists_torusBound_two_two_iff_exists_hilbert_equiv [Nonempty d] :
    (∃ A : ℝ≥0, TorusBound X d 2 2 A) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
        Nonempty (X ≃L[ℂ] H) := by
  simp only [torusBound_two_two_iff_fourierBound,
    exists_fourierBound_two_two_iff_exists_hilbert_equiv]

/-- **The reverse polynomial bound characterizes Hilbert spaces.** For a nonempty finite `d`, a
complex Banach space `X` satisfies `‖c‖_{ℓ²(ℤᵈ; X)} ≤ A ‖∑ₙ eₙ • c n‖_{L²(𝕋ᵈ; X)}` for some `A` and
all finitely supported `c : ℤᵈ →₀ X` if and only if it is isomorphic to a Hilbert space. -/
theorem exists_forall_eLpNorm_finsupp_two_le_iff_exists_hilbert_equiv [Nonempty d] :
    (∃ A : ℝ≥0, ∀ c : (d → ℤ) →₀ X, eLpNorm c 2 Measure.count ≤
        A * eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun n x ↦ mFourier n t • x) 2 volume) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
        Nonempty (X ≃L[ℂ] H) := by
  simp only [← torusBound_iff_forall_finsupp (p := 2) ENNReal.ofNat_ne_top,
    exists_torusBound_two_two_iff_exists_hilbert_equiv]

end TauCeti
