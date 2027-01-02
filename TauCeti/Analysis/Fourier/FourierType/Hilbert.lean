/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Torus
public import TauCeti.Analysis.Normed.Module.TypeCotype.Kwapien
public import TauCeti.Analysis.Normed.Operator.RBounded.Translation
import TauCeti.Analysis.Fourier.FourierType.Extension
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
tested on a dense set, so it is enough to consider the first. Let `U` be the Fourier transform on
`L²(V; X)` (`TauCeti.FourierBound.fourierCLM`). By Fourier inversion `U` is also bounded below,
`‖f‖₂ ≤ A ‖U f‖₂` (`TauCeti.FourierBound.norm_le_mul_norm_fourierCLM`), and it turns the translation
`f ↦ f (· + v)` into multiplication by the function `ξ ↦ 𝐞 ⟪v, ξ⟫` of modulus one
(`TauCeti.FourierBound.coeFn_fourierCLM_translateLp`). By Fubini's theorem such
multiplications preserve the random norms `(𝔼 ‖∑ᵢ γᵢ gᵢ‖²)^{1/2}` of finite families in
`L²(V; X)`, when the coefficients `γᵢ` are independent with a common law that is invariant under
scalars of modulus one. Hence the family of all translations of `L²(V; X)` is R-bounded, with bound
`A²` (`TauCeti.FourierBound.familyBound_translations_le`). R-boundedness of the translations bounds
the Gaussian type-two and cotype-two constants of `X`
(`MeasureTheory.MemLp.tau_le_familyBound_translations_mul`,
`MeasureTheory.MemLp.cot_le_familyBound_translations_div`) by `A²`
(`TauCeti.FourierBound.gaussian_tau_cot_two_le`), and Kwapień's theorem gives the isomorphism.
Conversely, an isomorphism to a Hilbert space transports Plancherel's theorem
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

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {A : ℝ≥0}

/-- **Fourier type two makes translations R-bounded.** If `A` is a Fourier bound for a complex
Banach space `X` at `(2, 2)` on `V`, then the family of all translations of `L²(V; X)` has family
bound at most `A²`, for every σ-finite measure on `ℂ` invariant under multiplication by scalars of
modulus one, in particular for every such probability law. -/
theorem FourierBound.familyBound_translations_le {ν : Measure ℂ} [SigmaFinite ν]
    (hν : SymmetricLaw ℂ id ν) (h : FourierBound X V 2 2 A) :
    familyBound ν 2 2 (translations ℂ X 2 (volume : Measure V)) ≤ A ^ 2 := by
  let U := h.fourierCLM
  refine familyBound_le_of_forall fun k T hT x ↦ ?_
  choose v hv using fun i ↦ mem_translations_iff.1 (hT i)
  have hTv (i) : T i (x i) = volume.translateLp 2 (v i) (x i) :=
    Lp.ext ((hv i (x i)).trans (coeFn_translateLp (v i) (x i)).symm)
  calc lawNorm ν 2 (fun i ↦ T i (x i))
      ≤ ENNReal.ofReal A * lawNorm ν 2 (fun i ↦ U (T i (x i))) :=
        U.toLinearMap.lawNorm_le_mul_comp (h.norm_le_mul_norm_fourierCLM h) _
    _ = ENNReal.ofReal A * lawNorm ν 2 (fun i ↦ U (x i)) := by
        rw [lawNorm_Lp_eq_eLpNorm_lawNorm (s := 2) ENNReal.ofNat_ne_top,
          lawNorm_Lp_eq_eLpNorm_lawNorm (s := 2) ENNReal.ofNat_ne_top]
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_all_iff.2 fun i ↦ h.coeFn_fourierCLM_translateLp (v i) (x i)] with ξ hξ
        simp only [hTv, U, hξ]
        exact lawNorm_smul_of_forall_norm_eq_one hν (fun i ↦ Circle.norm_coe _) _
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal A * lawNorm ν 2 x) := by
        gcongr
        exact U.toLinearMap.lawNorm_comp_le (U.le_of_opNorm_le h.norm_fourierCLM_le) x
    _ = A ^ 2 * lawNorm ν 2 x := by
        rw [ENNReal.ofReal_coe_nnreal, sq, mul_assoc]

/-- **Fourier type two gives Gaussian type and cotype two.** A Fourier bound `A` at `(2, 2)` on a
nonzero space, for a complex Banach space `X`, bounds the Gaussian type-two and cotype-two
constants of `X` by `A²`. -/
theorem FourierBound.gaussian_tau_cot_two_le [Nontrivial V] (h : FourierBound X V 2 2 A)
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
