/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Basic
public import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.Analysis.Fourier.Continuous

/-!
# Duality for Fourier type

Let `V` be a finite-dimensional real inner product space with its Lebesgue measure, `X` a complex
Banach space and `1 ≤ p < ∞` with conjugate exponent `q`. This file proves that `X` and its dual
`X⋆` have the same Fourier bounds at `(p, q)`
(`TauCeti.fourierBound_strongDual_iff`). For `1 ≤ p ≤ 2` this says that `X` has Fourier type `p`
exactly when `X⋆` has, with the same constant. It also moves the Fourier transform
`TauCeti.FourierBound.fourierCLM` across the integral pairings of `Lᵖ` with `L^q`, for all exponents
with a Fourier bound.

* `TauCeti.FourierBound.strongDual`: a Fourier bound for `X` is one for `X⋆`. For an integrable
  `G ∈ Lᵖ(V; X⋆)`, the continuous function `𝓕 G` is normed in `L^q(V; X⋆)` by its pairings with
  the integrable simple functions `g : V → X`
  (`MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le`),
  without knowing beforehand that `𝓕 G ∈ L^q`. By the self-duality of the Fourier integral
  (`MeasureTheory.Integrable.integral_bilin_fourier_eq`) and Hölder's inequality,
  `|∫ 𝓕 G (g)| = |∫ G (𝓕 g)| ≤ ‖G‖_p ‖𝓕 g‖_q ≤ A ‖G‖_p ‖g‖_p`.
* `TauCeti.FourierBound.of_strongDual`: conversely, a Fourier bound for `X⋆` is one for `X⋆⋆`,
  and hence for `X`, which embeds isometrically into `X⋆⋆`
  (`TauCeti.FourierBound.of_linearIsometry`).
* `TauCeti.FourierBound.integral_bilin_fourierCLM_eq`: if `X` and `Y` have Fourier bounds at the
  same exponents `(p, q)`, then `∫ M (𝓕 f) g = ∫ M f (𝓕 g)` for `f ∈ Lᵖ(V; X)`, `g ∈ Lᵖ(V; Y)` and a
  bounded bilinear map `M : X × Y → Z`. If `Z` is not complete, then both integrals are zero by
  convention.
* `TauCeti.FourierBound.bochnerDualMap_comp_fourierCLM`: if `X` and `X⋆` both have Fourier bounds at
  the same conjugate exponents `(p, q)`, then the adjoint of the Fourier transform of `X` sends the
  functional on `L^q(V; X)` represented by `G ∈ Lᵖ(V; X⋆)` to the functional on `Lᵖ(V; X)`
  represented by the Fourier transform of `G`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Proposition 2.4.16.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A B : ℝ≥0}

/-! ### The multiplication formula -/

section Multiplication

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- **The multiplication formula.** Let the complex Banach spaces `X` and `Y` have Fourier bounds at
the same exponents `(p, q)`. For a bounded bilinear map `M : X × Y → Z`, `f ∈ Lᵖ(V; X)` and
`g ∈ Lᵖ(V; Y)`, the Fourier transform can be moved from `f` to `g`:
`∫ M (𝓕 f ξ) (g ξ) dξ = ∫ M (f x) (𝓕 g x) dx`. These are Bochner integrals in `Z`. If `Z` is not
complete, then both are zero by Mathlib's convention and the formula has no content. -/
theorem FourierBound.integral_bilin_fourierCLM_eq (h : FourierBound X V p q A)
    (h' : FourierBound Y V p q B) (M : X →L[ℂ] Y →L[ℂ] Z) (f : Lp X p (volume : Measure V))
    (g : Lp Y p (volume : Measure V)) :
    ∫ ξ, M (h.fourierCLM f ξ) (g ξ) = ∫ x, M (f x) (h'.fourierCLM g x) := by
  by_cases hZ : CompleteSpace Z
  swap; · simp only [integral_of_not_completeSpace hZ]
  -- For integrable `f` and `g` this is the multiplication formula for the Fourier integral.
  have key {f : Lp X p (volume : Measure V)} {g : Lp Y p (volume : Measure V)}
      (hf : Integrable (f : V → X)) (hg : Integrable (g : V → Y)) :
      ∫ ξ, M (h.fourierCLM f ξ) (g ξ) = ∫ x, M (f x) (h'.fourierCLM g x) := by
    calc ∫ ξ, M (h.fourierCLM f ξ) (g ξ) = ∫ ξ, M (𝓕 (f : V → X) ξ) (g ξ) := by
          refine integral_congr_ae ?_
          filter_upwards [h.coeFn_fourierCLM hf] with ξ hξ
          rw [hξ]
      _ = ∫ x, M (f x) (𝓕 (g : V → Y) x) := hf.integral_bilin_fourier_eq hg M
      _ = ∫ x, M (f x) (h'.fourierCLM g x) := by
          refine integral_congr_ae ?_
          filter_upwards [h'.coeFn_fourierCLM hg] with x hx
          rw [hx]
  -- If `X` or `V` is trivial, then `p` and `q` need not be conjugate, but the formula is direct.
  rcases subsingleton_or_nontrivial X with _ | _
  · have hM (x : X) (y : Y) : M x y = 0 := by rw [Subsingleton.elim x 0, M.map_zero₂]
    simp only [hM]
  rcases subsingleton_or_nontrivial V with _ | _
  · exact key ((Lp.memLp f).integrable Fact.out) ((Lp.memLp g).integrable Fact.out)
  -- Otherwise both sides are bounded bilinear maps of `(f, g)`, and integrable functions are dense.
  have : p.HolderConjugate q := ENNReal.holderConjugate_iff.2 h.inv_add_inv_eq_one
  let S : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V) →L[ℂ] Z :=
    (M.lpPairing volume q p).bilinearComp h.fourierCLM (.id ℂ _)
  let T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V) →L[ℂ] Z :=
    (M.lpPairing volume p q).bilinearComp (.id ℂ _) h'.fourierCLM
  have hS (f g) : S f g = ∫ ξ, M (h.fourierCLM f ξ) (g ξ) := by
    rw [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
      M.lpPairing_eq_integral]
  have hT (f g) : T f g = ∫ x, M (f x) (h'.fourierCLM g x) := by
    rw [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
      M.lpPairing_eq_integral]
  have hST : Function.uncurry (fun f g ↦ S f g) = Function.uncurry fun f g ↦ T f g :=
    S.continuous₂.ext_on (h.dense_setOf_integrable.prod h'.dense_setOf_integrable) T.continuous₂
      fun ⟨f, g⟩ ⟨hf, hg⟩ ↦ by
        rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hS, hT, key hf hg]
  rw [← hS, ← hT]
  exact congrFun hST (f, g)

end Multiplication

/-! ### The dual space -/

variable [p.HolderConjugate q]

/-- **Fourier bounds pass to the dual.** For conjugate exponents `p < ∞` and `q`, a Fourier bound
for the complex Banach space `X` at `(p, q)` is a Fourier bound for its dual `X⋆`. -/
theorem FourierBound.strongDual (hp : p ≠ ∞) (h : FourierBound X V p q A) :
    FourierBound (StrongDual ℂ X) V p q A := by
  refine fourierBound_of_forall_eLpNorm_fourier_le hp fun G hG _ => ?_
  -- Test the continuous function `𝓕 G` against integrable simple functions `g : V → X`.
  refine hG.continuous_fourier.aestronglyMeasurable
    |>.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le (p := p) fun g hg => ?_
  have hgp : MemLp g p volume :=
    (SimpleFunc.memLp_iff_integrable hp).2 hg
  -- Move the Fourier integral from `G` to `g`.
  have hself := hG.integral_bilin_fourier_eq hg (ContinuousLinearMap.id ℂ (StrongDual ℂ X))
  simp only [ContinuousLinearMap.id_apply] at hself
  calc ‖∫ ξ, 𝓕 G ξ (g ξ)‖ₑ = ‖∫ x, G x (𝓕 (g : V → X) x)‖ₑ := by rw [hself]
    _ ≤ eLpNorm (fun x => G x (𝓕 (g : V → X) x)) 1 volume :=
        (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    -- Hölder's inequality for the pairing of `X⋆` with `X`.
    _ ≤ 1 * eLpNorm G p volume * eLpNorm (𝓕 (g : V → X)) q volume :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun (φ : StrongDual ℂ X) x => φ x) 1
          isBoundedBilinearMap_apply.continuous
          (ae_of_all _ fun x => by simpa using (G x).le_opNorm (𝓕 (g : V → X) x)) zero_lt_one
    _ ≤ 1 * eLpNorm G p volume * (A * eLpNorm g p volume) := by
        gcongr
        exact h.eLpNorm_fourier_le hg hgp
    _ = A * eLpNorm G p volume * eLpNorm g p volume := by ring

/-- **Fourier bounds pass from the dual.** For conjugate exponents `p < ∞` and `q`, a Fourier
bound for the dual `X⋆` of a complex Banach space `X` at `(p, q)` is a Fourier bound for `X`. -/
theorem FourierBound.of_strongDual (hp : p ≠ ∞) (h : FourierBound (StrongDual ℂ X) V p q A) :
    FourierBound X V p q A :=
  (h.strongDual hp).of_linearIsometry (NormedSpace.inclusionInDoubleDualLi ℂ) hp

/-- **Fourier type is self-dual.** For conjugate exponents `p < ∞` and `q`, a complex Banach space
`X` and its dual `X⋆` have the same Fourier bounds at `(p, q)`. For `1 ≤ p ≤ 2` this says that `X`
has Fourier type `p` exactly when `X⋆` has, with the same constant. -/
theorem fourierBound_strongDual_iff (hp : p ≠ ∞) :
    FourierBound (StrongDual ℂ X) V p q A ↔ FourierBound X V p q A :=
  ⟨FourierBound.of_strongDual hp, FourierBound.strongDual hp⟩

/-- **The adjoint of the Fourier transform on the integral pairings.** Let `p` and `q` be conjugate
exponents. The adjoint of the Fourier transform `𝓕 : Lᵖ(V; X) → L^q(V; X)` sends the functional
`g ↦ ∫ G ξ (g ξ) dξ` on `L^q(V; X)` represented by `G ∈ Lᵖ(V; X⋆)` to the functional
`f ↦ ∫ (𝓕 G x) (f x) dx` on `Lᵖ(V; X)` represented by `𝓕 G ∈ L^q(V; X⋆)`. The theorem says nothing
about functionals which are not represented in this way; these exist for example on `L^∞`, that is
at `p = 1`. For `p < ∞` the Fourier bound for `X⋆` follows from the one for `X`, by
`TauCeti.FourierBound.strongDual`. -/
theorem FourierBound.bochnerDualMap_comp_fourierCLM
    (h : FourierBound X V p q A) (h' : FourierBound (StrongDual ℂ X) V p q B)
    (G : Lp (StrongDual ℂ X) p (volume : Measure V)) :
    (bochnerDualMap ℂ X volume q p G).comp h.fourierCLM =
      bochnerDualMap ℂ X volume p q (h'.fourierCLM G) := by
  ext f
  rw [ContinuousLinearMap.comp_apply, bochnerDualMap_apply, bochnerDualMap_apply]
  simpa only [ContinuousLinearMap.id_apply] using
    (h'.integral_bilin_fourierCLM_eq h (.id ℂ (StrongDual ℂ X)) G f).symm

end TauCeti
