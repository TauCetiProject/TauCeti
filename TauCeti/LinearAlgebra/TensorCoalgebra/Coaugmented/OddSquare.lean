/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Insertion
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Odd squares of coderivations of the coaugmented tensor coalgebra

A `q`-twisted graded coderivation `b` of the coaugmented tensor coalgebra `Tᶜ(M)` is *odd* when it
anticommutes with the letterwise Koszul twist `τ` of parameter `q`. Its square is then a graded
coderivation of twist parameter zero, that is an ordinary coderivation: in the co-Leibniz
expansion of `Δ ∘ b ∘ b` the two mixed terms cancel. So the square is determined by its letter
component, the constant term on the empty word included, and it vanishes as soon as that letter
component does.

This is the coaugmented counterpart of
`TauCeti.ReducedTensorWords.IsGradedCoderivation.isCoderivation_comp_self_of_isHomogeneous`. It is
needed for coderivations which do not annihilate the empty word, such as the bar differential of a
curved `A∞` algebra, whose value on the empty word is the curvature.

## Main results

* `TauCeti.TensorWords.IsGradedCoderivation.comp_self`: the square of an odd graded coderivation
  is a graded coderivation of twist parameter zero.
* `TauCeti.TensorWords.IsGradedCoderivation.comp_self_eq_zero_iff`: an odd graded coderivation
  squares to zero exactly when the letter component of its square vanishes.
* `TauCeti.TensorWords.gradedCoderiv_comp_self_eq_zero_iff`: the graded coderivation with a Taylor
  map `F` of odd degree squares to zero exactly when `F` vanishes after it.

## References

* E. Getzler and J. D. S. Jones, *A-infinity algebras and the cyclic bar complex*, Sections 1--2.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.6.
-/

public section

open scoped TensorProduct

universe uR uM

namespace TauCeti

namespace TensorWords

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]
  {G : InternalGrading R M ℤ} {q : ℤ} {b : TensorWords R M →ₗ[R] TensorWords R M}

/-- **The square of an odd graded coderivation is a coderivation.** If a `q`-twisted graded
coderivation anticommutes with the letterwise Koszul twist of parameter `q`, its square is a graded
coderivation of twist parameter zero. -/
theorem IsGradedCoderivation.comp_self (hb : IsGradedCoderivation G q b)
    (hodd : b ∘ₗ map (G.koszulTwist q) + map (G.koszulTwist q) ∘ₗ b = 0) :
    IsGradedCoderivation G 0 (b ∘ₗ b) := by
  have hτ : map (G.koszulTwist q) ∘ₗ map (G.koszulTwist q) =
      (LinearMap.id : TensorWords R M →ₗ[R] TensorWords R M) := by
    rw [← map_comp, InternalGrading.koszulTwist_comp_self, map_id]
  -- Write the co-Leibniz rule as `Δ ∘ b = P ∘ Δ` for the operator `P = b ⊗ 1 + (1 ⊗ b) ∘ (τ ⊗ 1)`,
  -- whose square is `(b ∘ b) ⊗ 1 + 1 ⊗ (b ∘ b)` because `b` anticommutes with the involution `τ`.
  let P := LinearMap.rTensor (TensorWords R M) b +
    LinearMap.lTensor (TensorWords R M) b ∘ₗ
      LinearMap.rTensor (TensorWords R M) (map (G.koszulTwist q))
  have hP : deconcatenation R M ∘ₗ b = P ∘ₗ deconcatenation R M := by
    rw [isGradedCoderivation_iff.1 hb, LinearMap.add_comp]
  rw [isGradedCoderivation_iff, InternalGrading.koszulTwist_zero, map_id, LinearMap.rTensor_id,
    LinearMap.comp_id, ← LinearMap.add_comp,
    ← LinearMap.rTensor_add_lTensor_comp_rTensor_comp_self_of_comp_self_eq_id b _ b hτ hodd]
  rw [← LinearMap.comp_assoc, hP, LinearMap.comp_assoc, hP, LinearMap.comp_assoc]

/-- **An odd graded coderivation squares to zero exactly when the letter component of its square
vanishes**, on every word, the empty word included. -/
theorem IsGradedCoderivation.comp_self_eq_zero_iff (hb : IsGradedCoderivation G q b)
    (hodd : b ∘ₗ map (G.koszulTwist q) + map (G.koszulTwist q) ∘ₗ b = 0) :
    b ∘ₗ b = 0 ↔ ∀ w, ReducedTensorWords.letter R M (reducedProjection R M (b (b w))) = 0 := by
  refine ⟨fun h w ↦ ?_, fun h ↦ (hb.comp_self hodd).eq_zero_of_letter_reducedProjection_eq_zero h⟩
  rw [← LinearMap.comp_apply b b, h, LinearMap.zero_apply, map_zero, map_zero]

/-- **The graded coderivation with a Taylor map `F` of odd degree squares to zero exactly when `F`
vanishes after it**, the constant coefficient `F 1` included. -/
theorem gradedCoderiv_comp_self_eq_zero_iff {F : TensorWords R M →ₗ[R] M}
    (hF : LinearMap.IsHomogeneous F (gradedPiece G) G.piece q) (hq : Odd q) :
    gradedCoderiv G F q ∘ₗ gradedCoderiv G F q = 0 ↔ F ∘ₗ gradedCoderiv G F q = 0 := by
  -- A map of odd degree `q` anticommutes with the Koszul twist of parameter `q`.
  have hodd : gradedCoderiv G F q ∘ₗ map (G.koszulTwist q) +
      map (G.koszulTwist q) ∘ₗ gradedCoderiv G F q = 0 := by
    have hD := isHomogeneous_gradedCoderiv G F q q hF
    rw [← grading_piece] at hD
    refine LinearMap.ext fun w ↦ ?_
    have hw := hD.koszulTwist_apply q w
    rw [koszulTwist_grading, Int.negOnePow_odd _ (hq.mul hq)] at hw
    simp [hw]
  rw [(isGradedCoderivation_gradedCoderiv G F q).comp_self_eq_zero_iff hodd, LinearMap.ext_iff]
  simp

end TensorWords

end TauCeti
