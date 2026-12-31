/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Conormal.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Power

/-!
# Restriction of twists to the diagonal

Let `δ` be a quasi-compact diagonal with effective Cartier kernel ideal `J`.
For line bundles `L` and `K` and any integer `n`, restriction gives
`δ* ((L ⊠ K) ⊗ J^n) ≅ (L ⊗ K) ⊗ Ω_p^n`, with tensor powers on both sides.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

namespace CategoryTheory.IsPullback

variable {X Y P : Scheme.{u}} {p : X ⟶ Y} {g f : P ⟶ X} {δ : X ⟶ P}
  [QuasiCompact δ] (H : IsPullback g f p p) (hf : δ ≫ f = 𝟙 X) (hg : δ ≫ g = 𝟙 X)
  (hδ : δ.ker.IsEffectiveCartier)

/-- For a quasi-compact diagonal `δ` with effective Cartier kernel ideal `J`, line bundles
`L` and `K` and an integer `n`, we have `δ* ((L ⊠ K) ⊗ J^n) ≅ (L ⊗ K) ⊗ Ω_p^n`.
Negative powers use the dual lines. -/
def diagonalRestrictionIso (H : IsPullback g f p p) (hf : δ ≫ f = 𝟙 X) (hg : δ ≫ g = 𝟙 X)
    (hδ : δ.ker.IsEffectiveCartier) (L K : InvertibleSheaf X) (n : ℤ) :
    (pullback δ).obj (((pullback g).obj L ⊗ (pullback f).obj K) ⊗
      hδ.toInvertibleSheaf.tensorZPow n) ≅
    (L ⊗ K) ⊗ tensorZPow ⟨p.relativeDifferentials,
      H.isInvertible_relativeDifferentials_of_diagonal_ker_isEffectiveCartier hf hg hδ⟩ n :=
  (Functor.Monoidal.μIso (pullback δ) _ _).symm ≪≫
    (((Functor.Monoidal.μIso (pullback δ) _ _).symm ≪≫
      (((pullbackCompIsoOfEq hg).app L ≪≫ (pullbackId X).app L) ⊗ᵢ
        ((pullbackCompIsoOfEq hf).app K ≪≫ (pullbackId X).app K))) ⊗ᵢ
      (pullbackTensorZPowIso δ hδ.toInvertibleSheaf n ≪≫
        tensorZPowMapIso (H.diagonalConormalLineIso hf hg hδ) n))

/-- The restriction uses the comparison sending the first coordinate minus
the second to its differential, also for negative powers via duality. -/
lemma diagonalRestrictionIso_def (L K : InvertibleSheaf X) (n : ℤ) :
    H.diagonalRestrictionIso hf hg hδ L K n =
      (Functor.Monoidal.μIso (pullback δ) _ _).symm ≪≫
        (((Functor.Monoidal.μIso (pullback δ) _ _).symm ≪≫
          (((pullbackCompIsoOfEq hg).app L ≪≫ (pullbackId X).app L) ⊗ᵢ
            ((pullbackCompIsoOfEq hf).app K ≪≫ (pullbackId X).app K))) ⊗ᵢ
          (pullbackTensorZPowIso δ hδ.toInvertibleSheaf n ≪≫
            tensorZPowMapIso (H.diagonalConormalLineIso hf hg hδ) n)) := by
  rw [diagonalRestrictionIso]

end CategoryTheory.IsPullback
