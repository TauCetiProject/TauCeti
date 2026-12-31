/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.KoszulComplex
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ProjectionFormula
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Projective.Bundle
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic

/-!
# Direct images of the intermediate terms of the projective bundle Koszul complex

For a finite locally free sheaf `E` on `S` let `π : P(E) ⟶ S` be its projective bundle.
The `i`-th term identifies with `π^*(⋀ⁱ E) ⊗ 𝒪(-i)`. For `0 < i` below each positive rank
of `E`, the projection formula reduces its vanishing under every `R^q π_*` to that of `𝒪(-i)`.

## References

* Stacks Project, [Tag 01XX](https://stacks.math.columbia.edu/tag/01XX).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry

/-- Let `E` be a finite locally free sheaf and `i` a positive integer strictly below every
nonzero rank of `E`. All direct images of the `i`-th term of the Koszul complex of the twisted
universal quotient vanish, including the direct image in degree zero. -/
theorem isZero_higherDirectImage_koszulComplex_X {S : Scheme.{u}} (E : FiniteLocallyFreeSheaf S)
    {i : ℕ} (hi : 0 < i) (hE : ∀ x, E.rank x ≠ 0 → i < E.rank x) (q : ℕ) :
    Limits.IsZero (((projection S E.obj).higherDirectImage q).obj
      ((Scheme.Modules.koszulComplex (twistedUniversalQuotient S E.obj)).X i)) := by
  let π := projection S E.obj
  let T := (twistingSheaf S E.obj (-(i : ℤ))).obj
  let V := (FiniteLocallyFreeSheaf.exteriorPower S i).obj E
  have hTwist := isZero_higherDirectImage_twistingSheaf_of_neg_rank_lt_of_neg E q
    (n := -(i : ℤ)) (fun x hx ↦ neg_lt_neg (Int.ofNat_lt.mpr (hE x hx)))
    (neg_neg_of_pos (Int.ofNat_lt.mpr hi))
  have h := ((tensorLeft V.obj).map_isZero hTwist).of_iso
    ((V.higherDirectImageTensorLeftIso π q).app T).symm
  rw [Functor.comp_obj, FiniteLocallyFreeSheaf.pullback_obj_obj] at h
  dsimp only [V] at h
  rw [FiniteLocallyFreeSheaf.exteriorPower_obj_obj] at h
  exact h.of_iso ((π.higherDirectImage q).mapIso (exteriorPowerTensorTwistingSheafIso E.obj i))

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
