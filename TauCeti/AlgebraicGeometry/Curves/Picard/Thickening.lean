/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.AffineCover
public import TauCeti.AlgebraicGeometry.LineBundle.Thickening
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Lifting line bundles on a curve through first-order thickenings

The two affine opens of a smooth proper connected curve remain an affine cover with
affine intersection after base change to an affine scheme. Line bundles therefore lift
through first-order thickenings of affine test schemes.

## References

* [Stacks Project, Section 37.4](https://stacks.math.columbia.edu/tag/0C6Q).
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- Every line-bundle class on the base change of a smooth proper connected curve to a closed
subscheme of an affine test scheme lifts through a first-order thickening of the test scheme. -/
theorem pullback_surjective_of_curve_baseChange {k : Type u} [Field k]
    (C : Scheme.{u}) [C.Over (Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [ConnectedSpace C] {T T' : Scheme.{u}} [IsAffine T'] (g : T' ⟶ Spec (.of k))
    (i : T ⟶ T') [IsFirstOrderThickening i] :
    Function.Surjective (pullback (pullback.fst (pullback.snd (C ↘ Spec (.of k)) g) i)) := by
  obtain ⟨U, V, hU, hV, hcover⟩ := C.exists_two_affine_opens_of_smooth (k := k)
  let f : C ⟶ Spec (.of k) := C ↘ Spec (.of k)
  let p := Limits.pullback.fst f g
  have : IsAffineHom p := isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f g).flip (inferInstance : IsAffineHom g)
  have hd : IsAffineHom (Limits.pullback.diagonal f) := inferInstance
  have hUV : IsAffineOpen (U ⊓ V) :=
    (isAffineHom_diagonal_iff.mp hd) ⊤ (isAffineOpen_top _) U le_top V le_top hU hV
  have hcover' : (p ⁻¹ᵁ U) ⊔ (p ⁻¹ᵁ V) = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, hcover, Scheme.Hom.preimage_top]
  apply pullback_surjective_of_two_affine_opens _ (hU.preimage p) (hV.preimage p) _ hcover'
  rw [← Scheme.Hom.preimage_inf]
  exact hUV.preimage p

end TauCeti.AlgebraicGeometry.LineBundleClass
