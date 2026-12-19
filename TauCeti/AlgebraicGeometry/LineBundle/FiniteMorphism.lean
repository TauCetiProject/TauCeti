/-
Copyright (c) 2026 Axel Delaval. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
import TauCeti.AlgebraicGeometry.LineBundle.Limit
import TauCeti.RingTheory.QuasiFinite.Basic

/-!
# Local trivializations of line bundles along finite morphisms

A scheme finite over a semilocal ring is affine with a semilocal ring of global functions,
so its Picard group is trivial. Applying this to the local scheme at a point of the target
shows that a line bundle trivializes over the inverse image of some affine neighbourhood.

## References

* [Stacks Project, Tag 0BUT](https://stacks.math.columbia.edu/tag/0BUT)
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry

universe u

/-- Any line-bundle class on a scheme finite over the spectrum of a semilocal ring is trivial. -/
theorem eq_one_of_isFinite_to_semilocal {R : Type u} [CommRing R] [Finite (MaximalSpectrum R)]
    {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsFinite f] (c : LineBundleClass X) : c = 1 := by
  have : IsAffine X := isAffine_of_isAffineHom f
  let : Algebra R Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom.toAlgebra
  have := f.moduleFinite_appTop rfl
  have := TauCeti.finite_maximalSpectrum_of_isIntegral_of_quasiFinite R (B := Γ(X, ⊤))
  exact Subsingleton.elim _ _

/-- For a finite morphism, a line-bundle class is trivial above an affine neighbourhood of each
point of the target. -/
theorem exists_isAffineOpen_pullback_preimage_eq_one {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (c : LineBundleClass X) (y : Y) :
    ∃ U : Y.Opens, IsAffineOpen U ∧ y ∈ U ∧ pullback (f ⁻¹ᵁ U).ι c = 1 := by
  obtain ⟨U, hU, hy, h⟩ := f.exists_isAffineOpen_lineBundleClass_pullback_ι_eq y (a := c) (b := 1)
    (by
      rw [pullback_one]
      have hfinite : Finite (MaximalSpectrum (Y.presheaf.stalk y)) := by
        have : IsLocalRing (Y.presheaf.stalk y) := Y.toLocallyRingedSpace.isLocalRing y
        exact Finite.of_subsingleton
      exact @eq_one_of_isFinite_to_semilocal (Y.presheaf.stalk y) _ hfinite _
        (Limits.pullback.snd f (Y.fromSpecStalk y)) _ _)
  exact ⟨U, hU, hy, h.trans (pullback_one _)⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
