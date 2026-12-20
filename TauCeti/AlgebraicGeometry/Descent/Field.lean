/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

/-!
# Descent of smooth proper geometrically integral schemes along field extensions

If the base change `X_K = X ×_k K` of a scheme `X ⟶ Spec k` along a field extension `K / k` is
smooth of relative dimension `n`, proper and geometrically integral over `K`, then `X` is smooth
of relative dimension `n`, proper and geometrically integral over `k`. Each property descends
along the flat, surjective, quasi-compact morphism `Spec K ⟶ Spec k`. The extension is arbitrary;
it need not be algebraic or separable.

## Main declarations

In the namespace `TauCeti.AlgebraicGeometry`:

* `smoothOfRelativeDimension_and_isProper_and_geometricallyIntegral_of_isPullback`: the three
  properties descend along a field extension, given as a cartesian square.
* `isPullback_of_isIso_of_algebraMap_self`: an isomorphism of schemes over `Spec R` is a cartesian
  square over the identity extension `R → R`, so the descent statements specialise to invariance
  under isomorphisms over the base.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{u}}
  {f : X ⟶ Spec (.of k)} {f' : X' ⟶ Spec (.of K)} {g : X' ⟶ X}

/-- **Smooth proper geometrically integral schemes descend along field extensions.** If `X'` is
the base change of `f : X ⟶ Spec k` along `Spec K ⟶ Spec k` for a field extension `K / k`, given as
a cartesian square, and `f' : X' ⟶ Spec K` is smooth of relative dimension `n`, proper and
geometrically integral, then so is `f`. -/
theorem smoothOfRelativeDimension_and_isProper_and_geometricallyIntegral_of_isPullback {n : ℕ}
    (H : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (hs : SmoothOfRelativeDimension n f') (hp : IsProper f') (hg : GeometricallyIntegral f') :
    SmoothOfRelativeDimension n f ∧ IsProper f ∧ GeometricallyIntegral f := by
  -- `Spec K ⟶ Spec k` is flat, surjective and quasi-compact, and each property descends along it.
  have hK : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact ⟨MorphismProperty.of_isPullback_of_descendsAlong H.flip hK hs,
    MorphismProperty.of_isPullback_of_descendsAlong H.flip hK hp,
    MorphismProperty.of_isPullback_of_descendsAlong H.flip hK.1.1 hg⟩

/-- **An isomorphism over the base is a base change along the identity.** For an isomorphism
`e : X' ⟶ X` and `f : X ⟶ Spec R`, the square with sides `e`, `e ≫ f`, `f` and
`Spec R ⟶ Spec R` induced by `algebraMap R R` is cartesian. -/
theorem isPullback_of_isIso_of_algebraMap_self {R : Type u} [CommRing R] (e : X' ⟶ X) [IsIso e]
    (f : X ⟶ Spec (.of R)) :
    IsPullback e (e ≫ f) f (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

end TauCeti.AlgebraicGeometry
