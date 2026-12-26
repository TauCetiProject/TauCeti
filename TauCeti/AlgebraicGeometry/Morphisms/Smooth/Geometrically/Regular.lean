/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Smoothness over a field is geometric regularity

A scheme `X` locally of finite type over a field `k` is smooth over `k` exactly when it is
*geometrically regular*: for every field extension `K / k`, the base change
`X_K = X ×_k Spec K` is a regular scheme. Over an imperfect field regularity of `X` itself does not
suffice: the curve `y ^ 2 = x ^ p - t` over `𝔽_p(t)`, for an odd prime `p`, is regular but not
smooth.

One extension suffices. If `K` is perfect and `X_K` is regular, then `X_K` is smooth over `K`
(`AlgebraicGeometry.Scheme.Hom.smooth_of_isRegularLocalRing_stalk`), and smoothness descends along
the faithfully flat quasi-compact morphism `Spec K ⟶ Spec k`. Conversely a smooth `X` has smooth,
hence regular, base changes.

## Main results

* `AlgebraicGeometry.Scheme.Hom.smooth_iff_isRegular_pullback_of_perfectField`: over a field `k`,
  `X` is smooth exactly when its base change to one perfect extension field is regular.
* `AlgebraicGeometry.Scheme.Hom.smooth_iff_forall_isRegular_pullback`: **`X` is smooth over `k`
  exactly when it is geometrically regular**, that is, when every base change to an extension field
  is regular.

## References

* The Stacks Project, Chapter *Varieties*, Section *Geometrically regular schemes*, for
  geometric regularity of schemes over a field and its relation to smoothness.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X : Scheme.{u}}

variable {k : Type u} [Field k]

/-- **Smoothness over a field is regularity over a perfect extension.** Let `X` be locally of finite
type over a field `k` and let `K / k` be a field extension with `K` perfect, for instance an
algebraic closure of `k`. Then `X` is smooth over `k` exactly when its base change
`X ×_k Spec K` is a regular scheme. -/
theorem smooth_iff_isRegular_pullback_of_perfectField (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (K : Type u) [Field K] [Algebra k K] [PerfectField K] :
    Smooth f ↔ IsRegular (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  set g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  refine ⟨fun _ ↦ IsRegular.of_smooth (pullback.snd f g), fun _ ↦ ?_⟩
  have : Smooth (pullback.snd f g) := (pullback.snd f g).smooth_of_isRegularLocalRing_stalk
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ this

/-- **Smoothness over a field is geometric regularity.** A scheme `X` locally of finite type over
a field `k` is smooth over `k` exactly when its base change `X ×_k Spec K` to every field extension
`K / k`, with `K` in the universe of `k`, is a regular scheme. -/
theorem smooth_iff_forall_isRegular_pullback (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    Smooth f ↔ ∀ (K : Type u) [Field K] [Algebra k K],
      IsRegular (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
  ⟨fun _ _ _ _ ↦ IsRegular.of_smooth (pullback.snd _ _),
    fun h ↦ (f.smooth_iff_isRegular_pullback_of_perfectField (AlgebraicClosure k)).mpr (h _)⟩

end AlgebraicGeometry.Scheme.Hom
