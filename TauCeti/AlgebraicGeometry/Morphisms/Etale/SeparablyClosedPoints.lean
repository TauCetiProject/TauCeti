/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.FieldTheory.IsSepClosed
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Morphisms out of an étale scheme over a field are determined by geometric points

Let `X` be an étale scheme over a field `K` and `Ω` a separably closed field containing `K`.
Every point of `X` is the image of a point of `X` with values in `Ω`
(Mathlib's `AlgebraicGeometry.Scheme.exists_fac_of_etale_of_isSepClosed`), and `X` is reduced.
So two morphisms from `X` to a separated `K`-scheme that agree on all `Ω`-valued points agree:
their equalizer is a closed subscheme of the reduced scheme `X` containing every point.

This is what makes finite étale group schemes over a field, such as the torsion of an abelian
variety prime to the characteristic, detectable on points over a separable closure. Without
étaleness it fails: the Frobenius kernel `α_p` in characteristic `p` has a single geometric point,
yet its inclusion into the additive group is not the zero homomorphism.

## Main results

* `TauCeti.AlgebraicGeometry.hom_ext_of_etale_of_isSepClosed`: morphisms from an étale `K`-scheme
  to a separated `K`-scheme agreeing on all `Ω`-valued points are equal.

## References

* The Stacks Project, Tag 03QR (schemes étale over a point).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- **Morphisms out of an étale scheme over a field are determined by geometric points.** Two
morphisms from an étale `K`-scheme `X` to a separated `K`-scheme `Y` are equal if they agree on
all points of `X` with values in a separably closed field `Ω` containing `K`. -/
theorem hom_ext_of_etale_of_isSepClosed {K Ω : Type u} [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] {X Y : Over (Spec (.of K))} [Etale X.hom] [IsSeparated Y.hom] {f g : X ⟶ Y}
    (h : ∀ x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ X, x ≫ f = x ≫ g) :
    f = g := by
  have : IsReduced X.left := X.hom.isReduced_of_smooth
  have : Surjective (equalizer.ι f g).left := by
    refine ⟨fun x ↦ ?_⟩
    -- Every point of the étale scheme `X` lifts to an `Ω`-valued point.
    obtain ⟨l, hl, rfl⟩ := Scheme.exists_fac_of_etale_of_isSepClosed X.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) x (Subsingleton.elim _ _)
    refine ⟨(equalizer.lift (Over.homMk l hl :
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ X) (h _)).left
        (default : Spec (.of Ω)), ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, equalizer.lift_ι]
    simp only [Over.homMk_left]
  have := isIso_of_isClosedImmersion_of_surjective (Y := X.left) (equalizer.ι f g).left
  ext1
  rw [← cancel_epi (equalizer.ι f g).left, ← Over.comp_left, ← Over.comp_left,
    equalizer.condition]

end TauCeti.AlgebraicGeometry
