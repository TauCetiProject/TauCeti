/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Mixed.Face
import TauCeti.AlgebraicGeometry.AlgebraicCycle.BaseChange
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Specializing

/-!
# Proper pushforward of mixed cycles

Let `f : X ⟶ Y` be a universally closed morphism, for instance a proper one. Pushing forward along
the maps `X × □ⁿ × Δᵐ ⟶ Y × □ⁿ × Δᵐ` induced by `f` sends mixed cycles to mixed cycles, in every
bidegree and with the same dimension grading (`Chow.mixedCyclesMap`). A component whose image has
smaller dimension is sent to zero, and the other ones are weighted by their residue degrees.

For `f` proper between schemes locally of finite type over a field, the pushforward commutes with
the faces and the degeneracies in the directions of the cube and of the simplex. These are
identities of cycles.

The construction is adapted from those for cubical and simplicial cycles in
`TauCeti.AlgebraicGeometry.Chow.Cubical.Pushforward` and
`TauCeti.AlgebraicGeometry.Chow.Simplicial.Pushforward`.

## Main declarations

* `Chow.IsAdmissibleMixedSupport.image`: the image of an admissible support is admissible.
* `Chow.mixedCyclesMap`: the pushforward of mixed cycles, with `Chow.mixedCyclesMap_id` and
  `Chow.mixedCyclesMap_comp`.
* `Chow.cubicalFace_mixedCyclesMap` and `Chow.cubicalCyclesDegen_mixedCyclesMap`: compatibility with
  the faces and the degeneracies of the cube.
* `Chow.mixedCyclesMap_mixedSimplexFace` and `Chow.mixedCyclesMap_mixedSimplexDegen`: compatibility
  with the faces and the degeneracies of the simplex.

## References

* J. I. Burgos Gil, E. Feliu and Y. Takeda,
  [*On Goncharov's regulator and higher arithmetic Chow groups*](https://arxiv.org/abs/0909.5296),
  §6.4.
* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304, Proposition 1.3.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X Y Z : Scheme.{u}} {j : ℤ} {n m : ℕ}

/-- The image of an admissible support under a universally closed morphism of bases is admissible,
in the same dimension grading. -/
lemma IsAdmissibleMixedSupport.image {W : Set 𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X))}
    (hW : IsAdmissibleMixedSupport X j n m W) (f : X ⟶ Y) [UniversallyClosed f] :
    IsAdmissibleMixedSupport Y j n m (AffineSpace.map _ (AffineSpace.map _ f) '' W) := by
  refine isAdmissibleMixedSupport_iff.mpr fun _ φ ↦ ?_
  rw [← Scheme.image_preimage_eq_of_isPullback
    (isPullback_map_of_isPullback _ (isPullback_map_simplexMap φ f)).flip W]
  exact (isAdmissibleMixedSupport_iff.mp hW φ).image (AffineSpace.map _ f)

/-- The **pushforward of mixed cycles** along a universally closed morphism `f : X ⟶ Y`. A component
whose image drops dimension is sent to zero, and the other ones are weighted by their residue
degrees. -/
def mixedCyclesMap (f : X ⟶ Y) [UniversallyClosed f] (j : ℤ) (n m : ℕ) :
    mixedCycles X j n m →+ mixedCycles Y j n m :=
  mixedCyclesCodRestrict ((AlgebraicCycle.mapAddMonoidHom
      (AffineSpace.map _ (AffineSpace.map _ f)) height height).comp
        ((cubicalCycles _ (j + m) n).subtype.comp (mixedCycles X j n m).subtype.toAddMonoidHom))
    fun α _ hy ↦ mem_pointsOfDimension_and_closure_of_mem_support_map _
      (AffineSpace.map _ (AffineSpace.map _ f)).isClosedMap (fun _ hZ ↦ hZ.image f)
      (fun _ ↦ mem_pointsOfDimension_and_closure_of_mem_support_mixedCycles α)
      (by simpa using hy)

/-- Forgetting admissibility, the pushforward of mixed cycles is the pushforward of cycles. -/
@[simp]
lemma coe_mixedCyclesMap (f : X ⟶ Y) [UniversallyClosed f] (α : mixedCycles X j n m) :
    ((mixedCyclesMap f j n m α).val : AlgebraicCycle _ ℤ) =
      AlgebraicCycle.map (AffineSpace.map _ (AffineSpace.map _ f)) height height α.val.val :=
  (coe_mixedCyclesCodRestrict_apply _ _ α).trans
    (congrFun (AlgebraicCycle.coe_mapAddMonoidHom _ _ _) _)

/-- As a cubical cycle over the simplex, the pushforward of a mixed cycle is its pushforward along
the map of simplices. -/
lemma val_mixedCyclesMap (f : X ⟶ Y) [UniversallyClosed f] (α : mixedCycles X j n m) :
    (mixedCyclesMap f j n m α).val = cubicalCyclesMap (AffineSpace.map _ f) (j + m) n α.val :=
  Subtype.ext <| (coe_mixedCyclesMap f α).trans (coe_cubicalCyclesMap _ _).symm

/-- The pushforward along the identity is the identity. -/
@[simp]
lemma mixedCyclesMap_id : mixedCyclesMap (𝟙 X) j n m = AddMonoidHom.id _ := by
  ext1 α
  apply mixedCycles_ext
  simp only [coe_mixedCyclesMap, AffineSpace.map_id, AlgebraicCycle.map_id, AddMonoidHom.id_apply]

/-- The pushforward of mixed cycles is functorial. -/
lemma mixedCyclesMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) [UniversallyClosed f] [UniversallyClosed g] :
    mixedCyclesMap (f ≫ g) j n m = (mixedCyclesMap g j n m).comp (mixedCyclesMap f j n m) := by
  ext1 α
  apply mixedCycles_ext
  simp only [AddMonoidHom.comp_apply, coe_mixedCyclesMap, AffineSpace.map_comp]
  exact AlgebraicCycle.map_height_comp_of_specializingMap _ _
    (Scheme.Hom.isClosedMap _).specializingMap (Scheme.Hom.isClosedMap _).specializingMap _

section OverField

variable (k : Type u) [Field k] [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- **The faces of the cube commute with proper pushforward** of mixed cycles. -/
theorem cubicalFace_mixedCyclesMap [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (f : X ⟶ Y) [IsProper f] (i : Fin (n + 1)) (ε : Bool)
    (α : mixedCycles X j (n + 1) m) :
    cubicalFace k (j + m) i ε (mixedCyclesMap f j (n + 1) m α).val =
      (mixedCyclesMap f j n m ⟨cubicalFace k (j + m) i ε α.val,
        cubicalFace_mem_mixedCycles k i ε α.property⟩).val := by
  rw [val_mixedCyclesMap, val_mixedCyclesMap, cubicalCyclesMap_cubicalFace]

include k in
/-- **The degeneracies of the cube commute with pushforward** of mixed cycles along universally
closed morphisms locally of finite type to a scheme locally of finite type over a field `k`. -/
theorem cubicalCyclesDegen_mixedCyclesMap (f : X ⟶ Y) [LocallyOfFiniteType f] [UniversallyClosed f]
    (i : Fin (n + 1)) (α : mixedCycles X j n m) :
    cubicalCyclesDegen (j + m) i (mixedCyclesMap f j n m α).val =
      (mixedCyclesMap f j (n + 1) m ⟨cubicalCyclesDegen (j + m) i α.val,
        cubicalCyclesDegen_mem_mixedCycles i α.property⟩).val := by
  rw [val_mixedCyclesMap, val_mixedCyclesMap, cubicalCyclesMap_cubicalCyclesDegen k]

/-- **The faces of the simplex commute with proper pushforward** of mixed cycles. -/
theorem mixedCyclesMap_mixedSimplexFace [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (f : X ⟶ Y) [IsProper f] (i : Fin (m + 2))
    (α : mixedCycles X j n (m + 1)) :
    mixedCyclesMap f j n m (mixedSimplexFace k j n i α) =
      mixedSimplexFace k j n i (mixedCyclesMap f j n (m + 1) α) := by
  apply mixedCycles_ext
  rw [coe_mixedCyclesMap, coe_mixedSimplexFace, coe_mixedSimplexFace, coe_mixedCyclesMap,
    ← map_map_appTop_mixedSimplexCoord]
  exact map_principalRestriction_of_isPullback k
    (isPullback_map_of_isPullback _ (isPullback_map_simplexMap i.succAbove f)).flip _ _

include k in
/-- **The degeneracies of the simplex commute with pushforward** of mixed cycles along universally
closed morphisms locally of finite type to a scheme locally of finite type over a field `k`. -/
theorem mixedCyclesMap_mixedSimplexDegen (f : X ⟶ Y) [LocallyOfFiniteType f] [UniversallyClosed f]
    (i : Fin (m + 1)) (α : mixedCycles X j n m) :
    mixedCyclesMap f j n (m + 1) (mixedSimplexDegen j n i α) =
      mixedSimplexDegen j n i (mixedCyclesMap f j n m α) := by
  apply mixedCycles_ext
  rw [coe_mixedCyclesMap, coe_mixedSimplexDegen, coe_mixedSimplexDegen, coe_mixedCyclesMap]
  exact AlgebraicCycle.map_height_pullback_of_isPullback k
    (isPullback_map_of_isPullback _ (isPullback_map_cubeForget i f)) _

end OverField

end TauCeti.AlgebraicGeometry.Chow
