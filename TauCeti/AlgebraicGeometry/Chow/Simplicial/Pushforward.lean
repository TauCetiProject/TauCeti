/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.BaseChange
public import TauCeti.AlgebraicGeometry.Chow.Pushforward
public import TauCeti.AlgebraicGeometry.Chow.Simplicial.Basic
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Specializing
import TauCeti.AlgebraicGeometry.Chow.Cubical.Pushforward

/-!
# Proper pushforward of face-admissible cycles on simplices

Let `f : X ⟶ Y` be a universally closed morphism, for instance a proper one. Pushing forward along
the maps of algebraic simplices induced by `f` sends the group `z_j(X, n)` of face-admissible cycles
to `z_j(Y, n)`, in every simplicial degree `n` and with the same dimension grading `j`
(`Chow.simplicialCyclesMap`). A component whose image has smaller dimension is sent to zero, and the
other ones are weighted by their residue degrees. The image of an admissible support is admissible,
because the intersection of the image with a face is the image of the intersection, and closed maps
do not raise the dimensions of closures of points.

The construction and its proofs are adapted from those for cubical cycles in
`TauCeti.AlgebraicGeometry.Chow.Cubical.Pushforward`: `Chow.IsAdmissibleSimplexSupport.image`,
`Chow.simplicialCyclesMap` and its functoriality follow `Chow.IsAdmissibleCubeSupport.image`,
`Chow.cubicalCyclesMap` and `Chow.cubicalCyclesMap_comp`.

## Main declarations

* `Chow.IsAdmissibleSimplexSupport.image`: the image of an admissible support is admissible.
* `Chow.simplicialCyclesMap`: the pushforward of simplicial cycles, with
  `Chow.simplicialCyclesMap_id` and `Chow.simplicialCyclesMap_comp`.
* `Chow.simplicialCyclesZeroEquiv_simplicialCyclesMap`: in simplicial degree zero it is the
  pushforward of cycles on the base.

## References

* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304, Proposition 1.3.
* C. Mazza, V. Voevodsky and C. Weibel, *Lecture notes on motivic cohomology*, Properties 17.4.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X Y Z : Scheme.{u}} {j : ℤ} {n : ℕ}

/-- The image of an admissible support under a universally closed morphism of bases is admissible,
in the same dimension grading. -/
lemma IsAdmissibleSimplexSupport.image {W : Set 𝔸(ULift.{u} (Fin n); X)}
    (hW : IsAdmissibleSimplexSupport X j n W) (f : X ⟶ Y) [UniversallyClosed f] :
    IsAdmissibleSimplexSupport Y j n (AffineSpace.map _ f '' W) := by
  refine isAdmissibleSimplexSupport_iff.mpr fun m φ y hy ↦ ?_
  rw [← Scheme.image_preimage_eq_of_isPullback (isPullback_map_simplexMap φ f).flip W] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨b, hb, hj⟩ := isAdmissibleSimplexSupport_iff.mp hW φ x hx
  exact ⟨b, ((AffineSpace.map _ f).isClosedMap.specializingMap.height_apply_le_height x).trans hb,
    hj⟩

/-- The pushforward of a simplicial cycle is face-admissible. -/
private lemma map_mem_simplicialCycles (f : X ⟶ Y) [UniversallyClosed f]
    {α : AlgebraicCycle 𝔸(ULift.{u} (Fin n); X) ℤ} (hα : α ∈ simplicialCycles X j n) :
    AlgebraicCycle.map (AffineSpace.map _ f) height height α ∈ simplicialCycles Y j n :=
  mem_simplicialCycles_iff.mpr fun _ hy ↦ mem_admissibleSimplexPoints_iff.mpr <|
    mem_pointsOfDimension_and_closure_of_mem_support_map _ (AffineSpace.map _ f).isClosedMap
      (fun _ hZ ↦ hZ.image f)
      (fun _ hx ↦ mem_admissibleSimplexPoints_iff.mp (mem_simplicialCycles_iff.mp hα hx)) hy

/-- The **pushforward of simplicial cycles** `z_j(X, n) →+ z_j(Y, n)` along a universally closed
morphism `f : X ⟶ Y`. A component whose image drops dimension is sent to zero, and the other ones
are weighted by their residue degrees. -/
def simplicialCyclesMap (f : X ⟶ Y) [UniversallyClosed f] (j : ℤ) (n : ℕ) :
    simplicialCycles X j n →+ simplicialCycles Y j n :=
  ((AlgebraicCycle.mapAddMonoidHom (AffineSpace.map _ f) height height).domRestrict
    (simplicialCycles X j n)).codRestrict _ fun α ↦ by
      simpa using map_mem_simplicialCycles f α.property

/-- Forgetting admissibility, the pushforward of simplicial cycles is the pushforward of cycles
along the map of simplices. -/
@[simp]
lemma coe_simplicialCyclesMap (f : X ⟶ Y) [UniversallyClosed f] (α : simplicialCycles X j n) :
    (simplicialCyclesMap f j n α : AlgebraicCycle _ ℤ) =
      AlgebraicCycle.map (AffineSpace.map _ f) height height α.val :=
  congrFun (AlgebraicCycle.coe_mapAddMonoidHom _ _ _) _

/-- The pushforward along the identity is the identity. -/
@[simp]
lemma simplicialCyclesMap_id : simplicialCyclesMap (𝟙 X) j n = AddMonoidHom.id _ := by
  ext1 α
  apply Subtype.ext
  simp only [coe_simplicialCyclesMap, AffineSpace.map_id, AlgebraicCycle.map_id,
    AddMonoidHom.id_apply]

/-- The pushforward of simplicial cycles is functorial. -/
lemma simplicialCyclesMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) [UniversallyClosed f]
    [UniversallyClosed g] :
    simplicialCyclesMap (f ≫ g) j n =
      (simplicialCyclesMap g j n).comp (simplicialCyclesMap f j n) := by
  ext1 α
  apply Subtype.ext
  simp only [AddMonoidHom.comp_apply, coe_simplicialCyclesMap, AffineSpace.map_comp]
  exact AlgebraicCycle.map_height_comp_of_specializingMap _ _
    (Scheme.Hom.isClosedMap _).specializingMap (Scheme.Hom.isClosedMap _).specializingMap _

/-- In simplicial degree zero, the pushforward of simplicial cycles is the pushforward
`Chow.cyclesMap` of cycles on the base. -/
lemma simplicialCyclesZeroEquiv_simplicialCyclesMap {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    [UniversallyClosed f] (α : simplicialCycles X j 0) :
    simplicialCyclesZeroEquiv Y j (simplicialCyclesMap f j 0 α) =
      cyclesMap k f (simplicialCyclesZeroEquiv X j α) := by
  rw [simplicialCyclesZeroEquiv_eq_cubicalCyclesZeroEquiv,
    simplicialCyclesZeroEquiv_eq_cubicalCyclesZeroEquiv, ← cubicalCyclesZeroEquiv_cubicalCyclesMap]
  exact congrArg _ (Subtype.ext (by simp only [coe_simplicialCyclesMap, coe_cubicalCyclesMap]))

end TauCeti.AlgebraicGeometry.Chow
