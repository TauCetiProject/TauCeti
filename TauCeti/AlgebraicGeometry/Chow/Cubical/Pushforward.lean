/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.BaseChange
public import TauCeti.AlgebraicGeometry.Chow.Cubical.Basic
public import TauCeti.AlgebraicGeometry.Chow.Pushforward
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Specializing

/-!
# Proper pushforward of face-admissible cubical cycles

A proper image of a face-admissible support is face-admissible. Each face of the image
is the image of the corresponding face, and specializing maps do not increase point heights.
Universal closedness suffices for this argument and for the native height-weighted pushforward.

The resulting homomorphism preserves the dimension grading in each cube degree. For
equidimensional schemes `X` and `Y` of finite type over a field, pushforward along `X ⟶ Y`
sends codimension `p` to `p + dim Y − dim X`. Its multiplicities are those of Mathlib's
`AlgebraicCycle.map`. In cube degree zero it is the pushforward `Chow.cyclesMap` of cycles on
the base (`Chow.cubicalCyclesZeroEquiv_cubicalCyclesMap`).
See Burgos Gil and Feliu, [*Higher arithmetic Chow groups*](https://arxiv.org/abs/0907.5169),
§2.2.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X Y Z : Scheme.{u}} {j : ℤ} {n : ℕ}

/-- The image of an admissible support under a universally closed map of bases satisfies
the same dimension bounds on all iterated faces. -/
lemma IsAdmissibleCubeSupport.image {W : Set 𝔸(ULift.{u} (Fin n); X)}
    (hW : IsAdmissibleCubeSupport X j n W) (f : X ⟶ Y) [UniversallyClosed f] :
    IsAdmissibleCubeSupport Y j n (AffineSpace.map _ f '' W) := by
  have hdim (m : ℕ) (x : 𝔸(ULift.{u} (Fin m); X)) :
      height (AffineSpace.map _ f x) ≤ height x :=
    (AffineSpace.map _ f).isClosedMap.specializingMap.height_apply_le_height x
  induction n with
  | zero =>
    rw [isAdmissibleCubeSupport_zero_iff] at hW ⊢
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, hb, hj⟩ := hW x hx
    exact ⟨b, (hdim _ x).trans hb, hj⟩
  | succ n ih =>
    rw [isAdmissibleCubeSupport_succ_iff] at hW ⊢
    refine ⟨?_, fun i ε ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨b, hb, hj⟩ := hW.1 x hx
      exact ⟨b, (hdim _ x).trans hb, hj⟩
    · have hs := Scheme.image_preimage_eq_of_isPullback
        (isPullback_map_cubeFace i (if ε then 1 else 0) f).flip W
      have he : f.appTop (if ε then 1 else 0) = (if ε then 1 else 0) := by cases ε <;> simp
      rw [he] at hs
      exact hs ▸ ih (hW.2 i ε)

/-- The native height-weighted pushforward of a raw cubical cycle is face-admissible. -/
lemma map_mem_cubicalCycles (f : X ⟶ Y) [UniversallyClosed f]
    {α : AlgebraicCycle 𝔸(ULift.{u} (Fin n); X) ℤ} (hα : α ∈ cubicalCycles X j n) :
    AlgebraicCycle.map (AffineSpace.map _ f) height height α ∈ cubicalCycles Y j n := by
  let g := AffineSpace.map (ULift.{u} (Fin n)) f
  rw [mem_cubicalCycles_iff, AlgebraicCycle.map]
  apply Function.locallyFinsupp.support_map_subset_of_forall_mem _ _ α _ _
    (mem_cubicalCycles_iff.mp hα)
  intro x hx hw
  obtain ⟨hd, hW⟩ := mem_admissibleCubePoints_iff.mp hx
  have he : height x = height (g x) := by
    by_contra h
    dsimp only [g] at h
    exact hw (by simp [AlgebraicCycle.mapCoeff, h])
  refine mem_admissibleCubePoints_iff.mpr ⟨?_, (hW.image f).mono ?_⟩
  · obtain ⟨b, hb, hj⟩ := mem_pointsOfDimension.mp hd
    exact mem_pointsOfDimension.mpr ⟨b, he.symm.trans hb, hj⟩
  · simpa only [Set.image_singleton] using g.isClosedMap.closure_image_subset {x}

/-- Pushforward in dimension grading `j` and cube degree `n`. A generator whose image drops
dimension has coefficient zero, and a dimension-preserving image is weighted by its residue
degree. -/
def cubicalCyclesMap (f : X ⟶ Y) [UniversallyClosed f] (j : ℤ) (n : ℕ) :
    cubicalCycles X j n →+ cubicalCycles Y j n :=
  AddMonoidHom.mk' (fun α ↦ ⟨_, map_mem_cubicalCycles f α.property⟩) fun _ _ ↦
    Subtype.ext (AlgebraicCycle.map_add _ _ _ _ _)

/-- Forgetting face admissibility recovers the pushforward of the underlying algebraic cycle. -/
@[simp]
lemma coe_cubicalCyclesMap (f : X ⟶ Y) [UniversallyClosed f] (α : cubicalCycles X j n) :
    (cubicalCyclesMap f j n α : AlgebraicCycle _ ℤ) =
      AlgebraicCycle.map (AffineSpace.map _ f) height height α.val :=
  (rfl)

/-- The identity pushes each cubical cycle to itself. -/
@[simp]
lemma cubicalCyclesMap_id : cubicalCyclesMap (𝟙 X) j n = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro α
  apply Subtype.ext
  simp only [coe_cubicalCyclesMap, AffineSpace.map_id, AlgebraicCycle.map_id, AddMonoidHom.id_apply]

/-- Pushing forward successively agrees with pushing forward along the composite. -/
lemma cubicalCyclesMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) [UniversallyClosed f] [UniversallyClosed g] :
    cubicalCyclesMap (f ≫ g) j n = (cubicalCyclesMap g j n).comp (cubicalCyclesMap f j n) := by
  ext α : 1
  apply Subtype.ext
  simp only [AddMonoidHom.comp_apply, coe_cubicalCyclesMap, AffineSpace.map_comp]
  exact AlgebraicCycle.map_height_comp_of_specializingMap _ _
    (Scheme.Hom.isClosedMap _).specializingMap (Scheme.Hom.isClosedMap _).specializingMap _

/-- In cube degree zero, the identification of cubical cycles with cycles on the base is the
pushforward along the structure isomorphism of the zero-dimensional cube. -/
lemma coe_cubicalCyclesZeroEquiv (α : cubicalCycles X j 0) :
    (cubicalCyclesZeroEquiv X j α : AlgebraicCycle X ℤ) =
      AlgebraicCycle.map (𝔸(ULift.{u} (Fin 0); X) ↘ X) height height α.val := by
  ext x
  obtain ⟨y, rfl⟩ := (𝔸(ULift.{u} (Fin 0); X) ↘ X).surjective x
  rw [cubicalCyclesZeroEquiv_apply, AlgebraicCycle.map_height_apply_of_isClosedImmersion]

/-- In cube degree zero, the pushforward of cubical cycles is the pushforward `Chow.cyclesMap` of
cycles on the base. -/
lemma cubicalCyclesZeroEquiv_cubicalCyclesMap {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    [UniversallyClosed f] (α : cubicalCycles X j 0) :
    cubicalCyclesZeroEquiv Y j (cubicalCyclesMap f j 0 α) =
      cyclesMap k f (cubicalCyclesZeroEquiv X j α) := by
  have hs {S T : Scheme.{u}} (g : S ⟶ T) [UniversallyClosed g] : SpecializingMap g :=
    g.isClosedMap.specializingMap
  apply Subtype.ext
  rw [coe_cubicalCyclesZeroEquiv, coe_cubicalCyclesMap, coe_cyclesMap, coe_cubicalCyclesZeroEquiv,
    ← AlgebraicCycle.map_height_comp_of_specializingMap _ _ (hs _) (hs _),
    ← AlgebraicCycle.map_height_comp_of_specializingMap _ _ (hs _) (hs _)]
  simp only [map_over]

end TauCeti.AlgebraicGeometry.Chow
