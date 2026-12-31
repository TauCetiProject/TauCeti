/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Cone.LatticePoints
public import TauCeti.Geometry.Toric.Algebraic.Fan.Basic
public import TauCeti.Geometry.Toric.Algebraic.FanRing.Basic

import Mathlib.Order.Preorder.Finite

/-!
# The monoid ring of a family of cones

Let `C` be a family of convex cones in a vector space `V`, any two of which meet in a face of each,
and let `i : N →+ V` be an additive map, for instance the inclusion of a lattice. The cones need
not be strictly convex or rational. This file applies the monoid ring of a fan to the family of
the monoids of lattice points `σ ∩ N` of the cones `σ ∈ C`. For a finite family the ring embeds
into the product of the monoid algebras `R[σ ∩ N]` of the maximal cones, and the ring of the fan of
faces of one cone `σ` is `R[σ ∩ N]`.

## Main declarations

* `TauCeti.Toric.latticePointsFamily`: the monoids of lattice points of the cones of a family.
* `TauCeti.Toric.addSaturated_comap_subtype_latticePoints`: the lattice points of two cones which
  meet in a face of the second do so too.
* `TauCeti.Toric.meetInFaces_latticePointsFamily`: they meet in faces if the cones do.
* `TauCeti.Toric.FanRing.eq_zero_of_forall_maximal_toMember_eq_zero`: the restrictions to the
  maximal cones of a finite family are jointly injective.
* `TauCeti.Toric.Fan.meetInFaces`: the lattice points of the cones of a fan meet in faces.
* `TauCeti.Toric.FanRing.facesEquiv`: the monoid ring of the family of faces of a cone `σ` is the
  monoid algebra of `σ ∩ N`. This is the case of the fan `TauCeti.Toric.Fan.ofCone`.

## References

* M. Gross, B. Siebert, *From real affine geometry to complex geometry*, Ann. of Math. **174**
  (2011), the paragraph before Construction 1.17.
-/

public noncomputable section

namespace TauCeti.Toric

section Cones

variable {R 𝕜 N V : Type*} [CommRing R] [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
  [AddCommMonoid N] [AddCommMonoid V] [Module 𝕜 V] {i : N →+ V} {C : Set (PointedCone 𝕜 V)}

/-- The monoids of lattice points `σ ∩ N` of the cones `σ` of a family. -/
def latticePointsFamily (i : N →+ V) (C : Set (PointedCone 𝕜 V)) : Set (AddSubmonoid N) :=
  (fun σ ↦ σ.latticePoints i) '' C

theorem mem_latticePointsFamily_iff {τ : AddSubmonoid N} :
    τ ∈ latticePointsFamily i C ↔ ∃ σ ∈ C, σ.latticePoints i = τ :=
  Iff.rfl

theorem latticePoints_mem_latticePointsFamily {σ : PointedCone 𝕜 V} (hσ : σ ∈ C) :
    σ.latticePoints i ∈ latticePointsFamily i C :=
  Set.mem_image_of_mem _ hσ

/-- To quantify over the monoids of lattice points is to quantify over the cones. -/
theorem forall_mem_latticePointsFamily {P : AddSubmonoid N → Prop} :
    (∀ τ ∈ latticePointsFamily i C, P τ) ↔ ∀ σ ∈ C, P (σ.latticePoints i) :=
  Set.forall_mem_image

/-- Some monoid of lattice points satisfies `P` exactly when the lattice points of some cone do. -/
theorem exists_mem_latticePointsFamily {P : AddSubmonoid N → Prop} :
    (∃ τ ∈ latticePointsFamily i C, P τ) ↔ ∃ σ ∈ C, P (σ.latticePoints i) :=
  Set.exists_mem_image

/-- The family of monoids of lattice points is nonempty exactly when the family of cones is. -/
@[simp]
theorem latticePointsFamily_nonempty : (latticePointsFamily i C).Nonempty ↔ C.Nonempty :=
  Set.image_nonempty

/-- If two cones `σ` and `τ` meet in a face of `τ`, then so do their lattice points. -/
theorem addSaturated_comap_subtype_latticePoints {σ τ : PointedCone 𝕜 V} (i : N →+ V)
    (h : (σ ⊓ τ).IsFaceOf τ) :
    ((σ.latticePoints i).comap (τ.latticePoints i).subtype).AddSaturated :=
  .of_left fun p q hpq ↦ by
    have hp := PointedCone.mem_latticePoints.1 p.property
    have hq := PointedCone.mem_latticePoints.1 q.property
    simp only [AddSubmonoid.mem_comap, AddSubmonoid.subtype_apply,
      PointedCone.mem_latticePoints, map_add] at hpq ⊢
    exact (h.mem_of_add_mem_left hp hq ⟨hpq, add_mem hp hq⟩).1

/-- If any two cones of a family meet in a face of the first, then so do their lattice points. -/
theorem meetInFaces_latticePointsFamily (hC : ∀ σ ∈ C, ∀ τ ∈ C, (σ ⊓ τ).IsFaceOf σ) :
    MeetInFaces (latticePointsFamily i C) :=
  meetInFaces_def.2 <| forall_mem_latticePointsFamily.2 fun σ hσ ↦
    forall_mem_latticePointsFamily.2 fun τ hτ ↦
      addSaturated_comap_subtype_latticePoints i (inf_comm τ σ ▸ hC τ hτ σ hσ)

/-- An element of the monoid ring of a finite family of cones vanishes if its restrictions to the
maximal cones of the family do. It suffices that each maximal cone meets every cone of the family in
a face of the latter, as when any two cones of the family meet in a face of each. -/
theorem FanRing.eq_zero_of_forall_maximal_toMember_eq_zero (hfin : C.Finite)
    (hC : ∀ σ, Maximal (· ∈ C) σ → ∀ τ ∈ C, (σ ⊓ τ).IsFaceOf τ)
    {x : FanRing R (latticePointsFamily i C)}
    (hx : ∀ σ, ∀ hσ : Maximal (· ∈ C) σ, toMember R
      (forall_mem_latticePointsFamily.2 fun τ hτ ↦
        addSaturated_comap_subtype_latticePoints i (hC σ hσ τ hτ))
      (latticePoints_mem_latticePointsFamily hσ.prop) x = 0) : x = 0 := by
  refine eq_zero_of_forall_toMember_eq_zero
    (D := latticePointsFamily i {σ | Maximal (· ∈ C) σ}) (Set.image_mono fun σ hσ ↦ hσ.prop)
    (forall_mem_latticePointsFamily.2 fun σ hσ ↦ forall_mem_latticePointsFamily.2 fun τ hτ ↦
      addSaturated_comap_subtype_latticePoints i (hC σ hσ τ hτ)) ?_ ?_
  · refine forall_mem_latticePointsFamily.2 fun σ hσ p hp ↦ ?_
    obtain ⟨τ, hστ, hτ⟩ := hfin.exists_le_maximal hσ
    exact ⟨τ.latticePoints i, Set.mem_image_of_mem _ hτ, PointedCone.latticePoints_mono hστ i hp⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact hx σ hσ

/-- The lattice points of the faces of a cone meet in faces. -/
theorem meetInFaces_latticePointsFamily_faces (i : N →+ V) (σ : PointedCone 𝕜 V) :
    MeetInFaces (latticePointsFamily i {τ | τ.IsFaceOf σ}) :=
  meetInFaces_latticePointsFamily fun _ hτ _ hτ' ↦
    ((hτ.inf_left hτ').isFaceOf_iff_le hτ).2 inf_le_left

/-- The lattice points of a cone are the greatest member of the family of lattice points of its
faces. -/
theorem isGreatest_latticePointsFamily_faces (i : N →+ V) (σ : PointedCone 𝕜 V) :
    IsGreatest (latticePointsFamily i {τ | τ.IsFaceOf σ}) (σ.latticePoints i) :=
  (PointedCone.latticePoints_monotone i).map_isGreatest ⟨.refl σ, fun _ hτ ↦ hτ.le⟩

variable (R) in
/-- The monoid ring of the family of faces of a cone `σ` is the monoid algebra of the lattice points
of `σ`. The cone need not be strictly convex or rational; for a toric cone the family consists of
the cones of the fan `TauCeti.Toric.Fan.ofCone`. -/
def FanRing.facesEquiv (i : N →+ V) (σ : PointedCone 𝕜 V) :
    FanRing R (latticePointsFamily i {τ | τ.IsFaceOf σ}) ≃ₐ[R]
      AddMonoidAlgebra R (σ.latticePoints i) :=
  equivOfGreatest (isGreatest_latticePointsFamily_faces i σ)

@[simp]
theorem FanRing.facesEquiv_monomial (i : N →+ V) (σ : PointedCone 𝕜 V) (p : σ.latticePoints i) :
    facesEquiv R i σ (monomial R _ (p : N)) = AddMonoidAlgebra.single p 1 := by
  rw [facesEquiv, equivOfGreatest_apply, toMember_monomial _ _ p.property]

@[simp]
theorem FanRing.facesEquiv_symm_single (i : N →+ V) (σ : PointedCone 𝕜 V) (p : σ.latticePoints i)
    (r : R) : (facesEquiv R i σ).symm (AddMonoidAlgebra.single p r) = r • monomial R _ (p : N) := by
  rw [facesEquiv, equivOfGreatest_symm_apply, ofMember_single]

end Cones

section Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The lattice points of the cones of a fan meet in faces. -/
theorem Fan.meetInFaces (Φ : Fan i) : MeetInFaces (latticePointsFamily i Φ.cones) :=
  meetInFaces_latticePointsFamily fun _ hσ _ hτ ↦ Φ.inf_isFaceOf_left hσ hτ

end Fan

end TauCeti.Toric
