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
* `TauCeti.Toric.meetInFaces_latticePointsFamily`: they meet in faces if the cones do.
* `TauCeti.Toric.FanRing.eq_zero_of_forall_maximal`: the restrictions to the maximal cones of a
  finite family are jointly injective.
* `TauCeti.Toric.Fan.meetInFaces`: the lattice points of the cones of a fan meet in faces.
* `TauCeti.Toric.FanRing.ofConeEquiv`: the monoid ring of the fan of faces of a toric cone `σ` is
  the monoid algebra of `σ ∩ N`.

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

theorem latticePoints_mem_latticePointsFamily {σ : PointedCone 𝕜 V} (hσ : σ ∈ C) :
    σ.latticePoints i ∈ latticePointsFamily i C :=
  Set.mem_image_of_mem _ hσ

/-- To quantify over the monoids of lattice points is to quantify over the cones. -/
theorem forall_mem_latticePointsFamily {P : AddSubmonoid N → Prop} :
    (∀ τ ∈ latticePointsFamily i C, P τ) ↔ ∀ σ ∈ C, P (σ.latticePoints i) :=
  Set.forall_mem_image

/-- If any two cones of a family meet in a face of the first, then so do their lattice points. -/
theorem meetInFaces_latticePointsFamily (hC : ∀ σ ∈ C, ∀ τ ∈ C, (σ ⊓ τ).IsFaceOf σ) :
    MeetInFaces (latticePointsFamily i C) := by
  refine meetInFaces_iff.2 <| forall_mem_latticePointsFamily.2 fun σ hσ ↦
    forall_mem_latticePointsFamily.2 fun τ hτ p hp q hq h ↦ ?_
  simp only [PointedCone.mem_latticePoints, map_add] at hp hq h ⊢
  exact ((hC τ hτ σ hσ).mem_of_add_mem_left hp hq ⟨add_mem hp hq, h⟩).2

/-- An element of the monoid ring of a finite family of cones, any two of which meet in a face of
each, vanishes if its restrictions to the maximal cones of the family do. -/
theorem FanRing.eq_zero_of_forall_maximal (hfin : C.Finite)
    (hC : ∀ σ ∈ C, ∀ τ ∈ C, (σ ⊓ τ).IsFaceOf σ) {x : FanRing R (latticePointsFamily i C)}
    (hx : ∀ σ, ∀ hσ : Maximal (· ∈ C) σ, toMember R (meetInFaces_latticePointsFamily hC)
      (latticePoints_mem_latticePointsFamily hσ.prop) x = 0) : x = 0 := by
  refine eq_zero_of_forall_toMember_eq_zero (meetInFaces_latticePointsFamily hC)
    (D := latticePointsFamily i {σ | Maximal (· ∈ C) σ}) (Set.image_mono fun σ hσ ↦ hσ.prop)
    ?_ ?_
  · refine forall_mem_latticePointsFamily.2 fun σ hσ p hp ↦ ?_
    obtain ⟨τ, hστ, hτ⟩ := hfin.exists_le_maximal hσ
    exact ⟨τ.latticePoints i, Set.mem_image_of_mem _ hτ, PointedCone.latticePoints_mono hστ i hp⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact hx σ hσ

end Cones

section Fan

variable {R N V : Type*} [CommRing R] [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The lattice points of the cones of a fan meet in faces. -/
theorem Fan.meetInFaces (Φ : Fan i) : MeetInFaces (latticePointsFamily i Φ.cones) :=
  meetInFaces_latticePointsFamily fun _ hσ _ hτ ↦ Φ.inf_isFaceOf_left hσ hτ

/-- The lattice points of a toric cone are the greatest member of the family of lattice points of
its faces. -/
theorem isGreatest_latticePointsFamily_ofCone {σ : PointedCone ℝ V} (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) :
    IsGreatest (latticePointsFamily i (Fan.ofCone hi hσ).cones) (σ.latticePoints i) :=
  ⟨latticePoints_mem_latticePointsFamily ((Fan.mem_ofCone_cones hi hσ).2 (.refl σ)),
    forall_mem_latticePointsFamily.2 fun _ hτ ↦
      PointedCone.latticePoints_mono ((Fan.mem_ofCone_cones hi hσ).1 hτ).le i⟩

variable (R) in
/-- The monoid ring of the fan of faces of a toric cone `σ` is the monoid algebra of the lattice
points of `σ`. -/
def FanRing.ofConeEquiv {σ : PointedCone ℝ V} (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    FanRing R (latticePointsFamily i (Fan.ofCone hi hσ).cones) ≃ₐ[R]
      AddMonoidAlgebra R (σ.latticePoints i) :=
  equivOfGreatest (Fan.ofCone hi hσ).meetInFaces (isGreatest_latticePointsFamily_ofCone hi hσ)

@[simp]
theorem FanRing.ofConeEquiv_monomial {σ : PointedCone ℝ V} (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) (p : σ.latticePoints i) :
    ofConeEquiv R hi hσ (monomial R _ (p : N)) = AddMonoidAlgebra.single p 1 := by
  rw [ofConeEquiv, equivOfGreatest_apply, toMember_monomial _ _ p.property]

end Fan

end TauCeti.Toric
