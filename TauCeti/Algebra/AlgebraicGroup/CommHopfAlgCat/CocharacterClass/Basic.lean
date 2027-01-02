/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation

/-!
# Cocharacter conjugacy classes

The ground-ring points of an affine group act by conjugation on its homomorphisms from
the multiplicative group. The values of a cocharacter fix it under this action. A homomorphism of
target groups induces a map on cocharacter conjugacy classes.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- The value `ν(u)` of a cocharacter `ν` at a unit `u` centralizes it: `Ad(ν(u)) ∘ ν = ν`. -/
@[simp]
theorem Cocharacter.innerConjugationIso_pointsHom_comp {R : Type u} [CommRing R]
    {G : CommHopfAlgCat.{u} R} (ν : G ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)) (u : Rˣ) :
    (G.innerConjugationIso (pointsHom R ν.hom u)).hom ≫ ν = ν := by
  have h := ν.innerConjugationIso_hom_comp (WithConv.toConv (laurentEval (R := R) u))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  rw [pointsHom_apply, BialgHom.mapDomain_apply, h, ← Category.comp_id (Iso.hom _),
    ← CommHopfAlgCat.smul_hom_def, CommHopfAlgCat.smul_hom_of_isCocomm, Category.comp_id]

/-- Conjugacy classes of algebraic cocharacters under the ground-ring points of an
affine group with coordinate Hopf algebra `G`. -/
abbrev CocharacterClass {R : Type u} [CommRing R] (G : CommHopfAlgCat.{u} R) :=
  MulAction.orbitRel.Quotient (HopfAlgebra.points (R := R) (H := G) (CommAlgCat.of R R))
    (G ⟶ CommHopfAlgCat.of R (LaurentPolynomial R))

namespace CocharacterClass

variable {R : Type u} [CommRing R] {G H K : CommHopfAlgCat.{u} R}

/-- The conjugacy class represented by an algebraic cocharacter. -/
noncomputable def ofHom (μ : G ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)) :
    CocharacterClass G :=
  ⟦μ⟧

/-- The representative constructor is the quotient map by conjugacy. -/
theorem ofHom_eq_mk (μ : G ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)) :
    ofHom μ = ⟦μ⟧ :=
  (rfl)

/-- To prove a property for every class, it suffices to prove it for each representative. -/
@[elab_as_elim]
theorem induction_on {motive : CocharacterClass G → Prop} (X : CocharacterClass G)
    (h : ∀ μ, motive (ofHom μ)) : motive X :=
  Quotient.inductionOn X h

/-- The cocharacters in the class of a representative form its orbit. -/
@[simp]
theorem orbit_ofHom (μ : G ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)) :
    (ofHom μ).orbit =
      MulAction.orbit (HopfAlgebra.points (R := R) (H := G) (CommAlgCat.of R R)) μ :=
  MulAction.orbitRel.Quotient.orbit_mk μ

/-- A cocharacter belongs to a class exactly when it represents that class. -/
theorem mem_orbit_iff {μ : G ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)}
    {C : CocharacterClass G} :
    μ ∈ C.orbit ↔ ofHom μ = C :=
  MulAction.orbitRel.Quotient.mem_orbit

/-- Two cocharacters represent the same class exactly when a ground-ring point
conjugates the first to the second. -/
theorem ofHom_eq_ofHom_iff {μ ν : G ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)} :
    ofHom μ = ofHom ν ↔
      ∃ g : HopfAlgebra.points (R := R) (H := G) (CommAlgCat.of R R), g • μ = ν := by
  rw [eq_comm, ← mem_orbit_iff, orbit_ofHom, MulAction.mem_orbit_iff]

/-- The conjugation action preserves the class of a cocharacter. -/
-- Index this rule by the class constructor so simp can match the action across imports.
@[simp]
theorem ofHom_smul (g : HopfAlgebra.points (R := R) (H := G) (CommAlgCat.of R R))
    (μ : G ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)) :
    ofHom (no_index (g • μ)) = ofHom μ :=
  MulAction.orbitRel.Quotient.quotient_smul_eq

/-- Composing a cocharacter with an inner automorphism preserves its class. -/
@[simp]
theorem ofHom_innerConjugation
    (g : HopfAlgebra.points (R := R) (H := G) (CommAlgCat.of R R))
    (μ : G ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)) :
    ofHom ((G.innerConjugationIso g).hom ≫ μ) = ofHom μ := by
  rw [← CommHopfAlgCat.smul_hom_def g, ofHom_smul]

/-- Two cocharacters represent the same class exactly when a ground-ring point conjugates the first
to the second, in terms of `BialgHom.conjCocharacter`. -/
theorem ofHom_eq_ofHom_iff_exists_conjCocharacter_eq
    {μ ν : G ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)} :
    ofHom μ = ofHom ν ↔ ∃ g : WithConv (G →ₐ[R] R), μ.hom.conjCocharacter g = ν.hom :=
  ofHom_eq_ofHom_iff.trans <| exists_congr fun g ↦ CommHopfAlgCat.hom_ext_iff.trans <| by
    rw [CommHopfAlgCat.smul_hom_def, CommHopfAlgCat.hom_comp,
      CommHopfAlgCat.innerConjugationIso_hom_hom, BialgHom.conjCocharacter_def]

/-- In a commutative group, as for a torus, conjugate cocharacters are equal. -/
@[simp]
theorem ofHom_inj_of_isCocomm [Coalgebra.IsCocomm R G]
    {μ ν : G ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)} :
    ofHom μ = ofHom ν ↔ μ = ν := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := ofHom_eq_ofHom_iff.mp h
    exact (CommHopfAlgCat.smul_hom_of_isCocomm g μ).symm.trans hg
  · exact congrArg ofHom

/-- A homomorphism of target groups sends a cocharacter class to the class of the composite.
The coordinate map `f` acts by precomposition on the coordinate maps of the cocharacters. -/
noncomputable def map (f : H ⟶ G) (C : CocharacterClass G) : CocharacterClass H :=
  Quotient.lift (fun μ ↦ ofHom (f ≫ μ)) (by
    intro μ ν h
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp h
    rw [f.comp_smul g ν, ofHom_smul]) C

/-- The image class is represented by the composite with any representative. -/
@[simp]
theorem map_ofHom (f : H ⟶ G) (μ : G ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)) :
    map f (ofHom μ) = ofHom (f ≫ μ) := by
  rw [ofHom, map, Quotient.lift_mk]

/-- The identity morphism preserves each cocharacter class. -/
@[simp]
theorem map_id (C : CocharacterClass G) : map (𝟙 G) C = C := by
  refine Quotient.inductionOn C fun μ ↦ ?_
  exact (map_ofHom (𝟙 G) μ).trans (congrArg ofHom (Category.id_comp μ))

/-- The induced map on cocharacter classes respects composition. -/
@[simp]
theorem map_comp (f : K ⟶ H) (g : H ⟶ G) (C : CocharacterClass G) :
    map (f ≫ g) C = map f (map g C) := by
  refine Quotient.inductionOn C fun μ ↦ ?_
  calc
    map (f ≫ g) (ofHom μ) = ofHom ((f ≫ g) ≫ μ) := map_ofHom (f ≫ g) μ
    _ = ofHom (f ≫ g ≫ μ) := congrArg ofHom (Category.assoc f g μ)
    _ = map f (map g (ofHom μ)) := by simp only [map_ofHom]

/-- Mapping a class along the inverse and then the forward coordinate map cancels. -/
@[simp]
theorem map_hom_map_inv (e : H ≅ G) (X : CocharacterClass H) :
    map e.hom (map e.inv X) = X := by
  rw [← map_comp, e.hom_inv_id, map_id]

/-- Mapping a class along the forward and then the inverse coordinate map cancels. -/
@[simp]
theorem map_inv_map_hom (e : H ≅ G) (X : CocharacterClass G) :
    map e.inv (map e.hom X) = X := by
  rw [← map_comp, e.inv_hom_id, map_id]

/-- An isomorphism of coordinate Hopf algebras identifies cocharacter conjugacy classes. -/
noncomputable def mapEquiv (e : H ≅ G) : CocharacterClass H ≃ CocharacterClass G where
  toFun := map e.inv
  invFun := map e.hom
  left_inv := map_hom_map_inv e
  right_inv := map_inv_map_hom e

/-- Transport of classes along an isomorphism uses its inverse on coordinates. -/
@[simp]
theorem mapEquiv_apply (e : H ≅ G) (X : CocharacterClass H) :
    mapEquiv e X = map e.inv X :=
  (rfl)

/-- Inverse transport of classes uses the forward map on coordinates. -/
@[simp]
theorem mapEquiv_symm_apply (e : H ≅ G) (X : CocharacterClass G) :
    (mapEquiv e).symm X = map e.hom X :=
  (rfl)

end CocharacterClass

end TauCeti
