/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points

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

variable (G) in
/-- The class of the trivial cocharacter, the base point of the set of classes. -/
noncomputable def trivial : CocharacterClass G :=
  ofHom (CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R G)))

variable (G) in
theorem trivial_def : trivial G = ofHom (CommHopfAlgCat.ofHom
    ((Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R G))) :=
  (rfl)

/-- The only cocharacter in the class of the trivial cocharacter is the trivial one. -/
@[simp]
theorem ofHom_eq_trivial_iff {μ : G ⟶ CommHopfAlgCat.of R (LaurentPolynomial R)} :
    ofHom μ = trivial G ↔ μ = CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R G)) := by
  rw [trivial_def, eq_comm (a := ofHom μ), ofHom_eq_ofHom_iff]
  have hfix (g : HopfAlgebra.points (R := R) (H := G) (CommAlgCat.of R R)) :=
    CommHopfAlgCat.smul_hom_unit_comp_counit (H := G)
      (L := CommHopfAlgCat.of R (LaurentPolynomial R)) g
  exact ⟨fun ⟨g, hg⟩ ↦ hg.symm.trans (hfix g), fun h ↦ ⟨1, (hfix 1).trans h.symm⟩⟩

/-- A homomorphism sends the trivial class to the trivial class. -/
@[simp]
theorem map_trivial (f : H ⟶ G) : map f (trivial G) = trivial H := by
  rw [trivial_def, map_ofHom, ofHom_eq_trivial_iff]
  apply CommHopfAlgCat.hom_ext
  ext x
  simp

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

end CocharacterClass

end TauCeti
