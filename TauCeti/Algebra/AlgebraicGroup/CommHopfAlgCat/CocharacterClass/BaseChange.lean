/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Conjugation

/-!
# Changing the base ring of a conjugacy class of cocharacters

An algebraic cocharacter of an affine group gives one of any scalar extension.
A point conjugating two cocharacters also extends, so this operation descends
to conjugacy classes. In particular one can carry the integral cocharacter
class of an infinitesimal weight to the Hodge–Tate coefficient field.
-/

public section

open CategoryTheory

namespace TauCeti.CocharacterClass

universe u

variable {R : Type u} [CommRing R] {G : CommHopfAlgCat.{u} R}

local notation "L" => CommHopfAlgCat.of R (LaurentPolynomial R)

/-- On coordinate maps, the action on cocharacters is conjugation by the same point. -/
theorem hom_smul (g : HopfAlgebra.points (R := R) (H := G) (CommAlgCat.of R R)) (μ : G ⟶ L) :
    (g • μ).hom = μ.hom.conjCocharacter g := by
  rw [CommHopfAlgCat.smul_hom_def, CommHopfAlgCat.hom_comp,
    CommHopfAlgCat.innerConjugationIso_hom_hom]
  ext z : 1
  rw [BialgHom.comp_apply, BialgHom.conjCocharacter_apply]
  exact congrArg μ.hom (DFunLike.congr_fun (HopfAlgebra.pointConjugationBialgEquiv_toAlgHom g) z)

/-- Coordinate rings give the same conjugacy test on representatives. -/
theorem ofHom_eq_ofHom_iff_exists_conjCocharacter {μ ν : G ⟶ L} :
    ofHom μ = ofHom ν ↔ ∃ g : WithConv (G →ₐ[R] R), μ.hom.conjCocharacter g = ν.hom := by
  rw [ofHom_eq_ofHom_iff]
  refine exists_congr fun g ↦ ?_
  rw [← hom_smul]
  exact ⟨congrArg CommHopfAlgCat.Hom.hom, CommHopfAlgCat.hom_ext⟩

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Extend the scalars of the group and of a cocharacter representing the class. -/
noncomputable def baseChange (C : CocharacterClass G) :
    CocharacterClass (TauCeti.CommHopfAlgCat.baseChange (K := S) G) :=
  Quotient.lift (fun μ : G ⟶ L ↦
    ofHom (CommHopfAlgCat.ofHom (μ.hom.baseChangeCocharacter S))) (by
      intro μ ν h
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp h
      rw [hom_smul, BialgHom.baseChangeCocharacter_conjCocharacter, eq_comm]
      refine ofHom_eq_ofHom_iff_exists_conjCocharacter.mpr
        ⟨AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (Algebra.ofId R S) g), ?_⟩
      rw [CommHopfAlgCat.hom_ofHom, CommHopfAlgCat.hom_ofHom]) C

@[simp]
theorem baseChange_ofHom (μ : G ⟶ L) :
    baseChange S (ofHom μ) = ofHom (G := TauCeti.CommHopfAlgCat.baseChange (K := S) G)
      (CommHopfAlgCat.ofHom (μ.hom.baseChangeCocharacter S)) := by
  rw [ofHom_eq_mk, baseChange, Quotient.lift_mk]

end TauCeti.CocharacterClass
