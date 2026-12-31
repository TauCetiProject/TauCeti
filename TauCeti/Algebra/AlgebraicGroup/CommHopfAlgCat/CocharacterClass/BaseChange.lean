/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Cocharacter.BaseChange
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.CocharacterClass
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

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

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Extend the scalars of the group and of a cocharacter representing the class. -/
noncomputable def baseChange (C : CocharacterClass G) :
    CocharacterClass (TauCeti.CommHopfAlgCat.baseChange (K := S) G) :=
  MulAction.orbitRelQuotientLift (fun μ : G ⟶ L ↦
    ofHom (CommHopfAlgCat.ofHom (μ.hom.baseChangeCocharacter S))) (by
      intro g ν
      dsimp only
      rw [CommHopfAlgCat.smul_hom_def g ν, CommHopfAlgCat.ofHom_baseChangeCocharacter_comp,
        ← GaloisPoints.conjIso_ofRational, GaloisPoints.ofHom_conjIso_hom_comp]) C

/-- The scalar extension of the class of `μ` is represented by the scalar extension of `μ`. -/
@[simp]
theorem baseChange_ofHom (μ : G ⟶ L) :
    baseChange S (ofHom μ) = ofHom (G := TauCeti.CommHopfAlgCat.baseChange (K := S) G)
      (CommHopfAlgCat.ofHom (μ.hom.baseChangeCocharacter S)) := by
  rw [ofHom_eq_mk, baseChange, MulAction.orbitRelQuotientLift_mk]

/-- Taking the image class under a group homomorphism commutes with scalar extension. -/
theorem baseChange_map {H : CommHopfAlgCat.{u} R} (f : H ⟶ G) (C : CocharacterClass G) :
    baseChange S (map f C) = map (CommHopfAlgCat.baseChangeMap (K := S) f) (baseChange S C) := by
  refine induction_on C fun μ ↦ ?_
  rw [map_ofHom, baseChange_ofHom, baseChange_ofHom, map_ofHom,
    CommHopfAlgCat.ofHom_baseChangeCocharacter_comp]

/-- Extending over the identity and identifying the base change with the original group
recovers the given conjugacy class. -/
@[simp]
theorem map_baseChangeSelfIso_inv_baseChange (C : CocharacterClass G) :
    map G.baseChangeSelfIso.inv (baseChange R C) = C := by
  refine induction_on C fun μ ↦ ?_
  rw [baseChange_ofHom, map_ofHom]
  apply congrArg ofHom
  apply CommHopfAlgCat.hom_ext
  rw [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom]
  apply DFunLike.ext
  intro h
  rw [BialgHom.comp_apply, CommHopfAlgCat.baseChangeSelfIso_inv_apply,
    BialgHom.baseChangeCocharacter_tmul, one_smul, Algebra.ofId_self,
    AddMonoidAlgebra.mapAlgHom_id, AlgHom.id_apply]

/-- Extending a class through `S` agrees with extending it directly to `K` after identifying
the two base changes of the group by the canonical isomorphism. -/
@[simp]
theorem map_baseChangeTowerIso_inv_baseChange (K : Type u) [CommRing K] [Algebra S K]
    [Algebra R K] [IsScalarTower R S K] (C : CocharacterClass G) :
    map (CommHopfAlgCat.baseChangeTowerIso (E := S) R K G).inv
      (baseChange K (baseChange S C)) = baseChange K C := by
  refine induction_on C fun μ ↦ ?_
  rw [baseChange_ofHom, baseChange_ofHom, baseChange_ofHom, map_ofHom]
  apply congrArg ofHom
  apply CommHopfAlgCat.hom_ext
  rw [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom, CommHopfAlgCat.hom_ofHom,
    CommHopfAlgCat.hom_ofHom, CommHopfAlgCat.hom_baseChangeTowerIso_inv,
    BialgHom.baseChangeCocharacter_baseChangeCocharacter]

end TauCeti.CocharacterClass
