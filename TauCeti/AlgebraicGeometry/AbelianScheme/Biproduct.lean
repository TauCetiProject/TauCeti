/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.CommGrp
public import TauCeti.AlgebraicGeometry.AbelianScheme.Points
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp.Biproduct
public import TauCeti.CategoryTheory.Preadditive.BiproductEnd

/-!
# Products of commutative abelian schemes as direct sums, and the action of matrices

Let `A` and `B` be commutative abelian schemes over `S`. The fibre product `A ×_S B` and the fibre
powers `Aⁿ`, with their projections, are products in the category of all commutative group schemes
over `S`, not only of abelian schemes. Since that category is preadditive, they are also direct
sums, and the matrices over the endomorphism ring of `A` act on `Aⁿ`. If a ring `R` acts on `A`,
then the ring of `n × n` matrices over `R` acts on `Aⁿ` by `(a x) i = ∑ j, a i j · x j` on points.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.prodBicone`: the product `A ×_S B` as a direct sum of
  commutative group schemes, by `TauCeti.AlgebraicGeometry.AbelianScheme.prodBiconeIsBilimit`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.powBicone`: the power `Aⁿ` as a direct sum of
  commutative group schemes, by `TauCeti.AlgebraicGeometry.AbelianScheme.powBiconeIsBilimit`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.powMatrixAction`: the action of matrices on `Aⁿ`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj Opposite MonoidalCategory
  CartesianMonoidalCategory

open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} (A : AbelianScheme S) {n : ℕ}

/-! ### The zero abelian scheme and products -/

section Prod

variable (S) in
/-- The identity abelian scheme `S` is a zero object of the category of commutative group
schemes. -/
theorem isZero_commGrpMk_identity : IsZero (CommGrp.mk (identity S).toOver) :=
  (IsZero.iff_id_eq_zero _).2 (CommGrp.hom_ext _ _
    (Subsingleton.elim (α := (identity S).toOver ⟶ (identity S).toOver) _ _))

variable (B : AbelianScheme S) [IsCommMonObj A.toOver] [IsCommMonObj B.toOver]

/-- **The product `A ×_S B` is a product in the category of commutative group schemes.** -/
noncomputable def prodFanIsLimit :
    IsLimit (BinaryFan.mk (homEquivCommGrp _ _ (prod.fst A B))
      (homEquivCommGrp _ _ (prod.snd A B))) :=
  (CommGrp.prodFanIsLimit (.mk A.toOver) (.mk B.toOver)).ofIsoLimit <|
    -- The underlying object of `A.prod B` is `A.toOver ⊗ B.toOver` by definition.
    BinaryFan.ext (Iso.refl (CommGrp.mk (A.prod B).toOver))
      (CommGrp.hom_ext _ _ <| by
        simpa using! ((homEquivCommGrp_apply_hom_hom_hom _).trans (prod.toOverHom_fst A B)).symm)
      (CommGrp.hom_ext _ _ <| by
        simpa using! ((homEquivCommGrp_apply_hom_hom_hom _).trans (prod.toOverHom_snd A B)).symm)

/-- The product `A ×_S B` as a direct sum of commutative group schemes. -/
-- Exposed so that the point of the bicone is definitionally `A ×_S B`.
@[expose] noncomputable def prodBicone :
    BinaryBicone (CommGrp.mk A.toOver) (CommGrp.mk B.toOver) :=
  .ofLimitCone (prodFanIsLimit A B)

@[simp]
theorem prodBicone_pt : (A.prodBicone B).pt = CommGrp.mk (A.prod B).toOver :=
  (rfl)

@[simp]
theorem prodBicone_fst : (A.prodBicone B).fst = homEquivCommGrp _ _ (prod.fst A B) :=
  (rfl)

@[simp]
theorem prodBicone_snd : (A.prodBicone B).snd = homEquivCommGrp _ _ (prod.snd A B) :=
  (rfl)

/-- The product `A ×_S B` is a direct sum of `A` and `B` in the category of commutative group
schemes. -/
noncomputable def prodBiconeIsBilimit : (A.prodBicone B).IsBilimit :=
  binaryBiconeIsBilimitOfLimitConeOfIsLimit (prodFanIsLimit A B)

end Prod

/-! ### Powers as direct sums of commutative group schemes -/

variable [IsCommMonObj A.toOver]

variable (n) in
/-- **The power `Aⁿ` is a product in the category of commutative group schemes.** -/
noncomputable def powFanIsLimit :
    IsLimit (Fan.mk (CommGrp.mk (A.pow n).toOver) fun i : Fin n ↦
      homEquivCommGrp _ _ (A.powProj i)) :=
  Fan.IsLimit.mk _
    (fun s ↦ CommGrp.homMk (B := .mk (A.pow n).toOver) (powLift fun i ↦ (s.proj i).hom.hom.hom))
    (fun s i ↦ CommGrp.hom_ext _ _ <| by simp)
    fun s m hm ↦ CommGrp.hom_ext _ _ <| pow_hom_ext fun i ↦ by
      simpa using congrArg (fun g ↦ g.hom.hom.hom) (hm i)

variable (n) in
/-- The power `Aⁿ` as a direct sum of commutative group schemes. -/
-- Exposed so that the point of the bicone is definitionally `Aⁿ`.
@[expose] noncomputable def powBicone : Bicone fun _ : Fin n ↦ CommGrp.mk A.toOver :=
  .ofLimitCone (A.powFanIsLimit n)

@[simp]
theorem powBicone_pt : (A.powBicone n).pt = CommGrp.mk (A.pow n).toOver :=
  (rfl)

@[simp]
theorem powBicone_π (i : Fin n) : (A.powBicone n).π i = homEquivCommGrp _ _ (A.powProj i) :=
  (rfl)

variable (n) in
/-- The power `Aⁿ` is a direct sum of `n` copies of `A` in the category of commutative group
schemes. -/
noncomputable def powBiconeIsBilimit : (A.powBicone n).IsBilimit :=
  biconeIsBilimitOfLimitConeOfIsLimit (A.powFanIsLimit n)

/-! ### Matrices -/

variable {A} {R : Type*} [Ring R] (ρ : R →+* End (CommGrp.mk A.toOver))

variable (n) in
/-- **The matrix action on a power.** If a ring `R` acts on `A`, then the `n × n` matrices over `R`
act on `Aⁿ`. -/
noncomputable def powMatrixAction :
    Matrix (Fin n) (Fin n) R →+* End (CommGrp.mk (A.pow n).toOver) :=
  (A.powBiconeIsBilimit n).endRingEquivMatrix.symm.toRingHom.comp ρ.mapMatrix

theorem powMatrixAction_apply (a : Matrix (Fin n) (Fin n) R) :
    powMatrixAction n ρ a = (A.powBiconeIsBilimit n).endRingEquivMatrix.symm (a.map ρ) :=
  (rfl)

/-- The coordinate `i` of `a x` is `∑ j, a i j · x j`. -/
@[reassoc]
theorem powMatrixAction_apply_asHom_powProj (a : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (powMatrixAction n ρ a).asHom ≫ homEquivCommGrp _ _ (A.powProj i) =
      ∑ j, homEquivCommGrp _ _ (A.powProj j) ≫ (ρ (a i j)).asHom :=
  (A.powBiconeIsBilimit n).endRingEquivMatrix_symm_apply_asHom_π (a.map ρ) i

end TauCeti.AlgebraicGeometry.AbelianScheme
