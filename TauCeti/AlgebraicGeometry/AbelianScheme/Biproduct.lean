/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.CommGrp
public import TauCeti.AlgebraicGeometry.AbelianScheme.Points
public import TauCeti.CategoryTheory.Preadditive.BiproductEnd
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Products of commutative abelian schemes as direct sums, and the action of matrices

Let `A` and `B` be commutative abelian schemes over `S`. The fibre product `A ×_S B` and the fibre
powers `Aⁿ`, with their projections, are products in the category of all commutative group schemes
over `S`, not only of abelian schemes. Since that category is preadditive, they are also direct
sums, and the matrices over the
endomorphism ring of `A` act on it. If a ring `R` acts on `A`, then the ring of `n × n` matrices
over `R` acts on `Aⁿ` by `(a x) i = ∑ j, a i j · x j` on points.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.prodBicone`: the product `A ×_S B` as a direct sum of
  commutative group schemes, by `TauCeti.AlgebraicGeometry.AbelianScheme.prodBiconeIsBilimit`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.powLift`: the point of `Aⁿ` with given coordinates.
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

/-- The identity abelian scheme `S` is commutative. -/
instance isCommMonObj_identity : IsCommMonObj (identity S).toOver :=
  (isCommMonObj_iff_isMulCommutative _).2 fun _ ↦ ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩

variable (S) in
/-- The identity abelian scheme `S` is a zero object of the category of commutative group
schemes. -/
theorem isZero_commGrpMk_identity : IsZero (CommGrp.mk (identity S).toOver) :=
  (IsZero.iff_id_eq_zero _).2 (CommGrp.hom_ext _ _
    (Subsingleton.elim (α := (identity S).toOver ⟶ (identity S).toOver) _ _))

variable (B : AbelianScheme S) [IsCommMonObj A.toOver] [IsCommMonObj B.toOver]

/-- The product of commutative abelian schemes is commutative. -/
instance isCommMonObj_prod : IsCommMonObj (A.prod B).toOver :=
  inferInstanceAs (IsCommMonObj (A.toOver ⊗ B.toOver))

/-- **The product `A ×_S B` is a product in the category of commutative group schemes.** -/
noncomputable def prodFanIsLimit :
    IsLimit (BinaryFan.mk (homEquivCommGrp _ _ (prod.fst A B))
      (homEquivCommGrp _ _ (prod.snd A B))) :=
  -- On underlying morphisms over `S`, the two projections are the cartesian projections.
  have hfst : (homEquivCommGrp _ _ (prod.fst A B)).hom.hom.hom = fst A.toOver B.toOver :=
    (homEquivCommGrp_apply_hom_hom_hom _).trans (prod.toOverHom_fst A B)
  have hsnd : (homEquivCommGrp _ _ (prod.snd A B)).hom.hom.hom = snd A.toOver B.toOver :=
    (homEquivCommGrp_apply_hom_hom_hom _).trans (prod.toOverHom_snd A B)
  let l {G : CommGrp (Over S)} (f : G ⟶ .mk A.toOver) (g : G ⟶ .mk B.toOver) :
      G ⟶ .mk (A.prod B).toOver := CommGrp.homMk (lift f.hom.hom.hom g.hom.hom.hom)
  have hl₁ {G : CommGrp (Over S)} (f : G ⟶ .mk A.toOver) (g : G ⟶ .mk B.toOver) :
      l f g ≫ homEquivCommGrp _ _ (prod.fst A B) = f :=
    CommGrp.hom_ext _ _ ((congrArg₂ (· ≫ ·) (CommGrp.homMk_hom_hom_hom _) hfst).trans
      (lift_fst _ _))
  have hl₂ {G : CommGrp (Over S)} (f : G ⟶ .mk A.toOver) (g : G ⟶ .mk B.toOver) :
      l f g ≫ homEquivCommGrp _ _ (prod.snd A B) = g :=
    CommGrp.hom_ext _ _ ((congrArg₂ (· ≫ ·) (CommGrp.homMk_hom_hom_hom _) hsnd).trans
      (lift_snd _ _))
  BinaryFan.IsLimit.mk _ l hl₁ hl₂ fun f g m hf hg ↦
    CommGrp.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
      ((congrArg (m.hom.hom.hom ≫ ·) hfst).symm.trans
        ((congrArg (fun g ↦ g.hom.hom.hom) (hf.trans (hl₁ f g).symm)).trans
          (congrArg ((l f g).hom.hom.hom ≫ ·) hfst)))
      ((congrArg (m.hom.hom.hom ≫ ·) hsnd).symm.trans
        ((congrArg (fun g ↦ g.hom.hom.hom) (hg.trans (hl₂ f g).symm)).trans
          (congrArg ((l f g).hom.hom.hom ≫ ·) hsnd))))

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

/-! ### Points of a power -/

variable {A} in
/-- Points of `Aⁿ` are determined by their projections. -/
theorem pow_hom_ext {T : Over S} {x y : T ⟶ (A.pow n).toOver}
    (h : ∀ i, x ≫ toOverHom (A.powProj i) = y ≫ toOverHom (A.powProj i)) : x = y := by
  refine Additive.ofMul.injective (((powPointsIso A n).app (op T)).addGroupIsoToAddEquiv.injective
    (funext fun i ↦ Additive.toMul.injective ?_))
  exact (toMul_powPointsIso_hom_app_apply A (op T) (.ofMul x) i).trans
    ((h i).trans (toMul_powPointsIso_hom_app_apply A (op T) (.ofMul y) i).symm)

variable {A} in
/-- The point of `Aⁿ` with the given `n` projections. -/
noncomputable def powLift {T : Over S} (x : Fin n → (T ⟶ A.toOver)) : T ⟶ (A.pow n).toOver :=
  Additive.toMul (((powPointsIso A n).app (op T)).addGroupIsoToAddEquiv.symm
    fun i ↦ Additive.ofMul (x i))

@[reassoc (attr := simp)]
theorem powLift_powProj {T : Over S} (x : Fin n → (T ⟶ A.toOver)) (i : Fin n) :
    powLift x ≫ toOverHom (A.powProj i) = x i :=
  (toMul_powPointsIso_hom_app_apply A (op T) (.ofMul (powLift x)) i).symm.trans
    (congrArg Additive.toMul (congrFun
      (((powPointsIso A n).app (op T)).addGroupIsoToAddEquiv.apply_symm_apply
        fun i ↦ Additive.ofMul (x i)) i))

/-- A tuple of homomorphisms of group schemes gives a homomorphism to `Aⁿ`. -/
instance isMonHom_powLift {G : Over S} [GrpObj G] (x : Fin n → (G ⟶ A.toOver))
    [∀ i, IsMonHom (x i)] : IsMonHom (powLift x) :=
  (isMonHom_iff_forall_one_comp_mul_comp _).2 fun T ↦
    ⟨pow_hom_ext fun i ↦ by simp [MonObj.one_comp],
      fun y z ↦ pow_hom_ext fun i ↦ by simp [MonObj.mul_comp]⟩

/-! ### Powers as direct sums of commutative group schemes -/

variable [IsCommMonObj A.toOver]

/-- The powers of a commutative abelian scheme are commutative. -/
instance isCommMonObj_pow : IsCommMonObj (A.pow n).toOver :=
  (isCommMonObj_iff_isMulCommutative _).2 fun T ↦ ⟨⟨fun x y ↦ pow_hom_ext fun i ↦ by
    simp [MonObj.mul_comp, mul_comm]⟩⟩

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
