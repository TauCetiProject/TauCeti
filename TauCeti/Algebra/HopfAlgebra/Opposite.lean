/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.MulOpposite
public import TauCeti.Algebra.Bialgebra.Coop
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode

/-!
# Opposite and co-opposite Hopf algebras

For a Hopf algebra `H` over a commutative semiring `R`:

* `(TauCeti.Coop H)ᵐᵒᵖ` is unconditionally a Hopf algebra (`MulOpposite.instHopfAlgebraCoop`)
  whose antipode is induced directly from the antipode `S` of `H`.
* When the antipode `S` of `H` is bijective, `Hᵐᵒᵖ` (`MulOpposite.hopfAlgebra`) carries a Hopf
  algebra structure whose antipode is induced by `S⁻¹` (`TauCeti.HopfAlgebra.inverseAntipode`).
* When the antipode `S` of `H` is bijective, the co-opposite `TauCeti.Coop H` is also a Hopf algebra
  with antipode `S⁻¹` (`TauCeti.Coop.hopfAlgebra`).
* A coalgebra map `i : E → H` gives the coalgebra map `S ∘ i : Coop E → H`
  (`CoalgHom.antipodeComp`).

## Main declarations

* `LinearEquiv.antipode_axioms_of_antimultiplicative`: transports the antipode axioms along an
  anti-multiplicative linear equivalence.
* `MulOpposite.instHopfAlgebraCoop`: the `HopfAlgebra` instance on `(Coop H)ᵐᵒᵖ`.
* `MulOpposite.hopfAlgebra`: the `HopfAlgebra` structure on `Hᵐᵒᵖ` when `S` is bijective.
* `TauCeti.Coop.hopfAlgebra`: the `HopfAlgebra` structure on `Coop H` when `S` is bijective.
* `CoalgHom.antipodeComp`: a coalgebra map into `H` followed by the antipode, as a coalgebra map out
  of the co-opposite coalgebra.
-/

@[expose] public section

open scoped TensorProduct

namespace LinearEquiv

/-- Transports the left and right antipode axioms along an anti-multiplicative `R`-linear
equivalence `e : K ≃ₗ[R] H` whose inverse commutes with comultiplication up to a map `f`. -/
theorem antipode_axioms_of_antimultiplicative {R H K : Type*} [CommSemiring R]
    [Semiring H] [Bialgebra R H] [Semiring K] [Bialgebra R K]
    (e : K ≃ₗ[R] H) (S : H →ₗ[R] H)
    (hmul : ∀ a b : H, e.symm a * e.symm b = e.symm (b * a))
    (hone : e.symm 1 = 1)
    (hcounit : ∀ a : H, Coalgebra.counit (R := R) (e.symm a) = Coalgebra.counit (R := R) a)
    (f : H ⊗[R] H →ₗ[R] H ⊗[R] H)
    (hcomul : ∀ a : H, Coalgebra.comul (R := R) (e.symm a) =
      TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap (f (Coalgebra.comul (R := R) a)))
    (hl : ∀ a : H, LinearMap.mul' R H
        (S.lTensor H (TensorProduct.comm R H H (f (Coalgebra.comul (R := R) a)))) =
      algebraMap R H (Coalgebra.counit (R := R) a))
    (hr : ∀ a : H, LinearMap.mul' R H
        (S.rTensor H (TensorProduct.comm R H H (f (Coalgebra.comul (R := R) a)))) =
      algebraMap R H (Coalgebra.counit (R := R) a)) :
    let SK : K →ₗ[R] K := e.symm.toLinearMap ∘ₗ S ∘ₗ e.toLinearMap
    LinearMap.mul' R K ∘ₗ SK.rTensor K ∘ₗ Coalgebra.comul =
        Algebra.linearMap R K ∘ₗ Coalgebra.counit ∧
      LinearMap.mul' R K ∘ₗ SK.lTensor K ∘ₗ Coalgebra.comul =
        Algebra.linearMap R K ∘ₗ Coalgebra.counit := by
  intro SK
  have hR :
      LinearMap.mul' R K ∘ₗ SK.rTensor K ∘ₗ
          TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap =
        e.symm.toLinearMap ∘ₗ LinearMap.mul' R H ∘ₗ S.lTensor H ∘ₗ
          (TensorProduct.comm R H H).toLinearMap :=
    TensorProduct.ext' fun a b ↦ by simp [SK, hmul]
  have hL :
      LinearMap.mul' R K ∘ₗ SK.lTensor K ∘ₗ
          TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap =
        e.symm.toLinearMap ∘ₗ LinearMap.mul' R H ∘ₗ S.rTensor H ∘ₗ
          (TensorProduct.comm R H H).toLinearMap :=
    TensorProduct.ext' fun a b ↦ by simp [SK, hmul]
  have step (TK : K ⊗[R] K →ₗ[R] K ⊗[R] K) (TH : H ⊗[R] H →ₗ[R] H ⊗[R] H)
      (hT : LinearMap.mul' R K ∘ₗ TK ∘ₗ TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap =
        e.symm.toLinearMap ∘ₗ LinearMap.mul' R H ∘ₗ TH ∘ₗ
          (TensorProduct.comm R H H).toLinearMap)
      (hf : ∀ a : H,
        LinearMap.mul' R H (TH (TensorProduct.comm R H H (f (Coalgebra.comul (R := R) a)))) =
          algebraMap R H (Coalgebra.counit (R := R) a)) :
      LinearMap.mul' R K ∘ₗ TK ∘ₗ Coalgebra.comul =
        Algebra.linearMap R K ∘ₗ Coalgebra.counit := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨a, rfl⟩ := e.symm.surjective x
    have hTa := LinearMap.congr_fun hT (f (Coalgebra.comul (R := R) a))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hTa
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, hcomul, hcounit, hTa, hf]
    simp [Algebra.algebraMap_eq_smul_one, hone]
  exact ⟨step _ _ hR hl, step _ _ hL hr⟩

end LinearEquiv

namespace MulOpposite

open TauCeti

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

private theorem opCoop_antipode_axioms :
    LinearMap.mul' R (Coop H)ᵐᵒᵖ ∘ₗ
        ((Coop.unopLinearEquiv R H).symm.toLinearMap ∘ₗ HopfAlgebra.antipode R ∘ₗ
          (Coop.unopLinearEquiv R H).toLinearMap).rTensor (Coop H)ᵐᵒᵖ ∘ₗ
        Coalgebra.comul =
      Algebra.linearMap R (Coop H)ᵐᵒᵖ ∘ₗ Coalgebra.counit ∧
    LinearMap.mul' R (Coop H)ᵐᵒᵖ ∘ₗ
        ((Coop.unopLinearEquiv R H).symm.toLinearMap ∘ₗ HopfAlgebra.antipode R ∘ₗ
          (Coop.unopLinearEquiv R H).toLinearMap).lTensor (Coop H)ᵐᵒᵖ ∘ₗ
        Coalgebra.comul =
      Algebra.linearMap R (Coop H)ᵐᵒᵖ ∘ₗ Coalgebra.counit :=
  (Coop.unopLinearEquiv R H).antipode_axioms_of_antimultiplicative (HopfAlgebra.antipode R)
    (fun a b ↦ by
      rw [Coop.unopLinearEquiv_symm_apply, Coop.unopLinearEquiv_symm_apply,
        Coop.unopLinearEquiv_symm_apply, ← op_mul, ← Coop.mk_mul])
    (by rw [Coop.unopLinearEquiv_symm_apply, Coop.mk_one, op_one])
    (fun a ↦ by rw [Coop.unopLinearEquiv_symm_apply, counit_op, Coop.counit_mk])
    (TensorProduct.comm R H H).toLinearMap
    (fun a ↦ by
      simp only [Coop.unopLinearEquiv_symm_apply, LinearEquiv.coe_toLinearMap]
      rw [comul_op, Coop.comul_mk, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
      have hmap :
          TensorProduct.map
              ((opLinearEquiv R).toLinearMap ∘ₗ (Coop.linearEquiv R H).symm.toLinearMap)
              ((opLinearEquiv R).toLinearMap ∘ₗ (Coop.linearEquiv R H).symm.toLinearMap) =
            TensorProduct.map (Coop.unopLinearEquiv R H).symm.toLinearMap
              (Coop.unopLinearEquiv R H).symm.toLinearMap :=
        TensorProduct.ext' fun x y ↦ by simp
      exact LinearMap.congr_fun hmap _)
    (fun a ↦ by simp [HopfAlgebra.mul_antipode_lTensor_comul_apply])
    (fun a ↦ by simp [HopfAlgebra.mul_antipode_rTensor_comul_apply])

noncomputable instance instHopfAlgebraCoop : HopfAlgebra R (Coop H)ᵐᵒᵖ where
  antipode :=
    (Coop.unopLinearEquiv R H).symm.toLinearMap ∘ₗ HopfAlgebra.antipode R ∘ₗ
      (Coop.unopLinearEquiv R H).toLinearMap
  -- Tactic mode (`by exact`) is required under `module` so the public `Prop` field can use the
  -- `private` helper.
  mul_antipode_rTensor_comul := by exact opCoop_antipode_axioms.1
  mul_antipode_lTensor_comul := by exact opCoop_antipode_axioms.2

@[simp]
theorem antipode_op_coop (a : H) :
    HopfAlgebra.antipode R (op (Coop.mk a)) = op (Coop.mk (HopfAlgebra.antipode R a)) := by
  simp [HopfAlgebra.antipode]

private theorem mulOpposite_antipode_axioms
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    LinearMap.mul' R Hᵐᵒᵖ ∘ₗ
        ((opLinearEquiv R).toLinearMap ∘ₗ TauCeti.HopfAlgebra.inverseAntipode hS ∘ₗ
          (opLinearEquiv R).symm.toLinearMap).rTensor Hᵐᵒᵖ ∘ₗ
        Coalgebra.comul =
      Algebra.linearMap R Hᵐᵒᵖ ∘ₗ Coalgebra.counit ∧
    LinearMap.mul' R Hᵐᵒᵖ ∘ₗ
        ((opLinearEquiv R).toLinearMap ∘ₗ TauCeti.HopfAlgebra.inverseAntipode hS ∘ₗ
          (opLinearEquiv R).symm.toLinearMap).lTensor Hᵐᵒᵖ ∘ₗ
        Coalgebra.comul =
      Algebra.linearMap R Hᵐᵒᵖ ∘ₗ Coalgebra.counit :=
  (opLinearEquiv R (M := H)).symm.antipode_axioms_of_antimultiplicative
    (TauCeti.HopfAlgebra.inverseAntipode hS)
    (fun a b ↦ by simp only [LinearEquiv.symm_symm, coe_opLinearEquiv, ← op_mul])
    (by rw [LinearEquiv.symm_symm, coe_opLinearEquiv, op_one])
    (fun a ↦ by rw [LinearEquiv.symm_symm, coe_opLinearEquiv, counit_op])
    LinearMap.id
    (fun a ↦ by rw [LinearEquiv.symm_symm, coe_opLinearEquiv, comul_op, LinearMap.id_apply])
    (fun a ↦ TauCeti.HopfAlgebra.mul_inverseAntipode_lTensor_comm_comul_apply hS a)
    (fun a ↦ TauCeti.HopfAlgebra.mul_inverseAntipode_rTensor_comm_comul_apply hS a)

/-- When the antipode `S` of `H` is bijective, `Hᵐᵒᵖ` is a Hopf algebra with antipode `S⁻¹`. -/
@[instance_reducible]
noncomputable def hopfAlgebra
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    HopfAlgebra R Hᵐᵒᵖ where
  antipode := (opLinearEquiv R).toLinearMap ∘ₗ TauCeti.HopfAlgebra.inverseAntipode hS ∘ₗ
    (opLinearEquiv R).symm.toLinearMap
  -- Tactic mode (`by exact`) is required under `module` so the public `Prop` field can use the
  -- `private` helper.
  mul_antipode_rTensor_comul := by exact (mulOpposite_antipode_axioms hS).1
  mul_antipode_lTensor_comul := by exact (mulOpposite_antipode_axioms hS).2

/-- Action of the antipode on `Hᵐᵒᵖ` under `MulOpposite.hopfAlgebra`. -/
@[simp]
theorem antipode_op_hopfAlgebra
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (a : H) :
    letI := hopfAlgebra hS
    HopfAlgebra.antipode R (op a) = op (TauCeti.HopfAlgebra.inverseAntipode hS a) :=
  rfl

end MulOpposite

namespace TauCeti.Coop

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- When the antipode `S` of `H` is bijective, the co-opposite `Coop H` is a Hopf algebra with
antipode `S⁻¹`. -/
@[instance_reducible]
noncomputable def hopfAlgebra (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    HopfAlgebra R (Coop H) where
  antipode := (linearEquiv R H).symm.toLinearMap ∘ₗ TauCeti.HopfAlgebra.inverseAntipode hS ∘ₗ
    (linearEquiv R H).toLinearMap
  mul_antipode_rTensor_comul := by
    ext x : 1
    induction x with | mk a =>
    have h := congrArg (algEquiv R H).symm
      (TauCeti.HopfAlgebra.mul_inverseAntipode_rTensor_comm_comul_apply hS a)
    simpa [comul_mk, ← (Coalgebra.Repr.arbitrary R a).eq, map_sum] using h
  mul_antipode_lTensor_comul := by
    ext x : 1
    induction x with | mk a =>
    have h := congrArg (algEquiv R H).symm
      (TauCeti.HopfAlgebra.mul_inverseAntipode_lTensor_comm_comul_apply hS a)
    simpa [comul_mk, ← (Coalgebra.Repr.arbitrary R a).eq, map_sum] using h

/-- Action of the antipode on `Coop H` under `TauCeti.Coop.hopfAlgebra`. -/
@[simp]
theorem antipode_mk_hopfAlgebra
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (a : H) :
    letI := hopfAlgebra hS
    HopfAlgebra.antipode R (mk a) = mk (TauCeti.HopfAlgebra.inverseAntipode hS a) := by
  simp [HopfAlgebra.antipode]

end TauCeti.Coop

end

public section

namespace CoalgHom

open TauCeti

variable {R E H : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
  [CoalgebraStruct R E] [Semiring H] [HopfAlgebra R H]

/-- For a coalgebra map `i : E → H` into a Hopf algebra with antipode `S`, the map `S ∘ i` as a
coalgebra map out of the co-opposite of `E`. -/
noncomputable def antipodeComp (i : E →ₗc[R] H) : Coop E →ₗc[R] H where
  toLinearMap := HopfAlgebra.antipode R ∘ₗ i.toLinearMap ∘ₗ (Coop.linearEquiv R E).toLinearMap
  counit_comp := by
    ext x
    simp [Coop.counit_apply]
  map_comp_comul := by
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, CoalgHom.coe_toLinearMap]
    rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply,
      ← CoalgHomClass.map_comp_comul_apply, Coop.comul_linearEquiv, ← TensorProduct.map_comm,
      ← TensorProduct.map_comm, TensorProduct.comm_comm, TensorProduct.map_map,
      TensorProduct.map_map, LinearMap.comp_assoc, CoalgHom.toLinearMap_eq_ofClass]

/-- The linear map underlying `i.antipodeComp` is `S ∘ i`, read on the co-opposite of `E`. -/
@[simp]
theorem antipodeComp_toLinearMap (i : E →ₗc[R] H) :
    (i.antipodeComp : Coop E →ₗ[R] H) =
      HopfAlgebra.antipode R ∘ₗ (i : E →ₗ[R] H) ∘ₗ (Coop.linearEquiv R E).toLinearMap :=
  (rfl)

/-- The map `i.antipodeComp` applies `i` and then the antipode. -/
@[simp]
theorem antipodeComp_apply (i : E →ₗc[R] H) (x : Coop E) :
    i.antipodeComp x = HopfAlgebra.antipode R (i x.val) :=
  congrArg (fun e ↦ HopfAlgebra.antipode R (i e)) (Coop.linearEquiv_apply x)

/-- If the antipode of `H` is injective, for example if `H` is commutative, then `i.antipodeComp` is
injective if `i` is. -/
theorem antipodeComp_injective {i : E →ₗc[R] H}
    (hS : Function.Injective (HopfAlgebra.antipode R : H →ₗ[R] H)) (hi : Function.Injective i) :
    Function.Injective i.antipodeComp := fun x y h ↦ by
  rw [antipodeComp_apply, antipodeComp_apply] at h
  exact Coop.val_injective (hi (hS h))

end CoalgHom
