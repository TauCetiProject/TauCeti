/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Pivotal
public import TauCeti.QuantumGroups.UqSl2.Dual.LadderModule
public import TauCeti.QuantumGroups.UqSl2.Pivotal

/-!
# Left duals of `U_q(sl₂)`-modules and the pivot

For the pivotal structure on finite-dimensional `UqSl2 q`-modules with pivot `K⁻¹`, the
canonical identification `ᘁV ≅ Vᘁ` of the inverse-antipode and antipode contragredients
precomposes a functional with the action of `K` (`dualEquiv_leftDualIsoRightDual_hom_apply`).
At a generic parameter, each signed simple `L_m^ε` is isomorphic to its inverse-antipode
contragredient by `LadderModule.hopfLeftDualEquiv`, compatibly with the pivot: followed by the
pivotal comparison it is the antipode self-duality `LadderModule.hopfDualEquiv`. Its matrix
entries are those of `LadderModule.contragredientEquiv` rescaled by the weights of `K⁻¹`, and its
corner entry `ε (-ε)^m` does not depend on `q`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Section III.5, equation (5.6),
  and Exercise VII.8.6.
* A. Virelizier, *Quantum groups*, Sections 2.3--2.4, for the rank-one Hopf convention.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Module

namespace TauCeti.UqSl2

open BialgebraModule

variable {q : ℂ} [Fact (q ≠ 0)]

/-- For the pivotal structure with pivot `K⁻¹`, the canonical identification `ᘁV ≅ Vᘁ` of the
two duals of a finite-dimensional module precomposes a functional with the action of `K`. -/
theorem dualEquiv_leftDualIsoRightDual_hom_apply (V : FiniteHopfModuleCat ℂ (UqSl2 q))
    (ψ : FiniteHopfModuleCat.leftDual (antipode_bijective q) V) (v : V) :
    letI := rigidCategory q
    letI := pivotalCategory q
    dualEquiv ℂ (UqSl2 q) V ((leftDualIsoRightDual V).hom.hom.hom ψ) v =
      leftDualEquiv ℂ (UqSl2 q) V (antipode_bijective q) ψ (k q • v) := by
  let := rigidCategory q
  let := pivotalCategory q
  rw [FiniteHopfModuleCat.leftDualIsoRightDual_pivotalCategory,
    FiniteHopfModuleCat.dualEquiv_unitLeftDualIsoDual_hom_apply, inv_inv, val_kUnit]

namespace LadderModule

variable {m : ℕ} {ε : ℤˣ}

/-- The signed simple module is isomorphic to its inverse-antipode contragredient: the
isomorphism `hopfDualEquiv` onto the antipode contragredient, followed by the inverse of the
pivotal comparison `unitLeftDualEquivDual` for `K⁻¹`. -/
def hopfLeftDualEquiv (hq : IsGenericQuantumParameter q) :
    LadderModule q m ε ≃ₗ[UqSl2 q]
      LeftDual ℂ (UqSl2 q) (LadderModule q m ε) (antipode_bijective q) :=
  (hopfDualEquiv hq).trans
    (unitLeftDualEquivDual ℂ (UqSl2 q) _ (antipode_bijective q) (kUnit q)⁻¹
      (antipode_antipode_eq_kUnit_inv_conj q)).symm

/-- The left self-duality is compatible with the pivot: composed with the pivotal comparison it is
the right self-duality `hopfDualEquiv`. -/
@[simp]
theorem unitLeftDualEquivDual_hopfLeftDualEquiv (hq : IsGenericQuantumParameter q)
    (v : LadderModule q m ε) :
    unitLeftDualEquivDual ℂ (UqSl2 q) _ (antipode_bijective q) (kUnit q)⁻¹
        (antipode_antipode_eq_kUnit_inv_conj q) (hopfLeftDualEquiv hq v) = hopfDualEquiv hq v := by
  simp [hopfLeftDualEquiv]

/-- The functional attached to `v` by the left self-duality is `w ↦ C(v)(K⁻¹ w)`, for the
contragredient isomorphism `C = contragredientEquiv`. -/
@[simp]
theorem leftDualEquiv_hopfLeftDualEquiv_apply (hq : IsGenericQuantumParameter q)
    (v w : LadderModule q m ε) :
    leftDualEquiv ℂ (UqSl2 q) _ (antipode_bijective q) (hopfLeftDualEquiv hq v) w =
      contragredientEquiv hq v (kInv q • w) := by
  simp [hopfLeftDualEquiv]

/-- The inverse left self-duality is the pivotal comparison followed by the inverse right
self-duality. -/
@[simp]
theorem hopfLeftDualEquiv_symm_apply (hq : IsGenericQuantumParameter q)
    (ψ : LeftDual ℂ (UqSl2 q) (LadderModule q m ε) (antipode_bijective q)) :
    (hopfLeftDualEquiv hq).symm ψ =
      (hopfDualEquiv hq).symm
        (unitLeftDualEquivDual ℂ (UqSl2 q) _ (antipode_bijective q) (kUnit q)⁻¹
          (antipode_antipode_eq_kUnit_inv_conj q) ψ) := by
  rfl

/-- On ladder vectors the left self-duality is the right one rescaled by the weight of `K⁻¹`:
`C_left(v_j)(v_i) = ε q^(2i - m) C(v_j)(v_i)`. -/
theorem leftDualEquiv_hopfLeftDualEquiv_vec_apply_vec (hq : IsGenericQuantumParameter q)
    (j i : ℤ) :
    leftDualEquiv ℂ (UqSl2 q) _ (antipode_bijective q) (hopfLeftDualEquiv hq (vec q m ε j))
        (vec q m ε i) =
      (ε * q ^ (2 * i - m)) * contragredientEquiv hq (vec q m ε j) (vec q m ε i) := by
  rw [leftDualEquiv_hopfLeftDualEquiv_apply, kInv_smul_vec, map_smul, smul_eq_mul]

/-- The corner entry of the left self-duality, `C_left(v_m)(v₀) = ε (-ε)^m`, does not depend on
`q`, unlike the corner entry `(-ε)^m q^m` of the right self-duality. -/
theorem leftDualEquiv_hopfLeftDualEquiv_vec_apply_vec_zero (hq : IsGenericQuantumParameter q) :
    leftDualEquiv ℂ (UqSl2 q) _ (antipode_bijective q) (hopfLeftDualEquiv hq (vec q m ε m))
        (vec q m ε 0) =
      (ε : ℂ) * (-(ε : ℂ)) ^ m := by
  have hq0 : q ≠ 0 := Fact.out
  rw [leftDualEquiv_hopfLeftDualEquiv_vec_apply_vec, contragredientEquiv_vec_apply_vec_zero]
  rw [mul_zero, zero_sub, zpow_neg, zpow_natCast]
  field_simp

end LadderModule

end TauCeti.UqSl2
