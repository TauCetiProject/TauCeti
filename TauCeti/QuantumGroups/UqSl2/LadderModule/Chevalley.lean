/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Chevalley.Twist
public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic

/-!
# Chevalley twisting of the signed ladder modules

Reversing the ladder basis with coefficient `ε^j` intertwines the native action
with its Chevalley twist. The sign is necessary for the signed module: plain basis
reversal does not intertwine the raising and lowering actions when `ε = -1`.
Only `q ≠ 0` is needed; there is no genericity or root-of-unity restriction.
-/

public noncomputable section

open Module CategoryTheory

namespace TauCeti.UqSl2.LadderModule

variable (q : ℂ) (m : ℕ) (ε : ℤˣ)

/-- Reverse the ladder basis, with the sign coefficient `ε^j`. -/
def chevalleyReverse : Module.End ℂ (LadderModule q m ε) :=
  (basis q m ε).constr ℂ fun i => (ε : ℂ) ^ (i : ℤ) • vec q m ε (m - (i : ℤ))

/-- The signed basis reversal on every integer-indexed ladder vector, including boundaries. -/
@[simp] theorem chevalleyReverse_vec (j : ℤ) :
    chevalleyReverse q m ε (vec q m ε j) = (ε : ℂ) ^ j • vec q m ε (m - j) := by
  by_cases hj : 0 ≤ j ∧ j ≤ m
  · obtain ⟨i, rfl⟩ : ∃ i : Fin (m + 1), (i : ℤ) = j :=
      ⟨⟨j.toNat, by omega⟩, by simp; omega⟩
    rw [vec_coe, chevalleyReverse, Basis.constr_basis]
  · rw [vec_eq_zero_iff.mpr (by omega), map_zero,
      vec_eq_zero_iff.mpr (by omega), smul_zero]

/-- Reversing twice multiplies every vector by the same nonzero sign. -/
theorem chevalleyReverse_chevalleyReverse (v : LadderModule q m ε) :
    chevalleyReverse q m ε (chevalleyReverse q m ε v) = (ε : ℂ) ^ (m : ℤ) • v := by
  have h : (chevalleyReverse q m ε).comp (chevalleyReverse q m ε) =
      (ε : ℂ) ^ (m : ℤ) • LinearMap.id := by
    apply (basis q m ε).ext
    intro i
    simp only [LinearMap.comp_apply, ← vec_coe, chevalleyReverse_vec, map_smul,
      smul_smul, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← zpow_add₀ (Int.cast_ne_zero.mpr ε.ne_zero)]
    simp
  exact LinearMap.congr_fun h v

/-- Signed basis reversal is bijective at every parameter. -/
theorem chevalleyReverse_bijective : Function.Bijective (chevalleyReverse q m ε) := by
  have hc : (ε : ℂ) ^ (m : ℤ) ≠ 0 := zpow_ne_zero _ (Int.cast_ne_zero.mpr ε.ne_zero)
  constructor
  · intro v w hvw
    have h := congrArg (chevalleyReverse q m ε) hvw
    rw [chevalleyReverse_chevalleyReverse, chevalleyReverse_chevalleyReverse] at h
    exact (smul_right_injective _ hc) h
  · intro v
    refine ⟨((ε : ℂ) ^ (m : ℤ))⁻¹ • chevalleyReverse q m ε v, ?_⟩
    rw [map_smul, chevalleyReverse_chevalleyReverse, smul_smul, inv_mul_cancel₀ hc, one_smul]

variable [Fact (q ≠ 0)]

local notation "L" => ModuleCat.of (UqSl2 q) (LadderModule q m ε)

private theorem chevalleyReverse_e_vec (j : ℤ) :
    chevalleyReverse q m ε (e q • vec q m ε j) =
      f q • chevalleyReverse q m ε (vec q m ε j) := by
  simp only [e_smul_vec, map_smul, chevalleyReverse_vec, smul_comm (f q), f_smul_vec,
    smul_smul]
  rw [show (m : ℤ) - (j - 1) = m - j + 1 by omega]
  congr 1
  rw [show j = (j - 1) + 1 by omega, zpow_add₀ (Int.cast_ne_zero.mpr ε.ne_zero), zpow_one]
  ring

private theorem chevalleyReverse_f_vec (j : ℤ) :
    chevalleyReverse q m ε (f q • vec q m ε j) =
      e q • chevalleyReverse q m ε (vec q m ε j) := by
  simp only [f_smul_vec, map_smul, chevalleyReverse_vec, smul_comm (e q), e_smul_vec,
    smul_smul]
  rw [show (m : ℤ) - (m - j) + 1 = j + 1 by omega,
    show (m : ℤ) - (j + 1) = (m - j) - 1 by omega,
    zpow_add₀ (Int.cast_ne_zero.mpr ε.ne_zero), zpow_one]
  congr 1
  ring

private theorem chevalleyReverse_k_vec (j : ℤ) :
    chevalleyReverse q m ε (k q • vec q m ε j) =
      kInv q • chevalleyReverse q m ε (vec q m ε j) := by
  simp only [k_smul_vec, map_smul, chevalleyReverse_vec, smul_comm (kInv q),
    kInv_smul_vec, smul_smul]
  rw [show 2 * ((m : ℤ) - j) - m = m - 2 * j by omega]
  congr 1
  ring

private theorem chevalleyReverse_kInv_vec (j : ℤ) :
    chevalleyReverse q m ε (kInv q • vec q m ε j) =
      k q • chevalleyReverse q m ε (vec q m ε j) := by
  simp only [kInv_smul_vec, map_smul, chevalleyReverse_vec, smul_comm (k q),
    k_smul_vec, smul_smul]
  rw [show (m : ℤ) - 2 * (m - j) = 2 * j - m by omega]
  congr 1
  ring

/-- Signed reversal intertwines the original action with the Chevalley involution. -/
theorem chevalleyReverse_smul (a : UqSl2 q) (v : LadderModule q m ε) :
    chevalleyReverse q m ε (a • v) = chevalleyInvolution q a • chevalleyReverse q m ε v := by
  induction a using UqSl2.induction generalizing v with
  | generator g =>
    have h : (chevalleyReverse q m ε).comp
        (Algebra.lsmul ℂ ℂ (LadderModule q m ε) (generator q g)) =
        (Algebra.lsmul ℂ ℂ (LadderModule q m ε)
          (chevalleyInvolution q (generator q g))).comp (chevalleyReverse q m ε) := by
      apply (basis q m ε).ext
      intro i
      change chevalleyReverse q m ε (generator q g • basis q m ε i) =
        chevalleyInvolution q (generator q g) • chevalleyReverse q m ε (basis q m ε i)
      rw [← vec_coe]
      cases g
      · simpa only [chevalleyInvolution_e] using chevalleyReverse_e_vec q m ε i
      · simpa only [chevalleyInvolution_f] using chevalleyReverse_f_vec q m ε i
      · simpa only [chevalleyInvolution_k] using chevalleyReverse_k_vec q m ε i
      · simpa only [chevalleyInvolution_kInv] using chevalleyReverse_kInv_vec q m ε i
    exact LinearMap.congr_fun h v
  | algebraMap c => simp only [algebraMap_smul, map_smul, AlgEquiv.commutes]
  | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_smul]
  | mul a b ha hb => rw [mul_smul, ha, hb, map_mul, mul_smul]

/-- The signed ladder's Chevalley twist is module-linearly isomorphic to the original ladder
by signed basis reversal, using the existing scalar-restriction isomorphism API. -/
@[expose] def chevalleyReverseIso : chevalleyTwist q L ≅ L :=
  (chevalleyInvolution q).toAlgHom.toRingHom.restrictScalarsIsoOfAddEquiv
    (Z := L) (W := L)
    (LinearEquiv.ofBijective (chevalleyReverse q m ε)
      (chevalleyReverse_bijective q m ε)).toAddEquiv fun a v => by
      change chevalleyReverse q m ε (chevalleyInvolution q a • v) =
        a • chevalleyReverse q m ε v
      simpa only [chevalleyInvolution_chevalleyInvolution] using
        chevalleyReverse_smul q m ε (chevalleyInvolution q a) v

/-- The module isomorphism sends the twisted `v_j` to `ε^j v_(m-j)`. -/
@[simp] theorem chevalleyReverseIso_vec (j : ℤ) :
    (chevalleyReverseIso q m ε).hom (chevalleyTwistLinearEquiv q L (vec q m ε j)) =
      (ε : ℂ) ^ j • vec q m ε (m - j) := by
  unfold chevalleyReverseIso
  erw [RingHom.restrictScalarsIsoOfAddEquiv_hom_apply]
  exact chevalleyReverse_vec q m ε j

end TauCeti.UqSl2.LadderModule
