/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LineHyperplane.ZModTwo
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.Companion.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Algebra.Group.Conj
import TauCeti.GroupTheory.Sylow.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The Gassmann triple of the Fano plane

The stabilizers of a point and a line in the Fano plane are almost conjugate but
not conjugate. Both have order 24 and index seven. An involution fixes three points
and three lines. An element of order seven fixes neither a point nor a line.

The companion matrix of `X³ + X + 1` and its inverse represent the two conjugacy classes
of elements of order seven. Inverse transpose exchanges these classes, so preservation
of conjugacy classes cannot explain the equality of the two permutation characters.
-/

public section

open Matrix MulAction Pointwise Module

namespace TauCeti.FanoPlane

local notation "F" => ZMod 2
local notation "G" => GL (Fin 3) F
local notation "V" => Fin 3 → F
local notation "M" => Matrix (Fin 3) (Fin 3) F

/-- The general linear group of the Fano plane has order 168. -/
theorem natCard_GL : Nat.card G = 168 := by
  rw [Matrix.card_GL_field (𝔽 := F) 3, ZMod.card]
  decide

/-- The point and line stabilizers in the Fano plane form an index-seven Gassmann triple.
Both subgroups have order 24. -/
theorem isGassmannTriple_lineStabilizer_hyperplaneStabilizer (i : Fin 3) :
    (lineStabilizer F i).index = 7 ∧ (hyperplaneStabilizer F i).index = 7 ∧
    Nat.card (lineStabilizer F i) = 24 ∧ Nat.card (hyperplaneStabilizer F i) = 24 ∧
    (lineStabilizer F i).AlmostConjugate (hyperplaneStabilizer F i) ∧
    ∀ g : G, MulAut.conj g • lineStabilizer F i ≠ hyperplaneStabilizer F i := by
  have ha := almostConjugate_lineStabilizer_hyperplaneStabilizer (K := F) i
  have hi : (lineStabilizer F i).index = 7 := by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using index_lineStabilizer_mul (K := F) i
  have hc := (lineStabilizer F i).index_mul_card
  rw [hi, natCard_GL] at hc
  refine ⟨hi, ha.index_eq.symm.trans hi, by omega, ?_, ha,
    conj_smul_lineStabilizer_ne_hyperplaneStabilizer (by decide) i i⟩
  rw [← ha.natCard_eq]
  omega

/-- An involution of the Fano plane has a two-dimensional space of fixed vectors. -/
theorem finrank_ker_sub_one_of_orderOf_eq_two {g : G} (hg : orderOf g = 2) :
    finrank F (LinearMap.ker ((g : M).mulVecLin - 1)) = 2 := by
  let f := (g : M).mulVecLin - 1
  have hsq : g * g = 1 := by
    simpa only [hg, sq] using pow_orderOf_eq_one g
  have hle : LinearMap.range f ≤ LinearMap.ker f := by
    -- In characteristic two the square of the difference from the identity vanishes.
    rw [LinearMap.range_le_ker_iff, ← Module.End.mul_eq_comp]
    simp only [f, sub_mul, mul_sub, one_mul, mul_one, Module.End.mul_eq_comp,
      ← Matrix.mulVecLin_mul, ← Units.val_mul, hsq, Units.val_one, Matrix.mulVecLin_one]
    rw [sub_eq_zero, Module.End.one_eq_id]
    apply LinearMap.ext
    intro v
    rw [LinearMap.sub_apply, LinearMap.sub_apply]
    funext j
    rw [Pi.sub_apply, Pi.sub_apply, CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]
  have hne : LinearMap.ker f ≠ ⊤ := by
    intro h
    have hg1 : g = 1 := by
      apply Units.ext
      apply Matrix.mulVecLin_injective
      rw [Units.val_one, Matrix.mulVecLin_one]
      exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp h)
    simp [hg1] at hg
  have hlt := Submodule.finrank_lt hne
  have hr := f.finrank_range_add_finrank_ker
  have hd : finrank F V = 3 := by simp
  have := Submodule.finrank_mono hle
  change finrank F (LinearMap.ker f) = 2
  omega

/-- Every involution fixes three points and three lines of the Fano plane. -/
theorem natCard_fixedBy_quotient_eq_three_of_orderOf_eq_two
    (i : Fin 3) {g : G} (hg : orderOf g = 2) :
    Nat.card (fixedBy (G ⧸ lineStabilizer F i) g) = 3 ∧
      Nat.card (fixedBy (G ⧸ hyperplaneStabilizer F i) g) = 3 := by
  rw [natCard_fixedBy_quotient_lineStabilizer_zmod_two,
    natCard_fixedBy_quotient_hyperplaneStabilizer_zmod_two,
    finrank_ker_sub_one_of_orderOf_eq_two hg]
  decide

/-- An element of order seven fixes neither a point nor a line of the Fano plane. -/
theorem natCard_fixedBy_quotient_eq_zero_of_orderOf_eq_seven
    (i : Fin 3) {g : G} (hg : orderOf g = 7) :
    Nat.card (fixedBy (G ⧸ lineStabilizer F i) g) = 0 ∧
      Nat.card (fixedBy (G ⧸ hyperplaneStabilizer F i) g) = 0 := by
  obtain ⟨_, _, hc, _, ha, _⟩ := isGassmannTriple_lineStabilizer_hyperplaneStabilizer i
  rw [← Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq.mp ha g, and_self]
  refine @Nat.card_of_isEmpty _ ?_
  refine ⟨fun ⟨q, hq⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [mem_fixedBy, smul_quotientGroup_mk_eq_self_iff] at hq
  have hd := (lineStabilizer F i).orderOf_dvd_natCard hq
  have he : orderOf (x⁻¹ * g * x) = orderOf g := by
    simpa [MulAut.conj_apply] using (MulAut.conj x⁻¹).orderOf_eq g
  rw [he, hg, hc] at hd
  exact (by decide : ¬7 ∣ 24) hd

/-- An element of order seven has zero-dimensional fixed space. -/
theorem finrank_ker_sub_one_of_orderOf_eq_seven {g : G} (hg : orderOf g = 7) :
    finrank F (LinearMap.ker ((g : M).mulVecLin - 1)) = 0 := by
  have h := (natCard_fixedBy_quotient_eq_zero_of_orderOf_eq_seven 0 hg).1
  rw [natCard_fixedBy_quotient_lineStabilizer_zmod_two] at h
  by_contra hn
  have hp := Nat.pow_le_pow_right (n := 2) (by decide)
    (Nat.one_le_iff_ne_zero.mpr hn)
  omega

/-! ### The inverse transpose does not preserve conjugacy classes -/

open Polynomial

/-- The order-seven companion matrix of `X³ + X + 1` over the binary field. -/
def singerCycle : G where
  val := !![0, 0, 1; 1, 0, 1; 0, 1, 0]
  inv := !![1, 1, 0; 0, 0, 1; 1, 0, 0]
  val_inv := by decide
  inv_val := by decide

/-- `singerCycle` is the companion matrix of `X³ + X + 1`. -/
theorem coe_singerCycle : (singerCycle : M) = Matrix.companion ![1, 1, 0] := by
  ext i j
  rw [Matrix.companion_apply]
  fin_cases i <;> fin_cases j <;> decide

private theorem coe_inv_singerCycle :
    ((singerCycle⁻¹ : G) : M) = !![1, 1, 0; 0, 0, 1; 1, 0, 0] := by
  rw [singerCycle, Units.inv_mk, Units.val_mk]

/-- The companion matrix `singerCycle` has order seven. -/
theorem orderOf_singerCycle : orderOf singerCycle = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    decide
  · intro h
    have := congrArg (fun g : G ↦ (g : M) 0 0) h
    exact (by decide : (singerCycle : M) 0 0 ≠ ((1 : G) : M) 0 0) this

/-- The inverse transpose of `singerCycle` is conjugate to its inverse. -/
theorem isConj_inv_inverseTranspose_singerCycle :
    IsConj singerCycle⁻¹ (GeneralLinearGroup.inverseTranspose singerCycle) := by
  -- Swapping the last two basis vectors conjugates this matrix to its transpose.
  let p : M := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  have hp : p * p = 1 := by decide
  refine isConj_iff.mpr ⟨⟨p, p, hp, hp⟩, ?_⟩
  apply Units.ext
  simp only [Units.val_mul, Units.inv_mk,
    GeneralLinearGroup.coe_inverseTranspose, coe_inv_singerCycle]
  decide

/-- The characteristic polynomial of `singerCycle` is `X³ + X + 1`. -/
theorem charpoly_singerCycle : (singerCycle : M).charpoly = X ^ 3 + X + 1 := by
  rw [coe_singerCycle]
  simp [charpoly, det_fin_three, Matrix.companion_apply, CharTwo.sub_eq_add, CharTwo.neg_eq]
  ring

/-- The inverse transpose of `singerCycle` has characteristic polynomial `X³ + X² + 1`,
the reciprocal of `X³ + X + 1`. -/
theorem charpoly_inverseTranspose_singerCycle :
    (GeneralLinearGroup.inverseTranspose singerCycle : M).charpoly = X ^ 3 + X ^ 2 + 1 := by
  rw [GeneralLinearGroup.coe_inverseTranspose, charpoly_transpose, coe_inv_singerCycle]
  simp [charpoly, det_fin_three, CharTwo.sub_eq_add, CharTwo.neg_eq]
  ring

/-- The companion matrix is not conjugate to its inverse transpose, so inverse transpose
does not preserve conjugacy classes. -/
theorem not_isConj_inverseTranspose_singerCycle :
    ¬ IsConj singerCycle (GeneralLinearGroup.inverseTranspose singerCycle) := by
  intro h
  have he := Matrix.charpoly_eq_of_isConj (IsConj.units_val_iff.mpr h)
  rw [charpoly_inverseTranspose_singerCycle, charpoly_singerCycle] at he
  have hc := congrArg (fun p : F[X] ↦ p.coeff 1) he
  simp [coeff_X_pow] at hc

/-- `singerCycle` is conjugate to its square. -/
theorem isConj_singerCycle_sq : IsConj singerCycle (singerCycle ^ 2) := by
  -- Frobenius in the power basis of a root of the cubic.
  let p : M := !![1, 0, 0; 0, 0, 1; 0, 1, 1]
  let q : M := !![1, 0, 0; 0, 1, 1; 0, 1, 0]
  have hp : p * q = 1 := by decide
  have hq : q * p = 1 := by decide
  refine isConj_iff.mpr ⟨⟨p, q, hp, hq⟩, ?_⟩
  apply Units.ext
  simp only [Units.val_mul, Units.inv_mk,
    Units.val_pow_eq_pow_val]
  decide

/-- Every element of order seven is conjugate to `singerCycle` or its inverse. -/
theorem isConj_singerCycle_or_inv_of_orderOf_eq_seven {g : G} (hg : orderOf g = 7) :
    IsConj g singerCycle ∨ IsConj g singerCycle⁻¹ := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  -- Sylow conjugacy reduces the problem to the doubling orbits of 1 and -1 modulo 7.
  have hs : ¬7 ^ 2 ∣ Nat.card G := by rw [natCard_GL]; decide
  obtain ⟨a, ha⟩ := exists_mul_mul_inv_mem_zpowers_of_not_sq_dvd hs orderOf_singerCycle hg
  rw [mem_zpowers_iff_mem_range_orderOf, orderOf_singerCycle, Finset.mem_image] at ha
  obtain ⟨k, hk, he⟩ := ha
  have h : IsConj g (singerCycle ^ k) := isConj_iff.mpr ⟨a, he.symm⟩
  have h2 := isConj_singerCycle_sq
  have h4 : IsConj singerCycle (singerCycle ^ 4) := h2.trans (by
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    exact h2.pow 2)
  have h7 : singerCycle ^ 7 = 1 := orderOf_dvd_iff_pow_eq_one.mp orderOf_singerCycle.dvd
  rw [Finset.mem_range] at hk
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [pow_zero, isConj_one_left] at h
    simp [h] at hg
  · exact Or.inl (by simpa only [pow_one] using h)
  · exact Or.inl (h.trans h2.symm)
  · have e : singerCycle ^ 3 = (singerCycle ^ 4)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h7)
    rw [e] at h
    exact Or.inr (h.trans (isConj_inv_iff.mpr h4.symm))
  · exact Or.inl (h.trans h4.symm)
  · have e : singerCycle ^ 5 = (singerCycle ^ 2)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h7)
    rw [e] at h
    exact Or.inr (h.trans (isConj_inv_iff.mpr h2.symm))
  · have e : singerCycle ^ 6 = singerCycle⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h7)
    exact Or.inr (e ▸ h)

/-- Inverse transpose exchanges the two conjugacy classes of order seven, sending each
element to a conjugate of its inverse, never to a conjugate of itself. -/
theorem isConj_inv_and_not_isConj_inverseTranspose_of_orderOf_eq_seven
    {g : G} (hg : orderOf g = 7) :
    IsConj g⁻¹ (GeneralLinearGroup.inverseTranspose g) ∧
      ¬ IsConj g (GeneralLinearGroup.inverseTranspose g) := by
  let θ := (GeneralLinearGroup.inverseTranspose : G ≃* G)
  have step (x : G) (h : IsConj x singerCycle) : IsConj x⁻¹ (θ x) ∧ ¬ IsConj x (θ x) := by
    have hm : IsConj (θ x) (θ singerCycle) := θ.toMonoidHom.map_isConj h
    exact ⟨(isConj_inv_iff.mpr h).trans (isConj_inv_inverseTranspose_singerCycle.trans hm.symm),
      fun hx ↦ not_isConj_inverseTranspose_singerCycle (h.symm.trans (hx.trans hm))⟩
  rcases isConj_singerCycle_or_inv_of_orderOf_eq_seven hg with h | h
  · exact step g h
  · have hi : IsConj g⁻¹ singerCycle := by simpa only [inv_inv] using isConj_inv_iff.mpr h
    have hs := step g⁻¹ hi
    rw [map_inv, isConj_inv_iff, isConj_inv_iff] at hs
    exact hs

end TauCeti.FanoPlane
