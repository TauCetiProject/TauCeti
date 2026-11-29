/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.Duality
import all TauCeti.Combinatorics.PlanarMatching.Glue
import all TauCeti.Combinatorics.PlanarMatching.Associativity
import all TauCeti.Combinatorics.PlanarMatching.Duality
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Diagrammatic closures and half-turn circle invariance

Closing an endomorphism diagram `f : TLDiagram n n` on the left (bending its bottom up and top
down to the left) and on the right (bending to the right) produce the same empty diagram with the
same number of closed circles (`TauCeti.TLDiagram.leftClosure_eq_rightClosure`).

On the underlying `2n`-point planar matching, the two closures differ by a half-turn rotation
`PlanarMatching.rotate (n + n) ^ n`, and the circle count is invariant under this half-turn
because `orbitCount (x.1.val * Fin.revPerm) = 2 * glueCircles 0 n (pv x)` while the half-turn
commutes with `Fin.revPerm`.

## Main results

* `TauCeti.TLDiagram.leftClosure_eq_rightClosure`: left and right diagrammatic closures of any
  endomorphism `f : TLDiagram n n` coincide.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §2.
-/

public section

open Equiv

namespace TauCeti

/-! ### Orbit count of `x * Fin.revPerm` and half-turn invariance -/

namespace PlanarMatching

section ClosureHelpers

private def sumFinTwoEquivOptionOption (α : Type*) : α ⊕ Fin 2 ≃ Option (Option α) where
  toFun
    | .inl i => some (some i)
    | .inr 0 => none
    | .inr 1 => some none
  invFun
    | some (some i) => .inl i
    | none => .inr 0
    | some none => .inr 1
  left_inv x := by
    rcases x with i | b
    · rfl
    · fin_cases b <;> rfl
  right_inv x := by rcases x with _ | _ | i <;> rfl

/-- Equivalence splitting `Fin (k + 2)` into the remaining `k` points `Fin k` (embedded via
`skip a`) and the adjacent pair `{a.castSucc, a.succ}` indexed by `Fin 2`. -/
private def contractSumEquiv {k : ℕ} (a : Fin (k + 1)) : Fin k ⊕ Fin 2 ≃ Fin (k + 2) :=
  (sumFinTwoEquivOptionOption (Fin k)).trans
    ((Equiv.optionCongr (finSuccEquiv' a).symm).trans (finSuccEquiv' a.castSucc).symm)

private theorem contractSumEquiv_inl {k : ℕ} (a : Fin (k + 1)) (i : Fin k) :
    contractSumEquiv a (.inl i) = skip a i := by
  change (finSuccEquiv' a.castSucc).symm
      (Option.map (finSuccEquiv' a).symm (some (some i))) = skip a i
  simp [skip]

private theorem contractSumEquiv_inr_zero {k : ℕ} (a : Fin (k + 1)) :
    contractSumEquiv a (.inr 0) = a.castSucc := by
  change (finSuccEquiv' a.castSucc).symm
      (Option.map (finSuccEquiv' a).symm none) = a.castSucc
  simp

private theorem contractSumEquiv_inr_one {k : ℕ} (a : Fin (k + 1)) :
    contractSumEquiv a (.inr 1) = a.succ := by
  change (finSuccEquiv' a.castSucc).symm
      (Option.map (finSuccEquiv' a).symm (some none)) = a.succ
  simp only [Option.map_some, finSuccEquiv'_symm_none, finSuccEquiv'_symm_some]
  exact Fin.succAbove_of_le_castSucc a.castSucc a le_rfl

private theorem revPerm_contractSumEquiv_conj {n : ℕ} (a : Fin (n + n + 1)) (ha : (a : ℕ) = n) :
    (Fin.revPerm : Perm (Fin (n + n + 2))) =
      (contractSumEquiv a).permCongr
        (Perm.sumCongr (Fin.revPerm : Perm (Fin (n + n))) (swap (0 : Fin 2) 1)) := by
  refine Equiv.ext fun z => ?_
  obtain ⟨u, rfl⟩ := (contractSumEquiv a).surjective z
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases u with i | b
  · simp only [Perm.sumCongr_apply, Sum.map_inl, contractSumEquiv_inl]
    apply Fin.ext
    have hi : (i : ℕ) < n + n := i.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev, coe_skip]
    split_ifs <;> omega
  · rcases b with ⟨_ | _ | _, hb⟩
    · simp only [Fin.zero_eta, contractSumEquiv_inr_zero, Perm.sumCongr_apply, Sum.map_inr,
        show swap (0 : Fin 2) 1 0 = 1 by decide, contractSumEquiv_inr_one]
      exact Fin.ext (by simp [Fin.revPerm_apply, ha]; omega)
    · have h1 : (⟨1, hb⟩ : Fin 2) = 1 := rfl
      simp only [h1, contractSumEquiv_inr_one, Perm.sumCongr_apply, Sum.map_inr,
        show swap (0 : Fin 2) 1 1 = 0 by decide, contractSumEquiv_inr_zero]
      exact Fin.ext (by simp [Fin.revPerm_apply, ha])
    · exfalso; omega

private theorem reconnectPair_permCongr {k : ℕ} (x' : PlanarMatching (k + 2))
    (a : Fin (k + 1)) :
    (reconnectPair x' a).val =
      (contractSumEquiv a).permCongr
        (Perm.sumCongr (x'.contract a).val.val (swap (0 : Fin 2) 1)) := by
  refine Equiv.ext fun z => ?_
  obtain ⟨u, rfl⟩ := (contractSumEquiv a).surjective z
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases u with i | b
  · simp only [Perm.sumCongr_apply, Sum.map_inl, contractSumEquiv_inl, contract,
      PerfectMatching.ofInvolutive_apply]
    exact (skip_contractFun x' a i).symm
  · rcases b with ⟨_ | _ | _, hb⟩
    · simp only [Fin.zero_eta, contractSumEquiv_inr_zero, Perm.sumCongr_apply, Sum.map_inr,
        show swap (0 : Fin 2) 1 0 = 1 by decide, contractSumEquiv_inr_one,
        (isAdjacentReconnect x' a).apply_left]
    · have h1 : (⟨1, hb⟩ : Fin 2) = 1 := rfl
      simp only [h1, contractSumEquiv_inr_one, Perm.sumCongr_apply, Sum.map_inr,
        show swap (0 : Fin 2) 1 1 = 0 by decide, contractSumEquiv_inr_zero,
        (isAdjacentReconnect x' a).apply_right]
    · exfalso; omega

/-- One contraction step at the middle pair `a = n` relates the orbit count of
`x.val.val * Fin.revPerm` to that of `(x.contract a).val.val * Fin.revPerm` plus
`2 * circleInd n (pv x)`. -/
private theorem orbitCount_mul_revPerm_contract {n : ℕ} (x' : PlanarMatching (n + n + 2))
    (a : Fin (n + n + 1)) (ha : (a : ℕ) = n) :
    orbitCount (x'.val.val * Fin.revPerm) =
      orbitCount ((x'.contract a).val.val * Fin.revPerm) + 2 * circleInd n (pv x') := by
  have hrec_orb : orbitCount ((reconnectPair x' a).val * Fin.revPerm) =
      orbitCount ((x'.contract a).val.val * Fin.revPerm) + 2 := by
    have hmul : (reconnectPair x' a).val * Fin.revPerm =
        (contractSumEquiv a).permCongr
          (Perm.sumCongr ((x'.contract a).val.val * Fin.revPerm) (1 : Perm (Fin 2))) := by
      rw [reconnectPair_permCongr, revPerm_contractSumEquiv_conj a ha, ← Equiv.permCongr_mul,
        Perm.sumCongr_mul, swap_mul_self]
    rw [hmul, Equiv.orbitCount_permCongr, Perm.orbitCount_sumCongr, orbitCount_one,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hci : circleInd n (pv x') = if x'.val.val a.castSucc = a.succ then 1 else 0 := by
    unfold circleInd
    rw [pv_of_lt x' (by omega : n < n + n + 2)]
    have ha' : (⟨n, by omega⟩ : Fin (n + n + 2)) = a.castSucc :=
      Fin.ext (by simp [ha])
    rw [ha']
    have hiff : ((x'.val.val a.castSucc : Fin (n + n + 2)) : ℕ) = n + 1 ↔
        x'.val.val a.castSucc = a.succ := by
      rw [Fin.ext_iff, Fin.val_succ, ha]
    simp only [hiff]
  rw [hci]
  by_cases hAB : x'.val.val a.castSucc = a.succ
  · rw [ite_eq_left hAB]
    have hrec : reconnectPair x' a = x'.val := by
      rw [reconnectPair, ← hAB, PerfectMatching.reconnect_partner]
    rw [← hrec, hrec_orb]
  · rw [ite_eq_right hAB]
    have hτA : (Fin.revPerm : Perm (Fin (n + n + 2))) a.castSucc = a.succ :=
      Fin.ext (by simp [Fin.revPerm_apply, ha]; omega)
    have hcut := x'.val.orbitCount_mul_reconnect (T := Fin.revPerm) (a := a.castSucc)
      (Fin.rev_rev _) (by rw [hτA]; exact succ_ne_castSucc a) (by rw [hτA]; exact hAB)
    rw [hτA] at hcut
    rw [orbitCount_mul_comm Fin.revPerm, orbitCount_mul_comm Fin.revPerm] at hcut
    dsimp only [reconnectPair] at hrec_orb
    rw [hcut] at hrec_orb
    omega

private theorem orbitCount_mul_revPerm_eq_two_mul :
    ∀ (n : ℕ) (x : PlanarMatching (n + n)),
      orbitCount (x.val.val * Fin.revPerm) = 2 * glueCircles 0 n (pv x)
  | 0, x => by
    have h1 : x.val.val * Fin.revPerm = (1 : Perm (Fin 0)) := Subsingleton.elim _ _
    rw [h1, orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  | n + 1, x => by
    let hdim : (n + 1) + (n + 1) = n + n + 2 := by omega
    let x' : PlanarMatching (n + n + 2) := cast hdim x
    let a : Fin (n + n + 1) := ⟨n, by omega⟩
    let y : PlanarMatching (n + n) := x'.contract a
    have ih := orbitCount_mul_revPerm_eq_two_mul n y
    have hcast : orbitCount (x.val.val * Fin.revPerm) = orbitCount (x'.val.val * Fin.revPerm) := by
      have hconj :
          (finCongr hdim).permCongr (x.val.val * Fin.revPerm) = x'.val.val * Fin.revPerm := by
        ext i
        simp only [Equiv.permCongr_apply, Perm.mul_apply, x', coe_cast_apply,
          PerfectMatching.congr_val, Fin.revPerm_apply]
        have hrev : ((finCongr hdim).symm i).rev = (finCongr hdim).symm i.rev := by
          apply Fin.ext
          simp only [Fin.val_rev, finCongr_symm, finCongr_apply, Fin.val_cast, hdim]
        rw [hrev]
      rw [← hconj, Equiv.orbitCount_permCongr]
    have hgc : glueCircles 0 (n + 1) (pv x) = glueCircles 0 n (pv y) + circleInd n (pv x') := by
      simp only [glueCircles, Nat.zero_add]
      rw [← pv_cast_eq hdim x, ← pv_contract_eq x' a]
    have hstep := orbitCount_mul_revPerm_contract x' a rfl
    rw [hcast, hgc, hstep, ih]
    omega

/-- Rotating a `2n`-point planar matching by half a turn (`n` steps) does not change the number
of circles closed when gluing its two halves together. -/
private theorem glueCircles_rotate_pow_half (n : ℕ) (x : PlanarMatching (n + n)) :
    glueCircles 0 n (pv ((rotate (n + n) ^ n) x)) = glueCircles 0 n (pv x) := by
  have h1 := orbitCount_mul_revPerm_eq_two_mul n ((rotate (n + n) ^ n) x)
  have h2 := orbitCount_mul_revPerm_eq_two_mul n x
  set r : Perm (Fin (n + n)) := finRotate (n + n) ^ n
  have hcomm : r⁻¹ * Fin.revPerm = Fin.revPerm * r⁻¹ :=
    (Fin.commute_finRotate_pow_half_revPerm n).inv_left.eq
  have hconj : ((rotate (n + n) ^ n) x).val.val * Fin.revPerm =
      r * (x.val.val * Fin.revPerm) * r⁻¹ := by
    rw [coe_rotate_pow_apply, PerfectMatching.congr_val]
    have hconj_val : r.permCongr x.val.val = r * x.val.val * r⁻¹ := rfl
    rw [hconj_val]
    calc r * x.val.val * r⁻¹ * Fin.revPerm
        = r * x.val.val * (r⁻¹ * Fin.revPerm) := by group
      _ = r * x.val.val * (Fin.revPerm * r⁻¹) := by rw [hcomm]
      _ = r * (x.val.val * Fin.revPerm) * r⁻¹ := by group
  rw [hconj, orbitCount_conj] at h1
  omega

end ClosureHelpers

end PlanarMatching

namespace TLDiagram

section Closure

variable {n : ℕ}

open PlanarMatching in
/-- **Sphericality at the diagram level**: closing an endomorphism diagram `f : n → n` on the left
and on the right produce the same empty diagram with the same number of circles. -/
theorem leftClosure_eq_rightClosure (f : TLDiagram n n) :
    (nestedCup n).comp (((id n).tensor f).comp (nestedCap n)) =
      (nestedCup n).comp ((f.tensor (id n)).comp (nestedCap n)) := by
  rw [← comp_assoc, ← comp_assoc, nestedCup_comp_id_tensor, nestedCup_comp_tensor_id]
  ext : 1
  · exact PlanarMatching.ext fun i => Fin.elim0 i
  · have hL := glueFn_append_nested (n := n) (p := n)
      ((PlanarMatching.rotate (n + n) ^ n) f.matching)
    have hR := glueFn_append_nested (n := n) (p := n) f.matching
    have hcastL : pv ((PlanarMatching.cast (Nat.zero_add (n + n)).symm
        ((PlanarMatching.rotate (n + n) ^ n) f.matching)).append (nested n)) =
        pv (((PlanarMatching.rotate (n + n) ^ n) f.matching).append (nested n)) := by
      rw [pv_append_eq, pv_append_eq, pv_cast_eq, Nat.zero_add]
    have hcastR : pv ((PlanarMatching.cast (Nat.zero_add (n + n)).symm
        f.matching).append (nested n)) =
        pv (f.matching.append (nested n)) := by
      rw [pv_append_eq, pv_append_eq, pv_cast_eq, Nat.zero_add]
    have haddL := glueFn_add 0 n n (pv (((PlanarMatching.rotate (n + n) ^ n) f.matching).append
      (nested n)))
    have haddR := glueFn_add 0 n n (pv (f.matching.append (nested n)))
    simp only [circles_comp, circles_nestedCap, matching_nestedCap, glueMiddleCircles_eq,
      Nat.zero_add, hcastL, hcastR, haddL.2, haddR.2, hL.1, hL.2, hR.1, hR.2,
      glueCircles_rotate_pow_half]

end Closure

end TLDiagram

end TauCeti
