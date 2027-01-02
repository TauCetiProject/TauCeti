/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.RationalWeylGroup
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Parabolic
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.Data.Finset.Inversions
import TauCeti.GroupTheory.Coxeter.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient

/-!
# The maximal parabolic subgroup of `GL_(n+1)` with Levi subgroup `GL_n × GL_1`

The simple roots `e_k - e_(k+1)` of `GL_(n+1)` other than the last one, `e_(n-1) - e_n`, are those
of the Levi subgroup `M = GL_n × GL_1` of a maximal parabolic subgroup. This file describes the
Weyl group `W_M` of `M`, its longest element and the minimal elements of the cosets `W_M w`, in
the rational root pairing `TauCeti.GeneralLinear.rationalRootPairing n`, where the Weyl group acts
by permuting coordinates, `(w x)_a = x_(w⁻¹ a)`.

* `W_M` is the stabilizer of the last coordinate. Its longest element `w₀,M` reverses the first
  `n` coordinates and fixes the last one, and the sum of the positive roots outside `M` is
  `2ρ_nc = (1, …, 1, -n)`.
* The minimal elements of the cosets `W_M w` are the `n + 1` permutations `w_r`, `r = 0, …, n`,
  with one-line notation `(1, …, n - r, n + 1, n - r + 1, …, n)`: `w_r` moves the coordinate
  `n - r` to the end, keeping the others in order, and has length `r`.
* For the longest element `w₀` of the Weyl group, `w₀,M w_r w₀ = w_(n-r)`.

## Main definitions

* `TauCeti.GeneralLinear.MaximalParabolic.leviSupport`: the simple roots of `M = GL_n × GL_1`.
* `TauCeti.GeneralLinear.MaximalParabolic.leviLongestElement`: the longest element `w₀,M` of
  `W_M`.
* `TauCeti.GeneralLinear.MaximalParabolic.kostantRep`: the minimal coset representative `w_r`.

## Main results

* `TauCeti.GeneralLinear.MaximalParabolic.mem_parabolic_leviSupport_iff`: `W_M` is the stabilizer
  of the last coordinate.
* `TauCeti.GeneralLinear.MaximalParabolic.length_le_length_leviLongestElement`: `w₀,M` is the
  longest element of `W_M`.
* `TauCeti.GeneralLinear.MaximalParabolic.twoParabolicWeylVector_leviSupport`:
  `2ρ_nc = (1, …, 1, -n)`.
* `TauCeti.GeneralLinear.MaximalParabolic.isMinimalCosetRep_inv_iff`: the minimal elements of the
  cosets `W_M w` are the `w_r`.
* `TauCeti.GeneralLinear.MaximalParabolic.length_kostantRep`: `ℓ(w_r) = r`.
* `TauCeti.GeneralLinear.MaximalParabolic.leviLongestElement_mul_kostantRep_mul_longestElement`:
  `w₀,M w_r w₀ = w_(n-r)`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Plate I.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Section 1.10.
-/

public section

open RootPairing
open scoped TensorProduct

universe u

namespace TauCeti.GeneralLinear.MaximalParabolic

variable (n : ℕ)

/-! ### The Levi subgroup `GL_n × GL_1` -/

/-- The simple roots `e_k - e_(k+1)`, `k + 1 < n`, of the Levi subgroup `M = GL_n × GL_1` of
`GL_(n+1)`: all simple roots but the last one, `e_(n-1) - e_n`. -/
def leviSupport : Set (rationalRootBase.{u} n).support :=
  {j | (j : DiagonalRootIndex.{u} (n + 1)).val.2.down ≠ Fin.last n}

variable {n} in
/-- A simple root `e_a - e_b` is a root of `M` unless `b` is the last coordinate. -/
theorem mem_leviSupport_iff {j : (rationalRootBase.{u} n).support} :
    j ∈ leviSupport.{u} n ↔ (j : DiagonalRootIndex.{u} (n + 1)).val.2.down ≠ Fin.last n :=
  Iff.rfl

variable {n} in
/-- The simple root `e_k - e_(k+1)` is a root of `M` unless it is the last one. -/
@[simp]
theorem rationalSupportEquiv_symm_mem_leviSupport_iff (k : Fin n) :
    (rationalSupportEquiv.{u} n).symm k ∈ leviSupport.{u} n ↔ k.succ ≠ Fin.last n := by
  rw [mem_leviSupport_iff, coe_rationalSupportEquiv_symm, diagonalSimpleRootIndex_snd]

/-- The weight `-e_n`, whose stabilizer is the Weyl group of `M`. -/
private noncomputable def lastWeight : ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ) :=
  integralWeight (Pi.single (Fin.last n) (-1))

private theorem lastWeight_mem_dominantChamber :
    lastWeight.{u} n ∈ dominantChamber (rationalRootPairing.{u} n) (rationalRootBase n) := by
  rw [lastWeight, integralWeight_mem_dominantChamber_iff, Fin.antitone_iff_succ_le]
  intro k
  rw [Pi.single_apply, Pi.single_apply, ite_eq_right (Fin.castSucc_ne_last k)]
  split_ifs <;> decide

private theorem wallIndices_lastWeight :
    (rationalRootPairing.{u} n).wallIndices (rationalRootBase n) (lastWeight n) =
      leviSupport n := by
  ext j
  obtain ⟨k, rfl⟩ := (rationalSupportEquiv.{u} n).symm.surjective j
  rw [mem_wallIndices, lastWeight, coroot'_rationalSupportEquiv_symm_integralWeight,
    rationalSupportEquiv_symm_mem_leviSupport_iff, Pi.single_apply, Pi.single_apply,
    ite_eq_right (Fin.castSucc_ne_last k)]
  split_ifs with h <;> simp [h]

/-- **The Weyl group of `M` is the stabilizer of the last coordinate.** -/
theorem mem_parabolic_leviSupport_iff (w : (rationalRootPairing.{u} n).weylGroup) :
    w ∈ (weylCoxeterSystem _ (rationalRootBase.{u} n)).parabolic (leviSupport n) ↔
      rationalWeylGroupEquiv n w (Fin.last n) = Fin.last n := by
  rw [← wallIndices_lastWeight,
    parabolic_wallIndices_eq_stabilizer _ _ (lastWeight_mem_dominantChamber n),
    MulAction.mem_stabilizer_iff, lastWeight, smul_integralWeight,
    integralWeight_injective.eq_iff, ← Function.comp_def, Pi.single_comp_equiv, Equiv.symm_symm,
    Pi.single_left_inj (by decide)]

/-! ### The longest element of the Weyl group of `M` -/

/-- The longest element `w₀,M` of the Weyl group of `M = GL_n × GL_1`: it reverses the first `n`
coordinates and fixes the last one. -/
noncomputable def leviLongestElement : (rationalRootPairing.{u} n).weylGroup :=
  (rationalWeylGroupEquiv n).symm (Fin.revPerm * finRotate (n + 1))

variable {n} in
/-- `w₀,M` reverses the first `n` coordinates. -/
@[simp]
theorem rationalWeylGroupEquiv_leviLongestElement_castSucc (k : Fin n) :
    rationalWeylGroupEquiv.{u} n (leviLongestElement n) k.castSucc = k.rev.castSucc := by
  rw [leviLongestElement, MulEquiv.apply_symm_apply, Equiv.Perm.mul_apply,
    Fin.finRotate_castSucc, Fin.revPerm_apply, Fin.rev_succ]

/-- `w₀,M` fixes the last coordinate. -/
@[simp]
theorem rationalWeylGroupEquiv_leviLongestElement_last :
    rationalWeylGroupEquiv.{u} n (leviLongestElement n) (Fin.last n) = Fin.last n := by
  rw [leviLongestElement, MulEquiv.apply_symm_apply, Equiv.Perm.mul_apply, finRotate_last,
    Fin.revPerm_apply, Fin.rev_zero]

/-- `w₀,M` lies in the Weyl group of `M`. -/
@[simp]
theorem leviLongestElement_mem_parabolic :
    leviLongestElement.{u} n ∈
      (weylCoxeterSystem _ (rationalRootBase.{u} n)).parabolic (leviSupport n) :=
  (mem_parabolic_leviSupport_iff n _).mpr (rationalWeylGroupEquiv_leviLongestElement_last n)

variable {n} in
/-- **`w₀,M` is the longest element of the Weyl group of `M`**: the inversions of an element of
`W_M` are pairs `a < b < n`, all of which `w₀,M` inverts. -/
theorem length_le_length_leviLongestElement (v : (rationalRootPairing.{u} n).weylGroup)
    (hv : v ∈ (weylCoxeterSystem _ (rationalRootBase.{u} n)).parabolic (leviSupport n)) :
    (weylCoxeterSystem _ (rationalRootBase.{u} n)).length v ≤
      (weylCoxeterSystem _ (rationalRootBase.{u} n)).length (leviLongestElement n) := by
  rw [length_rationalWeylGroup, length_rationalWeylGroup]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp ⊢
  obtain ⟨-, hab, hinv⟩ := hp
  refine ⟨Finset.mem_univ _, hab, ?_⟩
  have hb : p.2 ≠ Fin.last n := by
    intro hb
    rw [hb, (mem_parabolic_leviSupport_iff n v).mp hv] at hinv
    exact not_lt.mpr (Fin.le_last _) hinv
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hb
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr (hab.trans_le (Fin.le_last _)).ne
  rw [← hi, ← hj] at hab ⊢
  rw [rationalWeylGroupEquiv_leviLongestElement_castSucc,
    rationalWeylGroupEquiv_leviLongestElement_castSucc, Fin.castSucc_lt_castSucc_iff,
    Fin.rev_lt_rev]
  exact Fin.castSucc_lt_castSucc_iff.mp hab

/-- `w₀,M` is an involution, as an element of maximal length of `W_M`. -/
@[simp]
theorem leviLongestElement_mul_self : leviLongestElement.{u} n * leviLongestElement n = 1 :=
  CoxeterSystem.mul_self_of_forall_length_le _ (leviLongestElement_mem_parabolic n)
    length_le_length_leviLongestElement

/-- `w₀,M` is its own inverse. -/
@[simp]
theorem inv_leviLongestElement : (leviLongestElement.{u} n)⁻¹ = leviLongestElement n :=
  CoxeterSystem.inv_eq_of_forall_length_le _ (leviLongestElement_mem_parabolic n)
    length_le_length_leviLongestElement

/-- The permutation of `w₀,M` is its own inverse. -/
@[simp]
theorem rationalWeylGroupEquiv_leviLongestElement_symm :
    (rationalWeylGroupEquiv.{u} n (leviLongestElement n)).symm =
      rationalWeylGroupEquiv.{u} n (leviLongestElement n) := by
  rw [← Equiv.Perm.inv_def, ← map_inv, inv_leviLongestElement]

/-- **`w₀,M` reverses the first `n` coordinates of an integral weight.** -/
theorem leviLongestElement_smul_integralWeight (x : Fin (n + 1) → ℤ) :
    leviLongestElement.{u} n • integralWeight x =
      integralWeight (Fin.snoc (fun k ↦ x k.rev.castSucc) (x (Fin.last n))) := by
  rw [smul_integralWeight, rationalWeylGroupEquiv_leviLongestElement_symm]
  congr 1
  funext a
  induction a using Fin.lastCases with
  | last => rw [rationalWeylGroupEquiv_leviLongestElement_last, Fin.snoc_last]
  | cast k => rw [rationalWeylGroupEquiv_leviLongestElement_castSucc, Fin.snoc_castSucc]

/-- **`2ρ_nc = (1, …, 1, -n)`**: the sum of the positive roots `e_a - e_n` of `GL_(n+1)` outside
`M`, those of the unipotent radical. -/
theorem twoParabolicWeylVector_leviSupport :
    twoParabolicWeylVector (rationalRootPairing.{u} n) (rationalRootBase n) (leviSupport n) =
      integralWeight fun a ↦ if a = Fin.last n then -(n : ℤ) else 1 := by
  have h := smul_weylVector_eq_twoParabolicWeylVector_sub (leviLongestElement_mem_parabolic n)
    length_le_length_leviLongestElement
  rw [eq_sub_iff_add_eq, smul_weylVector_add_weylVector] at h
  rw [← h, rationalWeylGroupEquiv_leviLongestElement_symm]
  congr 1
  funext a
  induction a using Fin.lastCases with
  | last => simp
  | cast k =>
    have hk := k.isLt
    rw [rationalWeylGroupEquiv_leviLongestElement_castSucc, ite_eq_right (Fin.castSucc_ne_last k),
      Fin.val_castSucc, Fin.val_castSucc, Fin.val_rev]
    omega

/-! ### The Kostant representatives -/

/-- The minimal representative `w_r` of a coset `W_M w`, `r = 0, …, n`: the permutation with
one-line notation `(1, …, n - r, n + 1, n - r + 1, …, n)`, counting coordinates from `1`. It moves
the coordinate `n - r` (counting from `0`) to the end and keeps the others in order; its inverse
is the cycle `(n - r, n - r + 1, …, n)`. -/
noncomputable def kostantRep (r : Fin (n + 1)) : (rationalRootPairing.{u} n).weylGroup :=
  (rationalWeylGroupEquiv n).symm (Fin.cycleIcc r.rev (Fin.last n))⁻¹

variable {n}

/-- The permutation of `w_r` is the inverse of the cycle `(n - r, n - r + 1, …, n)`. -/
theorem rationalWeylGroupEquiv_kostantRep (r : Fin (n + 1)) :
    rationalWeylGroupEquiv.{u} n (kostantRep n r) = (Fin.cycleIcc r.rev (Fin.last n))⁻¹ := by
  rw [kostantRep, MulEquiv.apply_symm_apply]

/-- **Kostant's representative `w_1` of `GL₂` is the simple reflection**, the transposition of the
two coordinates, which is the longest element of the Weyl group. -/
theorem rationalWeylGroupEquiv_kostantRep_one_one :
    rationalWeylGroupEquiv.{u} 1 (kostantRep 1 1) = Equiv.swap 0 1 := by
  rw [rationalWeylGroupEquiv_kostantRep]
  decide

/-- `w_r⁻¹` sends the coordinate `k < n` to the `k`-th coordinate other than `n - r`. -/
@[simp]
theorem rationalWeylGroupEquiv_kostantRep_symm_castSucc (r : Fin (n + 1)) (k : Fin n) :
    (rationalWeylGroupEquiv.{u} n (kostantRep n r)).symm k.castSucc = r.rev.succAbove k := by
  rw [rationalWeylGroupEquiv_kostantRep, ← Equiv.Perm.inv_def, inv_inv,
    ← Fin.succAbove_last_apply]
  exact congrFun (Fin.cycleIcc_comp_succAbove r.rev (Fin.last n) (Fin.le_last _)) k

/-- `w_r⁻¹` sends the last coordinate to `n - r`. -/
@[simp]
theorem rationalWeylGroupEquiv_kostantRep_symm_last (r : Fin (n + 1)) :
    (rationalWeylGroupEquiv.{u} n (kostantRep n r)).symm (Fin.last n) = r.rev := by
  rw [rationalWeylGroupEquiv_kostantRep, ← Equiv.Perm.inv_def, inv_inv,
    Fin.cycleIcc_of_last (Fin.le_last _)]

/-- `w_r` moves the coordinate `n - r` to the end. -/
@[simp]
theorem rationalWeylGroupEquiv_kostantRep_rev (r : Fin (n + 1)) :
    rationalWeylGroupEquiv.{u} n (kostantRep n r) r.rev = Fin.last n := by
  rw [← rationalWeylGroupEquiv_kostantRep_symm_last r, Equiv.apply_symm_apply]

/-- `w_r` keeps the coordinates other than `n - r` in order. -/
@[simp]
theorem rationalWeylGroupEquiv_kostantRep_succAbove (r : Fin (n + 1)) (k : Fin n) :
    rationalWeylGroupEquiv.{u} n (kostantRep n r) (r.rev.succAbove k) = k.castSucc := by
  rw [← rationalWeylGroupEquiv_kostantRep_symm_castSucc r k, Equiv.apply_symm_apply]

/-- **`w_r` moves the coordinate `n - r` of an integral weight to the end.** -/
theorem kostantRep_smul_integralWeight (r : Fin (n + 1)) (x : Fin (n + 1) → ℤ) :
    kostantRep.{u} n r • integralWeight x =
      integralWeight (Fin.snoc (fun k ↦ x (r.rev.succAbove k)) (x r.rev)) := by
  rw [smul_integralWeight]
  congr 1
  funext a
  induction a using Fin.lastCases with
  | last => rw [rationalWeylGroupEquiv_kostantRep_symm_last, Fin.snoc_last]
  | cast k => rw [rationalWeylGroupEquiv_kostantRep_symm_castSucc, Fin.snoc_castSucc]

/-- `w_0 = 1`. -/
@[simp]
theorem kostantRep_zero : kostantRep.{u} n 0 = 1 := by
  rw [kostantRep, Fin.rev_zero, Fin.cycleIcc_eq, inv_one, map_one]

/-- The `n + 1` Kostant representatives `w_r` are distinct. -/
theorem kostantRep_injective : Function.Injective (kostantRep.{u} n) := fun r s h ↦ by
  simpa using congrArg (fun w ↦ (rationalWeylGroupEquiv.{u} n w).symm (Fin.last n)) h

/-- **`w_r` is minimal in its coset `W_M w_r`**, since `w_r⁻¹` keeps the first `n` coordinates in
order. -/
theorem isMinimalCosetRep_kostantRep_inv (r : Fin (n + 1)) :
    (weylCoxeterSystem _ (rationalRootBase.{u} n)).IsMinimalCosetRep (leviSupport n)
      (kostantRep n r)⁻¹ := by
  rw [CoxeterSystem.isMinimalCosetRep_iff]
  intro j hj
  obtain ⟨k, rfl⟩ := (rationalSupportEquiv.{u} n).symm.surjective j
  rw [rationalSupportEquiv_symm_mem_leviSupport_iff] at hj
  obtain ⟨m, hm⟩ := Fin.exists_castSucc_eq.mpr hj
  rw [isRightDescent_weylCoxeterSystem_iff, not_not, coe_rationalSupportEquiv_symm,
    isPos_weylGroupToPerm_diagonalSimpleRootIndex_iff, map_inv, Equiv.Perm.inv_def, ← hm,
    rationalWeylGroupEquiv_kostantRep_symm_castSucc,
    rationalWeylGroupEquiv_kostantRep_symm_castSucc]
  refine Fin.strictMono_succAbove _ ?_
  rw [← Fin.castSucc_lt_castSucc_iff, hm]
  exact Fin.castSucc_lt_succ

/-- **The minimal elements of the cosets `W_M w` are the `w_r`**, `r = 0, …, n`. A coset is
determined by the position `w⁻¹ n` of the last coordinate. -/
theorem isMinimalCosetRep_inv_iff (w : (rationalRootPairing.{u} n).weylGroup) :
    (weylCoxeterSystem _ (rationalRootBase.{u} n)).IsMinimalCosetRep (leviSupport n) w⁻¹ ↔
      ∃ r, kostantRep n r = w := by
  refine ⟨fun hw ↦ ⟨((rationalWeylGroupEquiv n w).symm (Fin.last n)).rev, ?_⟩, ?_⟩
  · rw [← inv_inj]
    refine (isMinimalCosetRep_kostantRep_inv _).eq_of_inv_mul_mem _ hw ?_
    rw [inv_inv, mem_parabolic_leviSupport_iff, map_mul, map_inv, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, ← Equiv.eq_symm_apply, rationalWeylGroupEquiv_kostantRep_symm_last,
      Fin.rev_rev]
  · rintro ⟨r, rfl⟩
    exact isMinimalCosetRep_kostantRep_inv r

/-- **`w_r` has length `r`**: deleting the coordinate `n - r` leaves the increasing map
`Fin.castSucc`, and `w_r` sends `n - r` to the end, past the `r` coordinates after it. -/
theorem length_kostantRep (r : Fin (n + 1)) :
    (weylCoxeterSystem _ (rationalRootBase.{u} n)).length (kostantRep n r) = r := by
  have hσ : ⇑(rationalWeylGroupEquiv.{u} n (kostantRep n r)) ∘ r.rev.succAbove = Fin.castSucc :=
    funext (rationalWeylGroupEquiv_kostantRep_succAbove r)
  have hgt : ({j | r.rev < j ∧ rationalWeylGroupEquiv.{u} n (kostantRep n r) j <
      rationalWeylGroupEquiv.{u} n (kostantRep n r) r.rev} : Finset (Fin (n + 1))) =
        Finset.Ioi r.rev := by
    ext j
    rw [Finset.mem_filter, Finset.mem_Ioi, rationalWeylGroupEquiv_kostantRep_rev,
      and_iff_right (Finset.mem_univ j), and_iff_left_iff_imp, Fin.lt_last_iff_ne_last,
      ← rationalWeylGroupEquiv_kostantRep_rev r,
      (rationalWeylGroupEquiv.{u} n (kostantRep n r)).injective.ne_iff]
    exact fun h ↦ h.ne'
  have hlt : ({i | i < r.rev ∧ rationalWeylGroupEquiv.{u} n (kostantRep n r) r.rev <
      rationalWeylGroupEquiv.{u} n (kostantRep n r) i} : Finset (Fin (n + 1))) = ∅ := by
    simp only [rationalWeylGroupEquiv_kostantRep_rev, Finset.filter_eq_empty_iff,
      Finset.mem_univ, true_implies, not_and, not_lt]
    exact fun _ _ ↦ Fin.le_last _
  have hr := r.isLt
  rw [length_rationalWeylGroup, ← Finset.inversions_univ,
    Finset.card_univ_inversions_eq_comp_succAbove _ r.rev, hσ,
    Finset.inversions_eq_empty_of_monotoneOn (Fin.strictMono_castSucc.monotone.monotoneOn _),
    hgt, hlt,
    Finset.card_empty, Finset.card_empty, Fin.card_Ioi, Fin.val_rev]
  omega

/-- **The longest elements reverse the representatives `w_r`**: `w₀,M w_r w₀ = w_(n-r)`. -/
theorem leviLongestElement_mul_kostantRep_mul_longestElement (r : Fin (n + 1)) :
    leviLongestElement.{u} n * kostantRep n r * longestElement _ (rationalRootBase n) =
      kostantRep n r.rev := by
  rw [← inv_inj, mul_inv_rev, mul_inv_rev, longestElement_inv, inv_leviLongestElement]
  apply (rationalWeylGroupEquiv.{u} n).injective
  ext a : 1
  induction a using Fin.lastCases with
  | last => simp
  | cast k => simp [Fin.rev_succAbove]

end TauCeti.GeneralLinear.MaximalParabolic
