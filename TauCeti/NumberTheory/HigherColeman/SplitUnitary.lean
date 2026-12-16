/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.RationalWeylGroup
public import TauCeti.NumberTheory.HigherColeman.BundleWeight
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient

/-!
# The weight dictionary of split `U(n, 1)`

At a prime that splits in its imaginary quadratic field, the unitary group of signature `(n, 1)`
becomes `GL_(n+1)`, and the Levi subgroup of its Hodge parabolic is `M = GL_n × GL_1`, whose simple
roots are the simple roots `e_k - e_(k+1)` of `GL_(n+1)` but the last one. This file works out the
weight dictionary of higher Coleman theory for this datum, in the rational root pairing
`TauCeti.GeneralLinear.rationalRootPairing n`, where the Weyl group acts by permuting coordinates,
`(w x)_a = x_(w⁻¹ a)`.

* The Kostant representatives, the minimal elements of the cosets `W_M w`, are the `n + 1`
  permutations `w_r` (`TauCeti.SplitUnitary.kostantRep`), `r = 0, …, n`, with one-line notation
  `(1, …, n - r, n + 1, n - r + 1, …, n)`: `w_r` moves the coordinate `n - r` to the end, keeping
  the others in order, and has length `r`.
* For a dominant weight `ν`, the bundle weight `κ_r = -w₀,M w_r (ν + ρ) - ρ` is dominant for `M`,
  and `w_r` is the only stratum compatible with it, `C_{κ_r}⁺ = {w_r}`, in degree `r`. For integral
  `ν` it is integral, although `ρ = (n/2, n/2 - 1, …, -n/2)` need not be.
* Serre duality exchanges `κ_r(ν)` and `κ_(n-r)(-w₀ ν)`.

The finite slope cuspidal and canonical ranges, the Serre duality of cohomology and the
deformation statements that the roadmap derives from these weights need the geometric higher
Coleman theory, and are not treated here.

## Main definitions

* `TauCeti.SplitUnitary.leviSupport`: the simple roots of `M = GL_n × GL_1`.
* `TauCeti.SplitUnitary.leviLongestElement`: the longest element `w₀,M` of the Weyl group of `M`.
* `TauCeti.SplitUnitary.kostantRep`: the Kostant representative `w_r`.

## Main results

* `TauCeti.GeneralLinear.stratumBundleWeight_integralWeight`: the bundle weights of `GL_(n+1)`
  take integral weights to integral weights.
* `TauCeti.SplitUnitary.isMinimalCosetRep_inv_iff`: the Kostant representatives are the `w_r`.
* `TauCeti.SplitUnitary.length_kostantRep`: `ℓ(w_r) = r`.
* `TauCeti.SplitUnitary.stratumBundleWeight_kostantRep_integralWeight`: `κ_r` in coordinates.
* `TauCeti.SplitUnitary.coroot'_stratumBundleWeight_kostantRep_nonneg`: `κ_r` is dominant for
  `M`.
* `TauCeti.SplitUnitary.plusCompatibleStrata_stratumBundleWeight_kostantRep`:
  `C_{κ_r}⁺ = {w_r}`.
* `TauCeti.SplitUnitary.serreDualWeight_stratumBundleWeight_kostantRep`:
  `κ_r(ν)^∨ = κ_(n-r)(-w₀ ν)`.

The roadmap Checks for `n = 1`, for `n = 2` with `ν = (4, 2, 0)` and for `GL₂` follow at the end.

## References

* G. Boxer and V. Pilloni, *Higher Coleman theory*, §1.1.
-/

public section

open RootPairing
open scoped TensorProduct

universe u

namespace TauCeti.GeneralLinear

variable {n : ℕ}

/-- **Bundle weights of integral weights are integral** for `GL_(n+1)`: the coordinate of
`κ_w(x) = -w₀ w (x + ρ) - ρ` at `a` is `b + a - n - x_b`, for `b = σ⁻¹ a` and `σ` the permutation
of `w₀ w`. -/
theorem stratumBundleWeight_integralWeight (w₀ w : (rationalRootPairing.{u} n).weylGroup)
    (x : Fin (n + 1) → ℤ) :
    stratumBundleWeight _ (rationalRootBase n) w₀ w (integralWeight x) =
      integralWeight fun a ↦ ((rationalWeylGroupEquiv n (w₀ * w)).symm a : ℕ) + (a : ℕ) -
        (n : ℤ) - x ((rationalWeylGroupEquiv n (w₀ * w)).symm a) := by
  have h (u : (rationalRootPairing.{u} n).weylGroup)
      (ν v : ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ)) :
      -(u • (ν + v)) - v = -(u • ν) - (u • v + v) := by
    rw [smul_add]
    abel
  rw [stratumBundleWeight_def, h, smul_integralWeight, smul_weylVector_add_weylVector, ← map_neg,
    ← map_sub]
  congr 1
  funext a
  simp only [Pi.sub_apply, Pi.neg_apply]
  ring

end TauCeti.GeneralLinear

open TauCeti.GeneralLinear

namespace TauCeti.SplitUnitary

variable (n : ℕ)

/-! ### The Levi subgroup `GL_n × GL_1` -/

/-- The simple roots `e_k - e_(k+1)`, `k + 1 < n`, of the Levi subgroup `M = GL_n × GL_1` of
`GL_(n+1)`: all simple roots but the last one, `e_(n-1) - e_n`. -/
def leviSupport : Set (rationalRootBase.{u} n).support :=
  {j | (j : DiagonalRootIndex.{u} (n + 1)).val.2.down ≠ Fin.last n}

variable {n} in
/-- The simple root `e_k - e_(k+1)` is a root of `M` unless it is the last one. -/
@[simp]
theorem rationalSupportEquiv_symm_mem_leviSupport_iff (k : Fin n) :
    (rationalSupportEquiv.{u} n).symm k ∈ leviSupport.{u} n ↔ k.succ ≠ Fin.last n := by
  rw [leviSupport, Set.mem_ofPred_eq, coe_rationalSupportEquiv_symm, diagonalSimpleRootIndex_snd]

/-- The weight `-e_n`, whose stabilizer is the Weyl group of `M`. -/
private noncomputable def lastWeight : ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ) :=
  integralWeight fun a ↦ if a = Fin.last n then -1 else 0

private theorem lastWeight_mem_dominantChamber :
    lastWeight.{u} n ∈ dominantChamber (rationalRootPairing.{u} n) (rationalRootBase n) := by
  rw [lastWeight, integralWeight_mem_dominantChamber_iff, Fin.antitone_iff_succ_le]
  intro k
  rw [ite_eq_right (Fin.castSucc_ne_last k)]
  split_ifs <;> decide

private theorem wallIndices_lastWeight :
    (rationalRootPairing.{u} n).wallIndices (rationalRootBase n) (lastWeight n) =
      leviSupport n := by
  ext j
  obtain ⟨k, rfl⟩ := (rationalSupportEquiv.{u} n).symm.surjective j
  rw [mem_wallIndices, lastWeight, coroot'_rationalSupportEquiv_symm_integralWeight,
    rationalSupportEquiv_symm_mem_leviSupport_iff, ite_eq_right (Fin.castSucc_ne_last k)]
  split_ifs with h <;> simp [h]

/-- **The Weyl group of `M` is the stabilizer of the last coordinate.** -/
theorem mem_parabolic_leviSupport_iff (w : (rationalRootPairing.{u} n).weylGroup) :
    w ∈ (weylCoxeterSystem _ (rationalRootBase.{u} n)).parabolic (leviSupport n) ↔
      rationalWeylGroupEquiv n w (Fin.last n) = Fin.last n := by
  rw [← wallIndices_lastWeight,
    parabolic_wallIndices_eq_stabilizer _ _ (lastWeight_mem_dominantChamber n),
    MulAction.mem_stabilizer_iff, lastWeight, smul_integralWeight,
    integralWeight_injective.eq_iff, funext_iff]
  refine ⟨fun h ↦ ?_, fun h a ↦ ?_⟩
  · have ha := h (rationalWeylGroupEquiv n w (Fin.last n))
    rw [Equiv.symm_apply_apply, ite_eq_left rfl] at ha
    by_contra hne
    rw [ite_eq_right hne] at ha
    exact absurd ha (by decide)
  · simp only [Equiv.symm_apply_eq, h]

/-! ### The longest element of the Weyl group of `M` -/

private theorem finRotate_castSucc (k : Fin n) : finRotate (n + 1) k.castSucc = k.succ :=
  Fin.ext <| by
    rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last k), Fin.val_castSucc, Fin.val_succ]

/-- The longest element `w₀,M` of the Weyl group of `M = GL_n × GL_1`: it reverses the first `n`
coordinates and fixes the last one. -/
noncomputable def leviLongestElement : (rationalRootPairing.{u} n).weylGroup :=
  (rationalWeylGroupEquiv n).symm (Fin.revPerm * finRotate (n + 1))

variable {n} in
/-- `w₀,M` reverses the first `n` coordinates. -/
@[simp]
theorem rationalWeylGroupEquiv_leviLongestElement_castSucc (k : Fin n) :
    rationalWeylGroupEquiv.{u} n (leviLongestElement n) k.castSucc = k.rev.castSucc := by
  rw [leviLongestElement, MulEquiv.apply_symm_apply, Equiv.Perm.mul_apply, finRotate_castSucc,
    Fin.revPerm_apply, Fin.rev_succ]

/-- `w₀,M` fixes the last coordinate. -/
@[simp]
theorem rationalWeylGroupEquiv_leviLongestElement_last :
    rationalWeylGroupEquiv.{u} n (leviLongestElement n) (Fin.last n) = Fin.last n := by
  rw [leviLongestElement, MulEquiv.apply_symm_apply, Equiv.Perm.mul_apply, finRotate_last,
    Fin.revPerm_apply, Fin.rev_zero]

/-- `w₀,M` is an involution. -/
theorem leviLongestElement_mul_self : leviLongestElement.{u} n * leviLongestElement n = 1 := by
  apply (rationalWeylGroupEquiv.{u} n).injective
  ext a : 1
  induction a using Fin.lastCases with
  | last => simp
  | cast k => simp

/-- `w₀,M` is its own inverse. -/
theorem inv_leviLongestElement : (leviLongestElement.{u} n)⁻¹ = leviLongestElement n :=
  inv_eq_of_mul_eq_one_right (leviLongestElement_mul_self n)

/-- The permutation of `w₀,M` is its own inverse. -/
@[simp]
theorem rationalWeylGroupEquiv_leviLongestElement_symm :
    (rationalWeylGroupEquiv.{u} n (leviLongestElement n)).symm =
      rationalWeylGroupEquiv.{u} n (leviLongestElement n) := by
  rw [← Equiv.Perm.inv_def, ← map_inv, inv_leviLongestElement]

/-- `w₀,M` lies in the Weyl group of `M`. -/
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

/-- The Kostant representative `w_r` of split `U(n, 1)`, `r = 0, …, n`: the permutation with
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

/-- **`w_r` is a Kostant representative**: it is the minimal element of its coset `W_M w_r`, since
`w_r⁻¹` keeps the first `n` coordinates in order. -/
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

/-- **The Kostant representatives of split `U(n, 1)` are the `w_r`**: the minimal elements of the
cosets `W_M w` are exactly `w_0, …, w_n`. A coset is determined by the position `w⁻¹ n` of the
last coordinate. -/
theorem isMinimalCosetRep_inv_iff (w : (rationalRootPairing.{u} n).weylGroup) :
    (weylCoxeterSystem _ (rationalRootBase.{u} n)).IsMinimalCosetRep (leviSupport n) w⁻¹ ↔
      ∃ r, kostantRep n r = w := by
  refine ⟨fun hw ↦ ⟨((rationalWeylGroupEquiv n w).symm (Fin.last n)).rev, ?_⟩, ?_⟩
  · rw [← inv_inj]
    rw [← wallIndices_lastWeight] at hw
    refine eq_of_isMinimalCosetRep_of_smul_eq (lastWeight_mem_dominantChamber n) ?_ hw ?_
    · rw [wallIndices_lastWeight]
      exact isMinimalCosetRep_kostantRep_inv _
    · rw [lastWeight, smul_integralWeight, smul_integralWeight]
      congr 1
      funext a
      simp only [map_inv, Equiv.Perm.inv_def, Equiv.symm_symm, ← Equiv.eq_symm_apply,
        rationalWeylGroupEquiv_kostantRep_symm_last, Fin.rev_rev]
  · rintro ⟨r, rfl⟩
    exact isMinimalCosetRep_kostantRep_inv r

/-- **`w_r` has length `r`**: the inversions of `w_r⁻¹` are the pairs `(a, n)` with
`n - r ≤ a < n`. -/
theorem length_kostantRep (r : Fin (n + 1)) :
    (weylCoxeterSystem _ (rationalRootBase.{u} n)).length (kostantRep n r) = r := by
  rw [← CoxeterSystem.length_inv, length_rationalWeylGroup, map_inv, Equiv.Perm.inv_def]
  have h : ({p : Fin (n + 1) × Fin (n + 1) | p.1 < p.2 ∧
      (rationalWeylGroupEquiv.{u} n (kostantRep n r)).symm p.2 <
        (rationalWeylGroupEquiv.{u} n (kostantRep n r)).symm p.1} : Finset _) =
      Finset.Ico r.rev (Fin.last n) ×ˢ {Fin.last n} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_Ico,
      Finset.mem_singleton]
    induction b using Fin.lastCases with
    | last =>
      simp only [rationalWeylGroupEquiv_kostantRep_symm_last, and_true]
      refine ⟨fun ⟨hab, hlt⟩ ↦ ?_, fun ⟨hle, hab⟩ ↦ ?_⟩
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hab.ne
        rw [rationalWeylGroupEquiv_kostantRep_symm_castSucc,
          Fin.lt_succAbove_iff_le_castSucc] at hlt
        exact ⟨hlt, hab⟩
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hab.ne
        rw [rationalWeylGroupEquiv_kostantRep_symm_castSucc, Fin.lt_succAbove_iff_le_castSucc]
        exact ⟨hab, hle⟩
    | cast j =>
      simp only [Fin.castSucc_ne_last, and_false, iff_false, not_and]
      intro hab hlt
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (hab.trans (Fin.castSucc_lt_last j)).ne
      rw [rationalWeylGroupEquiv_kostantRep_symm_castSucc,
        rationalWeylGroupEquiv_kostantRep_symm_castSucc] at hlt
      exact lt_asymm hlt (Fin.strictMono_succAbove _ (Fin.castSucc_lt_castSucc_iff.mp hab))
  have hr := r.isLt
  rw [h, Finset.card_product, Finset.card_singleton, mul_one, Fin.card_Ico, Fin.val_last,
    Fin.val_rev]
  omega

/-- **Serre duality reverses the Kostant representatives**: `w₀,M w_r w₀ = w_(n-r)`. -/
theorem leviLongestElement_mul_kostantRep_mul_longestElement (r : Fin (n + 1)) :
    leviLongestElement.{u} n * kostantRep n r * longestElement _ (rationalRootBase n) =
      kostantRep n r.rev := by
  rw [← inv_inj, mul_inv_rev, mul_inv_rev, longestElement_inv, inv_leviLongestElement]
  apply (rationalWeylGroupEquiv.{u} n).injective
  ext a : 1
  induction a using Fin.lastCases with
  | last => simp [rationalWeylGroupEquiv_longestElement]
  | cast k => simp [rationalWeylGroupEquiv_longestElement, Fin.rev_succAbove]

/-! ### The bundle weights -/

/-- **The weights `κ_r` in coordinates.** For an integral weight `x`, `κ_r(x)` is integral: its
coordinate at `k < n` is `-x_(n-k)` for `k < r` and `-x_(n-1-k) - 1` for `k ≥ r`, and its last
coordinate is `n - r - x_(n-r)`. -/
theorem stratumBundleWeight_kostantRep_integralWeight (r : Fin (n + 1)) (x : Fin (n + 1) → ℤ) :
    stratumBundleWeight _ (rationalRootBase.{u} n) (leviLongestElement n) (kostantRep n r)
        (integralWeight x) =
      integralWeight (Fin.snoc (fun k : Fin n ↦ if k.castSucc < r then -x k.rev.succ
        else -x k.rev.castSucc - 1) ((r.rev : ℕ) - x r.rev)) := by
  rw [stratumBundleWeight_integralWeight]
  congr 1
  funext a
  rw [map_mul, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
    rationalWeylGroupEquiv_leviLongestElement_symm]
  induction a using Fin.lastCases with
  | last =>
    rw [rationalWeylGroupEquiv_leviLongestElement_last, rationalWeylGroupEquiv_kostantRep_symm_last,
      Fin.snoc_last, Fin.val_last]
    ring
  | cast k =>
    have hk := k.isLt
    rw [rationalWeylGroupEquiv_leviLongestElement_castSucc,
      rationalWeylGroupEquiv_kostantRep_symm_castSucc, Fin.snoc_castSucc]
    split_ifs with h
    · rw [Fin.lt_def, Fin.val_castSucc] at h
      rw [Fin.succAbove_of_le_castSucc _ _ (by
        rw [Fin.le_def, Fin.val_rev, Fin.val_castSucc, Fin.val_rev]; omega)]
      rw [Fin.val_succ, Fin.val_rev, Fin.val_castSucc]
      omega
    · rw [Fin.lt_def, Fin.val_castSucc, not_lt] at h
      rw [Fin.succAbove_of_castSucc_lt _ _ (by
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_rev, Fin.val_rev]; omega)]
      rw [Fin.val_castSucc, Fin.val_rev, Fin.val_castSucc]
      omega

/-- **`κ_r(ν)` is dominant for `M = GL_n × GL_1`** when `ν` is dominant. -/
theorem coroot'_stratumBundleWeight_kostantRep_nonneg (r : Fin (n + 1))
    {ν : ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ)}
    (hν : ν ∈ dominantChamber (rationalRootPairing.{u} n) (rationalRootBase n))
    {j : (rationalRootBase.{u} n).support} (hj : j ∈ leviSupport n) :
    0 ≤ (rationalRootPairing.{u} n).coroot' j
      (stratumBundleWeight _ (rationalRootBase n) (leviLongestElement n) (kostantRep n r) ν) :=
  coroot'_stratumBundleWeight_nonneg (leviLongestElement_mem_parabolic n)
    length_le_length_leviLongestElement (isMinimalCosetRep_kostantRep_inv r) hν hj

/-- **`w_r` is the only stratum compatible with `κ_r(ν)`**: `C_{κ_r(ν)}⁺ = {w_r}` when `ν + ρ` is
strictly dominant, for instance for a dominant `ν`, so the weight `κ_r(ν)` contributes in degree
`ℓ(w_r) = r`. -/
theorem plusCompatibleStrata_stratumBundleWeight_kostantRep (r : Fin (n + 1))
    {ν : ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ)}
    (hν : ν + weylVector _ (rationalRootBase n) ∈
      openDominantChamber (rationalRootPairing.{u} n) (rationalRootBase n)) :
    plusCompatibleStrata _ (rationalRootBase n) (leviSupport n) (leviLongestElement n)
        (stratumBundleWeight _ (rationalRootBase n) (leviLongestElement n) (kostantRep n r) ν) =
      {kostantRep n r} :=
  plusCompatibleStrata_stratumBundleWeight (leviLongestElement_mul_self n)
    (isMinimalCosetRep_kostantRep_inv r) hν

/-- **Serre duality exchanges `r` and `n - r`**: `κ_r(ν)^∨ = κ_(n-r)(-w₀ ν)`. -/
theorem serreDualWeight_stratumBundleWeight_kostantRep (r : Fin (n + 1))
    (ν : ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ)) :
    serreDualWeight _ (rationalRootBase n) (leviSupport n) (leviLongestElement n)
        (stratumBundleWeight _ (rationalRootBase n) (leviLongestElement n) (kostantRep n r) ν) =
      stratumBundleWeight _ (rationalRootBase n) (leviLongestElement n) (kostantRep n r.rev)
        (-(longestElement _ (rationalRootBase n) • ν)) := by
  rw [serreDualWeight_stratumBundleWeight (leviLongestElement_mem_parabolic n)
      length_le_length_leviLongestElement,
    ← leviLongestElement_mul_kostantRep_mul_longestElement,
    stratumBundleWeight_mul_mul_longestElement (leviLongestElement_mul_self n)]

/-! ### The checks for `n = 1` -/

/-- **Check (§9.9, `n = 1`).** For `GL₂` the Weyl vector is `ρ = (1/2, -1/2)`. -/
theorem weylVector_rationalRootBase_one :
    weylVector (rationalRootPairing.{u} 1) (rationalRootBase 1) =
      (2⁻¹ : ℚ) • integralWeight ![1, -1] := by
  rw [weylVector_rationalRootBase]
  congr 2
  funext a
  fin_cases a <;> decide

/-- **Check (§9.9, `n = 1`).** For `GL₂` the Levi subgroup `M` is the torus: it has no simple
roots. -/
theorem leviSupport_one : leviSupport.{u} 1 = ∅ := by
  ext j
  obtain ⟨k, rfl⟩ := (rationalSupportEquiv.{u} 1).symm.surjective j
  rw [rationalSupportEquiv_symm_mem_leviSupport_iff, Set.mem_empty_iff_false, iff_false, not_not]
  fin_cases k
  rfl

/-- **Check (§9.9, `n = 1`).** For `GL₂` the Weyl group `W_M` of `M` is trivial. -/
theorem parabolic_leviSupport_one :
    (weylCoxeterSystem _ (rationalRootBase.{u} 1)).parabolic (leviSupport 1) = ⊥ := by
  rw [leviSupport_one, CoxeterSystem.parabolic_empty]

/-- **Check (§9.9, `n = 1`).** For `GL₂`, `w₀,M = 1`. -/
theorem leviLongestElement_one : leviLongestElement.{u} 1 = 1 := by
  have h := leviLongestElement_mem_parabolic.{u} 1
  rwa [parabolic_leviSupport_one, Subgroup.mem_bot] at h

/-- **Check (§9.9, `n = 1`).** For `GL₂` and `ν = (2, 0)`, `κ_0 = -(5/2, -1/2) - ρ = (-3, 1)` and
`κ_1 = -(-1/2, 5/2) - ρ = (0, -2)`, of degrees `ℓ(w_0) = 0` and `ℓ(w_1) = 1`
(`TauCeti.SplitUnitary.length_kostantRep`). -/
theorem stratumBundleWeight_kostantRep_one :
    stratumBundleWeight _ (rationalRootBase.{u} 1) (leviLongestElement 1) (kostantRep 1 0)
        (integralWeight ![2, 0]) = integralWeight ![-3, 1] ∧
      stratumBundleWeight _ (rationalRootBase.{u} 1) (leviLongestElement 1) (kostantRep 1 1)
        (integralWeight ![2, 0]) = integralWeight ![0, -2] := by
  simp only [stratumBundleWeight_kostantRep_integralWeight]
  constructor <;> congr 1 <;> funext a <;> fin_cases a <;> decide

/-- **Check (§9.9, `n = 1`).** The inverse formula of §1.1 returns `ν = (2, 0)` from both weights:
`ν_(w_0)(κ_0) = -(-5/2, 1/2) - ρ` and `ν_(w_1)(κ_1) = -w_1⁻¹ (1/2, -5/2) - ρ`. -/
theorem stratumTorusWeight_kostantRep_one :
    stratumTorusWeight _ (rationalRootBase.{u} 1) (leviLongestElement 1) (kostantRep 1 0)
        (integralWeight ![-3, 1]) = integralWeight ![2, 0] ∧
      stratumTorusWeight _ (rationalRootBase.{u} 1) (leviLongestElement 1) (kostantRep 1 1)
        (integralWeight ![0, -2]) = integralWeight ![2, 0] := by
  obtain ⟨h₀, h₁⟩ := stratumBundleWeight_kostantRep_one.{u}
  rw [← h₀, ← h₁]
  exact ⟨stratumTorusWeight_stratumBundleWeight (leviLongestElement_mul_self 1) _,
    stratumTorusWeight_stratumBundleWeight (leviLongestElement_mul_self 1) _⟩

/-! ### The checks for `n = 2` -/

/-- **Check (§9.9, `n = 2`).** For `GL₃` the Weyl vector is `ρ = (1, 0, -1)`, so that
`ν + ρ = (5, 2, -1)` for `ν = (4, 2, 0)`. -/
theorem weylVector_rationalRootBase_two :
    weylVector (rationalRootPairing.{u} 2) (rationalRootBase 2) = integralWeight ![1, 0, -1] := by
  rw [weylVector_rationalRootBase, inv_smul_eq_iff₀ two_ne_zero, ofNat_smul_eq_nsmul,
    ← map_nsmul]
  congr 1
  funext a
  fin_cases a <;> decide

/-- **Check (§9.9, `n = 2`).** For `GL₃` and `ν = (4, 2, 0)`, the weights `κ_0`, `κ_1`, `κ_2` are
`(-3, -5, 2)`, `(0, -5, -1)` and `(0, -2, -4)`, in degrees `0`, `1` and `2`. -/
theorem stratumBundleWeight_kostantRep_two :
    stratumBundleWeight _ (rationalRootBase.{u} 2) (leviLongestElement 2) (kostantRep 2 0)
        (integralWeight ![4, 2, 0]) = integralWeight ![-3, -5, 2] ∧
      stratumBundleWeight _ (rationalRootBase.{u} 2) (leviLongestElement 2) (kostantRep 2 1)
        (integralWeight ![4, 2, 0]) = integralWeight ![0, -5, -1] ∧
      stratumBundleWeight _ (rationalRootBase.{u} 2) (leviLongestElement 2) (kostantRep 2 2)
        (integralWeight ![4, 2, 0]) = integralWeight ![0, -2, -4] := by
  simp only [stratumBundleWeight_kostantRep_integralWeight]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> funext a <;> fin_cases a <;> decide

/-- **Check (§9.9, action convention).** `w_2` has one-line notation `(3, 1, 2)`: it sends the
coordinates `0, 1, 2` to `2, 0, 1`. -/
theorem rationalWeylGroupEquiv_kostantRep_two_two :
    ⇑(rationalWeylGroupEquiv.{u} 2 (kostantRep 2 2)) = ![2, 0, 1] := by
  rw [rationalWeylGroupEquiv_kostantRep]
  decide

/-- **Check (§9.9, action convention).** With `(w x)_a = x_(w⁻¹ a)`, `w_2` sends
`ν + ρ = (5, 2, -1)` to `(2, -1, 5)`, for `ν = (4, 2, 0)`. -/
theorem kostantRep_two_two_smul_integralWeight :
    kostantRep.{u} 2 2 • integralWeight ![5, 2, -1] = integralWeight ![2, -1, 5] := by
  rw [kostantRep_smul_integralWeight]
  congr 1
  funext a
  fin_cases a <;> decide

/-- **Check (§9.9, action convention).** The other convention `(w x)_a = x_(w a)` acts by `w_2⁻¹`,
which sends `ν + ρ = (5, 2, -1)` to `(-1, 5, 2)`. -/
theorem inv_kostantRep_two_two_smul_integralWeight :
    (kostantRep.{u} 2 2)⁻¹ • integralWeight ![5, 2, -1] = integralWeight ![-1, 5, 2] := by
  rw [inv_smul_eq_iff, kostantRep_smul_integralWeight]
  congr 1
  funext a
  fin_cases a <;> decide

/-- **Check (§9.9, action convention).** With the other convention, `ν = (4, 2, 0)` gives the
weight `-w₀,M w_2⁻¹ (ν + ρ) - ρ = (-6, 1, -1)`. -/
theorem stratumBundleWeight_inv_kostantRep_two_two :
    stratumBundleWeight _ (rationalRootBase.{u} 2) (leviLongestElement 2) (kostantRep 2 2)⁻¹
      (integralWeight ![4, 2, 0]) = integralWeight ![-6, 1, -1] := by
  rw [stratumBundleWeight_def, mul_smul, weylVector_rationalRootBase_two, ← map_add,
    show (![4, 2, 0] + ![1, 0, -1] : Fin 3 → ℤ) = ![5, 2, -1] by decide,
    inv_kostantRep_two_two_smul_integralWeight, leviLongestElement_smul_integralWeight, ← map_neg,
    ← map_sub]
  congr 1
  funext a
  fin_cases a <;> decide

/-- **Check (§9.9, action convention).** The weight `(-6, 1, -1)` of the other convention is not
dominant for `M`, since `-6 < 1`, unlike `κ_2 = (0, -2, -4)`
(`TauCeti.SplitUnitary.coroot'_stratumBundleWeight_kostantRep_nonneg`). -/
theorem exists_coroot'_stratumBundleWeight_inv_kostantRep_two_two_neg :
    ∃ j ∈ leviSupport.{u} 2, (rationalRootPairing.{u} 2).coroot' j
      (stratumBundleWeight _ (rationalRootBase 2) (leviLongestElement 2) (kostantRep 2 2)⁻¹
        (integralWeight ![4, 2, 0])) < 0 := by
  refine ⟨(rationalSupportEquiv.{u} 2).symm 0,
    (rationalSupportEquiv_symm_mem_leviSupport_iff 0).mpr (by decide), ?_⟩
  rw [stratumBundleWeight_inv_kostantRep_two_two, coroot'_rationalSupportEquiv_symm_integralWeight]
  norm_num

/-- **Check (§9.9, action convention).** `w_1` is an involution. -/
theorem kostantRep_two_one_mul_self : kostantRep.{u} 2 1 * kostantRep 2 1 = 1 := by
  apply (rationalWeylGroupEquiv.{u} 2).injective
  rw [map_mul, rationalWeylGroupEquiv_kostantRep, map_one]
  decide

/-- **Check (§9.9, action convention).** Under both conventions, `w_1` sends `ν + ρ = (5, 2, -1)` to
`(5, -1, 2)`, so that the value at `r = 1` does not detect the convention. -/
theorem kostantRep_two_one_smul_integralWeight :
    kostantRep.{u} 2 1 • integralWeight ![5, 2, -1] = integralWeight ![5, -1, 2] ∧
      (kostantRep.{u} 2 1)⁻¹ • integralWeight ![5, 2, -1] = integralWeight ![5, -1, 2] := by
  have h : kostantRep.{u} 2 1 • integralWeight ![5, 2, -1] = integralWeight ![5, -1, 2] := by
    rw [kostantRep_smul_integralWeight]
    congr 1
    funext a
    fin_cases a <;> decide
  rw [inv_eq_of_mul_eq_one_right kostantRep_two_one_mul_self]
  exact ⟨h, h⟩

/-- **Check (§9.9, duality).** For `GL₃`, `2ρ_nc = (1, 1, -2)`. -/
theorem twoParabolicWeylVector_leviSupport_two :
    twoParabolicWeylVector (rationalRootPairing.{u} 2) (rationalRootBase 2) (leviSupport 2) =
      integralWeight ![1, 1, -2] := by
  rw [twoParabolicWeylVector_leviSupport]
  congr 1
  funext a
  fin_cases a <;> decide

/-- **Check (§9.9, duality).** For `ν = (4, 2, 0)`, `-w₀ ν = (0, -2, -4)`. -/
theorem neg_longestElement_smul_integralWeight_two :
    -(longestElement (rationalRootPairing.{u} 2) (rationalRootBase 2) •
      integralWeight ![4, 2, 0]) = integralWeight ![0, -2, -4] := by
  rw [longestElement_smul_integralWeight, ← map_neg]
  congr 1
  funext a
  fin_cases a <;> decide

/-- **Check (§9.9, duality).** For `GL₃` and `ν = (4, 2, 0)`, `κ_0^∨ = -w₀,M κ_0 - 2ρ_nc` is
`(4, 2, 0) = κ_2(-w₀ ν)`, and `κ_1^∨ = (4, -1, 3) = κ_1(-w₀ ν)`. -/
theorem serreDualWeight_stratumBundleWeight_kostantRep_two :
    serreDualWeight _ (rationalRootBase.{u} 2) (leviSupport 2) (leviLongestElement 2)
        (integralWeight ![-3, -5, 2]) = integralWeight ![4, 2, 0] ∧
      stratumBundleWeight _ (rationalRootBase.{u} 2) (leviLongestElement 2) (kostantRep 2 2)
        (integralWeight ![0, -2, -4]) = integralWeight ![4, 2, 0] ∧
      serreDualWeight _ (rationalRootBase.{u} 2) (leviSupport 2) (leviLongestElement 2)
        (integralWeight ![0, -5, -1]) = integralWeight ![4, -1, 3] ∧
      stratumBundleWeight _ (rationalRootBase.{u} 2) (leviLongestElement 2) (kostantRep 2 1)
        (integralWeight ![0, -2, -4]) = integralWeight ![4, -1, 3] := by
  simp only [serreDualWeight_def, leviLongestElement_smul_integralWeight,
    twoParabolicWeylVector_leviSupport, stratumBundleWeight_kostantRep_integralWeight, ← map_neg,
    ← map_sub]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> funext a <;> fin_cases a <;> decide

/-! ### The checks for `GL₂` -/

/-- **Check (§1.1, `GL₂`).** For an integral weight `κ = (κ₀, κ₁)` of `GL₂` with `k = κ₁ - κ₀ ≥ 2`,
the only compatible stratum is `w_0`, of degree `0`: `κ = κ_0(ν)` for the dominant weight
`ν = (-κ₀ - 1, -κ₁ + 1)`. -/
theorem plusCompatibleStrata_one_of_two_le {x : Fin 2 → ℤ} (hx : 2 ≤ x 1 - x 0) :
    plusCompatibleStrata _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
      (integralWeight x) = {kostantRep 1 0} := by
  have h : integralWeight.{u} x = stratumBundleWeight _ (rationalRootBase 1)
      (leviLongestElement 1) (kostantRep 1 0) (integralWeight ![-x 0 - 1, -x 1 + 1]) := by
    rw [stratumBundleWeight_kostantRep_integralWeight]
    congr 1
    funext a
    fin_cases a <;> simp [Fin.snoc]
  rw [h]
  refine plusCompatibleStrata_stratumBundleWeight_kostantRep 0
    (add_weylVector_mem_openDominantChamber _ _ ?_)
  rw [integralWeight_mem_dominantChamber_iff, Fin.antitone_iff_succ_le]
  intro k
  rw [Subsingleton.elim k 0]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  omega

/-- **Check (§1.1, `GL₂`).** For an integral weight `κ = (κ₀, κ₁)` of `GL₂` with `k = κ₁ - κ₀ ≤ 0`,
the only compatible stratum is `w_1`, of degree `1`: `κ = κ_1(ν)` for the dominant weight
`ν = (-κ₁, -κ₀)`. -/
theorem plusCompatibleStrata_one_of_le_zero {x : Fin 2 → ℤ} (hx : x 1 - x 0 ≤ 0) :
    plusCompatibleStrata _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
      (integralWeight x) = {kostantRep 1 1} := by
  have h : integralWeight.{u} x = stratumBundleWeight _ (rationalRootBase 1)
      (leviLongestElement 1) (kostantRep 1 1) (integralWeight ![-x 1, -x 0]) := by
    rw [stratumBundleWeight_kostantRep_integralWeight]
    congr 1
    funext a
    fin_cases a <;> simp [Fin.snoc]
  rw [h]
  refine plusCompatibleStrata_stratumBundleWeight_kostantRep 1
    (add_weylVector_mem_openDominantChamber _ _ ?_)
  rw [integralWeight_mem_dominantChamber_iff, Fin.antitone_iff_succ_le]
  intro k
  rw [Subsingleton.elim k 0]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  omega

/-- **Check (§1.1, `GL₂`).** The Serre dual of `κ = (κ₀, κ₁)` is `κ^∨ = (-κ₀ - 1, -κ₁ + 1)`, so
that on the modular curve the dual of the weight `k = κ₁ - κ₀` is `2 - k`. -/
theorem serreDualWeight_one (x : Fin 2 → ℤ) :
    serreDualWeight _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
      (integralWeight x) = integralWeight ![-x 0 - 1, -x 1 + 1] := by
  rw [serreDualWeight_def, leviLongestElement_one, one_smul, twoParabolicWeylVector_leviSupport,
    ← map_neg, ← map_sub]
  congr 1
  funext a
  fin_cases a <;> simp

end TauCeti.SplitUnitary
