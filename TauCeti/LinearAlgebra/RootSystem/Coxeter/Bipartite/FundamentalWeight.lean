/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Bipartite.Walk
public import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Coefficients

/-!
# Bipartite Weyl walks on fundamental weights

Let `c` be a two-colouring of the Dynkin diagram of a base `b`, and write `ϖ_i` for the
fundamental weights (the fundamental coweights of the coroot flip `b.flip`). The colour-class
product of colour `x` subtracts `α_i` from `ϖ_i` when `i` has colour `x` and fixes `ϖ_i`
otherwise. Consequently, the Weyl walks `b.weylWalk c x m` move a simple root `α_j` to a
difference of two walk images of `ϖ_j`, and the root form pairs the walk images of simple roots
against fundamental weights symmetrically.

## Main results

* `RootPairing.Base.colorClassProd_smul_fundamentalWeight`: a colour-class product on `ϖ_i`.
* `RootPairing.Base.weylWalk_smul_fundamentalWeight_diff`: a walk image of `α_j` as a difference
  of walk images of `ϖ_j`.
* `RootPairing.Base.rootForm_weylWalk_smul_root_fundamentalWeight`: exchanging the roles of `i`
  and `j` in `(w_m α_j, ϖ_i)`.
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti
open Bool (altBool altBool_succ altBool_zero)

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base)

/-- The colour-class product of colour `x` subtracts `α_i` from the fundamental weight `ϖ_i` when
`i` has colour `x`, and fixes `ϖ_i` otherwise. -/
theorem colorClassProd_smul_fundamentalWeight
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (i : b.support) :
    (weylCoxeterSystem P b).colorClassProd c x •
        b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm i) =
      if c i = x then b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm i) - P.root (i : ι)
      else b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm i) := by
  classical
  rw [RootPairing.colorClassProd_smul P b c x, Finset.sum_eq_single i]
  · rw [b.coroot'_fundamentalCoweightBasis_flip, ite_eq_left rfl]
    split_ifs <;> simp
  · intro j _ hji
    rw [b.coroot'_fundamentalCoweightBasis_flip, ite_eq_right hji, ite_self, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- A walk image of the simple root `α_j` of colour `x` is the difference of two walk images of
the fundamental weight `ϖ_j`. -/
theorem weylWalk_smul_fundamentalWeight_diff
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) {j : b.support} (hj : c j = x)
    (m : ℕ) :
    b.weylWalk c (!x) (m + 1) • b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm j) -
        b.weylWalk c (!x) (m + 3) • b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm j) =
      b.weylWalk c x (m + 2) • P.root (j : ι) := by
  induction m with
  | zero =>
    have h2 : b.weylWalk c (!x) 3 =
        (weylCoxeterSystem P b).colorClassProd c (!x) *
          (weylCoxeterSystem P b).colorClassProd c x := by
      rw [b.weylWalk_succ_succ c (!x) 1, b.weylWalk_succ_succ c (!x) 0]
      simp only [Nat.zero_add, altBool_succ, altBool_zero, Bool.not_not, weylWalk_one, mul_one]
    have hw : b.weylWalk c x 2 = (weylCoxeterSystem P b).colorClassProd c (!x) := by
      simpa only [Nat.zero_add, altBool_succ, altBool_zero, weylWalk_one, mul_one] using
        b.weylWalk_succ_succ c x 0
    rw [weylWalk_one, one_smul, h2, mul_smul, b.colorClassProd_smul_fundamentalWeight c x j,
      ite_eq_left hj, smul_sub, b.colorClassProd_smul_fundamentalWeight c (!x) j,
      ite_eq_right (by simp [hj]), hw, sub_sub_cancel]
  | succ m ih =>
    have halt : altBool x (m + 2) = altBool x m := by
      rw [altBool_succ, altBool_succ, Bool.not_not]
    have hleft1 : b.weylWalk c (!x) (m + 2) =
        (weylCoxeterSystem P b).colorClassProd c (altBool x m) *
          b.weylWalk c (!x) (m + 1) := by
      rw [weylWalk_succ_succ, Bool.altBool_succ_eq_altBool_not, Bool.not_not]
    have hleft2 : b.weylWalk c (!x) (m + 4) =
        (weylCoxeterSystem P b).colorClassProd c (altBool x m) *
          b.weylWalk c (!x) (m + 3) := by
      rw [weylWalk_succ_succ, Bool.altBool_succ_eq_altBool_not, Bool.not_not, halt]
    have hw : b.weylWalk c x (m + 3) =
        (weylCoxeterSystem P b).colorClassProd c (altBool x m) * b.weylWalk c x (m + 2) := by
      rw [← halt]
      exact b.weylWalk_succ_succ c x (m + 1)
    rw [hleft1, hleft2, mul_smul, mul_smul, ← smul_sub, ih, hw, mul_smul]

/-- A Weyl walk whose last step has a colour different from that of `i` fixes `ϖ_i` at that
step. -/
theorem weylWalk_smul_fundamentalWeight_of_ne
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {y : Bool} {i : b.support}
    (hi : c i ≠ y) (k : ℕ) :
    b.weylWalk c (!y) (k + 2) • b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm i) =
      b.weylWalk c y (k + 1) • b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm i) := by
  have hleft : b.weylWalk c (!y) (k + 2) =
      b.weylWalk c y (k + 1) * (weylCoxeterSystem P b).colorClassProd c y := by
    have hk : k + 2 - 1 = k + 1 := by omega
    simpa only [weylWalk_eq_prod, alternatingWordProd_eq_prod, hk, Nat.add_sub_cancel,
      Bool.not_not] using
      alternatingWordProd_succ_left ((weylCoxeterSystem P b).colorClassProd c) y k
  rw [hleft, mul_smul, b.colorClassProd_smul_fundamentalWeight c y i, ite_eq_right hi]

omit [Finite ι] [P.IsReduced] [P.IsRootSystem] in
/-- The root form moves a Weyl group element `g` across its arguments as `g⁻¹`, exchanging them. -/
private lemma rootForm_weylGroup_smul_left [Fintype ι] (g : P.weylGroup) (u v : M) :
    P.RootForm (g • u) v = P.RootForm (g⁻¹ • v) u :=
  (P.toInvariantForm.apply_weylGroup_smul_left g u v).trans (P.rootForm_symmetric.eq _ _)

private lemma rootForm_weylWalk_smul_root_fundamentalWeight_add_two [Fintype ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i j : b.support) (k : ℕ) :
    P.RootForm (b.weylWalk c (c j) (k + 2) • P.root (j : ι))
        (b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm i)) =
      P.RootForm (b.weylWalk c (c i)
          (if c i = altBool (c j) (k + 1) then k + 2 else k + 1) • P.root (i : ι))
        (b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm j)) := by
  classical
  let ω (s : b.support) := b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm s)
  let y := altBool (c j) (k + 1)
  -- Write `w_{k+2} α_j` as a difference of walk images of `ϖ_j`, move the walks across the form,
  -- and recognise the resulting inverse walks as walks starting in the colour `!y`.
  have hleft : P.RootForm (b.weylWalk c (c j) (k + 2) • P.root (j : ι)) (ω i) =
      P.RootForm ((b.weylWalk c (!(c j)) (k + 1))⁻¹ • ω i -
        (b.weylWalk c (!(c j)) (k + 3))⁻¹ • ω i) (ω j) := by
    rw [← b.weylWalk_smul_fundamentalWeight_diff c (c j) rfl k, map_sub, LinearMap.sub_apply,
      rootForm_weylGroup_smul_left (b.weylWalk c (!(c j)) (k + 1)),
      rootForm_weylGroup_smul_left (b.weylWalk c (!(c j)) (k + 3)), map_sub, LinearMap.sub_apply]
  have hinv (n : ℕ) : (b.weylWalk c (!(c j)) (n + 1))⁻¹ =
      b.weylWalk c (!(altBool (c j) (n - 1))) (n + 1) := by
    simpa only [weylWalk_eq_prod, alternatingWordProd_eq_prod, Nat.add_sub_cancel, Bool.not_not]
      using alternatingWordProd_inv ((weylCoxeterSystem P b).colorClassProd c)
        ((weylCoxeterSystem P b).colorClassProd_inv c) (c j) n
  have hsub_eq : (b.weylWalk c (!(c j)) (k + 1))⁻¹ • ω i -
      (b.weylWalk c (!(c j)) (k + 3))⁻¹ • ω i =
      b.weylWalk c (!y) (k + 1) • ω i - b.weylWalk c (!y) (k + 3) • ω i := by
    have hk2 : altBool (c j) (k + 2 - 1) = y := by rw [show k + 2 - 1 = k + 1 by omega]
    rw [hinv (k + 2), hk2]
    congr 1
    cases k with
    | zero => simp
    | succ k =>
      have hk1 : altBool (c j) (k + 1 - 1) = y := by
        rw [Nat.add_sub_cancel]
        simp only [y, altBool_succ, Bool.not_not]
      rw [hinv (k + 1), hk1]
  rw [hsub_eq] at hleft
  rw [hleft]
  rcases Bool.eq_or_eq_not (c i) y with hci | hci
  · rw [ite_eq_left hci, b.weylWalk_smul_fundamentalWeight_diff c y hci k, hci]
  · have hci_ne_y : c i ≠ y := by rw [hci]; simp
    rw [ite_eq_right hci_ne_y, b.weylWalk_smul_fundamentalWeight_of_ne c hci_ne_y (k + 1)]
    cases k with
    | zero =>
      rw [Nat.zero_add, weylWalk_one, one_smul, b.weylWalk_succ_succ c y 0, Nat.zero_add,
        altBool_succ, altBool_zero, weylWalk_one, mul_one, ← hci,
        b.colorClassProd_smul_fundamentalWeight c (c i) i, ite_eq_left rfl, sub_sub_cancel,
        weylWalk_one, one_smul]
    | succ k =>
      have hy : y = !(c i) := by rw [hci, Bool.not_not]
      rw [b.weylWalk_smul_fundamentalWeight_of_ne c hci_ne_y k, hy,
        b.weylWalk_smul_fundamentalWeight_diff c (c i) rfl k]

/-- **Exchanging the roles of `i` and `j`** in the root form of a walk image of `α_j` against
`ϖ_i`: for `m ≥ 1` (excluding `m = 1` with `i`, `j` of different colours),
`(w^{c j}_m α_j, ϖ_i) = (w^{c i}_{m'} α_i, ϖ_j)`, where `m' = m` if the last step of the walk has
the colour of `i` and `m' = m - 1` otherwise. -/
theorem rootForm_weylWalk_smul_root_fundamentalWeight [Fintype ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i j : b.support) {m : ℕ}
    (hm1 : 1 ≤ m) (hnot : ¬ (m = 1 ∧ c i ≠ c j)) :
    let m' := if c i = altBool (c j) (m - 1) then m else m - 1
    1 ≤ m' ∧ m' ≤ m ∧
      P.RootForm (b.weylWalk c (c j) m • P.root (j : ι))
          (b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm i)) =
        P.RootForm (b.weylWalk c (c i) m' • P.root (i : ι))
          (b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm j)) := by
  classical
  intro m'
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hcij : c i = c j := by by_contra hne; exact hnot ⟨rfl, hne⟩
    have hm' : m' = 1 := by simp [m', hcij]
    refine ⟨hm'.ge, hm'.le, ?_⟩
    simp only [hm', weylWalk_one, one_smul]
    apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
    rw [b.two_mul_rootForm_fundamentalWeight j i, b.two_mul_rootForm_fundamentalWeight i j,
      b.rootCoefficients_coe, b.rootCoefficients_coe, Pi.single_apply, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    refine ⟨by simp only [m']; split_ifs <;> omega, by simp only [m']; split_ifs <;> omega, ?_⟩
    exact b.rootForm_weylWalk_smul_root_fundamentalWeight_add_two c i j k

end RootPairing.Base
