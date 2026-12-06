/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic
public import TauCeti.GroupTheory.ZStar.Isolated

/-!
# Examples of isolated involutions and dihedral pairs

Concrete computations and counterexamples illustrating `TauCeti.IsIsolatedInvolution`, Sylow weak
closure, dihedral conjugation identities, quotient descent, overgroup fusion, and product conjugacy:

* `C₂`, `V₄`, `S₃`, `Q₈`, and `r 2 ∈ D₈`: positive instances of `TauCeti.IsIsolatedInvolution`,
  together with the Sylow weak-closure characterization on `S₃` and `Q₈`.
* `sr 0 ∈ D₈`, `A₅`, and `S₄`: non-isolated involutions; in `S₄`, `(0 1)(2 3)` is central in a
  Sylow `2`-subgroup yet not isolated.
* Dihedral identities in `D₈`, `S₃`, `V₄`, and the dihedral subgroup of order `12` in `GL₂(𝔽₃)`.
* Overgroup fusion failure in `S₄`, quotient descent failure when `t ∈ N` in `C₂`, product
  conjugacy failure in `S₄`, and product conjugacy in `S₃ × C₂`.
-/

public section

namespace TauCeti.Examples.IsolatedInvolution

section PositiveAndNegative

/-- In `C₂`, the nonidentity element is an isolated involution. -/
theorem isIsolatedInvolution_c2 :
    IsIsolatedInvolution (Multiplicative.ofAdd (1 : ZMod 2)) :=
  isIsolatedInvolution_of_isMulCommutative (by
    rw [orderOf_eq_two_iff]
    exact ⟨by decide, by decide⟩)

/-- In `S₃`, the transposition `(0 1)` is an isolated involution. -/
theorem isIsolatedInvolution_s3_swap :
    IsIsolatedInvolution (Equiv.swap (0 : Fin 3) 1) where
  orderOf_eq_two := by
    rw [orderOf_eq_two_iff]
    exact ⟨by decide, by decide⟩
  eq_of_commute_conj g hc := by
    rw [Commute, SemiconjBy] at hc
    fin_cases g <;> revert hc <;> decide

/-- In `V₄`, every nontrivial element is an isolated involution. -/
theorem isIsolatedInvolution_v4 {x : ZMod 2 × ZMod 2} (hx : x ≠ 0) :
    IsIsolatedInvolution (Multiplicative.ofAdd x) :=
  isIsolatedInvolution_of_isMulCommutative (by
    rw [orderOf_eq_two_iff]
    refine ⟨by simpa using hx, ?_⟩
    rw [← ofAdd_add]
    congr 1
    fin_cases x <;> decide)

/-- In `Q₈`, the unique central element `a 2` of order `2` is an isolated involution. -/
theorem isIsolatedInvolution_q8 :
    IsIsolatedInvolution (QuaternionGroup.a 2 : QuaternionGroup 2) :=
  isIsolatedInvolution_of_mem_center (quaternionGroup_a_self_mem_center (n := 2)) <| by
    rw [orderOf_eq_two_iff]
    exact ⟨by decide, by decide⟩

/-- In `D₈`, the central rotation `r 2` is an isolated involution. -/
theorem isIsolatedInvolution_d8_r2 :
    IsIsolatedInvolution (DihedralGroup.r (2 : ZMod 4)) :=
  isIsolatedInvolution_of_mem_center (by
    rw [Subgroup.mem_center_iff]
    rintro (i | i)
    · simp [add_comm]
    · simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq]
      fin_cases i <;> decide)
    (by
      rw [orderOf_eq_two_iff]
      exact ⟨by decide, by decide⟩)

/-- In `D₈`, the reflection `sr 0` is not isolated: conjugation by `r 1` sends it to `sr 2`, which
differs from `sr 0` and commutes with it. -/
theorem not_isIsolatedInvolution_d8_sr0 :
    ¬ IsIsolatedInvolution (DihedralGroup.sr (0 : ZMod 4)) := fun ht => by
  have hcomm : Commute (DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 *
      (DihedralGroup.r 1)⁻¹) (DihedralGroup.sr 0) := by
    rw [Commute, SemiconjBy]
    decide
  have hne : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ ≠
      DihedralGroup.sr 0 := by
    decide
  exact hne (ht.eq_of_commute_conj (DihedralGroup.r 1) hcomm)

/-- In `A₅`, `(0 1)(2 3)` is not isolated: conjugation by `(1 2 3)` sends it to `(0 2)(1 3)`, which
differs from it and commutes with it. -/
theorem not_isIsolatedInvolution_a5 :
    ¬ IsIsolatedInvolution (⟨Equiv.swap 0 1 * Equiv.swap 2 3,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 1, by decide, rfl⟩
        ⟨2, 3, by decide, rfl⟩⟩ : alternatingGroup (Fin 5)) := fun ht => by
  let t : alternatingGroup (Fin 5) := ⟨Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 1, by decide, rfl⟩
      ⟨2, 3, by decide, rfl⟩⟩
  let g : alternatingGroup (Fin 5) := ⟨Equiv.swap 1 2 * Equiv.swap 2 3,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 2, by decide, rfl⟩
      ⟨2, 3, by decide, rfl⟩⟩
  have hcomm : Commute (g * t * g⁻¹) t := by
    rw [Commute, SemiconjBy]
    exact Subtype.ext (by decide)
  have hne : g * t * g⁻¹ ≠ t := fun h => absurd (congrArg Subtype.val h) (by decide)
  exact hne (ht.eq_of_commute_conj g hcomm)

end PositiveAndNegative

section SylowAndS4

/-- Sylow weak-closure characterization on `S₃`: `S = ⟨(0 1)⟩` is a Sylow `2`-subgroup in which
`(0 1)` is weakly closed as a singleton. -/
theorem s3_sylow_weak_closure :
    ∃ (S : Sylow 2 (Equiv.Perm (Fin 3))),
      (S : Subgroup (Equiv.Perm (Fin 3))) = Subgroup.zpowers (Equiv.swap 0 1) ∧
      ∀ g : Equiv.Perm (Fin 3), g⁻¹ * Equiv.swap 0 1 * g ∈ S →
        g⁻¹ * Equiv.swap 0 1 * g = Equiv.swap 0 1 := by
  let P : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
  have hP_card : Nat.card P = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_two_iff.mpr ⟨by decide, by decide⟩
  have hP : IsPGroup 2 P := IsPGroup.of_card (by rw [hP_card, pow_one])
  have hnot : ¬ 2 ∣ P.index := by
    have hmul := P.card_mul_index
    rw [hP_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hmul
    simp [Nat.factorial] at hmul
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨hP.toSylow hnot, rfl, fun g hg => ?_⟩
  exact isIsolatedInvolution_s3_swap.eq_of_inv_mul_mem_sylow (S := hP.toSylow hnot)
    (Subgroup.mem_zpowers _) hg

/-- In `Q₈`, the unique central involution `a 2` is weakly closed in the unique Sylow `2`-subgroup
`⊤`. -/
theorem q8_sylow_weak_closure :
    ∃ (S : Sylow 2 (QuaternionGroup 2)),
      (S : Subgroup (QuaternionGroup 2)) = ⊤ ∧
      ∀ g : QuaternionGroup 2, g⁻¹ * (QuaternionGroup.a 2 : QuaternionGroup 2) * g ∈ S →
        g⁻¹ * (QuaternionGroup.a 2 : QuaternionGroup 2) * g = QuaternionGroup.a 2 := by
  have hP_card : Nat.card (⊤ : Subgroup (QuaternionGroup 2)) = 2 ^ 3 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
    decide
  have hP : IsPGroup 2 (⊤ : Subgroup (QuaternionGroup 2)) := IsPGroup.of_card hP_card
  have hnot : ¬ 2 ∣ (⊤ : Subgroup (QuaternionGroup 2)).index := by simp
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨hP.toSylow hnot, rfl, fun g hg => ?_⟩
  exact isIsolatedInvolution_q8.eq_of_inv_mul_mem_sylow (S := hP.toSylow hnot)
    (Subgroup.mem_top _) hg

/-- **Counterexample to "`t ∈ Z(S)` implies isolation"**: in `S₄`, the involution `(0 1)(2 3)`
lies in the center of the Sylow `2`-subgroup `S = ⟨(0 1), (0 2)(1 3)⟩`, yet is not isolated since
`(0 2)(1 3)` is a distinct commuting conjugate. -/
theorem s4_center_sylow_not_isolated :
    let t : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    ∃ S : Sylow 2 (Equiv.Perm (Fin 4)),
      ∃ htS : t ∈ S, (⟨t, htS⟩ : S) ∈ Subgroup.center S ∧ ¬ IsIsolatedInvolution t := by
  intro t
  let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let P : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.closure {a, b}
  have hab_ord : orderOf (a * b) = 4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (x := a * b) (p := 2) (n := 1) (by decide) (by decide)
  have hP_card : Nat.card P = 8 := by
    rw [natCard_closure_pair_of_mul_self (by decide) (by decide) (by decide) (by decide), hab_ord]
  have hP : IsPGroup 2 P := IsPGroup.of_card (by rw [hP_card]; decide : Nat.card P = 2 ^ 3)
  have hnot : ¬ 2 ∣ P.index := by
    have hmul := P.card_mul_index
    rw [hP_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hmul
    simp [Nat.factorial] at hmul
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Sylow 2 (Equiv.Perm (Fin 4)) := hP.toSylow hnot
  have htP : t ∈ P := by
    have ht_eq : (a * b) ^ 2 = t := by decide
    rw [← ht_eq]
    exact pow_mem (mul_mem (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))) 2
  have hSC : P ≤ Subgroup.centralizer {t} := by
    rw [Subgroup.closure_le]
    rintro y (rfl | rfl) <;>
      simp only [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, Commute, SemiconjBy] <;>
      decide
  refine ⟨S, htP, ?_, fun ht => ?_⟩
  · rw [Subgroup.mem_center_iff (G := (S : Subgroup (Equiv.Perm (Fin 4))))]
    rintro ⟨s, hs⟩
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp (hSC hs))
  · exact (by decide : Equiv.swap 1 2 * t * (Equiv.swap 1 2)⁻¹ ≠ t)
      (ht.eq_of_commute_conj (Equiv.swap 1 2) (by rw [Commute, SemiconjBy]; decide))

end SylowAndS4

section DihedralAndGL23

/-- In `D₈`, `a = sr 0` and `b = sr 1` satisfy `orderOf (a * b) = 4`, and conjugation of `a` by
`a * b` yields `a * (a * b) ^ 2 = sr 2` rather than `a * (a * b)`. -/
theorem d8_dihedral_conj :
    let a : DihedralGroup 4 := DihedralGroup.sr 0
    let b : DihedralGroup 4 := DihedralGroup.sr 1
    orderOf (a * b) = 4 ∧
      (a * b) ^ (-1 : ℤ) * a * (a * b) ^ (1 : ℤ) = a * (a * b) ^ (2 : ℤ) ∧
      (a * b) ^ (-1 : ℤ) * a * (a * b) ^ (1 : ℤ) ≠ a * (a * b) := by
  intro a b
  have hord : orderOf (a * b) = 4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (x := a * b) (p := 2) (n := 1) (by decide) (by decide)
  exact ⟨hord, zpow_neg_mul_mul_zpow_of_mul_self (by decide) (by decide) 1, by decide⟩

/-- In `S₃`, `a = (0 1)` and `b = (0 2)` have product of odd order `3` and are conjugate inside
the dihedral subgroup `⟨a, b⟩`. -/
theorem s3_dihedral_conj :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    orderOf (a * b) = 3 ∧
      IsConj (⟨a, Subgroup.subset_closure (by simp)⟩ : Subgroup.closure ({a, b} : Set _))
        ⟨b, Subgroup.subset_closure (by simp)⟩ := by
  intro a b
  have hord : orderOf (a * b) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  exact ⟨hord, isConj_closure_pair_of_odd_orderOf (by decide) (by decide) (by rw [hord]; decide)⟩

/-- In `V₄`, two distinct involutions `a` and `b` have product of order `2 = 2 * 1` (`k = 1` odd),
with `a * (a * b) = b`, yet `a` and `b` are not conjugate. -/
theorem v4_dihedral_odd_k :
    let a : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
    let b : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
    orderOf (a * b) = 2 * 1 ∧ a * (a * b) = b ∧ ¬ IsConj a b := by
  intro a b
  refine ⟨?_, by decide, fun hc => ?_⟩
  · rw [mul_one, orderOf_eq_two_iff]
    exact ⟨by decide, by decide⟩
  · obtain ⟨c, hc⟩ := isConj_iff.mp hc
    rw [mul_comm c a, mul_inv_cancel_right] at hc
    exact absurd hc (by decide)

private def gl23A : GL (Fin 2) (ZMod 3) :=
  ⟨!![(1 : ZMod 3), 0; 0, 2], !![(1 : ZMod 3), 0; 0, 2],
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

private def gl23B : GL (Fin 2) (ZMod 3) :=
  ⟨!![(2 : ZMod 3), 2; 0, 1], !![(2 : ZMod 3), 2; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

private def gl23U : GL (Fin 2) (ZMod 3) :=
  ⟨!![(1 : ZMod 3), 1; 1, 0], !![(0 : ZMod 3), 1; 1, 2],
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

private lemma gl23_ext {x y : GL (Fin 2) (ZMod 3)}
    (h : ∀ i j, (x : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j =
      (y : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j) : x = y :=
  Matrix.GeneralLinearGroup.ext h

private lemma gl23_entry_ne {x y : GL (Fin 2) (ZMod 3)} (i j : Fin 2)
    (h : (x : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j ≠
      (y : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j) : x ≠ y :=
  fun he => h (congrArg (fun z : GL (Fin 2) (ZMod 3) =>
    (z : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j) he)

/-- In `GL₂(𝔽₃)`, there exist conjugate involutions `a` and `b` whose product has order `6` and
which generate a dihedral subgroup of order `12`, while `a * (a * b) ^ 3` commutes with `a` and is
distinct from `a`, so `a` is not isolated. -/
theorem gl23_dihedral_nonisolated :
    ∃ a b : GL (Fin 2) (ZMod 3),
      orderOf (a * b) = 6 ∧
      IsConj a b ∧
      a * (a * b) ^ 3 ≠ a ∧
      Commute (a * (a * b) ^ 3) a ∧
      ¬ IsIsolatedInvolution a ∧
      Nonempty (DihedralGroup 6 ≃* Subgroup.closure ({a, b} : Set (GL (Fin 2) (ZMod 3)))) ∧
      Nat.card (Subgroup.closure ({a, b} : Set (GL (Fin 2) (ZMod 3)))) = 12 := by
  have ha2 : gl23A * gl23A = 1 := gl23_ext fun i j => by fin_cases i <;> fin_cases j <;> decide
  have hb2 : gl23B * gl23B = 1 := gl23_ext fun i j => by fin_cases i <;> fin_cases j <;> decide
  have ha1 : gl23A ≠ 1 := gl23_entry_ne 1 1 (by decide)
  have hb1 : gl23B ≠ 1 := gl23_entry_ne 0 0 (by decide)
  have h6 : (gl23A * gl23B) ^ 6 = 1 :=
    gl23_ext fun i j => by fin_cases i <;> fin_cases j <;> decide
  have hord : orderOf (gl23A * gl23B) = 6 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨h6, fun m hm0 hm6 => ?_⟩
    have hm5 : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hm5 with rfl | rfl | rfl | rfl | rfl
    · exact gl23_entry_ne 0 0 (by decide)
    · exact gl23_entry_ne 0 1 (by decide)
    · exact gl23_entry_ne 0 0 (by decide)
    · exact gl23_entry_ne 0 1 (by decide)
    · exact gl23_entry_ne 0 0 (by decide)
  have hconj : IsConj gl23A gl23B :=
    isConj_iff.mpr ⟨gl23U, gl23_ext fun i j => by fin_cases i <;> fin_cases j <;> decide⟩
  have hne_neg : gl23A * (gl23A * gl23B) ^ 3 ≠ gl23A := gl23_entry_ne 0 0 (by decide)
  have hcomm_neg : Commute (gl23A * (gl23A * gl23B) ^ 3) gl23A := by
    rw [Commute, SemiconjBy]
    exact gl23_ext fun i j => by fin_cases i <;> fin_cases j <;> decide
  have hnot : ¬ IsIsolatedInvolution gl23A :=
    not_isIsolatedInvolution_of_isConj_of_orderOf_mul_eq_two_mul_odd (r := 1) hconj hord
  have hequiv := nonempty_closure_pair_mulEquiv_dihedralGroup ha2 hb2 ha1 hb1
  have hcard : Nat.card (Subgroup.closure ({gl23A, gl23B} : Set (GL (Fin 2) (ZMod 3)))) = 12 := by
    rw [natCard_closure_pair_of_mul_self ha2 hb2 ha1 hb1, hord]
  exact ⟨gl23A, gl23B, hord, hconj, hne_neg, hcomm_neg, hnot, hord ▸ hequiv, hcard⟩

end DihedralAndGL23

section TransportAndDescent

/-- **Overgroup fusion fails without isolation**: in `S₄`, `t = (0 1)` and `x = (2 3)` are
`S₄`-conjugate and both lie in `H = ⟨(0 1), (2 3)⟩`, yet they are not `H`-conjugate. -/
theorem s4_overgroup_fusion_failure :
    let t : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let x : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let H := Subgroup.closure ({t, x} : Set (Equiv.Perm (Fin 4)))
    IsConj t x ∧
      ¬ IsConj (⟨t, Subgroup.subset_closure (by simp)⟩ : H)
        ⟨x, Subgroup.subset_closure (by simp)⟩ := by
  intro t x H
  refine ⟨isConj_iff.mpr ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide⟩, fun hc => ?_⟩
  obtain ⟨c, hceq⟩ := isConj_iff.mp hc
  have hHcomm : IsMulCommutative H := Subgroup.isMulCommutative_closure (by
    rintro y (rfl | rfl) z (rfl | rfl) _
    · exact Commute.refl _
    · rw [Commute, SemiconjBy]; decide
    · rw [Commute, SemiconjBy]; decide
    · exact Commute.refl _)
  have htx : (⟨t, Subgroup.subset_closure (by simp)⟩ : H) =
      ⟨x, Subgroup.subset_closure (by simp)⟩ := by
    have hcomm := hHcomm.is_comm.comm c ⟨t, Subgroup.subset_closure (by simp)⟩
    rwa [hcomm, mul_assoc, mul_inv_cancel, mul_one] at hceq
  exact (by decide : t ≠ x) (congrArg Subtype.val htx)

/-- **Quotient descent requires `t ∉ N`**: in `C₂`, `t = ofAdd 1` is isolated, but its image in
`C₂ ⧸ ⊤` is trivial and hence not isolated. -/
theorem c2_quotient_descent_needs_notMem :
    let t : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    IsIsolatedInvolution t ∧
      ¬ IsIsolatedInvolution (QuotientGroup.mk' (⊤ : Subgroup (Multiplicative (ZMod 2))) t) :=
  ⟨isIsolatedInvolution_c2, fun hq => by
    have h1 : QuotientGroup.mk' (⊤ : Subgroup (Multiplicative (ZMod 2)))
        (Multiplicative.ofAdd 1) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_top _)
    exact hq.ne_one h1⟩

/-- **Product conjugacy fails without isolation**: in `S₄`, for `t = (0 1)`, `a = (2 3)`, and
`b = (0 1)`, both `a` and `b` lie in `C_{S₄}(t)` and are conjugate, yet `t * a` and `t * b = 1` are
not conjugate. -/
theorem s4_product_conj_failure :
    let t : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let a : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let b : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    a ∈ Subgroup.centralizer {t} ∧ b ∈ Subgroup.centralizer {t} ∧
      IsConj a b ∧ ¬ IsConj (t * a) (t * b) := by
  intro t a b
  refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr (by rw [Commute, SemiconjBy]; decide),
    Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _),
    isConj_iff.mpr ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide⟩, fun h => ?_⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have h1 : t * b = 1 := by decide
  have hne : t * a ≠ 1 := by decide
  rw [h1] at hg
  exact hne (by simpa [mul_assoc] using congrArg (fun z => g⁻¹ * z * g) hg)

/-- **Product conjugacy witness**: in `S₃ × C₂`, `t = (1, ofAdd 1)` is central (hence isolated),
and for `a = ((0 1), 1)` and `b = ((0 2), 1)`, the products `t * a` and `t * b` are conjugate. -/
theorem s3_prod_c2_product_conj :
    let t : Equiv.Perm (Fin 3) × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
    let a : Equiv.Perm (Fin 3) × Multiplicative (ZMod 2) := (Equiv.swap 0 1, 1)
    let b : Equiv.Perm (Fin 3) × Multiplicative (ZMod 2) := (Equiv.swap 0 2, 1)
    IsIsolatedInvolution t ∧ IsConj (t * a) (t * b) := by
  intro t a b
  have ht : IsIsolatedInvolution t := isIsolatedInvolution_of_mem_center
    (by
      rw [Subgroup.mem_center_iff]
      rintro ⟨g₁, g₂⟩
      ext <;> simp [t, mul_comm])
    (by
      rw [orderOf_eq_two_iff]
      exact ⟨by decide, by decide⟩)
  refine ⟨ht, ht.isConj_mul_of_mem_centralizer isMulTorsion_of_finite ?_ ?_ ?_⟩
  · exact Subgroup.mem_centralizer_singleton_iff.mpr (by ext <;> simp [t, a])
  · exact Subgroup.mem_centralizer_singleton_iff.mpr (by ext <;> simp [t, b])
  · exact isConj_iff.mpr ⟨(Equiv.swap 1 2, 1), by decide⟩

end TransportAndDescent

end TauCeti.Examples.IsolatedInvolution
