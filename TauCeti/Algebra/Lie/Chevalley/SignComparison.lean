/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Transport
public import TauCeti.LinearAlgebra.RootSystem.ExtraspecialPair

import TauCeti.LinearAlgebra.RootSystem.Base.Integral
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# Comparison of Chevalley constants up to signs

Let `P` be a finite integral root datum. A table `c : P.ChevalleyConstants` is determined by the
signs of its entries on the extraspecial pairs of positive roots, and any two tables differ by a
sign twist `RootPairing.ChevalleyConstants.twist`. For a base of `P`, the values of the twisting
signs on the simple roots can be prescribed, and they determine all the other signs. So the integral
Lie algebra `RootPairing.ChevalleyLieAlgebra` does not depend on the table, up to an isomorphism
that is the identity on the cocharacter lattice `Y` and multiplies each root vector by a sign.

The datum need not be irreducible, and the coroots need not span `Y`.

## Main results

* `RootPairing.ChevalleyConstants.ext_of_forall_exists_root_eq_add`: two tables are equal if every
  positive root that is not simple is a sum of two positive roots on which they agree.
* `RootPairing.ChevalleyConstants.ext_of_isExtraspecialPair`: two tables that agree on the
  extraspecial pairs are equal.
* `RootPairing.ChevalleyConstants.twist_eq_twist_iff`: equality of two sign twists of a table.
* `RootPairing.ChevalleyConstants.existsUnique_eq_twist`: two tables differ by a unique sign twist
  with prescribed values on the simple roots.
* `RootPairing.ChevalleyLieAlgebra.exists_eq_twist_iff_exists_lieEquiv`: sign twists are the same as
  isomorphisms that fix `Y` and multiply the root vectors by signs.
* `RootPairing.ChevalleyLieAlgebra.exists_lieEquiv`: the Lie algebras of two tables are isomorphic
  in this way.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §4.2.
* C. Chevalley, *Sur certains groupes simples*, Tohoku Math. J. (2) **7** (1955), 14--66.
-/

public section

open Module Set

namespace RootPairing

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}

namespace ChevalleyConstants

/-! ### Tables that agree on one decomposition of each positive root -/

section Ext

variable {c₁ c₂ : P.ChevalleyConstants} {i j k : ι}

private theorem structConst_eq_swap (h : c₁.structConst i j = c₂.structConst i j) :
    c₁.structConst j i = c₂.structConst j i := by
  rw [c₁.structConst_swap i j, c₂.structConst_swap i j, h]

private theorem structConst_eq_of_reflectionPerm
    (h : c₁.structConst (P.reflectionPerm i i) (P.reflectionPerm j j) =
      c₂.structConst (P.reflectionPerm i i) (P.reflectionPerm j j)) :
    c₁.structConst i j = c₂.structConst i j := by
  simpa only [structConst_reflectionPerm, neg_inj] using h

/-- For three roots with sum zero, agreement on one pair gives agreement on the next pair. -/
private theorem structConst_eq_of_add_add_eq_zero (h0 : P.root i + P.root j + P.root k = 0)
    (h : c₁.structConst i j = c₂.structConst i j) :
    c₁.structConst j k = c₂.structConst j k := by
  have := c₁.isReduced
  have := P.flip_isReduced
  have hk : P.root (P.reflectionPerm k k) = P.root i + P.root j :=
    root_reflectionPerm_self_eq_add_of_add_add_eq_zero (by rw [← h0]; abel)
  have hij : i ≠ j := TauCeti.ne_of_root_eq_add hk
  have hneg : P.coroot i ≠ -P.coroot j := fun h' ↦ P.ne_zero (P.reflectionPerm k k) <| by
    rw [hk, P.root_eq_neg_iff.mpr (P.coroot_eq_neg_iff.mp h'), neg_add_cancel]
  have hli : LinearIndependent ℤ ![P.coroot i, P.coroot j] :=
    (IsReduced.linearIndependent_iff (P := P.flip)).mpr ⟨hij, hneg⟩
  have e₁ := c₁.coroot_jacobi h0
  have e₂ := c₂.coroot_jacobi h0
  refine sub_eq_zero.mp (LinearIndependent.pair_iff.mp hli
    (c₁.structConst j k - c₂.structConst j k) (c₁.structConst k i - c₂.structConst k i) ?_).1
  rw [← sub_self (0 : Y)]
  nth_rw 1 [← e₁]
  rw [← e₂, h]
  module

/-- If two tables agree on the positive pairs whose sum has height less than `n`, then they agree on
all pairs of roots of absolute height less than `n` whose sum is such a root. -/
private theorem structConst_eq_of_natAbs_height_lt (b : P.Base) {n : ℕ}
    (hpos : ∀ i j k, b.IsPos i → b.IsPos j → P.root k = P.root i + P.root j →
      (b.height k).natAbs < n → c₁.structConst i j = c₂.structConst i j)
    (hi : (b.height i).natAbs < n) (hj : (b.height j).natAbs < n) (hk : (b.height k).natAbs < n)
    (h : P.root k = P.root i + P.root j) : c₁.structConst i j = c₂.structConst i j := by
  have hneg (a : ι) : (b.height (P.reflectionPerm a a)).natAbs = (b.height a).natAbs := by
    have := b.height_reflectionPerm_self a
    rw [indexNeg_neg] at this
    rw [this, Int.natAbs_neg]
  -- The case of a positive and a negative root, with a sum of either sign.
  have mixed {i j : ι} (hi : (b.height i).natAbs < n) (hj : (b.height j).natAbs < n)
      (h : P.root k = P.root i + P.root j) (hip : b.IsPos i)
      (hjn : b.IsPos (P.reflectionPerm j j)) : c₁.structConst i j = c₂.structConst i j := by
    rcases Base.IsPos.or_neg b k with hkp | hkn
    · have h' := hpos k _ i hkp hjn (by simp [h]) hi
      exact structConst_eq_swap <| structConst_eq_of_reflectionPerm <|
        structConst_eq_of_add_add_eq_zero (i := k) (by simp [h]) h'
    · rw [indexNeg_neg] at hkn
      have h' := hpos i _ (P.reflectionPerm j j) hip hkn
        (by simp [P.root_reflectionPerm_self, h]) (by rwa [hneg])
      have h'' := structConst_eq_of_add_add_eq_zero (k := j)
        (by simp [P.root_reflectionPerm_self, h]) h'
      exact structConst_eq_swap <|
        structConst_eq_of_add_add_eq_zero (by simp [P.root_reflectionPerm_self, h]) h''
  rcases Base.IsPos.or_neg b i with hip | hin <;> rcases Base.IsPos.or_neg b j with hjp | hjn
  · exact hpos i j k hip hjp h hk
  · exact mixed hi hj h hip hjn
  · exact structConst_eq_swap (mixed hj hi (by rw [h, add_comm]) hjp hin)
  · exact structConst_eq_of_reflectionPerm <| hpos _ _ _ hin hjn
      (root_reflectionPerm_self_eq_add_of_root_eq_add h) (by rwa [hneg])

/-- The induction step: agreement below the height of a positive root `αₖ = αᵢ + αⱼ = αᵣ + αₛ`
and on `(r, s)` gives agreement on `(i, j)`. -/
private theorem structConst_eq_of_root_add_eq (b : P.Base) {r s : ι}
    (hlow : ∀ i j m, b.IsPos i → b.IsPos j → P.root m = P.root i + P.root j →
      (b.height m).natAbs < (b.height k).natAbs → c₁.structConst i j = c₂.structConst i j)
    (hi : b.IsPos i) (hj : b.IsPos j) (hr : b.IsPos r) (hs : b.IsPos s)
    (hij : P.root k = P.root i + P.root j) (hrs : P.root k = P.root r + P.root s)
    (h : c₁.structConst r s = c₂.structConst r s) :
    c₁.structConst i j = c₂.structConst i j := by
  have hijht := b.height_add hij
  have hrsht := b.height_add hrs
  have hneg := b.height_reflectionPerm_self i
  rw [indexNeg_neg] at hneg
  rw [Base.isPos_iff] at hi hj hr hs
  let i' := P.reflectionPerm i i
  -- In the Jacobi identity of `αᵣ, αₛ, -αᵢ` at `αⱼ`, two terms only involve smaller heights.
  have e₁ := c₁.root_jacobi r s i' j
  have e₂ := c₂.root_jacobi r s i' j
  have t₁ : P.tripleRootCoeff c₁.structConst r s i' j =
      P.tripleRootCoeff c₂.structConst r s i' j := P.tripleRootCoeff_congr fun m hm hjm ↦ by
    have := b.height_add hm
    exact ⟨structConst_eq_of_natAbs_height_lt b hlow (by lia) (by lia) (by lia) hm,
      structConst_eq_of_natAbs_height_lt b hlow (by lia) (by lia) (by lia) hjm⟩
  have t₂ : P.tripleRootCoeff c₁.structConst s i' r j =
      P.tripleRootCoeff c₂.structConst s i' r j := P.tripleRootCoeff_congr fun m hm hjm ↦ by
    have := b.height_add hm
    exact ⟨structConst_eq_of_natAbs_height_lt b hlow (by lia) (by lia) (by lia) hm,
      structConst_eq_of_natAbs_height_lt b hlow (by lia) (by lia) (by lia) hjm⟩
  have hjk : P.root j = P.root i' + P.root k := by simp [i', hij]
  rw [t₁, t₂, P.tripleRootCoeff_of_root_eq_add _ hrs, ite_eq_left hjk] at e₁
  rw [P.tripleRootCoeff_of_root_eq_add _ hrs, ite_eq_left hjk, ← h] at e₂
  have hk : c₁.structConst i' k = c₂.structConst i' k :=
    mul_right_cancel₀ (c₁.structConst_ne_zero hrs) (by linear_combination e₁ - e₂)
  -- Pass from `(-αᵢ, αₖ)` to `(αₖ, -αⱼ)`, `(-αⱼ, -αᵢ)` and then `(αⱼ, αᵢ)`.
  have hk' := structConst_eq_of_add_add_eq_zero (k := P.reflectionPerm j j) (by simp [i', hij]) hk
  exact structConst_eq_swap <| structConst_eq_of_reflectionPerm <|
    structConst_eq_of_add_add_eq_zero (by simp [hij]) hk'

/-- **Chevalley constants are determined by one decomposition of each positive root.** Two tables
are equal if every positive root that is not simple is a sum of two positive roots on which they
agree. -/
theorem ext_of_forall_exists_root_eq_add (b : P.Base)
    (h : ∀ k, b.IsPos k → k ∉ b.support → ∃ i j, b.IsPos i ∧ b.IsPos j ∧
      P.root k = P.root i + P.root j ∧ c₁.structConst i j = c₂.structConst i j) : c₁ = c₂ := by
  have hpos (n : ℕ) : ∀ i j k, b.IsPos i → b.IsPos j → P.root k = P.root i + P.root j →
      (b.height k).natAbs < n → c₁.structConst i j = c₂.structConst i j := by
    induction n with
    | zero => exact fun _ _ _ _ _ _ hn ↦ absurd hn (Nat.not_lt_zero _)
    | succ n ih =>
      intro i j k hi hj hk hn
      obtain ⟨r, s, hr, hs, hrs, heq⟩ :=
        h k (hi.add hj hk) fun hmem ↦ TauCeti.root_ne_add_of_mem_support hmem hi hj hk
      exact structConst_eq_of_root_add_eq b
        (fun a a' m ha ha' hm hlt ↦ ih a a' m ha ha' hm (by lia)) hi hj hr hs hk hrs heq
  refine ext_of_mem_range fun i j ⟨k, hk⟩ ↦ structConst_eq_of_natAbs_height_lt b
    (n := (b.height i).natAbs + (b.height j).natAbs + (b.height k).natAbs + 1)
    (hpos _) (by lia) (by lia) (by lia) hk

/-- **Chevalley constants are determined by the extraspecial pairs**, for every linear order on the
root indices. -/
theorem ext_of_isExtraspecialPair [LinearOrder ι] (b : P.Base)
    (h : ∀ i j, TauCeti.IsExtraspecialPair P b i j → c₁.structConst i j = c₂.structConst i j) :
    c₁ = c₂ := by
  have := c₁.isReduced
  refine ext_of_forall_exists_root_eq_add b fun k hk hk' ↦ ?_
  obtain ⟨⟨i, j⟩, ⟨hij, hsum⟩, -⟩ := TauCeti.existsUnique_isExtraspecialPair hk hk'
  exact ⟨i, j, hij.isPos_left, hij.isPos_right, hsum, h i j hij⟩

end Ext

/-! ### Sign twists -/

section Twist

variable (c c' : P.ChevalleyConstants)

/-- **Equality of two sign twists.** The twists of a table by `s` and `s'` are equal exactly when
`s * s'` is multiplicative on each root that is a sum of two roots. -/
theorem twist_eq_twist_iff {s s' : ι → ℤˣ} (hs : ∀ i, s (P.reflectionPerm i i) = s i)
    (hs' : ∀ i, s' (P.reflectionPerm i i) = s' i) :
    c.twist s hs = c.twist s' hs' ↔ ∀ i j k, P.root k = P.root i + P.root j →
      (s * s') k = (s * s') i * (s * s') j := by
  have key (i j k : ι) (hk : P.root k = P.root i + P.root j) :
      (c.twist s hs).structConst i j = (c.twist s' hs').structConst i j ↔
        (s * s') k = (s * s') i * (s * s') j := by
    rw [twist_structConst_of_root_eq_add c s hs hk, twist_structConst_of_root_eq_add c s' hs' hk,
      mul_left_inj' (c.structConst_ne_zero hk), Units.val_inj]
    simp only [Pi.mul_apply]
    generalize s i = a, s j = b, s k = d, s' i = a', s' j = b', s' k = d'
    revert a b d a' b' d'
    decide
  exact ⟨fun h i j k hk ↦ (key i j k hk).mp (by rw [h]),
    fun h ↦ ext_of_mem_range fun i j ⟨k, hk⟩ ↦ (key i j k hk).mpr (h i j k hk)⟩

omit [Finite ι] in
/-- Signs on the simple roots extend along a chosen decomposition `(L k, R k)` of each other
positive root `k`, with prescribed correction `t k`, to opposition-invariant signs on all roots. -/
private theorem exists_signs (b : P.Base) (ε : b.support → ℤˣ) {L R : ι → ι} (t : ι → ℤˣ)
    (hL : ∀ k, b.IsPos k → k ∉ b.support → b.IsPos (L k))
    (hR : ∀ k, b.IsPos k → k ∉ b.support → b.IsPos (R k))
    (hLR : ∀ k, b.IsPos k → k ∉ b.support → P.root k = P.root (L k) + P.root (R k)) :
    ∃ s : ι → ℤˣ, (∀ i : b.support, s i = ε i) ∧ (∀ i, s (P.reflectionPerm i i) = s i) ∧
      ∀ k, b.IsPos k → k ∉ b.support → s k = s (L k) * s (R k) * t k := by
  classical
  have hlt (k : ι) (h : b.IsPos k ∧ k ∉ b.support) :
      (b.height (L k)).natAbs < (b.height k).natAbs ∧
        (b.height (R k)).natAbs < (b.height k).natAbs := by
    have h₁ := hL k h.1 h.2
    have h₂ := hR k h.1 h.2
    have h₃ := b.height_add (hLR k h.1 h.2)
    rw [Base.isPos_iff] at h₁ h₂
    lia
  let s₀ : ι → ℤˣ := (measure fun k ↦ (b.height k).natAbs).wf.fix fun k rec ↦
    if h : b.IsPos k ∧ k ∉ b.support then rec (L k) (hlt k h).1 * rec (R k) (hlt k h).2 * t k
    else if h : k ∈ b.support then ε ⟨k, h⟩ else 1
  have hs₀ (k : ι) : s₀ k = if b.IsPos k ∧ k ∉ b.support then s₀ (L k) * s₀ (R k) * t k
      else if h : k ∈ b.support then ε ⟨k, h⟩ else 1 := by
    simp only [s₀]
    rw [WellFounded.fix_eq]
    split_ifs <;> rfl
  have hneg (i : ι) : b.IsPos (P.reflectionPerm i i) ↔ ¬ b.IsPos i := by
    simpa only [indexNeg_neg] using Base.IsPos.neg_iff_not b i
  refine ⟨fun i ↦ if b.IsPos i then s₀ i else s₀ (P.reflectionPerm i i), fun i ↦ ?_, fun i ↦ ?_,
    fun k hk hk' ↦ ?_⟩
  · simp [Base.isPos_of_mem_support i.property, hs₀ i]
  · have hinv : P.reflectionPerm (P.reflectionPerm i i) (P.reflectionPerm i i) = i :=
      TauCeti.reflectionPerm_self_involutive P i
    by_cases hi : b.IsPos i <;> simp only
      [hneg, hi, hinv, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
  · simp [hk, hL k hk hk', hR k hk hk', hs₀ k, hk']

/-- Two opposition-invariant sign functions with equal twists and equal values on the simple roots
are equal. -/
theorem eq_of_twist_eq_twist (b : P.Base) {s s' : ι → ℤˣ}
    (hs : ∀ i, s (P.reflectionPerm i i) = s i) (hs' : ∀ i, s' (P.reflectionPerm i i) = s' i)
    (h : c.twist s hs = c.twist s' hs') (hb : ∀ i ∈ b.support, s i = s' i) : s = s' := by
  have hmul := (c.twist_eq_twist_iff hs hs').mp h
  have hiff (i : ι) : (s * s') i = 1 ↔ s i = s' i := by
    rw [Pi.mul_apply, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self]
  refine funext fun i ↦ (hiff i).mp ?_
  induction i using b.induction_add with
  | h₀ i hi => rwa [Pi.mul_apply, hs, hs']
  | h₁ i hi => exact (hiff i).mpr (hb i hi)
  | h₂ i j k hk hi hj => rw [hmul i j k hk, hi, (hiff j).mpr (hb j hj), one_mul]

/-- **Two tables of Chevalley constants differ by a unique sign twist with prescribed values on the
simple roots.** -/
theorem existsUnique_eq_twist (b : P.Base) (ε : b.support → ℤˣ) :
    ∃! s : ι → ℤˣ, (∀ i : b.support, s i = ε i) ∧ ∃ hs, c' = c.twist s hs := by
  have hdec (k : ι) : ∃ i j, b.IsPos k → k ∉ b.support →
      b.IsPos i ∧ b.IsPos j ∧ P.root k = P.root i + P.root j := by
    by_cases h : b.IsPos k ∧ k ∉ b.support
    · obtain ⟨j, hj, i, hi, hk⟩ := TauCeti.exists_isPos_root_eq_add_of_notMem_support h.1 h.2
      exact ⟨i, j, fun _ _ ↦ ⟨hi, Base.isPos_of_mem_support hj, hk⟩⟩
    · exact ⟨k, k, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ h⟩
  choose L R hLR using hdec
  have hsign (k : ι) : ∃ t : ℤˣ, b.IsPos k → k ∉ b.support →
      c.structConst (L k) (R k) * t = c'.structConst (L k) (R k) := by
    by_cases h : b.IsPos k ∧ k ∉ b.support
    · have hk := (hLR k h.1 h.2).2.2
      obtain ⟨t, ht⟩ := Int.associated_iff_natAbs.mpr
        ((c.natAbs_structConst hk).trans (c'.natAbs_structConst hk).symm)
      exact ⟨t, fun _ _ ↦ ht⟩
    · exact ⟨1, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ h⟩
  choose t ht using hsign
  obtain ⟨s, hε, hs, hrec⟩ := exists_signs b ε t (fun k h h' ↦ (hLR k h h').1)
    (fun k h h' ↦ (hLR k h h').2.1) (fun k h h' ↦ (hLR k h h').2.2)
  have h : c' = c.twist s hs := by
    refine ext_of_forall_exists_root_eq_add b fun k hk hk' ↦ ?_
    obtain ⟨hL, hR, hsum⟩ := hLR k hk hk'
    refine ⟨L k, R k, hL, hR, hsum, ?_⟩
    have hu : s (L k) * s (R k) * s k = t k := by
      rw [hrec k hk hk', ← mul_assoc, Int.units_mul_self, one_mul]
    rw [c.twist_structConst_of_root_eq_add s hs hsum, hu, mul_comm, ht k hk hk']
  exact ⟨s, ⟨hε, hs, h⟩, fun s' ⟨hε', hs', h'⟩ ↦ c.eq_of_twist_eq_twist b hs' hs
    (h'.symm.trans h) fun i hi ↦ (hε' ⟨i, hi⟩).trans (hε ⟨i, hi⟩).symm⟩

/-- **Two tables of Chevalley constants on one root datum differ by a sign twist.** -/
theorem exists_eq_twist [Module.Finite ℤ Y] : ∃ (s : ι → ℤˣ) (hs : _), c' = c.twist s hs := by
  have := c.isReduced
  obtain ⟨b⟩ := P.nonempty_base_int
  obtain ⟨s, ⟨-, hs⟩, -⟩ := c.existsUnique_eq_twist c' b 1
  exact ⟨s, hs⟩

end Twist

end ChevalleyConstants

/-! ### Comparison of the Lie algebras -/

namespace ChevalleyLieAlgebra

variable (c c' : P.ChevalleyConstants)

/-- **Sign twists are the isomorphisms that fix `Y` and multiply the root vectors by signs.** -/
theorem exists_eq_twist_iff_exists_lieEquiv (s : ι → ℤˣ) :
    (∃ hs, c' = c.twist s hs) ↔ ∃ e : ChevalleyLieAlgebra c ≃ₗ⁅ℤ⁆ ChevalleyLieAlgebra c',
      (∀ y, e (cartan c y) = cartan c' y) ∧ ∀ i, e (root c i) = (s i : ℤ) • root c' i := by
  constructor
  · rintro ⟨hs, rfl⟩
    exact ⟨(twistLieEquiv c s hs).symm, by simp, by simp⟩
  · rintro ⟨e, hy, hr⟩
    have hs (i : ι) : s (P.reflectionPerm i i) = s i := by
      have h := congrArg e (root_lie_root_reflectionPerm c i)
      rw [LieEquiv.map_lie, hr, hr, hy, smul_lie, lie_smul, root_lie_root_reflectionPerm,
        smul_smul, ← map_smul, (cartan_injective c').eq_iff] at h
      have h2 := congrArg (P.toLinearMap (P.root i)) h
      rw [map_smul, root_coroot_eq_pairing, pairing_same, smul_eq_mul] at h2
      have h1 : s i * s (P.reflectionPerm i i) = 1 := Units.ext (by push_cast; lia)
      rw [← mul_right_inj (s i), h1, Int.units_mul_self]
    refine ⟨hs, ChevalleyConstants.ext_of_mem_range fun i j ⟨k, hk⟩ ↦ ?_⟩
    have h := congrArg e (root_lie_root_of_root_eq_add c hk)
    rw [LieEquiv.map_lie, map_smul, hr, hr, hr, smul_lie, lie_smul,
      root_lie_root_of_root_eq_add c' hk, smul_smul, smul_smul, smul_smul] at h
    have h' := congrArg (fun x ↦ (equivProd c' x).2 k) h
    simp only [map_smul, equivProd_root, Prod.smul_snd, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at h'
    rw [c.twist_structConst_of_root_eq_add s hs hk]
    have hi := Int.units_coe_mul_self (s i)
    have hj := Int.units_coe_mul_self (s j)
    push_cast
    linear_combination (s i * s j : ℤ) * h' - (c'.structConst i j * s j * s j : ℤ) * hi -
      c'.structConst i j * hj

/-- **The integral Chevalley Lie algebra is independent of the choice of the constants**, up to an
isomorphism that is the identity on `Y` and sends each root vector to itself up to a sign. The signs
on the simple roots can be prescribed, and they determine the other signs. -/
theorem existsUnique_exists_lieEquiv (b : P.Base) (ε : b.support → ℤˣ) :
    ∃! s : ι → ℤˣ, (∀ i : b.support, s i = ε i) ∧
      ∃ e : ChevalleyLieAlgebra c ≃ₗ⁅ℤ⁆ ChevalleyLieAlgebra c',
        (∀ y, e (cartan c y) = cartan c' y) ∧ ∀ i, e (root c i) = (s i : ℤ) • root c' i := by
  simpa only [exists_eq_twist_iff_exists_lieEquiv] using c.existsUnique_eq_twist c' b ε

/-- The integral Chevalley Lie algebras of two tables of Chevalley constants are isomorphic by a map
that is the identity on `Y` and sends each root vector to itself up to an opposition-invariant
sign. -/
theorem exists_lieEquiv [Module.Finite ℤ Y] :
    ∃ (s : ι → ℤˣ) (e : ChevalleyLieAlgebra c ≃ₗ⁅ℤ⁆ ChevalleyLieAlgebra c'),
      (∀ i, s (P.reflectionPerm i i) = s i) ∧ (∀ y, e (cartan c y) = cartan c' y) ∧
        ∀ i, e (root c i) = (s i : ℤ) • root c' i := by
  obtain ⟨s, hs, h⟩ := c.exists_eq_twist c'
  obtain ⟨e, he⟩ := (exists_eq_twist_iff_exists_lieEquiv c c' s).mp ⟨hs, h⟩
  exact ⟨s, e, hs, he⟩

end ChevalleyLieAlgebra

end RootPairing
