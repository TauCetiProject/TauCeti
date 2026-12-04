/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
public import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Cycle types of affine permutations

An element `g = (b, a)` of the affine group `AffineGroup F` of a division ring `F` acts on `F` by
`x ↦ b + a x`. This file computes the cycle type of the permutation of `F` it induces.

* If the linear part `a` is not `1`, then `g` has exactly one fixed point, `(1 - a)⁻¹ b`, and
  every other point lies on a cycle of length `orderOf a`. More generally, whenever `g` fixes a
  point `c`, every other point has period `orderOf a` under `g`, because
  `g • x - c = a (x - c)`.
* If `a = 1` and `g ≠ 1`, then over a ring of prime cardinality `g` is a single cycle through all
  of `F`. The identity fixes every point.

For the prime field `𝔽_q` this gives the three possible full cycle types `(1, …, 1)`, `(q)` and
`(1, r, …, r)` with `1 < r ∣ q - 1`, which have `q`, `1` and `1 + (q - 1) / r` cycles. The
number of fixed points detects whether the linear part is trivial; when it is not, the cycle
type determines its order; and over a field of prime order the number of cycles alone
determines the cycle type. This is how the monodromy of a degree-`q` cover with monodromy group
`Aff(q)` around a closed curve is read off from homology in Lawrence–Venkatesh, §8.3.

## Main results

* `TauCeti.AffineGroup.smul_sub_smul`: `g • x - g • y = a (x - y)`.
* `TauCeti.AffineGroup.smul_eq_self_iff` and `TauCeti.AffineGroup.existsUnique_smul_eq_self`:
  an element with nontrivial linear part has exactly one fixed point.
* `TauCeti.AffineGroup.period_eq_orderOf_right`: if `g` fixes `c`, every point other than `c` has
  period `orderOf a`.
* `TauCeti.AffineGroup.cycleType_toPerm_of_right_ne_one` and
  `TauCeti.AffineGroup.fullCycleType_toPerm_of_right_ne_one`: for `a ≠ 1` the full cycle type is
  `1 ::ₘ replicate ((|F| - 1) / orderOf a) (orderOf a)`.
* `TauCeti.AffineGroup.cycleType_translation` and `TauCeti.AffineGroup.fullCycleType_translation`:
  in prime cardinality a nonidentity translation is a single cycle of length `|F|`.
* `TauCeti.AffineGroup.count_one_fullCycleType_toPerm_eq_one_iff`: `g` has exactly one fixed point
  if and only if `a ≠ 1`.
* `TauCeti.AffineGroup.right_eq_one_iff_of_fullCycleType_eq` and
  `TauCeti.AffineGroup.orderOf_right_eq_of_fullCycleType_eq`: the full cycle type determines
  whether `a = 1`, and otherwise the order of `a`.
* `TauCeti.AffineGroup.fullCycleType_toPerm_eq_of_card_eq`: over a division ring of prime
  cardinality, two elements with the same number of cycles have the same full cycle type.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §8.3.
-/

public section

namespace TauCeti.AffineGroup

open Equiv.Perm MulAction

section Ring

variable {F : Type*} [Ring F]

/-- An affine map multiplies differences by its linear part: `g • x - g • y = a (x - y)`. -/
theorem smul_sub_smul (g : AffineGroup F) (x y : F) :
    g • x - g • y = (g.right : F) * (x - y) := by
  rw [smul_def, smul_def, mul_sub, add_sub_add_left_eq_sub]

/-- A nonidentity translation `g` over a ring of prime cardinality acts as a single
cycle of length `Fintype.card F`. See Lawrence–Venkatesh, §8.3, p. 42. -/
theorem cycleType_translation [Fintype F] [DecidableEq F]
    (g : AffineGroup F) (hp : (Fintype.card F).Prime)
    (hright : g.right = 1) (hleft : g.left ≠ 1) :
    (MulAction.toPerm g : Equiv.Perm F).cycleType = {Fintype.card F} := by
  have hinl : SemidirectProduct.inl g.left = g := by
    simpa only [hright, map_one, mul_one] using SemidirectProduct.inl_left_mul_inr_right g
  have hb : g.left ^ Fintype.card F = 1 := by
    simpa only [Fintype.card_multiplicative] using (pow_card_eq_one (x := g.left))
  have hpow : g ^ Fintype.card F = 1 := by
    rw [← hinl, ← map_pow, hb, map_one]
  let ρ := MulAction.toPermHom (AffineGroup F) F
  have hρ : Function.Injective ρ := MulAction.toPerm_injective
  have hne : g ≠ 1 := by
    intro h
    have : g.left = 1 := by
      have := congrArg (fun x : AffineGroup F => x.left) h
      simpa using this
    exact hleft this
  have hord : orderOf (ρ g) = Fintype.card F := by
    let : Fact (Fintype.card F).Prime := ⟨hp⟩
    exact orderOf_eq_prime (by rw [← map_pow, hpow, map_one])
      ((map_ne_one_iff ρ hρ).mpr hne)
  have hcycle : (ρ g).IsCycle :=
    Equiv.Perm.isCycle_of_prime_order'' hp hord
  rw [← MulAction.toPermHom_apply, hcycle.cycleType, ← hcycle.orderOf, hord]

/-- A nonidentity translation over a ring of prime cardinality has full cycle type
`{Fintype.card F}`: it moves every point. -/
theorem fullCycleType_translation [Fintype F] [DecidableEq F]
    (g : AffineGroup F) (hp : (Fintype.card F).Prime)
    (hright : g.right = 1) (hleft : g.left ≠ 1) :
    (MulAction.toPerm g : Equiv.Perm F).fullCycleType = {Fintype.card F} := by
  have h := cycleType_translation g hp hright hleft
  have hsupp : (MulAction.toPerm g : Equiv.Perm F).support.card = Fintype.card F := by
    rw [← sum_cycleType, h, Multiset.sum_singleton]
  rw [fullCycleType_def, parts_partition, h, hsupp, Nat.sub_self, Multiset.replicate_zero, add_zero]

end Ring

section DivisionRing

variable {F : Type*} [DivisionRing F]

/-- An affine map with nontrivial linear part `a` fixes exactly the point `(1 - a)⁻¹ b`. -/
theorem smul_eq_self_iff {g : AffineGroup F} (hg : g.right ≠ 1) {x : F} :
    g • x = x ↔ x = (1 - (g.right : F))⁻¹ * g.left.toAdd := by
  have h1 : 1 - (g.right : F) ≠ 0 :=
    sub_ne_zero.mpr fun h => hg (Units.ext h.symm)
  rw [smul_def, eq_inv_mul_iff_mul_eq₀ h1, sub_mul, one_mul, sub_eq_iff_eq_add, eq_comm]

/-- An affine map with nontrivial linear part has exactly one fixed point. -/
theorem existsUnique_smul_eq_self {g : AffineGroup F} (hg : g.right ≠ 1) :
    ∃! x : F, g • x = x :=
  ⟨_, (smul_eq_self_iff hg).mpr rfl, fun _ hx => (smul_eq_self_iff hg).mp hx⟩

/-- If an affine map `g` fixes a point `c`, then every other point has period the order of the
linear part of `g`: `g ^ n • x - c = a ^ n (x - c)`. -/
theorem period_eq_orderOf_right {g : AffineGroup F} {c x : F} (hc : g • c = c) (hxc : x ≠ c) :
    MulAction.period g x = orderOf g.right := by
  have key (n : ℕ) : g ^ n • x = x ↔ g.right ^ n = 1 := by
    have hcn : g ^ n • c = c :=
      pow_smul_eq_iff_period_dvd.mpr (by rw [period_eq_one_iff.mpr hc]; exact one_dvd n)
    have h := smul_sub_smul (g ^ n) x c
    have hr : (g ^ n).right = g.right ^ n := map_pow SemidirectProduct.rightHom g n
    rw [hcn, hr] at h
    refine ⟨fun hx => ?_, fun h1 => ?_⟩
    · rw [hx] at h
      exact Units.val_eq_one.mp
        (mul_right_cancel₀ (sub_ne_zero.mpr hxc) (h.symm.trans (one_mul _).symm))
    · rwa [h1, Units.val_one, one_mul, sub_left_inj] at h
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← pow_smul_eq_iff_period_dvd, key]
    exact pow_orderOf_eq_one _
  · rw [orderOf_dvd_iff_pow_eq_one, ← key]
    exact pow_period_smul g x

variable [Fintype F]

/-- The order of a unit of a finite division ring divides `|Fˣ| = |F| - 1`. -/
private theorem orderOf_dvd_card_sub_one (a : Fˣ) : orderOf a ∣ Fintype.card F - 1 := by
  classical
  rw [← Fintype.card_units]
  exact orderOf_dvd_card

/-- For a unit `a` of a finite division ring, the number `(|F| - 1) / orderOf a` of cycles of
length `orderOf a` of the dilation by `a` is positive. -/
private theorem one_le_card_sub_one_div_orderOf (a : Fˣ) :
    1 ≤ (Fintype.card F - 1) / orderOf a :=
  (Nat.one_le_div_iff (orderOf_pos a)).mpr
    (Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card) (orderOf_dvd_card_sub_one a))

variable [DecidableEq F]

/-- The permutation induced by an affine map with nontrivial linear part `a` moves every point
but one. -/
theorem card_support_toPerm_of_right_ne_one {g : AffineGroup F} (hg : g.right ≠ 1) :
    (MulAction.toPerm g : Equiv.Perm F).support.card = Fintype.card F - 1 := by
  obtain ⟨c, hc, huniq⟩ := existsUnique_smul_eq_self hg
  have hsupp : (MulAction.toPerm g : Equiv.Perm F).support = Finset.univ.erase c := by
    ext x
    simp only [mem_support, MulAction.toPerm_apply, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hx hxc => hx (by rw [hxc]; exact hc), fun hxc hx => hxc (huniq x hx)⟩
  rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]

/-- **Cycle type of an affine map with nontrivial linear part.** If the linear part `a` of `g` is
not `1`, then every cycle of `g` of length at least two has length `orderOf a`; there are
`(|F| - 1) / orderOf a` of them. See Lawrence–Venkatesh, §8.3, p. 42. -/
theorem cycleType_toPerm_of_right_ne_one {g : AffineGroup F} (hg : g.right ≠ 1) :
    (MulAction.toPerm g : Equiv.Perm F).cycleType =
      Multiset.replicate ((Fintype.card F - 1) / orderOf g.right) (orderOf g.right) := by
  obtain ⟨c, hc, -⟩ := existsUnique_smul_eq_self hg
  rw [← card_support_toPerm_of_right_ne_one hg]
  refine cycleType_eq_replicate_of_forall_minimalPeriod_eq fun x hx => ?_
  rw [mem_support, MulAction.toPerm_apply] at hx
  have hσ : ⇑(MulAction.toPerm g : Equiv.Perm F) = (g • ·) := funext (MulAction.toPerm_apply g)
  rw [← period_eq_orderOf_right (x := x) hc fun hxc => hx (by rw [hxc]; exact hc),
    period_eq_minimalPeriod, hσ]

/-- **Full cycle type of an affine map with nontrivial linear part.** If the linear part `a` of
`g` is not `1`, then `g` has one fixed point and `(|F| - 1) / orderOf a` cycles of length
`orderOf a`. -/
theorem fullCycleType_toPerm_of_right_ne_one {g : AffineGroup F} (hg : g.right ≠ 1) :
    (MulAction.toPerm g : Equiv.Perm F).fullCycleType =
      1 ::ₘ Multiset.replicate ((Fintype.card F - 1) / orderOf g.right) (orderOf g.right) := by
  have hcard : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [fullCycleType_def, parts_partition, cycleType_toPerm_of_right_ne_one hg,
    card_support_toPerm_of_right_ne_one hg,
    Nat.sub_sub_self hcard, Multiset.replicate_one, add_comm, Multiset.singleton_add]

/-- An affine map has exactly one fixed point, that is, exactly one part equal to one in its full
cycle type, if and only if its linear part is not `1`. -/
theorem count_one_fullCycleType_toPerm_eq_one_iff {g : AffineGroup F} :
    (MulAction.toPerm g : Equiv.Perm F).fullCycleType.count 1 = 1 ↔ g.right ≠ 1 := by
  refine ⟨fun h hg => ?_, fun hg => ?_⟩
  · rw [count_one_fullCycleType_eq_card_filter] at h
    simp only [MulAction.toPerm_apply, smul_def, hg, Units.val_one, one_mul,
      add_eq_right] at h
    by_cases hb : g.left.toAdd = 0
    · rw [Finset.filter_true_of_mem fun _ _ => hb, Finset.card_univ] at h
      exact (Fintype.one_lt_card (α := F)).ne' h
    · rw [Finset.filter_false_of_mem fun _ _ => hb, Finset.card_empty] at h
      exact zero_ne_one h
  · rw [count_one_fullCycleType, card_support_toPerm_of_right_ne_one hg,
      Nat.sub_sub_self Fintype.card_pos]

/-- The full cycle type of an affine map determines whether its linear part is `1`. -/
theorem right_eq_one_iff_of_fullCycleType_eq {g g' : AffineGroup F}
    (h : (MulAction.toPerm g : Equiv.Perm F).fullCycleType =
      (MulAction.toPerm g' : Equiv.Perm F).fullCycleType) :
    g.right = 1 ↔ g'.right = 1 := by
  have h1 := count_one_fullCycleType_toPerm_eq_one_iff (g := g)
  rw [h, count_one_fullCycleType_toPerm_eq_one_iff] at h1
  exact not_iff_not.mp h1.symm

/-- When the linear part of an affine map is not `1`, the full cycle type of the map determines
the order of its linear part. -/
theorem orderOf_right_eq_of_fullCycleType_eq {g g' : AffineGroup F} (hg : g.right ≠ 1)
    (h : (MulAction.toPerm g : Equiv.Perm F).fullCycleType =
      (MulAction.toPerm g' : Equiv.Perm F).fullCycleType) :
    orderOf g.right = orderOf g'.right := by
  have hg' : g'.right ≠ 1 := mt (right_eq_one_iff_of_fullCycleType_eq h).mpr hg
  rw [fullCycleType_toPerm_of_right_ne_one hg, fullCycleType_toPerm_of_right_ne_one hg',
    Multiset.cons_inj_right] at h
  have hmem : orderOf g.right ∈
      Multiset.replicate ((Fintype.card F - 1) / orderOf g.right) (orderOf g.right) :=
    Multiset.mem_replicate.mpr
      ⟨Nat.one_le_iff_ne_zero.mp (one_le_card_sub_one_div_orderOf g.right), rfl⟩
  rw [h] at hmem
  exact Multiset.eq_of_mem_replicate hmem

/-- The full cycle type of an affine map of a prime field of order `q` with `k` cycles: the
identity has `q` cycles, a nonidentity translation has one, and an element whose linear part has
order `r > 1` has `k = 1 + (q - 1) / r` cycles, `k - 1` of them of length `r = (q - 1) / (k - 1)`.
-/
private def fullCycleTypeOfCard (q k : ℕ) : Multiset ℕ :=
  if k = q then Multiset.replicate q 1
  else if k = 1 then {q}
  else 1 ::ₘ Multiset.replicate (k - 1) ((q - 1) / (k - 1))

/-- Over a division ring of prime cardinality, the full cycle type of an affine map is a
function of its number of cycles. -/
private theorem fullCycleType_toPerm_eq_fullCycleTypeOfCard (hp : (Fintype.card F).Prime)
    (g : AffineGroup F) :
    (MulAction.toPerm g : Equiv.Perm F).fullCycleType = fullCycleTypeOfCard (Fintype.card F)
      (Multiset.card (MulAction.toPerm g : Equiv.Perm F).fullCycleType) := by
  have hq := hp.two_le
  by_cases hr : g.right = 1
  · by_cases hg : g = 1
    · -- The identity has `q` fixed points.
      have h1 : (MulAction.toPerm g : Equiv.Perm F) = 1 := by
        ext x
        simp [hg]
      simp [h1, fullCycleTypeOfCard]
    · -- A nonidentity translation is a single `q`-cycle.
      have hl : g.left ≠ 1 := fun hl =>
        hg (SemidirectProduct.ext (by simpa using hl) (by simpa using hr))
      have hq1 : 1 ≠ Fintype.card F := by omega
      simp only [fullCycleType_translation g hp hr hl, Multiset.card_singleton,
        fullCycleTypeOfCard, hq1, ↓reduceIte]
  · -- An element whose linear part has order `r ≥ 2` has `1 + m` cycles, `1 ≤ m < q - 1`.
    have h1 := one_le_card_sub_one_div_orderOf g.right
    have h2 : 2 ≤ orderOf g.right := by
      have := orderOf_pos g.right
      have : orderOf g.right ≠ 1 := by rwa [Ne, orderOf_eq_one_iff]
      omega
    have h3 : (Fintype.card F - 1) / orderOf g.right < Fintype.card F - 1 :=
      Nat.div_lt_self (by omega) (by omega)
    have hk : (Fintype.card F - 1) / orderOf g.right + 1 ≠ Fintype.card F := by omega
    have hk1 : (Fintype.card F - 1) / orderOf g.right + 1 ≠ 1 := by omega
    simp only [fullCycleType_toPerm_of_right_ne_one hr, Multiset.card_cons,
      Multiset.card_replicate, fullCycleTypeOfCard, hk, hk1, ↓reduceIte, Nat.add_sub_cancel,
      Nat.div_div_self (orderOf_dvd_card_sub_one g.right) (by omega : Fintype.card F - 1 ≠ 0)]

/-- **The number of cycles determines the cycle type in prime degree.** Over a division ring of
prime cardinality `q`, the identity has `q` cycles, a nonidentity translation has one cycle, and
an element whose linear part has order `r > 1` has `1 + (q - 1) / r` cycles, strictly between
these. So two affine maps with the same number of cycles have the same full cycle type.
See Lawrence–Venkatesh, §8.3, Lemma 8.3. -/
theorem fullCycleType_toPerm_eq_of_card_eq (hp : (Fintype.card F).Prime) {g g' : AffineGroup F}
    (h : Multiset.card (MulAction.toPerm g : Equiv.Perm F).fullCycleType =
      Multiset.card (MulAction.toPerm g' : Equiv.Perm F).fullCycleType) :
    (MulAction.toPerm g : Equiv.Perm F).fullCycleType =
      (MulAction.toPerm g' : Equiv.Perm F).fullCycleType := by
  rw [fullCycleType_toPerm_eq_fullCycleTypeOfCard hp g,
    fullCycleType_toPerm_eq_fullCycleTypeOfCard hp g', h]

end DivisionRing

/-! ### Worked examples in `Aff(5)` -/

/-- The unit `2` of `ZMod 5`, with inverse `3`. -/
private def two₅ : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

private theorem orderOf_two₅ : orderOf two₅ = 4 :=
  orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩

/-- The unit `4 = -1` of `ZMod 5`, its own inverse. -/
private def four₅ : (ZMod 5)ˣ := ⟨4, 4, by decide, by decide⟩

private theorem orderOf_four₅ : orderOf four₅ = 2 :=
  orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩

/-- `x ↦ 2x + 1` on `𝔽₅` has full cycle type `(1, 4)`. -/
example : (MulAction.toPerm (⟨Multiplicative.ofAdd 1, two₅⟩ : AffineGroup (ZMod 5)) :
    Equiv.Perm (ZMod 5)).fullCycleType = {1, 4} := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine (fullCycleType_toPerm_of_right_ne_one (show two₅ ≠ 1 by decide)).trans ?_
  rw [orderOf_two₅]
  rfl

/-- `x ↦ 4x` on `𝔽₅` has full cycle type `(1, 2, 2)`. -/
example : (MulAction.toPerm (⟨Multiplicative.ofAdd 0, four₅⟩ : AffineGroup (ZMod 5)) :
    Equiv.Perm (ZMod 5)).fullCycleType = {1, 2, 2} := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine (fullCycleType_toPerm_of_right_ne_one (show four₅ ≠ 1 by decide)).trans ?_
  rw [orderOf_four₅]
  rfl

/-- `x ↦ x + 1` on `𝔽₅` is a `5`-cycle. -/
example : (MulAction.toPerm (⟨Multiplicative.ofAdd 1, 1⟩ : AffineGroup (ZMod 5)) :
    Equiv.Perm (ZMod 5)).fullCycleType = {5} :=
  fullCycleType_translation _ (by rw [ZMod.card]; exact Nat.prime_five) rfl (by decide)

end TauCeti.AffineGroup
