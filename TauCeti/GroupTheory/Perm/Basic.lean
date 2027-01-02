/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Int.Cast.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.BigOperators.Module
import TauCeti.GroupTheory.GroupAction.Orbit.Card

/-!
# Elementary facts about permutations

`TauCeti.sum_sign_smul_eq_zero_of_mul_swap` cancels a signed sum invariant under a fixed
transposition, for arbitrary additive commutative groups.

This file records general-purpose facts about permutations: a map intertwining two permutations
intertwines their integer powers (`Function.Semiconj.perm_zpow_right`), the values of the powers
with exponents `m + n` and `n + 1` (`Equiv.Perm.zpow_add_apply`, `Equiv.Perm.zpow_add_one_apply`), a
transposition preserves the complement of a set containing neither of its swapped points, an
identity between transpositions, a permutation transporting two points outside a fixed set to
another such pair, the values of the three-cycle written as a product of two transpositions
sharing a point, a characterization of permutations with a unique fixed point, functions constant
on a permutation orbit, properties invariant under a permutation
(`Equiv.Perm.zpow_apply_iff_of_apply_iff`), the cycle of two exchanged points
(`Equiv.Perm.sameCycle_iff_mem_pair_of_exchange`), the orbit relation of an involution, a
positive-power representative of a relation inside a periodic orbit, a function whose difference
`z ↦ c (σ⁻¹ z) - c z` joins points in the same orbit
(`Equiv.Perm.SameCycle.exists_comp_symm_sub_eq`, `Equiv.Perm.exists_comp_symm_sub_eq_sum`), the
vanishing sum of such a difference over a finite type and summation by parts along a permutation
(`Equiv.Perm.sum_comp_symm_sub_eq_zero`, `Equiv.Perm.two_mul_sum_comp_symm_sub_mul_self`), the
functions that are such differences when `σ` is a single cycle on each fibre of a map, namely those
summing to zero on every fibre (`Equiv.Perm.exists_comp_symm_sub_eq_iff_forall_sum_eq_zero`), a
transposition of the only two points of a type forming one cycle on each fibre over a
subsingleton, a permutation transported along an injection, the combination of two
permutations transported along injections with disjoint ranges, a fiber-preserving permutation
carrying one finite family to another with the same equality pattern
(`TauCeti.exists_perm_apply_eq_of_eq_iff`), so that two finite families have the same kernel
exactly when a permutation of the target carries one to the other
(`Setoid.ker_eq_ker_iff_exists_perm_comp_eq`), the fact that a permutation
is a single cycle on each of its own orbits, the transport of its cycles along an equivalence of
types, the fact that a permutation agreeing on a set with a single cycle on it is itself a single
cycle there (`Equiv.Perm.IsCycleOn.congr`), transport of cycle quotients along conjugating
equivalences, and the factorization of an invariant function through a map on whose fibres the
permutation is a single cycle, also stated for the difference `x ↦ c (σ⁻¹ x) - c x`
(`Equiv.Perm.forall_comp_symm_sub_eq_zero_iff`), and a correction by a power of a cycle for a
permutation commuting with it. The set of points on the
cycle through `x` has `Function.minimalPeriod σ x` elements, counted by `Set.ncard`
(`Equiv.Perm.ncard_setOf_sameCycle`, and `Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle`
for a single cycle through every point), so an equivalence that sends each cycle of one
permutation onto a cycle of another preserves minimal periods
(`Equiv.Perm.minimalPeriod_eq_of_forall_sameCycle_iff`). Points over distinct classes of the cycle
quotient are distinct (`Equiv.Perm.ne_of_sameCycle_out`), the representatives `Quotient.out` of the
`⟨σ⟩`-orbits pick exactly one point on every cycle
(`Equiv.Perm.existsUnique_sameCycle_orbitRel_out`), every such class is nonempty
(`Equiv.Perm.card_sameCycle_out_pos`), and precomposing with `σ` does not change a sum over a
`σ`-orbit (`Equiv.Perm.sum_filter_sameCycle_comp`). It also identifies functions invariant under a
permutation with functions on its cycle quotient (`TauCeti.invariantColouringEquiv`). Finally, right
multiplication by `a` is a single cycle on the whole group exactly when `a` generates it
(`Equiv.isCycleOn_mulRight_univ_iff`). Alternating a signed sum over permutations a second time,
along a sign-preserving map of permutation groups, multiplies it by the number of permutations
alternated over (`TauCeti.sum_sign_smul_sum_sign_smul_eq_card_nsmul`), and a signed sum over the
permutations of `Fin (n + 1)` evaluated on a tuple `Fin.cons x w` expands along the slot that
receives `x` (`TauCeti.sum_sign_smul_cons_comp_eq_sum_insertNth`), or along the entry moved to the
front or to any other slot (`TauCeti.sum_sign_smul_comp_eq_sum_cons_removeNth`,
`TauCeti.sum_sign_smul_comp_eq_sum_insertNth_removeNth`). Removing a pair `{a, σ a}` from an
involution `σ` by left multiplication with `Equiv.swap a (σ a)` leaves an involution that agrees
with `σ` off the pair (`Function.Involutive.swap_mul`,
`Function.Involutive.swap_mul_apply_eq_self_or`), and multiplying back on the right recovers `σ`
(`Function.Involutive.swap_mul_mul_swap`). An involutive permutation of an infinite type has
infinitely many cycles (`Equiv.Perm.infinite_quotient_sameCycle_of_involutive`). A permutation of a
finite type sends as many points into a set as out of it
(`Equiv.Perm.card_filter_not_and_apply_eq`), the total decrease of a natural-number valued
function along it equals the total increase (`Equiv.Perm.sum_tsub_comp_eq_sum_comp_tsub`), a
permutation fixing every point except possibly one is the identity
(`Equiv.Perm.eq_one_of_forall_ne_apply_eq_self`), and a type admitting a transposition is
nontrivial (`Equiv.Perm.IsSwap.nontrivial`, `Equiv.Perm.IsSwap.two_le_card`). A transposition is
an involution (`Equiv.Perm.IsSwap.mul_self_eq_one`). A nontrivial permutation of a finite linear
order moves some element strictly upward and some element strictly downward
(`Equiv.Perm.exists_lt_apply_of_ne_one`, `Equiv.Perm.exists_apply_lt_of_ne_one`), a monotone
permutation of a well-ordered type is the identity (`Equiv.Perm.eq_one_of_monotone`), and for any
two distinct elements `i ≠ j` of a linear order, either `σ` or `σ * Equiv.swap i j` preserves their
order (`Equiv.Perm.lt_or_mul_swap_lt`), with `(σ * Equiv.swap i j)⁻¹ = σ⁻¹ * Equiv.swap (σ i) (σ j)`
(`Equiv.Perm.mul_swap_inv`). A family relabelled along `σ⁻¹` takes at `σ a` its old value at `a`
(`Equiv.Perm.comp_inv_apply_of_apply_eq`).
-/

public section

namespace Function.Semiconj

variable {α γ : Type*} {σ : Equiv.Perm α} {τ : Equiv.Perm γ} {g : α → γ}

/-- A map intertwining two permutations also intertwines all of their integer powers. This
extends `Function.Semiconj.iterate_right` to negative exponents. -/
theorem perm_zpow_right (hg : Function.Semiconj g σ τ) (k : ℤ) :
    Function.Semiconj g ⇑(σ ^ k) ⇑(τ ^ k) := by
  intro z
  have hinv : Function.Semiconj g (σ⁻¹ : Equiv.Perm α) (τ⁻¹ : Equiv.Perm γ) :=
    inverses_right hg σ.right_inv τ.left_inv
  cases k with
  | ofNat m =>
      simpa only [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow] using
        (iterate_right hg m z)
  | negSucc m =>
      simpa only [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow] using
        (iterate_right hinv (m + 1) z)

end Function.Semiconj

namespace Equiv.Perm

variable {α : Type*}

/-- Moving `m + n` steps along a permutation is moving `n` steps and then `m` steps. The order is
that of `Homeomorph.zpow_add_apply`. -/
theorem zpow_add_apply (σ : Equiv.Perm α) (m n : ℤ) (x : α) :
    (σ ^ (m + n)) x = (σ ^ m) ((σ ^ n) x) := by
  rw [zpow_add, mul_apply]

/-- Moving `n + 1` steps along a permutation is moving `n` steps and then one step. -/
theorem zpow_add_one_apply (σ : Equiv.Perm α) (n : ℤ) (x : α) :
    (σ ^ (n + 1)) x = σ ((σ ^ n) x) := by
  rw [add_comm, zpow_add_apply, zpow_one]

end Equiv.Perm

namespace Equiv.Perm.SameCycle

variable {α : Type*} {β : Sort*} {σ : Equiv.Perm α} {x y : α} {f : α → β}

variable {γ : Type*} {τ : Equiv.Perm γ} {g : α → γ}

/-- A function invariant under one application of a permutation is constant on every orbit of
that permutation. -/
theorem apply_eq_of_apply_eq (hσ : σ.SameCycle x y) (hf : ∀ z, f (σ z) = f z) : f x = f y := by
  obtain ⟨k, rfl⟩ := hσ
  have hmap := Function.Semiconj.perm_zpow_right (τ := 1) (g := fun z => PLift.up (f z))
    (fun z => congrArg PLift.up (hf z)) k x
  exact congrArg PLift.down (by simpa only [_root_.one_zpow, Equiv.Perm.one_apply] using hmap.symm)

/-- A property that is invariant under `σ` holds at `(σ ^ n) x` exactly when it holds at `x`. -/
theorem _root_.Equiv.Perm.zpow_apply_iff_of_apply_iff (σ : Equiv.Perm α) {P : α → Prop}
    (hP : ∀ z, P (σ z) ↔ P z) (n : ℤ) (x : α) : P ((σ ^ n) x) ↔ P x :=
  have h : σ.SameCycle x ((σ ^ n) x) := ⟨n, _root_.rfl⟩
  iff_of_eq (h.apply_eq_of_apply_eq fun z ↦ propext (hP z)).symm

/-- Points in the same permutation cycle have the same minimal period. -/
theorem minimalPeriod_eq (h : σ.SameCycle x y) :
    Function.minimalPeriod σ x = Function.minimalPeriod σ y := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  have hi : ∀ z, Function.IsPeriodicPt σ n (σ z) ↔ Function.IsPeriodicPt σ n z := by
    intro z
    constructor
    · intro hz
      simpa only [σ.symm_apply_apply] using
        hz.map (g := σ.symm) (fun z ↦ by simp)
    · exact fun hz ↦ hz.apply
  exact Iff.of_eq (h.apply_eq_of_apply_eq fun z ↦ propext (hi z))

/-- A map intertwining two permutations carries orbits of the first permutation into orbits of
the second. -/
theorem map (hσ : σ.SameCycle x y) (hg : ∀ z, g (σ z) = τ (g z)) :
    τ.SameCycle (g x) (g y) := by
  obtain ⟨k, rfl⟩ := hσ
  exact ⟨k, (Function.Semiconj.perm_zpow_right hg k x).symm⟩

/-- If a periodic point `x` of `σ` shares its orbit with `y`, some positive natural power of `σ`
carries `x` to `y`. -/
theorem exists_pos_pow_eq_of_mem_periodicPts (h : σ.SameCycle x y)
    (hx : x ∈ Function.periodicPts (σ : α → α)) : ∃ j : ℕ, 0 < j ∧ (σ ^ j) x = y := by
  obtain ⟨k, hk⟩ := h
  have hperiod : MulAction.period σ x = Function.minimalPeriod (σ : α → α) x :=
    MulAction.period_eq_minimalPeriod
  have hpos : 0 < MulAction.period σ x :=
    hperiod ▸ Function.minimalPeriod_pos_of_mem_periodicPts hx
  have hnonneg : 0 ≤ k % (MulAction.period σ x : ℤ) :=
    Int.emod_nonneg k (by exact_mod_cast hpos.ne')
  refine ⟨(k % (MulAction.period σ x : ℤ)).toNat + MulAction.period σ x, by omega, ?_⟩
  have hred : σ ^ (k % (MulAction.period σ x : ℤ) + (MulAction.period σ x : ℤ)) • x = y := by
    rw [MulAction.zpow_add_period_smul, MulAction.zpow_mod_period_smul]
    exact hk
  rw [Equiv.Perm.smul_def] at hred
  rw [← zpow_natCast, Nat.cast_add, Int.toNat_of_nonneg hnonneg]
  exact hred

/-- Two points `x`, `y` in the same orbit of `σ` are joined along the orbit: some `c : α → M`
has difference `z ↦ c (σ⁻¹ z) - c z` equal to `Pi.single y a - Pi.single x a`. -/
theorem exists_comp_symm_sub_eq [DecidableEq α] {M : Type*} [AddCommGroup M]
    (h : σ.SameCycle x y) (a : M) :
    ∃ c : α → M, (fun z => c (σ.symm z) - c z) = Pi.single y a - Pi.single x a := by
  -- Adding `s • [w]` to `c` adds `s • ([σ w] - [w])` to its difference.
  have step (c : α → M) (w : α) (s : ℤ) :
      (fun z => (c + s • Pi.single w a : α → M) (σ.symm z) - (c + s • Pi.single w a : α → M) z) =
        (fun z => c (σ.symm z) - c z) + s • (Pi.single (σ w) a - Pi.single w a) := by
    ext z
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, Equiv.symm_apply_eq]
    split_ifs <;> simp only [smul_sub] <;> abel
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => exact ⟨0, funext fun z => by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + (1 : ℤ) • Pi.single ((σ ^ (k : ℤ)) x) a, ?_⟩
    rw [step, hc, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm (1 : ℤ)]
    abel
  | pred k ih =>
    obtain ⟨c, hc⟩ := ih
    have h_exp : (1 + (-k - 1) : ℤ) = -k := by omega
    refine ⟨c + (-1 : ℤ) • Pi.single ((σ ^ (-k - 1 : ℤ)) x) a, ?_⟩
    rw [step, hc, ← Equiv.Perm.mul_apply, ← zpow_one_add, h_exp]
    abel

/-- If `σ` moves only points `≤ m`, every point in the cycle of a point `x` other than `x`
itself is `≤ m`. -/
theorem le_of_ne_of_forall_apply_ne_le [LE α] {m : α} (hle : ∀ x, σ x ≠ x → x ≤ m)
    (h : σ.SameCycle x y) (hxy : x ≠ y) : y ≤ m :=
  hle y fun hy => hxy (h.eq_of_right hy)

end Equiv.Perm.SameCycle

namespace TauCeti

/-- The transposition of the only two points of a type is one cycle on every fibre of a map to a
subsingleton. -/
theorem isCycleOn_swap_fiber {α β : Type*} [DecidableEq α] [Subsingleton β] {a b : α}
    (hα : ∀ p, p = a ∨ p = b) (f : α → β) (i : β) :
    (Equiv.swap a b).IsCycleOn {p | f p = i} := by
  convert Equiv.Perm.isCycleOn_swap (a := a) (b := b) using 1
  ext p
  rcases hα p with rfl | rfl <;> simp [Subsingleton.elim (f _) i]

/-- A permutation any two of whose points lie in the same cycle is one cycle on every fibre of a
map to a subsingleton. -/
theorem isCycleOn_fiber_of_forall_sameCycle {α β : Type*} [Subsingleton β]
    {σ : Equiv.Perm α} (h : ∀ x y, σ.SameCycle x y) (f : α → β) (i : β) :
    σ.IsCycleOn {p | f p = i} :=
  ⟨σ.bijOn fun p => by simp [Subsingleton.elim (f _) (f p)], fun x _ y _ => h x y⟩

end TauCeti

namespace Equiv.Perm

variable {α : Type*} (σ : Equiv.Perm α)

/-- A permutation is a single cycle on each of its own orbits. -/
theorem isCycleOn_setOf_sameCycle (x : α) : σ.IsCycleOn {y | σ.SameCycle x y} :=
  ⟨σ.bijOn fun _ => sameCycle_apply_right, fun _ hy _ hz => hy.symm.trans hz⟩

/-- Two points lie on the same cycle of `σ` exactly when one is a `⟨σ⟩`-translate of the
other. -/
theorem sameCycle_iff_mem_orbit_zpowers {x y : α} :
    σ.SameCycle x y ↔ y ∈ MulAction.orbit (Subgroup.zpowers σ) x := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨⟨σ ^ i, Subgroup.zpow_mem_zpowers σ i⟩, hi⟩
  · rintro ⟨g, hg⟩
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp g.property
    exact ⟨i, by rw [hi]; exact hg⟩

/-- A point lies in the `⟨σ⟩`-orbit `ω` exactly when it lies on the cycle of `ω.out`. -/
theorem sameCycle_orbitRel_out_iff {x : α}
    {ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) α} :
    σ.SameCycle ω.out x ↔
      (Quotient.mk'' x : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) α) = ω := by
  rw [σ.sameCycle_iff_mem_orbit_zpowers, ← MulAction.orbitRel_apply, ← Quotient.eq'',
    Quotient.out_eq']

/-- The representatives `Quotient.out` of the `⟨σ⟩`-orbits pick exactly one point on every
cycle of `σ`. -/
theorem existsUnique_sameCycle_orbitRel_out (x : α) :
    ∃! ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) α, σ.SameCycle ω.out x :=
  ⟨Quotient.mk'' x, σ.sameCycle_orbitRel_out_iff.mpr rfl,
    fun _ h ↦ (σ.sameCycle_orbitRel_out_iff.mp h).symm⟩

/-- The number `Set.ncard {y | σ.SameCycle x y}` of points on the cycle of `σ` through `x` is
`Function.minimalPeriod σ x`; a fixed point is a cycle of length one. If the cycle is infinite, then
both sides are `0`. -/
theorem ncard_setOf_sameCycle (x : α) :
    {y | σ.SameCycle x y}.ncard = Function.minimalPeriod σ x := by
  simp_rw [sameCycle_iff_mem_orbit_zpowers, Set.ofPred_mem_eq, ← Nat.card_coe_set_eq]
  exact MulAction.natCard_orbit_zpowers σ x

/-- If a single cycle of `σ` passes through every point, then every point has minimal period
`Nat.card α`. If `α` is infinite, then both sides are `0`. -/
theorem minimalPeriod_eq_natCard_of_forall_sameCycle {x : α}
    (hx : ∀ y, σ.SameCycle x y) (y : α) : Function.minimalPeriod σ y = Nat.card α := by
  rw [← ncard_setOf_sameCycle, Set.eq_univ_of_forall (s := {z | σ.SameCycle y z})
    fun z => (hx y).symm.trans (hx z), Set.ncard_univ]

variable {σ} in
/-- An equivalence `f` that sends the cycle of `σ` through `x` onto the cycle of `τ` through `f x`
preserves the minimal period: both periods count the points of these cycles. If the cycles are
infinite, then both sides are `0`. -/
theorem minimalPeriod_eq_of_forall_sameCycle_iff {β : Type*} {τ : Equiv.Perm β} (f : α ≃ β)
    {x : α} (h : ∀ y, σ.SameCycle x y ↔ τ.SameCycle (f x) (f y)) :
    Function.minimalPeriod σ x = Function.minimalPeriod τ (f x) := by
  rw [← ncard_setOf_sameCycle, ← ncard_setOf_sameCycle,
    ← Set.ncard_image_of_injective _ f.injective]
  congr 1
  ext z
  obtain ⟨y, rfl⟩ := f.surjective z
  simp only [f.injective.mem_set_image, Set.mem_ofPred_eq]
  exact h y

/-- A permutation is a single cycle on each fibre of the quotient map onto its orbits. This is the
form in which the cyclic order around a vertex of a ribbon graph is read off a permutation. -/
theorem isCycleOn_preimage_quotientMk (b : Quotient (SameCycle.setoid σ)) :
    σ.IsCycleOn (Quotient.mk (SameCycle.setoid σ) ⁻¹' {b}) := by
  induction b using Quotient.inductionOn with
  | _ x =>
    have hfibre : Quotient.mk (SameCycle.setoid σ) ⁻¹' {Quotient.mk _ x} =
        {y | σ.SameCycle x y} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Quotient.eq, Set.mem_ofPred_eq]
      exact sameCycle_comm
    rw [hfibre]
    exact σ.isCycleOn_setOf_sameCycle x

/-- A function invariant under a permutation that is a single cycle on each fibre of `g` factors
through `g`. -/
theorem factorsThrough_of_forall_isCycleOn {ι β : Type*} {g : α → ι}
    (hσ : ∀ i, σ.IsCycleOn {x | g x = i}) {f : α → β} (hf : ∀ x, f (σ x) = f x) :
    f.FactorsThrough g :=
  fun _ b hab => ((hσ (g b)).2 hab rfl).apply_eq_of_apply_eq hf

/-- If `σ` is a single cycle on each fibre of `g`, then a function `c` has vanishing difference
`x ↦ c (σ⁻¹ x) - c x` exactly when it factors through `g`. -/
theorem forall_comp_symm_sub_eq_zero_iff {ι M : Type*} [AddGroup M] {g : α → ι}
    (hσ : ∀ i, σ.IsCycleOn {x | g x = i}) (c : α → M) :
    (∀ x, c (σ.symm x) - c x = 0) ↔ ∃ a : ι → M, ∀ x, c x = a (g x) := by
  simp only [sub_eq_zero]
  constructor
  · intro hc
    obtain ⟨a, ha⟩ := (Function.factorsThrough_iff _).mp
      (σ.factorsThrough_of_forall_isCycleOn hσ fun x => by simpa using (hc (σ x)).symm)
    exact ⟨a, congrFun ha⟩
  · rintro ⟨a, ha⟩ x
    have hg : g (σ (σ.symm x)) = g (σ.symm x) := (hσ (g (σ.symm x))).1.mapsTo rfl
    rw [Equiv.apply_symm_apply] at hg
    rw [ha, ha, hg]

variable {σ} in
/-- Points in the orbits of the representatives of two distinct classes of the cycle quotient
are distinct. -/
theorem ne_of_sameCycle_out {x y : α} {O P : Quotient (SameCycle.setoid σ)}
    (hx : σ.SameCycle x O.out) (hy : σ.SameCycle y P.out) (hOP : O ≠ P) : x ≠ y := by
  rintro rfl
  exact hOP ((Quotient.mk_eq_iff_out.mpr hx).symm.trans (Quotient.mk_eq_iff_out.mpr hy))

open _root_.Finset in
/-- A cycle of `σ` has at least one element. -/
theorem card_sameCycle_out_pos [Fintype α] [DecidableRel σ.SameCycle]
    (O : Quotient (SameCycle.setoid σ)) : 0 < #{j | σ.SameCycle j O.out} :=
  card_pos.2 ⟨O.out, by simp [SameCycle.refl]⟩

/-- Precomposing with `σ` does not change a product over a `σ`-orbit. -/
@[to_additive /-- Precomposing with `σ` does not change a sum over a `σ`-orbit. -/]
theorem prod_filter_sameCycle_comp {M : Type*} [CommMonoid M] [Fintype α]
    [DecidableRel σ.SameCycle] (x : α) (f : α → M) :
    ∏ y with σ.SameCycle y x, f (σ y) = ∏ y with σ.SameCycle y x, f y :=
  Finset.prod_equiv σ (fun _ => by simp [sameCycle_apply_left]) fun _ _ => rfl

/-- Finitely many pairs `u i`, `v i`, each in a single orbit of `σ`, are joined along the
orbits with weights `a i`: some `c : α → M` has difference `z ↦ c (σ⁻¹ z) - c z` equal to
`∑ i, Pi.single (v i) (a i) - ∑ i, Pi.single (u i) (a i)`. -/
theorem exists_comp_symm_sub_eq_sum [DecidableEq α] {ι M : Type*} [Fintype ι] [AddCommGroup M]
    {σ : Perm α} {u v : ι → α} (h : ∀ i, σ.SameCycle (u i) (v i)) (a : ι → M) :
    ∃ c : α → M, (fun z => c (σ.symm z) - c z) =
      ∑ i, Pi.single (v i) (a i) - ∑ i, Pi.single (u i) (a i) := by
  choose c hc using fun i => (h i).exists_comp_symm_sub_eq (a i)
  refine ⟨∑ i, c i, funext fun z => ?_⟩
  simp only [Finset.sum_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => congrFun (hc i) z

open _root_.Finset in
/-- If `σ` is a single cycle on each fibre of `g`, then a function `b` is a difference
`x ↦ c (σ⁻¹ x) - c x` exactly when it sums to zero over every fibre of `g`. -/
theorem exists_comp_symm_sub_eq_iff_forall_sum_eq_zero [Fintype α] {ι M : Type*} [DecidableEq ι]
    [AddCommGroup M] {g : α → ι} (hσ : ∀ i, σ.IsCycleOn {x | g x = i}) (b : α → M) :
    (∃ c : α → M, ∀ x, c (σ.symm x) - c x = b x) ↔ ∀ i, ∑ x with g x = i, b x = 0 := by
  classical
  constructor
  · rintro ⟨c, hc⟩ i
    have hsymm (x : α) : g (σ.symm x) = g x := by
      simpa using ((hσ (g (σ.symm x))).1.mapsTo (rfl : g (σ.symm x) = _)).symm
    rw [← sum_congr rfl fun x _ => hc x, sum_sub_distrib, sub_eq_zero]
    exact sum_equiv σ.symm (fun x => by simp [hsymm]) fun _ _ => rfl
  · intro hb
    rcases isEmpty_or_nonempty α with hα | hα
    · exact ⟨0, fun x => isEmptyElim x⟩
    -- Join every point to the representative `r x` of its fibre, with weight `b x`.
    set r : α → α := fun x => Function.invFun g (g x)
    have hgr (x : α) : g (r x) = g x := Function.invFun_eq ⟨x, rfl⟩
    have hr {x w : α} : r x = w ↔ g x = g w ∧ r w = w := by
      constructor
      · rintro rfl
        exact ⟨(hgr x).symm, by simp only [r, hgr]⟩
      · rintro ⟨h, hw⟩
        simpa only [r, h] using hw
    obtain ⟨c, hc⟩ := exists_comp_symm_sub_eq_sum (σ := σ) (u := r) (v := id)
      (fun x => (hσ (g x)).2 (hgr x) rfl) b
    refine ⟨c, fun x => ?_⟩
    have hzero : ∑ y, (Pi.single (r y) (b y) : α → M) x = 0 := by
      have hcond (y : α) : x = r y ↔ g y = g x ∧ r x = x := by rw [eq_comm, hr]
      by_cases hx : r x = x
      · rw [← hb (g x), sum_filter]
        exact sum_congr rfl fun y _ => by
          rw [Pi.single_apply]
          exact if_congr ((hcond y).trans (and_iff_left hx)) rfl rfl
      · exact sum_eq_zero fun y _ => by
          rw [Pi.single_apply]
          exact ite_eq_right_iff.mpr fun h => absurd ((hcond y).mp h).2 hx
    simpa [Finset.sum_apply, Finset.univ_sum_single, hzero] using congrFun hc x

/-- A permutation commuting with a cycle can be corrected by a power of that cycle to fix its
support pointwise, without changing it outside the support. -/
theorem IsCycle.exists_mul_zpow_inv_apply_eq_of_commute [Fintype α] [DecidableEq α]
    {g t : Perm α} (hgc : g.IsCycle) (htg : Commute t g) :
    ∃ j : ℤ, (∀ z ∈ g.supportFinset, (t * (g ^ j)⁻¹) z = z) ∧
      (∀ z ∉ g.supportFinset, (t * (g ^ j)⁻¹) z = t z) := by
  obtain ⟨hts, j, hj⟩ := hgc.commute_iff.1 htg
  refine ⟨j, ?_, ?_⟩
  · intro z hz
    have hw : (g ^ j)⁻¹ z ∈ g.supportFinset := by
      rwa [← _root_.zpow_neg, zpow_apply_mem_supportFinset]
    rw [mul_apply, ← ofSubtype_subtypePerm_of_mem hts hw, ← hj, ← mul_apply,
      mul_inv_cancel, one_apply]
  · intro z hz
    rw [mul_apply, Perm.inv_eq_iff_eq.2 (zpow_apply_eq_self_of_apply_eq_self
      (notMem_supportFinset_iff.1 hz) j).symm]

/-- Transporting a permutation along an equivalence transports its cycles. -/
@[simp]
theorem sameCycle_permCongr {β : Type*} (e : α ≃ β) {x y : α} :
    (e.permCongr σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map fun z ↦ by simp⟩
  simpa using h.map (g := e.symm) fun z ↦ by simp

/-- The cycles of a permutation transported along an equivalence are the transported cycles:
two points lie in the same cycle of `e.permCongr σ` exactly when their preimages under `e` lie in
the same cycle of `σ`. -/
theorem sameCycle_permCongr_iff {β : Type*} (e : α ≃ β) {x y : β} :
    (e.permCongr σ).SameCycle x y ↔ σ.SameCycle (e.symm x) (e.symm y) := by
  rw [← sameCycle_permCongr σ e, e.apply_symm_apply, e.apply_symm_apply]

/-- Transporting a permutation along an equivalence transports its cycles on a set: the analogue of
`Equiv.Perm.IsCycleOn.conj` for an equivalence between two types. -/
theorem IsCycleOn.permCongr {σ : Perm α} {β : Type*} (e : α ≃ β) {s : Set α}
    (h : σ.IsCycleOn s) : (e.permCongr σ).IsCycleOn (e '' s) := by
  refine ⟨⟨?_, (e.permCongr σ).injective.injOn, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨σ x, h.1.mapsTo hx, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h.1.surjOn hx
    exact ⟨e y, ⟨y, hy, rfl⟩, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (sameCycle_permCongr σ e).2 (h.2 hx hy)

/-- A permutation agreeing on `s` with a permutation that is one cycle on `s` is itself one cycle
on `s`. -/
theorem IsCycleOn.congr {σ τ : Perm α} {s : Set α} (h : σ.IsCycleOn s) (hστ : Set.EqOn σ τ s) :
    τ.IsCycleOn s := by
  replace hστ : Set.EqOn τ σ s := hστ.symm
  have hmem : ∀ x, τ x ∈ s ↔ x ∈ s := by
    intro x
    refine ⟨fun hx => ?_, fun hx => hστ hx ▸ h.1.mapsTo hx⟩
    obtain ⟨y, hy, hyx⟩ := h.1.surjOn hx
    rw [← hστ hy] at hyx
    exact τ.injective hyx ▸ hy
  have hmemσ : ∀ x, σ x ∈ s ↔ x ∈ s := fun _ => h.apply_mem_iff
  have heq : τ.subtypePerm hmem = σ.subtypePerm hmemσ := by
    ext ⟨z, hz⟩
    simpa using hστ hz
  refine ⟨τ.bijOn hmem, fun x hx y hy => ?_⟩
  have hxy := (sameCycle_subtypePerm (h := hmemσ) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)).mpr (h.2 hx hy)
  rw [← heq] at hxy
  exact sameCycle_subtypePerm.mp hxy

open _root_.Finset in
/-- A permutation of a finite type sends as many points from outside `p` into `p` as from
inside `p` out of it. -/
theorem card_filter_not_and_apply_eq [Fintype α] (p : α → Prop) [DecidablePred p] :
    #{x | ¬p x ∧ p (σ x)} = #{x | ¬p (σ x) ∧ p x} := by
  have hσ : #{x | p (σ x)} = #{x | p x} := card_equiv σ fun x ↦ by simp
  have h₁ := card_filter_add_card_filter_not (s := {x | p x}) fun x ↦ p (σ x)
  have h₂ := card_filter_add_card_filter_not (s := {x | p (σ x)}) p
  simp only [filter_filter] at h₁ h₂
  have h₃ : #{x | p (σ x) ∧ p x} = #{x | p x ∧ p (σ x)} := by simp only [and_comm]
  have h₄ : #{x | p x ∧ ¬p (σ x)} = #{x | ¬p (σ x) ∧ p x} := by simp only [and_comm]
  have h₅ : #{x | p (σ x) ∧ ¬p x} = #{x | ¬p x ∧ p (σ x)} := by simp only [and_comm]
  omega

/-- For a permutation `σ` of a finite type and `f : α → ℕ`, the total decrease of `f` along
`x ↦ σ x` equals its total increase. -/
theorem sum_tsub_comp_eq_sum_comp_tsub [Fintype α] (f : α → ℕ) :
    ∑ x, (f x - f (σ x)) = ∑ x, (f (σ x) - f x) := by
  have h : ((∑ x, (f x - f (σ x)) : ℕ) : ℤ) - ((∑ x, (f (σ x) - f x) : ℕ) : ℤ) = 0 := by
    push_cast [← Finset.sum_sub_distrib]
    simp_rw [Nat.cast_sub_sub_cast_sub]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun x ↦ (f x : ℤ)), sub_self]
  omega

/-- For a permutation `σ` of a finite type, the difference `x ↦ c (σ⁻¹ x) - c x` sums to zero. -/
theorem sum_comp_symm_sub_eq_zero [Fintype α] {M : Type*} [AddCommGroup M] (c : α → M) :
    ∑ x, (c (σ.symm x) - c x) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ.symm c, sub_self]

/-- Summation by parts along a permutation `σ` of a finite type: twice the pairing of the
difference `x ↦ c (σ⁻¹ x) - c x` with `c` is minus the sum of the squares of that difference. -/
theorem two_mul_sum_comp_symm_sub_mul_self [Fintype α] {R : Type*} [CommRing R] (c : α → R) :
    2 * ∑ x, (c (σ.symm x) - c x) * c x = -∑ x, (c (σ.symm x) - c x) ^ 2 := by
  rw [Finset.mul_sum, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib,
    ← σ.sum_comp_symm_sub_eq_zero fun x ↦ c x ^ 2]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

variable {σ} in
/-- A permutation that fixes every point other than `x` also fixes `x`, and is therefore the
identity. -/
theorem eq_one_of_forall_ne_apply_eq_self (x : α) (h : ∀ y ≠ x, σ y = y) : σ = 1 := by
  ext y
  rw [one_apply]
  by_cases hy : y = x
  · subst hy
    by_contra hne
    exact hne (σ.injective (h (σ y) hne))
  · exact h y hy

variable {σ} {a b x : α} in
/-- Two points exchanged by a permutation form a whole cycle. -/
theorem sameCycle_iff_mem_pair_of_exchange (ha : σ a = b) (hb : σ b = a) :
    σ.SameCycle x a ↔ x ∈ ({a, b} : Set α) := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := h.symm
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, ha] using
      zpow_apply_eq_of_apply_apply_eq_self (f := σ) (x := a) (by rw [ha, hb]) i
  · rintro (rfl | rfl)
    · exact SameCycle.refl _ _
    · rw [← ha]
      exact (SameCycle.refl _ _).apply_left

variable {σ} in
/-- A transposition is an involution. -/
theorem IsSwap.mul_self_eq_one [DecidableEq α] (hσ : σ.IsSwap) : σ * σ = 1 := by
  obtain ⟨a, b, -, rfl⟩ := hσ
  exact swap_mul_self a b

end Equiv.Perm

namespace Equiv

/-- Right multiplication by `a` is a single cycle on the whole group exactly when `a` generates
the group. -/
@[to_additive /-- Right addition of `a` is a single cycle on the whole group exactly when `a`
generates the group. -/]
theorem isCycleOn_mulRight_univ_iff {G : Type*} [Group G] {a : G} :
    (Equiv.mulRight a).IsCycleOn _root_.Set.univ ↔ Subgroup.zpowers a = ⊤ := by
  simp only [Subgroup.eq_top_iff', Subgroup.mem_zpowers_iff]
  refine ⟨fun h y => ?_, fun h => ⟨(Equiv.mulRight a).bijective.bijOn_univ, fun x _ y _ => ?_⟩⟩
  · obtain ⟨k, hk⟩ := h.2 (Set.mem_univ 1) (Set.mem_univ y)
    exact ⟨k, by simpa using hk⟩
  · obtain ⟨k, hk⟩ := h (x⁻¹ * y)
    exact ⟨k, by simp [hk]⟩

end Equiv

namespace Equiv

section CycleQuotient

open Equiv.Perm

/-- An equivalence conjugating two permutations transports their cycle quotients. -/
def sameCycleQuotientCongr {α β : Type*} (e : α ≃ β)
    {σ : Perm α} {τ : Perm β} (h : τ = e.permCongr σ) :
    Quotient (SameCycle.setoid σ) ≃ Quotient (SameCycle.setoid τ) :=
  Quotient.congr e fun _ _ => by
    rw [h]
    exact (sameCycle_permCongr σ e).symm

/-- Cycle-quotient transport sends a class to the class of its transported representative. -/
@[simp] theorem sameCycleQuotientCongr_mk {α β : Type*} (e : α ≃ β)
    {σ : Perm α} {τ : Perm β} (h : τ = e.permCongr σ) (x : α) :
    sameCycleQuotientCongr e h (Quotient.mk _ x) = Quotient.mk _ (e x) := (rfl)

/-- Identity conjugacy induces identity transport of cycle quotients. -/
@[simp] theorem sameCycleQuotientCongr_refl {α : Type*} (σ : Perm α) :
    sameCycleQuotientCongr (Equiv.refl α) (σ := σ) (by ext x; simp) =
      Equiv.refl _ := by
  ext q
  induction q using Quotient.inductionOn with
  | _ x => rfl

/-- Inverting cycle-quotient transport reverses the conjugating equivalence. -/
@[simp] theorem sameCycleQuotientCongr_symm {α β : Type*} (e : α ≃ β)
    {σ : Perm α} {τ : Perm β} (h : τ = e.permCongr σ) :
    (sameCycleQuotientCongr e h).symm =
      sameCycleQuotientCongr e.symm (by ext x; simp [h]) := by
  ext q
  induction q using Quotient.inductionOn with
  | _ x => rfl

/-- Transport of cycle quotients respects composition of conjugating equivalences. -/
theorem sameCycleQuotientCongr_trans {α β γ : Type*} (e : α ≃ β) (f : β ≃ γ)
    {σ : Perm α} {τ : Perm β} {υ : Perm γ}
    (he : τ = e.permCongr σ) (hf : υ = f.permCongr τ) :
    (sameCycleQuotientCongr e he).trans (sameCycleQuotientCongr f hf) =
      sameCycleQuotientCongr (e.trans f) (by ext x; simp [hf, he]) := by
  ext q
  induction q using Quotient.inductionOn with
  | _ x => rfl

end CycleQuotient

end Equiv

namespace TauCeti

open Equiv Equiv.Perm

variable {α σ : Type*}

/-- Colourings fixed by a permutation are exactly the colourings of its cycles. -/
def invariantColouringEquiv (π : Perm α) :
    (Quotient (SameCycle.setoid π) → σ) ≃ {f : α → σ // f ∘ π = f} where
  toFun g := ⟨fun a => g (Quotient.mk _ a), funext fun a =>
    congrArg g (Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl π a)))⟩
  invFun f := Quotient.lift f.val fun _ _ h =>
    SameCycle.apply_eq_of_apply_eq h (congrFun f.property)
  left_inv _ := funext fun c => Quotient.inductionOn c fun _ => rfl
  right_inv _ := rfl

/-- The colouring corresponding to a map on cycles evaluates at the cycle containing the point. -/
@[simp]
theorem invariantColouringEquiv_apply_coe (π : Perm α)
    (g : Quotient (SameCycle.setoid π) → σ) (a : α) :
    (invariantColouringEquiv π g : α → σ) a = g (Quotient.mk _ a) :=
  (rfl)

/-- The map on cycles corresponding to an invariant colouring evaluates at a cycle by evaluating
the colouring at any point in that cycle. -/
@[simp]
theorem invariantColouringEquiv_symm_apply (π : Perm α)
    (f : {f : α → σ // f ∘ π = f}) (a : α) :
    (invariantColouringEquiv π).symm f (Quotient.mk _ a) = f.val a :=
  congrFun (congrArg Subtype.val ((invariantColouringEquiv π).apply_symm_apply f)) a

/-- Precomposing a function with a permutation preserves the cardinality of each fiber. -/
theorem card_filter_comp_perm {ι : Type*} [Fintype α] [DecidableEq ι]
    (f : α → ι) (g : Perm α) (i : ι) :
    (Finset.univ.filter fun a => f (g a) = i).card =
      (Finset.univ.filter fun a => f a = i).card :=
  Finset.card_equiv g fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- A transposition of two points outside `s` maps the complement of `s` to itself. -/
theorem swap_apply_notMem {α : Type*} [DecidableEq α] {s : Finset α} {a b z : α}
    (ha : a ∉ s) (hb : b ∉ s) (hz : z ∉ s) : Equiv.swap a b z ∉ s := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption

/-- Any ordered pair of distinct points outside `s` can be carried to another such pair by a
permutation fixing `s` pointwise. -/
theorem exists_pair_perm_fixed {α : Type*} {s : Set α}
    {i j i' j' : α} (hij : i ≠ j) (hi'j' : i' ≠ j')
    (hi : i ∉ s) (hj : j ∉ s) (hi' : i' ∉ s) (hj' : j' ∉ s) :
    ∃ perm : Equiv.Perm α, (∀ a ∈ s, perm a = a) ∧ perm i = i' ∧ perm j = j' := by
  classical
  let τ := Equiv.swap i i'
  let υ := Equiv.swap (τ j) j'
  have hτs (a : α) (ha : a ∈ s) : τ a = a :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ ha)) (fun h => hi' (h ▸ ha))
  have hτj : τ j ∉ s := by
    by_cases hji' : j = i'
    · simpa [τ, hji'] using hi
    · simpa [τ, Equiv.swap_apply_of_ne_of_ne hij.symm hji'] using hj
  have hτji' : τ j ≠ i' := by
    intro h
    exact hij (τ.injective ((Equiv.swap_apply_left i i').trans h.symm))
  refine ⟨τ.trans υ, ?_, ?_, ?_⟩
  · intro a ha
    simp only [Equiv.trans_apply]
    rw [hτs a ha]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => hτj (h ▸ ha)) (fun h => hj' (h ▸ ha))
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hτji'.symm hi'j'
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- Two points of an involutive permutation lie in one cycle exactly when they coincide or
one is the image of the other. -/
theorem _root_.Function.Involutive.sameCycle_iff {α : Type*} {f : Equiv.Perm α}
    (hf : Function.Involutive f) (x y : α) :
    f.SameCycle x y ↔ x = y ∨ x = f y := by
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
    Equiv.Perm.sameCycle_iff_mem_pair_of_exchange (σ := f) (x := x) (a := y) rfl (hf y)

/-- An involutive permutation of an infinite type has infinitely many orbits, since each orbit has
at most two points. -/
theorem _root_.Equiv.Perm.infinite_quotient_sameCycle_of_involutive {α : Type*} [Infinite α]
    {f : Equiv.Perm α} (hf : Function.Involutive f) :
    Infinite (Quotient (Equiv.Perm.SameCycle.setoid f)) := by
  by_contra hQ
  rw [not_infinite_iff_finite] at hQ
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber
    (Quotient.mk (Equiv.Perm.SameCycle.setoid f) : α → _)
  refine (Set.infinite_coe_iff.mp hq) ((Set.toFinite {q.out, f q.out}).subset fun a ha => ?_)
  have hq' : f.SameCycle q.out a :=
    Quotient.exact (s := Equiv.Perm.SameCycle.setoid f) (q.out_eq.trans ha.symm)
  exact (hf.sameCycle_iff a q.out).mp hq'.symm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A permutation moves all but one point exactly when it has a unique fixed point. -/
theorem card_support_add_one_eq_card_iff_existsUnique_fixedPoint (σ : Equiv.Perm α) :
    σ.supportFinset.card + 1 = Fintype.card α ↔ ∃! x : α, σ x = x := by
  have hfixed : (∃! x : α, x ∈ σ.supportFinsetᶜ) ↔ ∃! x : α, σ x = x := by
    simp only [Finset.mem_compl, Equiv.Perm.notMem_supportFinset_iff]
  rw [← hfixed, ← Finset.card_eq_one_iff_existsUnique, Finset.card_compl]
  omega

/-- Whenever `a` and `c` are both distinct from `b`, the transpositions `(a b)` and `(b c)`
satisfy the braid relation. The two points `a` and `c` need not be distinct: for `a = c` both
sides are `(a b)`. -/
theorem swap_braid {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hcb : c ≠ b) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
      Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
  rcases eq_or_ne a c with rfl | hac
  · rw [Equiv.swap_comm b a]
  · calc Equiv.swap a b * Equiv.swap b c * Equiv.swap a b
        = Equiv.swap b a * Equiv.swap c b * Equiv.swap b a := by
          rw [Equiv.swap_comm a b, Equiv.swap_comm b c]
      _ = Equiv.swap a c := Equiv.swap_mul_swap_mul_swap hcb (Ne.symm hac)
      _ = Equiv.swap c a := Equiv.swap_comm a c
      _ = Equiv.swap b c * Equiv.swap a b * Equiv.swap b c :=
          (Equiv.swap_mul_swap_mul_swap hab hac).symm

/-- The product `Equiv.swap a b * Equiv.swap b c` of two transpositions sharing the point `b`
carries `a` to `b`. Together with `TauCeti.swap_mul_swap_apply_middle` and
`TauCeti.swap_mul_swap_apply_right` this evaluates that product, which for three distinct points
is the three-cycle `a ↦ b ↦ c ↦ a`, at each of the three points it moves. -/
@[simp]
theorem swap_mul_swap_apply_left {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b)
    (hca : c ≠ a) : (Equiv.swap a b * Equiv.swap b c) a = b := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hca.symm, Equiv.swap_apply_left]

/-- The product `Equiv.swap a b * Equiv.swap b c` of two transpositions sharing the point `b`
carries `b` to `c`, the point the second transposition moves it to. -/
@[simp]
theorem swap_mul_swap_apply_middle {α : Type*} [DecidableEq α] {a b c : α} (hca : c ≠ a)
    (hcb : c ≠ b) : (Equiv.swap a b * Equiv.swap b c) b = c := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hca hcb]

/-- The product `Equiv.swap a b * Equiv.swap b c` of two transpositions sharing the point `b`
carries `c` to `a`, through the shared point `b`; no distinctness is needed for this value. -/
@[simp]
theorem swap_mul_swap_apply_right {α : Type*} [DecidableEq α] (a b c : α) :
    (Equiv.swap a b * Equiv.swap b c) c = a := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]

/-- **A permutation along an injection extends to a permutation of the ambient type.** Given an
injection `e : α → γ`, every permutation `σ` of `α` is realized along `e` by some
`ρ : Equiv.Perm γ`. This is `Equiv.Perm.viaEmbedding` stated in terms of the underlying function
of the injection, which is the form a consumer reindexing along `e` needs. -/
theorem exists_perm_apply_eq {α γ : Type*} {e : α → γ} (he : Function.Injective e)
    (σ : Equiv.Perm α) : ∃ ρ : Equiv.Perm γ, ∀ a, ρ (e a) = e (σ a) :=
  ⟨σ.viaEmbedding ⟨e, he⟩, fun a => Equiv.Perm.viaEmbedding_apply (ι := ⟨e, he⟩) σ a⟩

/-- **Two permutations along disjoint injections extend to one permutation of the ambient type.**
Given injections `e : α → γ` and `f : β → γ` with disjoint ranges, every pair of permutations
`σ` of `α` and `τ` of `β` is realized by a single `ρ : Equiv.Perm γ` which acts as `σ` along `e`
and as `τ` along `f`. -/
theorem exists_perm_apply_eq_of_disjoint_range {α β γ : Type*} {e : α → γ} {f : β → γ}
    (he : Function.Injective e) (hf : Function.Injective f)
    (hd : Disjoint (Set.range e) (Set.range f)) (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    ∃ ρ : Equiv.Perm γ, (∀ a, ρ (e a) = e (σ a)) ∧ ∀ b, ρ (f b) = f (τ b) := by
  -- `Function.Embedding.coeFn_mk` is what carries a statement about the bundled embedding
  -- `⟨e, he⟩` over to the function `e` it is built from.
  have hrange_e : Set.range (⟨e, he⟩ : α ↪ γ) = Set.range e := by
    rw [Function.Embedding.coeFn_mk]
  have hrange_f : Set.range (⟨f, hf⟩ : β ↪ γ) = Set.range f := by
    rw [Function.Embedding.coeFn_mk]
  have hone : ∀ a, σ.viaEmbedding ⟨e, he⟩ (e a) = e (σ a) :=
    fun a => Equiv.Perm.viaEmbedding_apply (ι := ⟨e, he⟩) σ a
  have htwo : ∀ b, τ.viaEmbedding ⟨f, hf⟩ (f b) = f (τ b) :=
    fun b => Equiv.Perm.viaEmbedding_apply (ι := ⟨f, hf⟩) τ b
  refine ⟨σ.viaEmbedding ⟨e, he⟩ * τ.viaEmbedding ⟨f, hf⟩, fun a => ?_, fun b => ?_⟩
  · have hmem : e a ∉ Set.range (⟨f, hf⟩ : β ↪ γ) :=
      hrange_f ▸ Set.disjoint_left.mp hd ⟨a, rfl⟩
    rw [Equiv.Perm.mul_apply,
      Equiv.Perm.viaEmbedding_apply_of_notMem (ι := ⟨f, hf⟩) _ _ hmem, hone]
  · have hmem : f (τ b) ∉ Set.range (⟨e, he⟩ : α ↪ γ) :=
      hrange_e ▸ Set.disjoint_right.mp hd ⟨τ b, rfl⟩
    rw [Equiv.Perm.mul_apply, htwo,
      Equiv.Perm.viaEmbedding_apply_of_notMem (ι := ⟨e, he⟩) _ _ hmem]

/-- **Families with the same equality pattern are related by a fiber-preserving permutation.**
If two finite families `a b : ι → β` have the same pattern of equalities between their entries,
and corresponding entries lie in the same fiber of `c : β → γ`, then some permutation of `β`
preserving every fiber of `c` carries `a` to `b`. Repeated entries are allowed, and `β` may be
infinite. With `c` constant this is a permutation of `β` carrying `a` to `b`. -/
theorem exists_perm_apply_eq_of_eq_iff {ι β γ : Type*} [Finite ι] (c : β → γ) {a b : ι → β}
    (hab : ∀ i j, a i = a j ↔ b i = b j) (hc : ∀ i, c (a i) = c (b i)) :
    ∃ σ : Equiv.Perm β, (∀ x, c (σ x) = c x) ∧ ∀ i, σ (a i) = b i := by
  classical
  -- The entries of `b`, read as a function of the entries of `a`.
  let g : Set.range a → β := fun x => b x.property.choose
  have hg (i : ι) : g ⟨a i, i, rfl⟩ = b i :=
    (hab _ _).mp (⟨a i, i, rfl⟩ : Set.range a).property.choose_spec
  have hg_inj : Function.Injective g := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hij
    rw [hg, hg] at hij
    exact Subtype.ext ((hab i j).mpr hij)
  have hcg (x : Set.range a) : c (g x) = c x := by
    obtain ⟨_, i, rfl⟩ := x
    rw [hg, hc]
  -- Extend `g` separately on each fiber of `c`.
  have hfiber (k : γ) : ∃ τ : Equiv.Perm {y // c y = k},
      ∀ x : {x : Set.range a // c x = k}, (τ ⟨x.val, x.property⟩ : β) = g x.val := by
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair
      (fun x : {x : Set.range a // c x = k} => (⟨x.val, x.property⟩ : {y // c y = k}))
      (fun x => ⟨g x.val, (hcg x.val).trans x.property⟩)
      (fun _ _ hxy => Subtype.ext (Subtype.ext (Subtype.mk.inj hxy)))
      (fun _ _ hxy => Subtype.ext (hg_inj (Subtype.mk.inj hxy)))
    exact ⟨τ, fun x => congrArg Subtype.val (hτ x)⟩
  choose τ hτ using hfiber
  refine ⟨Equiv.ofFiberEquiv τ, Equiv.ofFiberEquiv_map τ, fun i => ?_⟩
  exact (hτ (c (a i)) ⟨⟨a i, i, rfl⟩, rfl⟩).trans (hg i)

/-- Two finite families have the same kernel, that is the same pattern of equal entries, exactly
when some permutation of the target carries one to the other. -/
theorem _root_.Setoid.ker_eq_ker_iff_exists_perm_comp_eq {ι β : Type*} [Finite ι] {a b : ι → β} :
    Setoid.ker a = Setoid.ker b ↔ ∃ σ : Equiv.Perm β, σ ∘ a = b := by
  constructor
  · intro h
    obtain ⟨σ, -, hσ⟩ := exists_perm_apply_eq_of_eq_iff (fun _ : β ↦ ()) (a := a) (b := b)
      (fun i j ↦ by rw [← Setoid.ker_def, h, Setoid.ker_def]) fun _ ↦ rfl
    exact ⟨σ, funext hσ⟩
  · rintro ⟨σ, rfl⟩
    ext i j
    simp [Setoid.ker_def]

/-- A signed permutation sum vanishes if its summand is invariant under a fixed transposition.
This pairs each ordering with its translate by that odd involution. -/
theorem sum_sign_smul_eq_zero_of_mul_swap {M : Type*} [AddCommGroup M]
    (F : Perm α → M) (i j : α) (hij : i ≠ j)
    (hF : ∀ σ, F (σ * swap i j) = F σ) : ∑ σ : Perm α, σ.sign • F σ = 0 := by
  refine Finset.sum_involution (fun σ _ ↦ σ * swap i j) (fun σ _ ↦ ?_)
    (fun σ _ _ ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) (fun σ _ ↦ by simp [mul_assoc])
  · rw [hF, Perm.sign_mul, Perm.sign_swap hij]
    simp [Units.smul_def]
  · rw [Ne, mul_eq_left, swap_eq_one_iff]
    exact hij

/-- Alternating a signed sum over the permutations of `α` a second time, along any
sign-preserving map `ext` from the permutations of `β`, only multiplies it by the number of
permutations of `β`. With `ext` the
extension of permutations of a block of indices by the identity, this is the statement that the
alternatization of a partially alternatized multilinear map is a multiple of the alternatization. -/
theorem sum_sign_smul_sum_sign_smul_eq_card_nsmul {β M : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup M] (ext : Perm β → Perm α) (hext : ∀ τ, sign (ext τ) = sign τ)
    (T : Perm α → M) :
    ∑ σ : Perm α, sign σ • ∑ τ : Perm β, sign τ • T (σ * ext τ) =
      Fintype.card (Perm β) • ∑ σ : Perm α, sign σ • T σ := by
  have h (τ : Perm β) : (Units.coeHom ℤ).comp sign (ext τ)⁻¹ * (sign τ : ℤ) = 1 := by
    simp [hext, ← Units.val_mul]
  have key := ((Units.coeHom ℤ).comp sign).sum_map_smul_sum_smul_mul_right .univ ext
    (fun τ ↦ (sign τ : ℤ)) T fun _ ↦ .all _ _
  rw [Finset.sum_congr rfl fun τ _ ↦ h τ, Finset.sum_const, Finset.card_univ, nsmul_one,
    natCast_zsmul] at key
  simpa only [MonoidHom.comp_apply, Units.coeHom_apply, ← Units.smul_def] using key

/-- Expansion of a signed sum over the permutations of `Fin (n + 1)` along the slot that receives
the first entry: rearranging `Fin.cons x w` by all permutations is the same as inserting `x` at
each position `j`, with sign `(-1) ^ j`, into all rearrangements of `w`. Applied to the summand of
an alternatization, this expands the alternatization along its first argument, in the manner of
the Laplace expansion of a determinant along a column. -/
theorem sum_sign_smul_cons_comp_eq_sum_insertNth {α M : Type*} [AddCommGroup M] {n : ℕ}
    (g : (Fin (n + 1) → α) → M) (x : α) (w : Fin n → α) :
    ∑ σ : Perm (Fin (n + 1)), sign σ • g (Fin.cons x w ∘ σ) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        ∑ τ : Perm (Fin n), sign τ • g (j.insertNth x (w ∘ τ)) := by
  cases n with
  | zero => simp [Fin.insertNth_zero']
  | succ n =>
  -- Reindex by Mathlib's `decomposeFin'`: `(decomposeFin'Symm j τ⁻¹)⁻¹` sends `j` to `0` and
  -- `j.succAbove m` to `(τ m).succ`, so it rearranges `Fin.cons x w` into
  -- `j.insertNth x (w ∘ τ)`, and its sign is `(-1) ^ j * sign τ`.
  symm
  simp_rw [Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.prodCongr (Equiv.refl _) (Equiv.inv _)).trans
    (decomposeFin'.symm.trans (Equiv.inv _))) _ _ fun ⟨j, τ⟩ => ?_
  have hcomp : Fin.cons x w ∘ ⇑((decomposeFin'Symm j τ⁻¹)⁻¹) = j.insertNth x (w ∘ τ) := by
    rw [Fin.eq_insertNth_iff]
    refine ⟨by simp, funext fun m => ?_⟩
    have : (decomposeFin'Symm j τ⁻¹)⁻¹ (j.succAbove m) = (τ m).succ :=
      Perm.inv_eq_iff_eq.mpr (by simp)
    simp only [Fin.removeNth, Function.comp_apply, this, Fin.cons_succ]
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq,
    Equiv.inv_apply, decomposeFin'_symm]
  rw [hcomp, Perm.sign_inv, sign_decomposeFin'Symm, Perm.sign_inv, mul_smul]
  simp [Units.smul_def]

/-- Expansion of a signed sum over the permutations of `Fin (n + 1)` along the entry moved to the
front: rearranging `w` by all permutations is the same as moving each entry `w j` to the front,
with sign `(-1) ^ j`, followed by all rearrangements of the remaining entries `j.removeNth w`.
This is the expansion of an alternatization along the entry placed in its first argument. -/
theorem sum_sign_smul_comp_eq_sum_cons_removeNth {α M : Type*} [AddCommGroup M] {n : ℕ}
    (g : (Fin (n + 1) → α) → M) (w : Fin (n + 1) → α) :
    ∑ σ : Perm (Fin (n + 1)), sign σ • g (w ∘ σ) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        ∑ τ : Perm (Fin n), sign τ • g (Fin.cons (w j) (j.removeNth w ∘ τ)) := by
  cases n with
  | zero =>
    -- Both permutation groups are trivial and `Fin.cons (w 0) (Fin.removeNth 0 w) = w`.
    have h1 : ∀ σ : Perm (Fin (0 + 1)), σ = 1 := fun σ => Equiv.ext fun i => Fin.ext (by omega)
    rw [Fintype.sum_eq_single 1 (fun σ hσ => (hσ (h1 σ)).elim), Fin.sum_univ_one,
      Fintype.sum_eq_single 1 (fun σ hσ => (hσ (Subsingleton.elim _ _)).elim)]
    simp only [Perm.sign_one, Perm.coe_one, Function.comp_id, one_smul, Fin.val_zero, pow_zero]
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  | succ n =>
  -- Reindex by Mathlib's `decomposeFin'`: `decomposeFin'Symm j τ` sends `0` to `j` and `m.succ`
  -- to `j.succAbove (τ m)`, so it rearranges `w` into `Fin.cons (w j) (j.removeNth w ∘ τ)`,
  -- and its sign is `(-1) ^ j * sign τ`.
  simp_rw [Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv decomposeFin'.symm _ _ fun ⟨j, τ⟩ => ?_
  have hcomp : w ∘ decomposeFin'Symm j τ = Fin.cons (w j) (j.removeNth w ∘ τ) := by
    funext m
    cases m using Fin.cases <;> simp [Fin.removeNth]
  rw [decomposeFin'_symm, hcomp, sign_decomposeFin'Symm, mul_smul]
  simp [Units.smul_def]

/-- Expansion of a signed sum over the permutations of `Fin (n + 1)` along the entry moved to an
arbitrary slot `p`: rearranging `w` by all permutations is, up to the sign `(-1) ^ p`, the same as
inserting each entry `w j` at `p`, with sign `(-1) ^ j`, into all rearrangements of the remaining
entries `j.removeNth w`. -/
theorem sum_sign_smul_comp_eq_sum_insertNth_removeNth {α M : Type*} [AddCommGroup M] {n : ℕ}
    (g : (Fin (n + 1) → α) → M) (w : Fin (n + 1) → α) (p : Fin (n + 1)) :
    ∑ σ : Perm (Fin (n + 1)), sign σ • g (w ∘ σ) =
      (-1 : ℤ) ^ (p : ℕ) • ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        ∑ τ : Perm (Fin n), sign τ • g (p.insertNth (w j) (j.removeNth w ∘ τ)) := by
  -- Precomposing with `p.cycleRange` moves the front slot to `p` and costs the sign `(-1) ^ p`.
  have h := sum_sign_smul_comp_eq_sum_cons_removeNth (fun u => g (u ∘ p.cycleRange)) w
  simp only [Function.comp_assoc, Fin.cons_comp_cycleRange] at h
  rw [← h, ← Fintype.sum_equiv (Equiv.mulRight p.cycleRange)
    (fun σ => sign (σ * p.cycleRange) • g (w ∘ ⇑(σ * p.cycleRange))) _ fun σ => rfl]
  simp only [sign_mul, Fin.sign_cycleRange, Perm.coe_mul, mul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_comm, Units.smul_def ((-1) ^ (p : ℕ))]
  simp

end TauCeti

/-! ### Removing a transposition from an involution -/

namespace Function.Involutive

open Equiv (Perm)

variable {α : Type*} [DecidableEq α] {σ : Perm α}

/-- Removing the pair `{a, σ a}` from an involution `σ` fixes its two points and keeps every other
pair: `Equiv.swap a (σ a) * σ` agrees with `σ` away from `a` and `σ a`. -/
theorem swap_mul_apply_eq_self_or (hσ : Function.Involutive σ) (a x : α) :
    ((x = a ∨ x = σ a) ∧ (Equiv.swap a (σ a) * σ) x = x) ∨
      (x ≠ a ∧ x ≠ σ a ∧ (Equiv.swap a (σ a) * σ) x = σ x) := by
  by_cases hxa : x = a
  · subst hxa
    simp
  by_cases hxc : x = σ a
  · subst hxc
    simp [hσ a]
  refine Or.inr ⟨hxa, hxc, Equiv.swap_apply_of_ne_of_ne ?_ ?_⟩
  · exact fun h => hxc (by rw [← h]; exact (hσ x).symm)
  · exact fun h => hxa (σ.injective h)

/-- Removing a pair `{a, σ a}` from an involution `σ` leaves an involution. -/
theorem swap_mul (hσ : Function.Involutive σ) (a : α) :
    Function.Involutive (Equiv.swap a (σ a) * σ) := by
  intro x
  rcases hσ.swap_mul_apply_eq_self_or a x with ⟨-, hx⟩ | ⟨hxa, hxc, hx⟩
  · rw [hx, hx]
  rcases hσ.swap_mul_apply_eq_self_or a (σ x) with ⟨hy, -⟩ | ⟨-, -, hy⟩
  · rcases hy with hy | hy
    · exact (hxc (by rw [← hy, hσ x])).elim
    · exact (hxa (σ.injective hy)).elim
  · rw [hx, hy, hσ x]

/-- Putting a removed pair back: `σ = (Equiv.swap a (σ a) * σ) * Equiv.swap a (σ a)` for an
involution `σ`. -/
theorem swap_mul_mul_swap (hσ : Function.Involutive σ) (a : α) :
    Equiv.swap a (σ a) * σ * Equiv.swap a (σ a) = σ := by
  rw [mul_assoc, Equiv.mul_swap_eq_swap_mul, hσ a, Equiv.swap_comm, Equiv.swap_mul_self_mul]

end Function.Involutive

namespace Equiv.Perm

/-- If a type admits a transposition, it has at least two distinct elements. -/
theorem IsSwap.nontrivial {α : Type*} [DecidableEq α] {τ : Perm α} (hτ : τ.IsSwap) :
    Nontrivial α := by
  obtain ⟨x, y, hxy, -⟩ := hτ
  exact ⟨⟨x, y, hxy⟩⟩

/-- On a finite type admitting a transposition, the cardinality is at least `2`. -/
theorem IsSwap.two_le_card {α : Type*} [Fintype α] [DecidableEq α] {τ : Perm α} (hτ : τ.IsSwap) :
    2 ≤ Fintype.card α := by
  have := hτ.nontrivial
  exact Fintype.one_lt_card

/-- A nontrivial permutation of a finite linear order moves some element strictly downward. -/
theorem exists_apply_lt_of_ne_one {α : Type*} [LinearOrder α] [Finite α] {σ : Perm α}
    (hσ : σ ≠ 1) : ∃ x, σ x < x := by
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra! h
    exact hσ (Perm.ext h)
  obtain ⟨b, -, hb⟩ :=
    Function.exists_apply_lt_of_mem_periodicPts (σ.injective.mem_periodicPts x) hx
  exact ⟨b, hb⟩

/-- A nontrivial permutation of a finite linear order moves some element strictly upward. -/
theorem exists_lt_apply_of_ne_one {α : Type*} [LinearOrder α] [Finite α] {σ : Perm α}
    (hσ : σ ≠ 1) : ∃ x, x < σ x :=
  exists_apply_lt_of_ne_one (α := αᵒᵈ) hσ

/-- A monotone permutation of a well-ordered type, for instance of a finite linear order, is the
identity. -/
theorem eq_one_of_monotone {α : Type*} [LinearOrder α] [WellFoundedLT α] {π : Equiv.Perm α}
    (h : Monotone π) : π = 1 :=
  Equiv.ext fun x ↦ by
    simpa using DFunLike.congr_fun (Subsingleton.elim
      ((h.strictMono_of_injective π.injective).orderIsoOfSurjective π π.surjective) (.refl α)) x

/-- For any permutation `σ` of a linear order and distinct `i ≠ j`, either `σ i < σ j` or
`(σ * Equiv.swap i j) i < (σ * Equiv.swap i j) j`. -/
theorem lt_or_mul_swap_lt {α : Type*} [LinearOrder α] (σ : Perm α) {i j : α} (h : i ≠ j) :
    σ i < σ j ∨ (σ * Equiv.swap i j) i < (σ * Equiv.swap i j) j :=
  (σ.injective.ne h).lt_or_gt.imp id fun hlt ↦ by simpa using hlt

/-- The inverse of `σ * Equiv.swap i j` equals `σ⁻¹ * Equiv.swap (σ i) (σ j)`. -/
theorem mul_swap_inv {α : Type*} [DecidableEq α] (σ : Perm α) (i j : α) :
    (σ * Equiv.swap i j)⁻¹ = σ⁻¹ * Equiv.swap (σ i) (σ j) := by
  rw [Equiv.mul_swap_eq_swap_mul, mul_inv_rev, Equiv.swap_inv]

/-- Relabelling a family `f` along `σ` moves its value at `a` to `σ a`: if `σ a = b`, then
`(f ∘ σ⁻¹) b = f a`. -/
theorem comp_inv_apply_of_apply_eq {α : Type*} {β : Sort*} (f : α → β) {σ : Perm α} {a b : α}
    (h : σ a = b) : (f ∘ ⇑σ⁻¹) b = f a := by
  rw [Function.comp_apply, inv_eq_iff_eq.mpr h.symm]

end Equiv.Perm
