/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.Data.Multiset.Bind
import TauCeti.Dynamics.PeriodicPts.Basic

/-!
# Cycles of permutations intertwined by a map

Let `f : α → β` intertwine a permutation `σ` of `α` with a permutation `τ` of `β`, that is
`f (σ x) = τ (f x)` for every `x` (`Function.Semiconj f σ τ`). Then `f` carries the cycle of `x`
onto the cycle of `f x`, going round it a whole number of times. This file records the resulting
relations between the cycle data of `σ` and of `τ`. The length of the cycle of `f x` divides the
length of the cycle of `x` (`Function.Semiconj.minimalPeriod_dvd`), and moreover:

* `Function.Semiconj.sameCycle_iff_of_injective`: if `f` is injective, then it carries distinct
  cycles to distinct cycles. In particular a restriction of a permutation to an invariant set keeps
  the minimal periods (`Equiv.Perm.minimalPeriod_subtypePerm`).
* `Function.Semiconj.ncard_sameCycle_and_eq_mul_minimalPeriod`: the length of the
  cycle of `x` is the length of the cycle of `f x` times the number of points of the cycle of `x`
  that lie in the fibre of `f` through `x`.
* `Function.Semiconj.fullCycleType_eq_sum`: the cycle type of `σ`, fixed points included, is
  assembled from the cycles of `τ`. A cycle of `τ` of length `k` through `y` contributes `k` times
  the cycle lengths of `σ ^ k` on the fibre of `f` over `y`.
* `TauCeti.orbitCount_le_mul_orbitCount_of_semiconj`: if every fibre of `f` has at most `s`
  points, then `σ` has at most `s` times as many cycles as `τ`.

The typical instance is a permutation preserving a partition of `α` into blocks, with `f` the map
sending a point to its block and `τ` the induced permutation of the blocks. The cycle of a block
then has length the cycle length of any of its points divided by the number of points that cycle
has in the block.
-/

public section

open Equiv Equiv.Perm Function MulAction

variable {α β : Type*}

namespace Function.Semiconj

variable {f : α → β} {σ : Perm α} {τ : Perm β}

/-- An injective map intertwining two permutations carries distinct cycles to distinct cycles: two
points lie in one cycle iff their images do. -/
theorem sameCycle_iff_of_injective (h : Semiconj f σ τ) (hf : Injective f) {x y : α} :
    τ.SameCycle (f x) (f y) ↔ σ.SameCycle x y :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, hf ((h.perm_zpow_right k x).trans hk)⟩, fun hxy ↦ hxy.map h⟩

/-- The restriction of a permutation to an invariant set keeps the minimal periods. -/
@[simp]
theorem _root_.Equiv.Perm.minimalPeriod_subtypePerm {p : α → Prop} (hp : ∀ x, p (σ x) ↔ p x)
    (x : {x // p x}) : minimalPeriod (σ.subtypePerm hp) x = minimalPeriod σ x := by
  have hval : Semiconj Subtype.val (σ.subtypePerm hp) σ := fun x ↦ by rw [subtypePerm_apply]
  exact (hval.minimalPeriod_eq_of_injective Subtype.val_injective x).symm

/-- If `f` intertwines the permutations `σ` and `τ`, the points of the cycle of `x` that `f`
sends to `f x` form a single cycle of `σ ^ k`, where `k` is the length of the cycle of `f x`. -/
theorem setOf_sameCycle_and_eq (h : Semiconj f σ τ) (x : α) :
    {y | σ.SameCycle x y ∧ f y = f x} = {y | (σ ^ minimalPeriod τ (f x)).SameCycle x y} := by
  have hσ : ∀ i : ℤ, f ((σ ^ i) x) = (τ ^ i) (f x) := fun i ↦ by
    have hinv : Semiconj f ⇑(σ⁻¹) ⇑(τ⁻¹) := fun y ↦ by
      rw [Perm.eq_inv_iff_eq, ← h, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rcases i with i | i
    · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, coe_pow, coe_pow]
      exact h.iterate_right i x
    · rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, coe_pow, coe_pow]
      exact hinv.iterate_right _ x
  have hk : ∀ i : ℤ, (τ ^ i) (f x) = f x ↔ (minimalPeriod τ (f x) : ℤ) ∣ i := fun i ↦
    zpow_smul_eq_iff_minimalPeriod_dvd (a := τ) (b := f x)
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, rfl⟩, hfy⟩
    obtain ⟨j, rfl⟩ := (hk i).1 (by rw [← hσ, hfy])
    exact ⟨j, by rw [← zpow_natCast, ← _root_.zpow_mul]⟩
  · rintro ⟨j, rfl⟩
    rw [← zpow_natCast, ← _root_.zpow_mul]
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [hσ]
    exact (hk _).2 (dvd_mul_right _ _)

/-- **The cycle of a point wraps round the cycle of its image.** If `f` intertwines the
permutations `σ` and `τ`, the length of the cycle of `x` is the length of the cycle of `f x` times
the number of points of the cycle of `x` lying in the fibre of `f` through `x`. An infinite cycle
counts as having length `0`, and an infinite set of points as having `0` elements. -/
theorem ncard_sameCycle_and_eq_mul_minimalPeriod (h : Semiconj f σ τ) (x : α) :
    {y | σ.SameCycle x y ∧ f y = f x}.ncard * minimalPeriod τ (f x) = minimalPeriod σ x := by
  rw [h.setOf_sameCycle_and_eq, ncard_setOf_sameCycle, coe_pow,
    h.minimalPeriod_iterate_mul_minimalPeriod]

/-- If `f` intertwines the permutations `σ` and `τ` and `k` is the length of the cycle of `y`, then
`σ ^ k` preserves the fibre of `f` over `y`. -/
theorem apply_pow_minimalPeriod_eq_iff (h : Semiconj f σ τ) (y : β) (x : α) :
    f ((σ ^ minimalPeriod τ y) x) = y ↔ f x = y := by
  have hy : (τ ^ minimalPeriod τ y) y = y := by
    rw [coe_pow, iterate_minimalPeriod]
  rw [coe_pow, h.iterate_right _ x, ← coe_pow, (τ ^ minimalPeriod τ y).injective.eq_iff' hy]

/-- The return map of `σ` to the fibre of `f` over `y`: the restriction of `σ ^ k`, for `k` the
length of the cycle of `y` under `τ`. -/
private noncomputable abbrev fibrePerm (h : Semiconj f σ τ) (y : β) : Perm {x // f x = y} :=
  (σ ^ minimalPeriod τ y).subtypePerm (h.apply_pow_minimalPeriod_eq_iff y)

/-- Two points of one fibre lie on one cycle of `σ` exactly when they lie on one cycle of the
return map. -/
private theorem sameCycle_fibrePerm_iff (h : Semiconj f σ τ) {y : β} {x x' : {x // f x = y}} :
    (h.fibrePerm y).SameCycle x x' ↔ σ.SameCycle x.val x'.val := by
  have hset := Set.ext_iff.mp (h.setOf_sameCycle_and_eq x.val) x'.val
  simp only [Set.mem_ofPred_eq, x.property, x'.property, and_true] at hset
  rw [sameCycle_subtypePerm, hset]

/-- The length of a cycle of `σ` is its length under the return map times the length of the cycle
below. -/
private theorem minimalPeriod_fibrePerm_mul (h : Semiconj f σ τ) {y : β} (x : {x // f x = y}) :
    minimalPeriod (h.fibrePerm y) x * minimalPeriod τ y = minimalPeriod σ x.val := by
  rw [fibrePerm, minimalPeriod_subtypePerm, coe_pow,
    ← h.minimalPeriod_iterate_mul_minimalPeriod x.val, x.property]

/-- The cycles of `σ` are the cycles of the return maps to the fibres over one representative of
each cycle of `τ`. -/
private theorem exists_equiv_sigma_quotient_fibrePerm (h : Semiconj f σ τ) :
    ∃ e : (Σ q : orbitRel.Quotient (Subgroup.zpowers τ) β,
        Quotient (SameCycle.setoid (h.fibrePerm q.out))) ≃ Quotient (SameCycle.setoid σ),
      ∀ q x, e ⟨q, Quotient.mk _ x⟩ = Quotient.mk _ x.val := by
  refine ⟨Equiv.ofBijective (fun p ↦ Quotient.map Subtype.val
    (fun _ _ ↦ h.sameCycle_fibrePerm_iff.mp) p.2) ⟨?_, ?_⟩, fun _ _ ↦ rfl⟩
  · rintro ⟨q, ⟨x⟩⟩ ⟨r, ⟨y⟩⟩ hxy
    -- `SameCycle.setoid σ` relates two points when they are on the same cycle of `σ`.
    have hσ : σ.SameCycle x.val y.val := Quotient.exact hxy
    obtain rfl : q = r := (τ.existsUnique_sameCycle_orbitRel_out r.out).unique
      (by simpa only [x.property, y.property] using hσ.map h) (SameCycle.refl τ _)
    exact congrArg (Sigma.mk q) (Quotient.sound (h.sameCycle_fibrePerm_iff.mpr hσ))
  · rintro ⟨x⟩
    obtain ⟨q, hq, -⟩ := τ.existsUnique_sameCycle_orbitRel_out (f x)
    obtain ⟨i, hi⟩ := hq.symm
    have hx : f ((σ ^ i) x) = q.out := by rw [h.perm_zpow_right, hi]
    exact ⟨⟨q, Quotient.mk _ ⟨_, hx⟩⟩, Quotient.sound (SameCycle.symm ⟨i, rfl⟩)⟩

/-- **The cycle type of a permutation lying over another.** If `f` intertwines the permutations
`σ` and `τ`, a cycle of `τ` of length `k` through `y` contributes to the cycle type of `σ`, fixed
points included, the parts `a * k`, for `a` running over the parts of the cycle type of `σ ^ k` on
the fibre of `f` over `y`. -/
theorem fullCycleType_eq_sum [Fintype α] [DecidableEq α] [DecidableEq β]
    [Fintype (orbitRel.Quotient (Subgroup.zpowers τ) β)] (h : Semiconj f σ τ) :
    σ.fullCycleType = ∑ q : orbitRel.Quotient (Subgroup.zpowers τ) β,
      ((σ ^ minimalPeriod τ q.out).subtypePerm (p := fun x ↦ f x = q.out)
        (h.apply_pow_minimalPeriod_eq_iff q.out)).fullCycleType.map
          (· * minimalPeriod τ q.out) := by
  classical
  obtain ⟨e, he⟩ := h.exists_equiv_sigma_quotient_fibrePerm
  have hout (y) (x : {x // f x = y}) :
      minimalPeriod (h.fibrePerm y) (Quotient.mk (SameCycle.setoid (h.fibrePerm y)) x).out =
        minimalPeriod (h.fibrePerm y) x :=
    SameCycle.minimalPeriod_eq (Quotient.mk_out (s := SameCycle.setoid (h.fibrePerm y)) x)
  -- The cycle lengths of `σ`, listed over the cycles of the return maps.
  have hσ : σ.fullCycleType = Finset.univ.val.map
      fun p : Σ q : orbitRel.Quotient (Subgroup.zpowers τ) β,
        Quotient (SameCycle.setoid (h.fibrePerm q.out)) ↦
      minimalPeriod (h.fibrePerm p.1.out) p.2.out * minimalPeriod τ p.1.out := by
    refine fullCycleType_eq_map_univ σ e.symm fun x ↦ ?_
    obtain ⟨⟨q, ⟨y⟩⟩, hy⟩ := e.surjective (Quotient.mk _ x)
    rw [← hy, e.symm_apply_apply]
    exact (congrArg (· * _) (hout q.out y)).trans ((h.minimalPeriod_fibrePerm_mul y).trans
      (SameCycle.minimalPeriod_eq (Quotient.exact ((he q y).symm.trans hy))))
  have hfibre (y) : (h.fibrePerm y).fullCycleType = Finset.univ.val.map
      fun c : Quotient (SameCycle.setoid (h.fibrePerm y)) ↦ minimalPeriod (h.fibrePerm y) c.out :=
    fullCycleType_eq_map_univ (h.fibrePerm y) (Equiv.refl _) (hout y)
  simp only [hσ, hfibre, Multiset.map_map, comp_def, ← Finset.univ_sigma_univ, Finset.sigma,
    Multiset.map_sigma, Multiset.bind, Multiset.join, Finset.sum_eq_multiset_sum]

end Function.Semiconj

namespace TauCeti

/-- If `f` intertwines the permutations `σ` and `τ` of finite types and every fibre of `f` has at
most `s` points, then `σ` has at most `s` times as many cycles as `τ`. -/
theorem orbitCount_le_mul_orbitCount_of_semiconj [Finite α] [Finite β] {f : α → β}
    {σ : Perm α} {τ : Perm β} (h : Semiconj f σ τ) {s : ℕ}
    (hs : ∀ y, (f ⁻¹' {y}).ncard ≤ s) :
    orbitCount σ ≤ s * orbitCount τ := by
  classical
  let Q := Quotient (SameCycle.setoid τ)
  have := Fintype.ofFinite Q
  -- Each cycle of `σ` is the cycle of a point lying over the representative of the cycle below.
  have hsurj : Surjective fun p : Σ c : Q, f ⁻¹' {c.out} ↦
      Quotient.mk (SameCycle.setoid σ) p.2.val := by
    rintro ⟨x⟩
    obtain ⟨i, -, hi⟩ := (Quotient.mk_out (s := SameCycle.setoid τ) (f x)).symm.exists_pow_eq'
    refine ⟨⟨Quotient.mk _ (f x), (σ ^ i) x, ?_⟩,
      Quotient.sound (sameCycle_pow_left.2 (SameCycle.refl _ _))⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff, coe_pow, h.iterate_right i x, ← coe_pow, hi]
  calc orbitCount σ = Nat.card (Quotient (SameCycle.setoid σ)) := orbitCount_def σ
    _ ≤ Nat.card (Σ c : Q, f ⁻¹' {c.out}) := Nat.card_le_card_of_surjective _ hsurj
    _ = ∑ c : Q, (f ⁻¹' {c.out}).ncard := by simp [Nat.card_sigma, Nat.card_coe_set_eq]
    _ ≤ ∑ _c : Q, s := Finset.sum_le_sum fun c _ ↦ hs c.out
    _ = s * orbitCount τ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, orbitCount_def,
        Nat.card_eq_fintype_card]

end TauCeti
