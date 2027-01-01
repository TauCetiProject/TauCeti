/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType
public import Mathlib.Data.Stream.Init
public import Mathlib.Topology.Constructions
import Mathlib.Topology.Clopen

/-!
# The shift of a one-sided subshift of finite type and its inverse branches

The shift `σ` restricts to a map `TauCeti.sftShift A` of the one-sided subshift of finite type
`sftOneSided A`. A point `x` has one preimage `(i, x 0, x 1, …)` for every symbol `i` that may
precede `x 0` (`TauCeti.sftCons`, `TauCeti.sftShift_eq_iff`), so over a finite alphabet the fibres
of `σ` and of every iterate of `σ` are finite (`TauCeti.finite_preimage_sftShift`,
`TauCeti.finite_preimage_sftShift_iterate`). If every symbol has a predecessor, `σ` is surjective
(`TauCeti.sftShift_surjective`).

More generally a point `y` and a point `x` with `y n = x 0` can be spliced to the point
`(y 0, …, y (n - 1), x 0, x 1, …)` (`TauCeti.sftSplice`), which `σ^n` maps to `x`. If `x` and `x'`
have the same first symbol, splicing gives a bijection from the fibre of `σ^n` over `x` to the
fibre over `x'` (`TauCeti.sftFiberEquiv`). It changes no coordinate before `n`, and agrees with
the identity on `n + m` coordinates if `x` and `x'` agree on `m` coordinates. This pairing of
inverse branches is what makes the distortion estimates for transfer operators work.

## Main definitions

* `TauCeti.sftShift A`: the shift as a map of `sftOneSided A`.
* `TauCeti.sftCons i x h`: the preimage `(i, x 0, x 1, …)` of `x` under the shift.
* `TauCeti.sftSplice n y x h`: the point `(y 0, …, y (n - 1), x 0, x 1, …)`.
* `TauCeti.sftFiberEquiv n h`: the bijection between the fibres of the `n`-th iterate of the shift
  over two points with the same first symbol.
-/

public section

open Set SymbolicDynamics.FullShift

namespace TauCeti

variable {α : Type*} {A : α → α → Bool}

/-! ### The shift -/

/-- The shift `(σ x) k = x (k + 1)` as a map of the one-sided subshift of finite type of `A`. -/
def sftShift (A : α → α → Bool) : sftOneSided A → sftOneSided A :=
  (mapsTo_shift_sftOneSided A).restrict _ _ _

/-- The underlying sequence of `sftShift A x` is the shift of `x`. -/
theorem coe_sftShift (x : sftOneSided A) : (sftShift A x : ℕ → α) = shift (1 : ℕ) x.val :=
  (rfl)

/-- `sftShift A` is the restriction of the shift of the space of all sequences. -/
theorem sftShift_eq_restrict : sftShift A = (mapsTo_shift_sftOneSided A).restrict _ _ _ :=
  (rfl)

@[simp]
theorem sftShift_apply (x : sftOneSided A) (k : ℕ) : (sftShift A x).val k = x.val (k + 1) := by
  rw [coe_sftShift, shift_apply, add_comm]

@[simp]
theorem sftShift_iterate_apply (n : ℕ) (x : sftOneSided A) (k : ℕ) :
    ((sftShift A)^[n] x).val k = x.val (n + k) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, sftShift_apply, Nat.add_right_comm]

/-- Two points that agree before `n` and have the same image under the `n`-th iterate of the shift
are equal. -/
theorem eq_of_sftShift_iterate_eq {n : ℕ} {y z : sftOneSided A}
    (h : ∀ k < n, y.val k = z.val k) (hn : (sftShift A)^[n] y = (sftShift A)^[n] z) : y = z := by
  refine Subtype.ext <| funext fun k ↦ ?_
  rcases lt_or_ge k n with hk | hk
  · exact h k hk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [← sftShift_iterate_apply, ← sftShift_iterate_apply, hn]

/-! ### Inverse branches -/

/-- The point `(i, x 0, x 1, …)` of a one-sided subshift of finite type, for a point `x` and a
symbol `i` that may precede `x 0`. -/
def sftCons (i : α) (x : sftOneSided A) (h : A i (x.val 0)) : sftOneSided A :=
  ⟨Stream'.cons i x.val, mem_sftOneSided.2 fun k ↦ by
    cases k with
    | zero => exact h
    | succ k => exact mem_sftOneSided.1 x.property k⟩

@[simp]
theorem sftCons_zero (i : α) (x : sftOneSided A) (h : A i (x.val 0)) : (sftCons i x h).val 0 = i :=
  (rfl)

@[simp]
theorem sftCons_succ (i : α) (x : sftOneSided A) (h : A i (x.val 0)) (k : ℕ) :
    (sftCons i x h).val (k + 1) = x.val k :=
  (rfl)

/-- The second symbol of `(i, x 0, x 1, …)` is `x 0`. -/
theorem sftCons_one (i : α) (x : sftOneSided A) (h : A i (x.val 0)) :
    (sftCons i x h).val 1 = x.val 0 :=
  (rfl)

@[simp]
theorem sftShift_sftCons (i : α) (x : sftOneSided A) (h : A i (x.val 0)) :
    sftShift A (sftCons i x h) = x :=
  Subtype.ext <| funext fun k ↦ by simp

/-- The first symbol of `y` may precede the first symbol of the shift of `y`. -/
theorem rel_apply_zero_sftShift (y : sftOneSided A) : A (y.val 0) ((sftShift A y).val 0) := by
  simpa using mem_sftOneSided.1 y.property 0

@[simp]
theorem sftCons_sftShift (y : sftOneSided A) :
    sftCons (y.val 0) (sftShift A y) (rel_apply_zero_sftShift y) = y :=
  Subtype.ext <| funext fun k ↦ by cases k <;> simp

/-- The preimages of `x` under the shift are the points `(i, x 0, x 1, …)` with `A i (x 0)`. -/
theorem sftShift_eq_iff {x y : sftOneSided A} :
    sftShift A y = x ↔ ∃ (i : α) (h : A i (x.val 0)), sftCons i x h = y := by
  constructor
  · rintro rfl
    exact ⟨_, _, sftCons_sftShift y⟩
  · rintro ⟨i, h, rfl⟩
    exact sftShift_sftCons i x h

/-- If every symbol has a predecessor, the shift of the one-sided subshift of finite type is
surjective. -/
theorem sftShift_surjective (hcol : ∀ j, ∃ i, A i j) : Function.Surjective (sftShift A) := fun x ↦
  let ⟨i, hi⟩ := hcol (x.val 0)
  ⟨sftCons i x hi, sftShift_sftCons i x hi⟩

/-- Over a finite alphabet, every fibre of every iterate of the shift is finite. -/
theorem finite_preimage_sftShift_iterate [Finite α] (n : ℕ) (x : sftOneSided A) :
    ((sftShift A)^[n] ⁻¹' {x}).Finite := by
  refine Set.Finite.of_injOn (f := fun y (k : Fin n) ↦ y.val k) (t := univ) (fun _ _ ↦ mem_univ _)
    (fun y hy z hz hyz ↦ eq_of_sftShift_iterate_eq (fun k hk ↦ congrFun hyz ⟨k, hk⟩)
      ((mem_singleton_iff.1 hy).trans (mem_singleton_iff.1 hz).symm)) (Set.toFinite _)

/-- Over a finite alphabet, every fibre of the shift is finite. -/
theorem finite_preimage_sftShift [Finite α] (x : sftOneSided A) : (sftShift A ⁻¹' {x}).Finite :=
  finite_preimage_sftShift_iterate 1 x

/-! ### Splicing -/

/-- The point `(y 0, …, y (n - 1), x 0, x 1, …)` of a one-sided subshift of finite type, for points
`y` and `x` with `y n = x 0`. -/
def sftSplice (n : ℕ) (y x : sftOneSided A) (h : y.val n = x.val 0) : sftOneSided A :=
  ⟨fun k ↦ if k < n then y.val k else x.val (k - n), mem_sftOneSided.2 fun k ↦ by
    rcases lt_trichotomy (k + 1) n with hk | hk | hk
    · simpa [hk, (Nat.lt_succ_self k).trans hk] using mem_sftOneSided.1 y.property k
    · subst hk
      simpa [← h] using mem_sftOneSided.1 y.property k
    · have hk' : ¬ k < n := by omega
      have hk'' : k + 1 - n = k - n + 1 := by omega
      simpa [hk', hk.not_gt, hk''] using mem_sftOneSided.1 x.property (k - n)⟩

variable {n : ℕ} {x x' y : sftOneSided A}

@[simp]
theorem sftSplice_apply_of_lt (h : y.val n = x.val 0) {k : ℕ} (hk : k < n) :
    (sftSplice n y x h).val k = y.val k :=
  ite_eq_left hk

@[simp]
theorem sftSplice_apply_add (h : y.val n = x.val 0) (k : ℕ) :
    (sftSplice n y x h).val (n + k) = x.val k :=
  (ite_eq_right (by omega)).trans (by rw [Nat.add_sub_cancel_left])

/-- The `n`-th iterate of the shift removes the `n` symbols of `y` in front of `x`. -/
@[simp]
theorem sftShift_iterate_sftSplice (h : y.val n = x.val 0) :
    (sftShift A)^[n] (sftSplice n y x h) = x :=
  Subtype.ext <| funext fun k ↦ by rw [sftShift_iterate_apply, sftSplice_apply_add]

/-- If `y` is mapped to `x` by the `n`-th iterate of the shift and `x`, `x'` agree on the first `m`
coordinates, then `y` agrees on the first `n + m` coordinates with its splice to `x'`. -/
theorem sftSplice_apply_eq_of_lt_add {m : ℕ} (hy : (sftShift A)^[n] y = x)
    (hx : ∀ k < m, x.val k = x'.val k) (h : y.val n = x'.val 0) {k : ℕ} (hk : k < n + m) :
    (sftSplice n y x' h).val k = y.val k := by
  rcases lt_or_ge k n with hkn | hkn
  · exact sftSplice_apply_of_lt h hkn
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
    rw [sftSplice_apply_add, ← sftShift_iterate_apply, hy, hx j (by omega)]

/-- If the `n`-th iterate of the shift maps `y` to `x`, then `y n = x 0`. -/
theorem apply_eq_of_mem_preimage_sftShift_iterate (hy : y ∈ (sftShift A)^[n] ⁻¹' {x}) :
    y.val n = x.val 0 := by
  rw [← mem_singleton_iff.1 hy, sftShift_iterate_apply, add_zero]

/-- Splicing `y` to `x'` and then back to its own tail `x` gives back `y`. -/
theorem sftSplice_sftSplice (hy : (sftShift A)^[n] y = x) (h : y.val n = x'.val 0)
    (h' : (sftSplice n y x' h).val n = x.val 0) : sftSplice n (sftSplice n y x' h) x h' = y :=
  eq_of_sftShift_iterate_eq (n := n)
    (fun k hk ↦ by rw [sftSplice_apply_of_lt _ hk, sftSplice_apply_of_lt _ hk])
    ((sftShift_iterate_sftSplice h').trans hy.symm)

/-- **Pairing of inverse branches.** If `x` and `x'` have the same first symbol, then replacing the
tail `x` by `x'` is a bijection from the fibre of the `n`-th iterate of the shift over `x` to the
fibre over `x'`. -/
def sftFiberEquiv (n : ℕ) (hx : x.val 0 = x'.val 0) :
    (sftShift A)^[n] ⁻¹' {x} ≃ (sftShift A)^[n] ⁻¹' {x'} where
  toFun y := ⟨sftSplice n y x' ((apply_eq_of_mem_preimage_sftShift_iterate y.property).trans hx),
    sftShift_iterate_sftSplice _⟩
  invFun z :=
    ⟨sftSplice n z x ((apply_eq_of_mem_preimage_sftShift_iterate z.property).trans hx.symm),
      sftShift_iterate_sftSplice _⟩
  left_inv y := Subtype.ext <| sftSplice_sftSplice (mem_singleton_iff.1 y.property)
    ((apply_eq_of_mem_preimage_sftShift_iterate y.property).trans hx)
    ((apply_eq_of_mem_preimage_sftShift_iterate (sftShift_iterate_sftSplice _)).trans hx.symm)
  right_inv z := Subtype.ext <| sftSplice_sftSplice (mem_singleton_iff.1 z.property)
    ((apply_eq_of_mem_preimage_sftShift_iterate z.property).trans hx.symm)
    ((apply_eq_of_mem_preimage_sftShift_iterate (sftShift_iterate_sftSplice _)).trans hx)

@[simp]
theorem coe_sftFiberEquiv (hx : x.val 0 = x'.val 0) (y : (sftShift A)^[n] ⁻¹' {x}) :
    (sftFiberEquiv n hx y : sftOneSided A) =
      sftSplice n y x' ((apply_eq_of_mem_preimage_sftShift_iterate y.property).trans hx) :=
  (rfl)

/-- The inverse of the pairing of the fibres over `x` and `x'` is the pairing of the fibres over
`x'` and `x`. -/
@[simp]
theorem sftFiberEquiv_symm (hx : x.val 0 = x'.val 0) :
    (sftFiberEquiv n hx).symm = sftFiberEquiv n hx.symm :=
  (rfl)

/-- If `x` and `x'` have the same first symbol and agree on the first `m` coordinates, paired points
of the fibres over `x` and `x'` agree on the first `n + m` coordinates. -/
theorem sftFiberEquiv_apply_eq_of_lt_add {m : ℕ} (hx : ∀ k < m, x.val k = x'.val k)
    (hx0 : x.val 0 = x'.val 0) (y : (sftShift A)^[n] ⁻¹' {x}) {k : ℕ} (hk : k < n + m) :
    (sftFiberEquiv n hx0 y).val.val k = y.val.val k := by
  rw [coe_sftFiberEquiv]
  exact sftSplice_apply_eq_of_lt_add (mem_singleton_iff.1 y.property) hx _ hk

/-! ### Topology -/

section Topology

variable [TopologicalSpace α]

/-- The shift of a one-sided subshift of finite type is continuous. -/
@[fun_prop]
theorem continuous_sftShift : Continuous (sftShift A) :=
  (continuous_shift (1 : ℕ)).restrict (mapsTo_shift_sftOneSided A)

variable [DiscreteTopology α]

/-- The set of points of a one-sided subshift of finite type whose first symbol may be preceded by
`i` is open and closed. -/
theorem isClopen_setOf_rel_apply_zero (i : α) : IsClopen {x : sftOneSided A | A i (x.val 0)} :=
  (isClopen_discrete {j | A i j}).preimage ((continuous_apply 0).comp continuous_subtypeVal)

omit [DiscreteTopology α] in
/-- The inverse branch `x ↦ (i, x 0, x 1, …)` is continuous on its domain. -/
theorem continuous_sftCons (i : α) :
    Continuous fun x : {x : sftOneSided A // A i (x.val 0)} ↦ sftCons i x.val x.property :=
  continuous_induced_rng.2 <| continuous_pi fun k ↦ by
    cases k with
    | zero => simpa using continuous_const
    | succ k =>
      simp only [Function.comp_apply, sftCons_succ]
      exact (continuous_apply k).comp (continuous_subtypeVal.comp continuous_subtypeVal)

end Topology

end TauCeti
