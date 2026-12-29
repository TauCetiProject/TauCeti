/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Logic.Equiv.Defs

import TauCeti.Algebra.BigOperators.Finprod

/-!
# Fixed points of the iterates of a map, sorted by periodic orbit

Let `f : α → α` and let `x i` be points of least periods `d i > 0`, one on each periodic orbit of
`f`. The pairs `(n, y)` with `n > 0` and `f^[n] y = y` are then the pairs
`(d i * (k + 1), f^[j] (x i))` with `k : ℕ` and `j < d i`, each exactly once
(`Function.periodicPairEquiv`). Indeed the least period of a point `y` on the orbit of `x i` is
`d i`, which divides every period of `y`, and the points `f^[j] (x i)`, `j < d i`, are distinct.
Such a choice of representatives always exists, indexed by the periodic orbits of `f`
(`Function.exists_forall_mem_periodicPts_existsUnique_iterate_eq`), and its points lie on pairwise
distinct orbits (`Function.eq_of_iterate_eq_of_existsUnique_iterate`), so it is injective
(`Function.injective_of_existsUnique_iterate`).

This is the reindexing by which a sum over the fixed points of the iterates of `f`, such as the
fixed-point form of a zeta function, becomes a sum over periodic orbits and their iterates. The
fixed points of a single iterate `f^[n]`, `n > 0`, are the pairs `(n, y)`, so a sum over the pairs
cut off to the first entry `n` is a sum over these fixed points
(`Function.finsum_ite_fst_eq_finsum_fixedPoints_iterate`). When they are finitely many, the
reindexing sorts them by orbit: they are the `d i` points of the orbits of the `x i` with
`d i ∣ n`, so a sum of labels `s (n, y)` over them, constant along each orbit, is
`∑_{d i ∣ n} d i • ε i (n / d i)`
(`Function.finsum_fixedPoints_iterate_eq_finsum_ite`). No finiteness is needed for the other
iterates.
-/

public section

namespace Function

variable {α ι : Type*} {f : α → α} {x : ι → α} {d : ι → ℕ}

/-- If the `x i` are periodic points of `f` and every periodic point lies on the orbit of exactly
one `x i`, then distinct `x i` lie on distinct orbits: `f^[j] (x i) = x k` forces `i = k`. -/
theorem eq_of_iterate_eq_of_existsUnique_iterate (hper : ∀ i, x i ∈ periodicPts f)
    (hrep : ∀ y ∈ periodicPts f, ∃! i, ∃ j, f^[j] (x i) = y) {i k : ι} {j : ℕ}
    (h : f^[j] (x i) = x k) : i = k :=
  (hrep _ (hper k)).unique ⟨j, h⟩ ⟨0, rfl⟩

/-- If the `x i` are periodic points of `f` and every periodic point lies on the orbit of exactly
one `x i`, then the `x i` are pairwise distinct. -/
theorem injective_of_existsUnique_iterate (hper : ∀ i, x i ∈ periodicPts f)
    (hrep : ∀ y ∈ periodicPts f, ∃! i, ∃ j, f^[j] (x i) = y) : Injective x :=
  fun _ _ h ↦ eq_of_iterate_eq_of_existsUnique_iterate (j := 0) hper hrep h

/-- **The fixed points of the iterates, sorted by orbit.** If `x i` has least period `d i > 0` and
every periodic point of `f` lies on the orbit of exactly one `x i`, then
`(i, k, j) ↦ (d i * (k + 1), f^[j] (x i))`, `j < d i`, is an equivalence onto the pairs `(n, y)`
with `n > 0` and `f^[n] y = y`. -/
noncomputable def periodicPairEquiv (hmin : ∀ i, minimalPeriod f (x i) = d i)
    (hd : ∀ i, 0 < d i) (hrep : ∀ y ∈ periodicPts f, ∃! i, ∃ j, f^[j] (x i) = y) :
    ((p : ι × ℕ) × Fin (d p.1)) ≃ {q : ℕ × α // 0 < q.1 ∧ IsPeriodicPt f q.1 q.2} :=
  Equiv.ofBijective (fun q ↦ ⟨(d q.1.1 * (q.1.2 + 1), f^[q.2] (x q.1.1)),
      Nat.mul_pos (hd q.1.1) q.1.2.succ_pos,
      (((hmin q.1.1).symm ▸ isPeriodicPt_minimalPeriod f _ :
        IsPeriodicPt f (d q.1.1) (x q.1.1)).mul_const _).apply_iterate _⟩) <| by
    have hxd (i : ι) : IsPeriodicPt f (d i) (x i) := hmin i ▸ isPeriodicPt_minimalPeriod f (x i)
    have hper (i : ι) : x i ∈ periodicPts f := mk_mem_periodicPts (hd i) (hxd i)
    constructor
    · rintro ⟨⟨i, k⟩, j⟩ ⟨⟨i', k'⟩, j'⟩ h
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨hn, hy⟩ := h
      -- The common point lies on the orbits of `x i` and of `x i'`, so `i = i'`.
      have hii : i = i' := (hrep _ (mk_mem_periodicPts (hd i) ((hxd i).apply_iterate j))).unique
        ⟨j, rfl⟩ ⟨j', hy.symm⟩
      subst hii
      have hkk : k = k' := by
        have := Nat.eq_of_mul_eq_mul_left (hd i) hn
        omega
      subst hkk
      -- Distinct iterates below the least period give distinct points.
      have hj : (j : ℕ) < minimalPeriod f (x i) := by rw [hmin]; exact j.isLt
      have hj' : (j' : ℕ) < minimalPeriod f (x i) := by rw [hmin]; exact j'.isLt
      have hjj : (j : ℕ) = j' := iterate_injOn_Iio_minimalPeriod hj hj' hy
      rw [Fin.ext hjj]
    · rintro ⟨⟨n, y⟩, hn, hy⟩
      obtain ⟨i, ⟨j, hj⟩, -⟩ := hrep y (mk_mem_periodicPts hn hy)
      -- The least period of `y` is `d i`, which divides `n`.
      have hmy : minimalPeriod f y = d i := by
        rw [← hj, minimalPeriod_apply_iterate (hper i), hmin]
      obtain ⟨m, rfl⟩ : d i ∣ n := hmy ▸ hy.minimalPeriod_dvd
      have hm : m ≠ 0 := by rintro rfl; simp at hn
      refine ⟨⟨(i, m - 1), ⟨j % d i, Nat.mod_lt _ (hd i)⟩⟩, ?_⟩
      simp only [Subtype.mk.injEq, Prod.mk.injEq]
      refine ⟨by rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)], ?_⟩
      rw [← hj, ← hmin i, iterate_mod_minimalPeriod_eq]

/-- The pair `(n, y)` that `Function.periodicPairEquiv` assigns to `(i, k, j)` is
`(d i * (k + 1), f^[j] (x i))`. -/
@[simp]
theorem coe_periodicPairEquiv_apply (hmin : ∀ i, minimalPeriod f (x i) = d i)
    (hd : ∀ i, 0 < d i) (hrep : ∀ y ∈ periodicPts f, ∃! i, ∃ j, f^[j] (x i) = y)
    (q : (p : ι × ℕ) × Fin (d p.1)) :
    (periodicPairEquiv hmin hd hrep q : ℕ × α) = (d q.1.1 * (q.1.2 + 1), f^[q.2] (x q.1.1)) :=
  (rfl)

/-- **The fixed points of one iterate among the periodic pairs.** For `n > 0`, a sum over the pairs
`(m, y)` with `m > 0` and `f^[m] y = y` of a function `s` cut off to the pairs with `m = n` is the
sum of `s (n, y)` over the fixed points `y` of `f^[n]`. -/
theorem finsum_ite_fst_eq_finsum_fixedPoints_iterate {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : 0 < n) (s : {q : ℕ × α // 0 < q.1 ∧ IsPeriodicPt f q.1 q.2} → M) :
    ∑ᶠ q : {q : ℕ × α // 0 < q.1 ∧ IsPeriodicPt f q.1 q.2}, (if q.val.1 = n then s q else 0) =
      ∑ᶠ y : {y : α // f^[n] y = y}, s ⟨(n, y), hn, y.property⟩ := by
  let e : {y : α // f^[n] y = y} → {q : ℕ × α // 0 < q.1 ∧ IsPeriodicPt f q.1 q.2} :=
    fun y ↦ ⟨(n, y), hn, y.property⟩
  have he : Injective e := fun y y' h ↦ Subtype.ext (congrArg (fun q ↦ q.val.2) h)
  have hsupp : support (fun q ↦ if q.val.1 = n then s q else 0) ⊆ Set.range e := by
    intro q hq
    by_cases hqn : q.val.1 = n
    · exact ⟨⟨q.val.2, hqn ▸ q.property.2⟩, Subtype.ext (Prod.ext hqn.symm rfl)⟩
    · exact absurd (ite_eq_right hqn) hq
  rw [← Set.indicator_eq_self.2 hsupp, ← finsum_mem_def, finsum_mem_range he]
  exact finsum_congr fun y ↦ ite_eq_left rfl

/-- **The fixed points of one iterate, sorted by orbit.** Let `x i` be points of least periods
`d i > 0` such that every periodic point of `f` lies on the orbit of exactly one `x i`, and let
`n > 0` be such that `f^[n]` has finitely many fixed points. Label each pair `(m, y)` with `m > 0`
and `f^[m] y = y` by `s (m, y)`, such that the pair `(d i * k, f^[j] (x i))` has label `ε i k` for
`k ≥ 1`. Then the labels `s (n, y)` of the fixed points `y` of `f^[n]` add up to
`∑_{d i ∣ n} d i • ε i (n / d i)`: these fixed points are the `d i` points of the orbits of the
`x i` with `d i ∣ n`. -/
theorem finsum_fixedPoints_iterate_eq_finsum_ite {M : Type*} [AddCommMonoid M]
    (hmin : ∀ i, minimalPeriod f (x i) = d i) (hd : ∀ i, 0 < d i)
    (hrep : ∀ y ∈ periodicPts f, ∃! i, ∃ j, f^[j] (x i) = y) {n : ℕ} (hn : 0 < n)
    (hfin : (ptsOfPeriod f n).Finite)
    (s : {q : ℕ × α // 0 < q.1 ∧ IsPeriodicPt f q.1 q.2} → M) (ε : ι → ℕ → M)
    (hs : ∀ i k j h, s ⟨(d i * (k + 1), f^[j] (x i)), h⟩ = ε i (k + 1)) :
    ∑ᶠ y : {y : α // f^[n] y = y}, s ⟨(n, y), hn, y.property⟩ =
      ∑ᶠ i, if d i ∣ n then d i • ε i (n / d i) else 0 := by
  set e := periodicPairEquiv hmin hd hrep
  have hxd (i : ι) : IsPeriodicPt f (d i) (x i) := hmin i ▸ isPeriodicPt_minimalPeriod f (x i)
  have hx : Injective x := injective_of_existsUnique_iterate
    (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep
  -- The label of the pair `e (i, k, j)` of period `n`, as a function of `(i, k)`.
  set G : ι × ℕ → M := fun p ↦ if d p.1 * (p.2 + 1) = n then ε p.1 (p.2 + 1) else 0 with hG
  -- Only the finitely many orbits whose period divides `n` contribute.
  have hGfin : (support G).Finite := by
    have hI : {i | d i ∣ n}.Finite :=
      (hfin.preimage hx.injOn).subset fun i hi ↦ (hxd i).trans_dvd hi
    refine (hI.prod (Set.finite_Iio n)).subset fun p hp ↦ ?_
    have h : d p.1 * (p.2 + 1) = n := by
      by_contra h
      exact hp (ite_eq_right h)
    refine ⟨⟨p.2 + 1, h.symm⟩, ?_⟩
    have := Nat.le_mul_of_pos_left (p.2 + 1) (hd p.1)
    simp only [Set.mem_Iio]
    omega
  -- The fixed points of `f^[n]` are the pairs `(n, y)`.
  let g : {q : ℕ × α // 0 < q.1 ∧ IsPeriodicPt f q.1 q.2} → M :=
    fun q ↦ if q.val.1 = n then s q else 0
  have h₁ : ∑ᶠ y : {y : α // f^[n] y = y}, s ⟨(n, y), hn, y.property⟩ = ∑ᶠ q, g q :=
    (finsum_ite_fst_eq_finsum_fixedPoints_iterate hn s).symm
  -- Through `Function.periodicPairEquiv` they are the triples `(i, k, j)` with `j < d i`.
  have h₂ (q : (p : ι × ℕ) × Fin (d p.1)) : g (e q) = G q.1 := by
    have hq : e q = ⟨(d q.1.1 * (q.1.2 + 1), f^[q.2] (x q.1.1)), (e q).property⟩ :=
      Subtype.ext (coe_periodicPairEquiv_apply hmin hd hrep q)
    rw [hq]
    exact if_congr Iff.rfl (hs _ _ _ _) rfl
  have hsig : (support fun q : (p : ι × ℕ) × Fin (d p.1) ↦ G q.1).Finite := by
    refine (hGfin.biUnion fun p _ ↦ Set.finite_range (Sigma.mk p)).subset fun q hq ↦ ?_
    exact Set.mem_biUnion (x := q.1) hq ⟨q.2, rfl⟩
  rw [h₁, ← finsum_comp_equiv e, finsum_congr h₂, TauCeti.finsum_sigma _ hsig]
  simp only [TauCeti.finsum_const, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [finsum_curry _ (hGfin.subset fun p hp h ↦ hp (by simp only [h, smul_zero]))]
  refine finsum_congr fun i ↦ ?_
  simp only [hG, smul_ite, smul_zero]
  exact TauCeti.finsum_ite_mul_succ_eq hn fun k ↦ d i • ε i k

variable (f) in
/-- **One point on each periodic orbit.** Every map `f` has points `x o`, indexed by the periodic
orbits `o` of `f` (`Function.periodicOrbit`), each a periodic point of `f`, such that every periodic
point of `f` lies on the orbit of exactly one `x o`. With `d o = minimalPeriod f (x o)`, these are
the representatives taken by `Function.periodicPairEquiv`. -/
theorem exists_forall_mem_periodicPts_existsUnique_iterate_eq :
    ∃ x : Set.range (fun y : periodicPts f ↦ periodicOrbit f y) → α,
      (∀ o, x o ∈ periodicPts f) ∧ ∀ y ∈ periodicPts f, ∃! o, ∃ j, f^[j] (x o) = y := by
  -- Each orbit `o` is the orbit of a periodic point `x o`.
  choose x hx using fun o : Set.range (fun y : periodicPts f ↦ periodicOrbit f y) ↦
    Set.mem_range.1 o.property
  refine ⟨fun o ↦ x o, fun o ↦ (x o).property, fun y hy ↦
    ⟨⟨periodicOrbit f y, Set.mem_range_self (f := fun y : periodicPts f ↦ periodicOrbit f y)
      ⟨y, hy⟩⟩, ?_, ?_⟩⟩
  · beta_reduce
    rw [← mem_periodicOrbit_iff (x _).property, hx]
    exact self_mem_periodicOrbit hy
  · rintro o ⟨j, rfl⟩
    exact Subtype.ext ((periodicOrbit_apply_iterate_eq (x o).property j).trans (hx o)).symm

end Function
