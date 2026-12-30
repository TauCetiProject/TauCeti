/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.ReturnTime
public import TauCeti.Dynamics.ForwardOrbit
import TauCeti.GroupTheory.Perm.Cycle.SameCycle
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Induced maps

For a map `T : X → X` and a set `A ⊆ X`, the first-return (induced) map
`TauCeti.inducedMap T A x = T^[positiveReturnTime T A x] x` sends a point to its first return to
`A`; where the return time is infinite it fixes the point (`ℕ∞.toNat ⊤ = 0`).

For a measure-preserving map of a finite measure space and a measurable set `A`, the induced map
preserves the restriction `μ.restrict A` (`TauCeti.measurePreserving_inducedMap`), and so the
normalized restriction `(μ A)⁻¹ • μ.restrict A`
(`TauCeti.measurePreserving_inducedMap_smul`). No invertibility is needed: the return time is
finite almost everywhere on `A` by Poincaré recurrence
(`MeasureTheory.Conservative.ae_mem_imp_positiveReturnTime_ne_top`). For measurable `B ⊆ A`,
splitting `μ B = μ (T⁻¹ B)` according to whether `x ∈ A` gives

`μ B = ∑_{1 ≤ k ≤ n} μ (A ∩ {τ = k} ∩ T^[k]⁻¹ B) + μ D_n`,

where `D_n` is the set of points avoiding `A` before time `n` and lying in `B` at time `n`, that
is, first entering `A` at time `n`, inside `B`. These sets are disjoint, so `μ D_n → 0`.

## Main definitions

* `TauCeti.inducedMap T A`: the first-return map of `T` to `A`.

## Main results

* `TauCeti.inducedMap_mem`: points with finite return time return to `A`.
* `Set.EqOn.inducedMap_eq_inducedMap`: the first return to `A` of a point that returns to `A`
  depends only on the first step and on the map outside `A`.
* `Function.Injective.inducedMap_compl_pair_of_apply_eq`: for an injective map, the first return to
  the complement of two points of a point sent to one of them.
* `TauCeti.mapsTo_inducedMap`: the induced map sends `A` into `A`.
* `TauCeti.inducedMap_eq_iterate_of_first_return`: the induced map at a first return is the
  corresponding iterate.
* `TauCeti.apply_inducedMap_of_comp_eq`: a function invariant under the map is invariant under the
  induced map.
* `Function.Semiconj.semiconj_inducedMap`: first returns under a semiconjugacy.
* `TauCeti.inducedMap_inducedMap_of_subset`: for `A ⊆ B`, taking first returns to `B` and then to
  `A` gives the first-return map to `A`.
* `TauCeti.inducedMap_eq_iterate_and_inducedMap_iterate_eq`: the induced map swaps a
  periodic point of `A` with the only other visit of its orbit to `A` during a period.
* `TauCeti.forwardOrbit_inducedMap_subset`: the forward orbit under the induced map is contained
  in the original forward orbit.
* `TauCeti.exists_pos_iterate_inducedMap_eq_of_forall_notMem`: a visit at positive time stays a
  positive visit under the induced map, preserving avoidance of another set at earlier times.
* `TauCeti.exists_iterate_inducedMap_eq`: visits to `A` are iterates of the induced map.
* `TauCeti.exists_iterate_inducedMap_eq_iff`: the iterates of the induced map and the visits of
  the orbit of a point to `A` reach the same points of `A`.
* `Equiv.Perm.sameCycle_inducedMap_iff`: a permutation of `A` given by the first return has the
  cycles of `T` on `A`.
* `TauCeti.measurable_inducedMap`.
* `TauCeti.measure_inter_inducedMap_preimage`: `μ (A ∩ inducedMap T A ⁻¹' B) = μ B` for
  measurable `B ⊆ A`.
* `TauCeti.measurePreserving_inducedMap`, `TauCeti.measurePreserving_inducedMap_smul`.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), Theorem 1.7,
  p. 28.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

variable {X : Type*}

/-- The first-return (induced) map of `T` to `A`: `x ↦ T^[positiveReturnTime T A x] x`, and `x`
itself where the return time is infinite. -/
noncomputable def inducedMap (T : X → X) (A : Set X) (x : X) : X :=
  T^[(positiveReturnTime T A x).toNat] x

theorem inducedMap_def (T : X → X) (A : Set X) (x : X) :
    inducedMap T A x = T^[(positiveReturnTime T A x).toNat] x :=
  (rfl)

/-- Where the return time is a natural number `n`, the induced map is `T^[n]`. -/
theorem inducedMap_eq_iterate_of_positiveReturnTime_eq {T : X → X} {A : Set X} {x : X} {n : ℕ}
    (h : positiveReturnTime T A x = n) : inducedMap T A x = T^[n] x := by
  rw [inducedMap_def, h, ENat.toNat_natCast]

/-- Where the return time is infinite, the induced map fixes the point. -/
@[simp]
theorem inducedMap_eq_self_of_positiveReturnTime_eq_top {T : X → X} {A : Set X} {x : X}
    (h : positiveReturnTime T A x = ⊤) : inducedMap T A x = x := by
  simp [inducedMap_def, h]

/-- A point with finite return time is sent into `A`. -/
theorem inducedMap_mem {T : X → X} {A : Set X} {x : X} (h : positiveReturnTime T A x ≠ ⊤) :
    inducedMap T A x ∈ A :=
  iterate_toNat_positiveReturnTime_mem h

/-- If `T x` is in `A`, then the first return of `x` to `A` is `T x`. -/
theorem inducedMap_of_apply_mem {T : X → X} {A : Set X} {x : X} (h : T x ∈ A) :
    inducedMap T A x = T x :=
  inducedMap_eq_iterate_of_positiveReturnTime_eq (n := 1) <|
    (positiveReturnTime_eq_coe_iff one_pos).2 ⟨by simpa using h, fun _ hi hi' ↦ by omega⟩

/-- **The first return depends only on the first step and on the map outside `A`.** Let `T` and
`T'` agree outside `A`, and let `T x = T' z`. If `x` returns to `A` under `T`, then its first
return is that of `z` under `T'`. -/
theorem _root_.Set.EqOn.inducedMap_eq_inducedMap {T T' : X → X} {A : Set X} {x z : X}
    (h : EqOn T T' Aᶜ) (hxz : T x = T' z) (hx : positiveReturnTime T A x ≠ ⊤) :
    inducedMap T A x = inducedMap T' A z := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hx
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦
    positiveReturnTime_ne_zero T A x (by simp [← hn, h0])
  obtain ⟨hmem, hlt⟩ := (positiveReturnTime_eq_coe_iff hpos).1 hn.symm
  -- Up to the first return time, the two orbits agree.
  have hiter (i : ℕ) (hi : 0 < i) (hin : i ≤ n) : T^[i] x = T'^[i] z := by
    induction i, hi using Nat.le_induction with
    | base => exact hxz
    | succ i hi ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih (by omega)]
      exact h (hlt i hi (by omega))
  have hz : positiveReturnTime T' A z = n := (positiveReturnTime_eq_coe_iff hpos).2
    ⟨hiter n hpos le_rfl ▸ hmem, fun i hi hin ↦ hiter i hi hin.le ▸ hlt i hi hin⟩
  rw [inducedMap_eq_iterate_of_positiveReturnTime_eq hn.symm,
    inducedMap_eq_iterate_of_positiveReturnTime_eq hz, hiter n hpos le_rfl]

/-- Let `T` be injective, let `x ≠ b` and let `T x = a`. Then the first return of `x` to the
complement of `{a, b}` is `T a`, or `T b` if `T a = b`. If `x = a`, then `T` fixes `a`, which never
returns, and both sides are `a`. -/
theorem _root_.Function.Injective.inducedMap_compl_pair_of_apply_eq [DecidableEq X] {T : X → X}
    (hT : Function.Injective T) {a b x : X} (hxb : x ≠ b) (h : T x = a) :
    inducedMap T {a, b}ᶜ x = if T a = b then T b else T a := by
  obtain rfl | hxa := eq_or_ne x a
  · rw [inducedMap_eq_self_of_positiveReturnTime_eq_top <| positiveReturnTime_eq_top_iff.2
      fun n _ ↦ by simp [Function.iterate_fixed h], h]
    simp [hxb]
  have ha : T a ≠ a := fun h' ↦ hxa (hT (h.trans h'.symm))
  have hb : T b ≠ a := fun h' ↦ hxb (hT (h.trans h'.symm))
  have h₂ : T^[2] x = T a := by rw [Function.iterate_succ_apply', Function.iterate_one, h]
  split_ifs with hab
  · have h₃ : T^[3] x = T b := by rw [Function.iterate_succ_apply', h₂, hab]
    have hb' : T b ≠ b := fun h' ↦ ha (hab.trans (hT (hab.trans h'.symm)).symm)
    refine (inducedMap_eq_iterate_of_positiveReturnTime_eq (n := 3)
      ((positiveReturnTime_eq_coe_iff three_pos).2 ⟨?_, fun i hi hi' ↦ ?_⟩)).trans h₃
    · simp [h₃, hb, hb']
    · interval_cases i <;> simp [h, h₂, hab]
  · refine (inducedMap_eq_iterate_of_positiveReturnTime_eq (n := 2)
      ((positiveReturnTime_eq_coe_iff two_pos).2 ⟨?_, fun i hi hi' ↦ ?_⟩)).trans h₂
    · simp [h₂, hab, ha]
    · interval_cases i
      simp [h]

/-- The induced map sends `A` into `A`: a point of `A` either returns to `A` or is fixed. -/
theorem mapsTo_inducedMap (T : X → X) (A : Set X) : MapsTo (inducedMap T A) A A := fun x hx ↦ by
  by_cases h : positiveReturnTime T A x = ⊤
  · rwa [inducedMap_eq_self_of_positiveReturnTime_eq_top h]
  · exact inducedMap_mem h

/-- If the orbit visits `B` at positive time `n` and avoids `A` at earlier positive times,
that visit is reached at a positive iterate of the first-return map to `B`, with the same avoidance
condition on the earlier positive iterates. -/
theorem exists_pos_iterate_inducedMap_eq_of_forall_notMem {T : X → X} {A B : Set X}
    {x : X} {n : ℕ} (hn : 0 < n) (hmem : T^[n] x ∈ B)
    (hno : ∀ i, 0 < i → i < n → T^[i] x ∉ A) :
    ∃ k, 0 < k ∧ (inducedMap T B)^[k] x = T^[n] x ∧
      ∀ i, 0 < i → i < k → (inducedMap T B)^[i] x ∉ A := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hneTop : positiveReturnTime T B x ≠ ⊤ :=
      positiveReturnTime_ne_top_iff.2 ⟨n, hn, hmem⟩
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hneTop
    have hmpos : 0 < m := pos_of_positiveReturnTime_eq_coe hm.symm
    have hmle : m ≤ n := ENat.natCast_le_natCast.1 (hm ▸ positiveReturnTime_le_of_mem hn hmem)
    have hSx : inducedMap T B x = T^[m] x :=
      inducedMap_eq_iterate_of_positiveReturnTime_eq hm.symm
    rcases lt_or_eq_of_le hmle with hmlt | rfl
    · have hSxNotA : inducedMap T B x ∉ A := hSx ▸ hno m hmpos hmlt
      have hshift (i : ℕ) : T^[i] (inducedMap T B x) = T^[i + m] x := by
        rw [hSx, Function.iterate_add_apply]
      have hrem : T^[n - m] (inducedMap T B x) = T^[n] x := by
        rw [hshift, Nat.sub_add_cancel hmlt.le]
      obtain ⟨k, _, hkiter, hkno⟩ := ih (n - m) (by omega) (by omega) (hrem ▸ hmem)
        (fun i hi hin ↦ hshift i ▸ hno (i + m) (by omega) (by omega))
      refine ⟨k + 1, Nat.succ_pos k, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, hkiter, hrem]
      · intro i hi0 hik
        by_cases hi1 : i = 1
        · subst hi1
          simpa using hSxNotA
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
          rw [Function.iterate_succ_apply]
          exact hkno j (by omega) (by omega)
    · refine ⟨1, Nat.one_pos, ?_, fun i hi0 hi1 ↦ by omega⟩
      simpa using hSx

/-- **Visits to `A` are induced iterates.** If the orbit of `x` is in `A` at time `n`, then
`T^[n] x` is an iterate of `x` under the induced map. -/
theorem exists_iterate_inducedMap_eq {T : X → X} {A : Set X} {n : ℕ} {x : X}
    (hx : T^[n] x ∈ A) : ∃ k, (inducedMap T A)^[k] x = T^[n] x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, rfl⟩
  · obtain ⟨k, -, hk, -⟩ :=
      exists_pos_iterate_inducedMap_eq_of_forall_notMem (A := ∅) hn hx (by simp)
    exact ⟨k, hk⟩

/-- Taking first returns can only shrink the forward orbit of a point. -/
theorem forwardOrbit_inducedMap_subset (T : X → X) (A : Set X) (x : X) :
    Function.forwardOrbit (inducedMap T A) x ⊆ Function.forwardOrbit T x := by
  have hmap : MapsTo (inducedMap T A) (Function.forwardOrbit T x) (Function.forwardOrbit T x) := by
    intro y hy
    rw [inducedMap_def]
    exact Function.forwardOrbit_subset_of_mem hy (Function.iterate_mem_forwardOrbit _ _ _)
  exact hmap.forwardOrbit_subset_iff.2 (Function.self_mem_forwardOrbit T x)

/-- An iterate of the first return to `A` is an iterate of the map, and conversely every visit of
the orbit of `x` to `A` is reached by an iterate of the first return. -/
theorem exists_iterate_inducedMap_eq_iff {T : X → X} {A : Set X} {x y : X} (hy : y ∈ A) :
    (∃ n : ℕ, (inducedMap T A)^[n] x = y) ↔ ∃ n : ℕ, T^[n] x = y := by
  constructor
  · rintro ⟨n, hn⟩
    have hmem : y ∈ Function.forwardOrbit (inducedMap T A) x := Function.mem_forwardOrbit.2 ⟨n, hn⟩
    exact Function.mem_forwardOrbit.1 (forwardOrbit_inducedMap_subset T A x hmem)
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := exists_iterate_inducedMap_eq (T := T) (A := A) (n := n) (x := x)
      (by rw [hn]; exact hy)
    exact ⟨k, hk.trans hn⟩

/-- **Check.** The induced map of the identity is the identity. -/
@[simp]
theorem inducedMap_id (A : Set X) : inducedMap id A = id :=
  funext fun x ↦ by simp [inducedMap_def]

/-- Where the orbit first returns to `A` at time `n > 0`, the induced map is `T^[n]`. -/
theorem inducedMap_eq_iterate_of_first_return {T : X → X} {A : Set X} {x : X} {n : ℕ}
    (hn : 0 < n) (hnA : T^[n] x ∈ A) (hno : ∀ i, 0 < i → i < n → T^[i] x ∉ A) :
    inducedMap T A x = T^[n] x :=
  inducedMap_eq_iterate_of_positiveReturnTime_eq
    ((positiveReturnTime_eq_coe_iff hn).2 ⟨hnA, hno⟩)

/-- A function invariant under `T` is invariant under the induced map. -/
theorem apply_inducedMap_of_comp_eq {Y : Type*} {T : X → X} {f : X → Y}
    (hf : ∀ x, f (T x) = f x) (A : Set X) (x : X) : f (inducedMap T A x) = f x := by
  rw [inducedMap_def]
  have h : f ∘ T = f := funext hf
  simpa using congrFun (Function.iterate_invariant h (positiveReturnTime T A x).toNat) x

/-- **First returns under a semiconjugacy.** If `e` carries `g` to `T`, that is, `e ∘ g = T ∘ e`,
then it carries the first return of `g` to the preimage of `A` to the first return of `T` to `A`. -/
theorem _root_.Function.Semiconj.semiconj_inducedMap {Y : Type*} {e : Y → X} {g : Y → Y}
    {T : X → X} (h : Function.Semiconj e g T) (A : Set X) :
    Function.Semiconj e (inducedMap g (e ⁻¹' A)) (inducedMap T A) := fun x ↦ by
  rw [inducedMap_def, inducedMap_def, h.positiveReturnTime_apply, (h.iterate_right _).eq]

/-- **First returns in stages.** For `A ⊆ B`, the first return to `A` of the first-return map of `T`
to `B` is the first return of `T` to `A`. This holds at every point: both sides fix a point that
never returns to `A`. -/
theorem inducedMap_inducedMap_of_subset (T : X → X) {A B : Set X} (h : A ⊆ B) :
    inducedMap (inducedMap T B) A = inducedMap T A := by
  funext x
  by_cases hret : positiveReturnTime T A x = ⊤
  · rw [inducedMap_eq_self_of_positiveReturnTime_eq_top hret]
    by_cases hSret : positiveReturnTime (inducedMap T B) A x = ⊤
    · exact inducedMap_eq_self_of_positiveReturnTime_eq_top hSret
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hSret
      have hmemA : (inducedMap T B)^[k] x ∈ A := by
        rw [← inducedMap_eq_iterate_of_positiveReturnTime_eq hk.symm]
        exact inducedMap_mem hSret
      obtain ⟨m, hm⟩ := Function.mem_forwardOrbit.1
        (forwardOrbit_inducedMap_subset T B x (Function.iterate_mem_forwardOrbit _ _ k))
      have hm0 : m = 0 := by
        by_contra h0
        exact positiveReturnTime_eq_top_iff.1 hret m (Nat.pos_of_ne_zero h0) (hm.symm ▸ hmemA)
      subst hm0
      rw [inducedMap_eq_iterate_of_positiveReturnTime_eq hk.symm]
      simpa using hm.symm
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hret
    have hnpos : 0 < n := pos_of_positiveReturnTime_eq_coe hn.symm
    obtain ⟨hmemA, hnoA⟩ := (positiveReturnTime_eq_coe_iff hnpos).1 hn.symm
    obtain ⟨k, hkpos, hkiter, hkno⟩ :=
      exists_pos_iterate_inducedMap_eq_of_forall_notMem hnpos (h hmemA) hnoA
    have hSret : positiveReturnTime (inducedMap T B) A x = k :=
      (positiveReturnTime_eq_coe_iff hkpos).2 ⟨hkiter ▸ hmemA, hkno⟩
    rw [inducedMap_eq_iterate_of_positiveReturnTime_eq hSret,
      inducedMap_eq_iterate_of_positiveReturnTime_eq hn.symm]
    exact hkiter

/-- Suppose `x ∈ A` satisfies `T^[n] x = x` with `0 < n`, the orbit visits `A` at time `k`, and it
visits `A` at no time `0 < i < n` other than `k`. Then the induced map swaps `x` and `T^[k] x`
(both are `x` when `n` divides `k`). -/
theorem inducedMap_eq_iterate_and_inducedMap_iterate_eq {T : X → X} {A : Set X} {x : X}
    {n k : ℕ} (hn : T^[n] x = x) (hx : x ∈ A) (hn0 : 0 < n)
    (hkA : T^[k] x ∈ A) (hno : ∀ i, 0 < i → i < n → i ≠ k → T^[i] x ∉ A) :
    inducedMap T A x = T^[k] x ∧ inducedMap T A (T^[k] x) = x := by
  have hmod : T^[k % n] x = T^[k] x := Function.IsPeriodicPt.iterate_mod_apply hn k
  have hlt : k % n < n := Nat.mod_lt k hn0
  rcases Nat.eq_zero_or_pos (k % n) with h0 | hpos
  · have hk : T^[k] x = x := by rw [← hmod, h0, Function.iterate_zero_apply]
    have h : inducedMap T A x = x := by
      rw [inducedMap_eq_iterate_of_first_return hn0 (by rwa [hn]) fun i hi hin ↦
        hno i hi hin (by rintro rfl; rw [Nat.mod_eq_of_lt hin] at h0; omega), hn]
    rw [hk]
    exact ⟨h, h⟩
  · have hkn : k < n := by
      by_contra h
      exact hno (k % n) hpos hlt (by omega) (hmod ▸ hkA)
    have hk : 0 < k := hpos.trans_le (Nat.mod_le k n)
    refine ⟨inducedMap_eq_iterate_of_first_return hk hkA fun i hi hik ↦
      hno i hi (by omega) (by omega), ?_⟩
    rw [inducedMap_eq_iterate_of_first_return (n := n - k) (by omega)
      (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkn.le, hn]; exact hx) ?_]
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkn.le, hn]
    · intro i hi hik
      rw [← Function.iterate_add_apply]
      exact hno (i + k) (by omega) (by omega) (by omega)

variable [MeasurableSpace X]

/-- The induced map of a measurable map to a measurable set is measurable. -/
theorem measurable_inducedMap {T : X → X} (hT : Measurable T) {A : Set X} (hA : MeasurableSet A) :
    Measurable (inducedMap T A) :=
  (measurable_from_prod_countable_left (f := fun p : X × ℕ ↦ T^[p.2] p.1)
    fun n ↦ hT.iterate n).comp
    (measurable_id.prodMk ((measurable_from_top (f := ENat.toNat)).comp
      (measurable_positiveReturnTime hT hA)))

variable {μ : Measure X}

section Core

variable {T : X → X} {A B : Set X}

/-- The points avoiding `A` before time `n` and lying in `B` at time `n`: `T^[i] x ∉ A` for
`i < n` and `T^[n] x ∈ B`. When `B ⊆ A`, these are the points first entering `A` at time `n`,
inside `B`. -/
def firstEntrySet (T : X → X) (A B : Set X) (n : ℕ) : Set X :=
  {x | (∀ i < n, T^[i] x ∉ A) ∧ T^[n] x ∈ B}

/-- The points of `A` returning first at time `n + 1`, into `B`. -/
def returnSet (T : X → X) (A B : Set X) (n : ℕ) : Set X :=
  A ∩ {x | positiveReturnTime T A x = (n + 1 : ℕ)} ∩ T^[n + 1] ⁻¹' B

omit [MeasurableSpace X] in
theorem firstEntrySet_def (T : X → X) (A B : Set X) (n : ℕ) :
    firstEntrySet T A B n = {x | (∀ i < n, T^[i] x ∉ A) ∧ T^[n] x ∈ B} :=
  (rfl)

omit [MeasurableSpace X] in
theorem returnSet_def (T : X → X) (A B : Set X) (n : ℕ) :
    returnSet T A B n =
      A ∩ {x | positiveReturnTime T A x = (n + 1 : ℕ)} ∩ T^[n + 1] ⁻¹' B :=
  (rfl)

omit [MeasurableSpace X] in
@[simp]
theorem mem_firstEntrySet_iff {n : ℕ} {x : X} :
    x ∈ firstEntrySet T A B n ↔ (∀ i < n, T^[i] x ∉ A) ∧ T^[n] x ∈ B :=
  Iff.rfl

omit [MeasurableSpace X] in
@[simp]
theorem mem_returnSet_iff {n : ℕ} {x : X} :
    x ∈ returnSet T A B n ↔
      (x ∈ A ∧ positiveReturnTime T A x = (n + 1 : ℕ)) ∧ T^[n + 1] x ∈ B :=
  Iff.rfl

theorem measurableSet_firstEntrySet (hT : Measurable T) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (n : ℕ) : MeasurableSet (firstEntrySet T A B n) := by
  have : firstEntrySet T A B n = (⋂ i ∈ Finset.range n, T^[i] ⁻¹' Aᶜ) ∩ T^[n] ⁻¹' B := by
    ext x
    simp
  rw [this]
  exact (Finset.measurableSet_biInter _ fun i _ ↦ hT.iterate i hA.compl).inter (hT.iterate n hB)

theorem measurableSet_returnSet (hT : Measurable T) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (n : ℕ) : MeasurableSet (returnSet T A B n) :=
  (hA.inter (measurable_positiveReturnTime hT hA (measurableSet_singleton _))).inter
    (hT.iterate _ hB)

omit [MeasurableSpace X] in
/-- Splitting `T⁻¹ (firstEntrySet n)` according to `A`: the part in `A` is `returnSet n`. -/
theorem preimage_firstEntrySet_inter (hBA : B ⊆ A) (n : ℕ) :
    T ⁻¹' firstEntrySet T A B n ∩ A = returnSet T A B n := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_firstEntrySet_iff, mem_returnSet_iff,
    ← Function.iterate_succ_apply]
  rw [positiveReturnTime_eq_coe_iff (Nat.succ_pos n)]
  constructor
  · rintro ⟨⟨h, hB⟩, hx⟩
    refine ⟨⟨hx, hBA hB, fun i hi hin ↦ ?_⟩, hB⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi.ne'
    exact h j (by omega)
  · rintro ⟨⟨hx, -, h⟩, hB⟩
    exact ⟨⟨fun i hi ↦ h (i + 1) (by omega) (by omega), hB⟩, hx⟩

omit [MeasurableSpace X] in
/-- Splitting `T⁻¹ (firstEntrySet n)` according to `A`: the part outside `A` is
`firstEntrySet (n + 1)`. -/
theorem preimage_firstEntrySet_sdiff (n : ℕ) :
    T ⁻¹' firstEntrySet T A B n \ A = firstEntrySet T A B (n + 1) := by
  ext x
  simp only [Set.mem_sdiff, mem_preimage, mem_firstEntrySet_iff, ← Function.iterate_succ_apply]
  constructor
  · rintro ⟨⟨h, hB⟩, hx⟩
    refine ⟨fun i hi ↦ ?_, hB⟩
    rcases i with _ | i
    · exact hx
    · exact h i (by omega)
  · rintro ⟨h, hB⟩
    exact ⟨⟨fun i hi ↦ h (i + 1) (by omega), hB⟩, h 0 (by omega)⟩

omit [MeasurableSpace X] in
/-- The first-entry sets into `B ⊆ A` at different times are disjoint. -/
theorem pairwise_disjoint_firstEntrySet (hBA : B ⊆ A) :
    Pairwise (Function.onFun Disjoint (firstEntrySet T A B)) := by
  intro m n hmn
  refine Set.disjoint_left.2 fun x hm hn ↦ ?_
  rcases hmn.lt_or_gt with h | h
  · exact hn.1 m h (hBA hm.2)
  · exact hm.1 n h (hBA hn.2)

omit [MeasurableSpace X] in
/-- The return sets at different times are disjoint. -/
theorem pairwise_disjoint_returnSet : Pairwise (Function.onFun Disjoint (returnSet T A B)) := by
  intro m n hmn
  refine Set.disjoint_left.2 fun x hm hn ↦ hmn ?_
  rw [mem_returnSet_iff] at hm hn
  have := ENat.natCast_inj.1 (hm.1.2.symm.trans hn.1.2)
  omega

/-- Telescoping `μ B = μ (T⁻¹ B)` along the splitting by `A`:
`μ B = ∑_{k < n} μ (T⁻¹ (firstEntrySet k) ∩ A) + μ (firstEntrySet n)`. -/
theorem measure_eq_sum_preimage_firstEntrySet_inter_add (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (n : ℕ) :
    μ B = ∑ k ∈ Finset.range n, μ (T ⁻¹' firstEntrySet T A B k ∩ A) +
      μ (firstEntrySet T A B n) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    congr 1
    ext x
    simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, add_assoc, ← hT.measure_preimage
      (measurableSet_firstEntrySet hT.measurable hA hB n).nullMeasurableSet,
      ← measure_inter_add_sdiff _ hA, preimage_firstEntrySet_sdiff]

/-- `μ B = ∑_{k < n} μ (returnSet k) + μ (firstEntrySet n)`. -/
theorem measure_eq_sum_returnSet_add (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hBA : B ⊆ A) (n : ℕ) :
    μ B = ∑ k ∈ Finset.range n, μ (returnSet T A B k) + μ (firstEntrySet T A B n) := by
  simpa only [preimage_firstEntrySet_inter hBA] using
    measure_eq_sum_preimage_firstEntrySet_inter_add hT hA hB n

/-- `μ B` is the sum of the measures of the return sets. -/
theorem measure_eq_tsum_returnSet [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) :
    μ B = ∑' k, μ (returnSet T A B k) := by
  have hE : Tendsto (fun n ↦ μ (firstEntrySet T A B n)) atTop (𝓝 0) := by
    refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top ?_
    rw [← measure_iUnion (pairwise_disjoint_firstEntrySet hBA)
      (measurableSet_firstEntrySet hT.measurable hA hB)]
    exact measure_ne_top _ _
  have h := (ENNReal.tendsto_nat_tsum fun k ↦ μ (returnSet T A B k)).add hE
  rw [add_zero] at h
  exact tendsto_nhds_unique (tendsto_const_nhds.congr
    (measure_eq_sum_returnSet_add hT hA hB hBA)) h

/-- For measurable `B ⊆ A`, `μ (A ∩ inducedMap T A ⁻¹' B) = μ B`. -/
theorem measure_inter_inducedMap_preimage [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) :
    μ (A ∩ inducedMap T A ⁻¹' B) = μ B := by
  rw [measure_eq_tsum_returnSet hT hA hB hBA, ← measure_iUnion pairwise_disjoint_returnSet
    (measurableSet_returnSet hT.measurable hA hB)]
  refine measure_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hT.conservative.ae_mem_imp_positiveReturnTime_ne_top hA.nullMeasurableSet]
    with x hx
  simp only [mem_iUnion, mem_returnSet_iff, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hxA, hxB⟩
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (hx hxA)
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact positiveReturnTime_ne_zero T A x (by simpa using hm.symm)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm0
    refine ⟨k, ⟨hxA, hm.symm⟩, ?_⟩
    rwa [inducedMap_eq_iterate_of_positiveReturnTime_eq hm.symm] at hxB
  · rintro ⟨k, ⟨hxA, hk⟩, hxB⟩
    exact ⟨hxA, by rwa [inducedMap_eq_iterate_of_positiveReturnTime_eq hk]⟩

end Core

/-- **The induced map preserves the restricted measure.** For a measure-preserving map of a
finite measure space and a measurable set `A`, the induced map preserves `μ.restrict A`. -/
theorem measurePreserving_inducedMap [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) :
    MeasurePreserving (inducedMap T A) (μ.restrict A) (μ.restrict A) where
  measurable := measurable_inducedMap hT.measurable hA
  map_eq := by
    ext S hS
    rw [Measure.map_apply (measurable_inducedMap hT.measurable hA) hS,
      Measure.restrict_apply (measurable_inducedMap hT.measurable hA hS),
      Measure.restrict_apply hS, ← measure_inter_inducedMap_preimage hT hA (hS.inter hA)
        inter_subset_right]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hT.conservative.ae_mem_imp_positiveReturnTime_ne_top hA.nullMeasurableSet]
      with x hx
    simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun h ↦ ⟨h.2, h.1, inducedMap_mem (hx h.2)⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩

/-- The induced map preserves the normalized restriction `(μ A)⁻¹ • μ.restrict A`. -/
theorem measurePreserving_inducedMap_smul [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) :
    MeasurePreserving (inducedMap T A) ((μ A)⁻¹ • μ.restrict A) ((μ A)⁻¹ • μ.restrict A) :=
  (measurePreserving_inducedMap hT hA).smul_measure _

end TauCeti

namespace Equiv.Perm

/-- A permutation of a set `A` that acts as the first return of a permutation `T` has the cycles
of `T` on the points of `A`. -/
theorem sameCycle_inducedMap_iff {X : Type*} {T : Perm X} {A : Set X}
    (e : Perm A) (he : ∀ x : A, (e x : X) = TauCeti.inducedMap T A x) {x y : A} :
    e.SameCycle x y ↔ T.SameCycle (x : X) (y : X) := by
  have hcoe : ∀ (n : ℕ) (a : A),
      ((e^[n] a : A) : X) = (TauCeti.inducedMap T A)^[n] (a : X) := fun n a ↦
    Function.Semiconj.iterate_right (f := Subtype.val) he n a
  have hstep : ∀ a : A, T.SameCycle (a : X) ((e a : X)) := by
    intro a
    rw [he a, TauCeti.inducedMap_def]
    refine ⟨((TauCeti.positiveReturnTime T A (a : X)).toNat : ℤ), ?_⟩
    rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]
  constructor
  · intro h
    exact h.map_of_forall_sameCycle_apply (g := Subtype.val) hstep
  · intro h
    rw [sameCycle_iff_exists_iterate_or_exists_iterate T] at h
    rw [sameCycle_iff_exists_iterate_or_exists_iterate e]
    have key (a b : A) :
        (∃ n : ℕ, e^[n] a = b) ↔ ∃ n : ℕ, T^[n] (a : X) = (b : X) := by
      constructor
      · rintro ⟨n, hn⟩
        have hv := congrArg Subtype.val hn
        rw [hcoe n a] at hv
        exact (TauCeti.exists_iterate_inducedMap_eq_iff (T := T) (A := A)
          (x := (a : X)) (y := (b : X)) b.property).1 ⟨n, hv⟩
      · intro h
        obtain ⟨k, hk⟩ := (TauCeti.exists_iterate_inducedMap_eq_iff (T := T) (A := A)
          (x := (a : X)) (y := (b : X)) b.property).2 h
        exact ⟨k, Subtype.ext (by rw [hcoe k a]; exact hk)⟩
    exact (or_congr (key x y) (key y x)).mpr h

end Equiv.Perm
