/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import TauCeti.Dynamics.Ergodic.InducedMap.Kac
public import TauCeti.Logic.Function.Iterate

/-!
# The Rokhlin lemma

Let `T : X ≃ᵐ X` preserve a measure `μ`. A *Rokhlin tower* of height `n` with base `B` is a
measurable set `B` whose first `n` images `B, T B, …, T^(n-1) B` are pairwise disjoint. The
**Rokhlin lemma** (`MeasureTheory.MeasurePreserving.exists_rokhlinTower_of_aperiodic`) says that if
`μ` is finite, `X` is countably separated (for instance standard Borel) and `T` is aperiodic, then
for every `n ≥ 1` and `ε > 0` there is a tower of height `n` whose union misses a set of measure
less than `ε`. No ergodicity is assumed.

A set `A` is a *complete section* (`MeasurableEquiv.IsCompleteSection`) when its orbit saturation
`⋃ k : ℤ, T^k A` (`MeasurableEquiv.orbitSaturation`) is conull, that is, when almost every point
visits `A` in forward or backward time (`MeasurableEquiv.isCompleteSection_iff`). The lemma
combines two results.

* `MeasureTheory.MeasurePreserving.exists_rokhlinTower`: if almost every point visits `A` in
  backward time, then for every `n ≥ 1` there is a tower of height `n` whose union misses a set of
  measure at most `(n - 1) μ(A)`. This needs no aperiodicity and no finiteness of `μ`. For a
  finite measure, almost every point visits a complete section in backward time, by Poincaré
  recurrence (`MeasureTheory.MeasurePreserving.ae_exists_symm_iterate_mem`).
* `MeasureTheory.MeasurePreserving.exists_completeSection_mul_measure_le`: an aperiodic system on
  a countably separated space has, for every `N`, a complete section `A` with `N μ(A) ≤ μ(X)`. For
  a finite measure this gives complete sections of arbitrarily small measure
  (`MeasureTheory.MeasurePreserving.exists_small_completeSection`).

For an ergodic system with a finite measure and a measurable set of positive measure, almost every
point visits the set in backward time, which gives towers from any set of small positive measure
without assumptions on `X` (`Ergodic.exists_rokhlinTower`).

## Implementation notes

The base of the tower over `A` is cut out of the Kakutani tower over `A`. A point `x` that has
visited `A` in backward time has a *level*, the number `k` of steps since its last visit, so that
`x ∈ disjointed (fun j ↦ T.symm^[j] ⁻¹' A) k`. The base consists of the points whose level is a
multiple of `n` and which do not visit `A` at the times `1, …, n - 1`. Then every point of
`T^[i] '' B`, `i < n`, has level `i` modulo `n`, so these sets are disjoint. For `n ≥ 1`, every
point that has visited `A` in backward time and does not visit `A` at the times `1, …, n - 1` lies
in one of them.

The small complete section is built without measure theory, following the marker lemma of
Kechris and Miller. A countable separating family of
measurable sets covers the points with `T^[j] x ≠ x` for `0 < j < N` by countably many
measurable sets `C m` none of whose points returns to `C m` at these times. Keeping on each orbit
the points of the first `C m` that the orbit meets gives a measurable set `A` with the same
property that meets every such orbit (`MeasurableEquiv.exists_separated_completeSection`). Then
`A, T⁻¹ A, …, T^(-(N-1)) A` are pairwise disjoint, so `N μ(A) ≤ μ(X)` (Mathlib's
`MeasurePreserving.exists_mem_iterate_mem_of_measure_univ_lt_mul_measure`).

## References

* V. A. Rokhlin, *A general measure-preserving transformation is not mixing*, Dokl. Akad. Nauk
  SSSR 60 (1948), 349–351.
* P. R. Halmos, *Lectures on Ergodic Theory*, Mathematical Society of Japan (1956), Rohlin's
  theorem.
* A. S. Kechris and B. D. Miller, *Topics in Orbit Equivalence*, Lecture Notes in Mathematics
  1852, Springer (2004), §6, the marker lemma (Lemma 6.7).
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {A : Set X}

/-- Membership in the `k`-th disjointed set of the backward visits to `A`: the last visit of `x`
to `A` in backward time happened exactly `k` steps ago. -/
private theorem mem_disjointed_symm_iterate_preimage_iff {k : ℕ} {x : X} :
    x ∈ disjointed (fun j ↦ T.symm^[j] ⁻¹' A) k ↔
      T.symm^[k] x ∈ A ∧ ∀ j < k, T.symm^[j] x ∉ A := by
  simp [disjointed_eq_inter_compl]

/-- If the last backward visit of `x` to `A` was `k` steps ago and `x` does not visit `A` at the
times `1, …, i`, then the last backward visit of `T^[i] x` to `A` was `k + i` steps ago. -/
private theorem iterate_mem_disjointed {k i : ℕ} {x : X}
    (hx : x ∈ disjointed (fun j ↦ T.symm^[j] ⁻¹' A) k)
    (hi : ∀ j, 0 < j → j ≤ i → T^[j] x ∉ A) :
    T^[i] x ∈ disjointed (fun j ↦ T.symm^[j] ⁻¹' A) (k + i) := by
  have hl : LeftInverse T.symm T := T.symm_apply_apply
  rw [mem_disjointed_symm_iterate_preimage_iff] at hx ⊢
  refine ⟨by rw [hl.iterate_iterate_of_ge (Nat.le_add_left i k), Nat.add_sub_cancel]; exact hx.1,
    fun j hj ↦ ?_⟩
  rcases lt_or_ge j i with hji | hij
  · rw [hl.iterate_iterate_of_le hji.le]
    exact hi _ (by omega) (by omega)
  · rw [hl.iterate_iterate_of_ge hij]
    exact hx.2 _ (by omega)

/-- If the last backward visit of `x` to `A` was `k` steps ago and `x` does not visit `A` at the
times `1, …, n - 1`, then `T.symm^[i] x` does not visit `A` at the times `1, …, n - 1` either, for
every `i ≤ k`. -/
private theorem symm_iterate_notMem {k n i : ℕ} {x : X}
    (hx : x ∈ disjointed (fun j ↦ T.symm^[j] ⁻¹' A) k)
    (hxn : ∀ j, 0 < j → j < n → T^[j] x ∉ A) (hik : i ≤ k) :
    ∀ j, 0 < j → j < n → T^[j] (T.symm^[i] x) ∉ A := by
  have hl : LeftInverse T T.symm := T.apply_symm_apply
  intro j hj hjn
  rcases le_or_gt j i with hji | hij
  · rw [hl.iterate_iterate_of_le hji]
    exact (mem_disjointed_symm_iterate_preimage_iff.1 hx).2 _ (by omega)
  · rw [hl.iterate_iterate_of_ge hij.le]
    exact hxn _ (by omega) (by omega)

/-- The base of the Rokhlin tower of height `n` over `A`: the points whose last backward visit to
`A` happened a multiple of `n` steps ago and which do not visit `A` at the times `1, …, n - 1`. -/
private def rokhlinBase (T : X ≃ᵐ X) (A : Set X) (n : ℕ) : Set X :=
  (⋃ q : ℕ, disjointed (fun j ↦ T.symm^[j] ⁻¹' A) (q * n)) \
    ⋃ i ∈ Finset.Ioo 0 n, T^[i] ⁻¹' A

private theorem mem_rokhlinBase_iff {n : ℕ} {x : X} :
    x ∈ rokhlinBase T A n ↔ (∃ q : ℕ, x ∈ disjointed (fun j ↦ T.symm^[j] ⁻¹' A) (q * n)) ∧
      ∀ j, 0 < j → j < n → T^[j] x ∉ A := by
  simp [rokhlinBase, and_imp]

private theorem measurableSet_rokhlinBase (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (rokhlinBase T A n) :=
  (MeasurableSet.iUnion fun _ ↦
      .disjointed (fun j ↦ T.symm.measurable.iterate j hA) _).diff <|
    .biUnion (Finset.Ioo 0 n).countable_toSet fun i _ ↦ T.measurable.iterate i hA

/-- Every point of the `i`-th level `T^[i] '' rokhlinBase T A n` of the tower, `i < n`, had its last
backward visit to `A` a number of steps ago that is `i` modulo `n`. -/
private theorem image_rokhlinBase_subset {n i : ℕ} (hi : i < n) :
    T^[i] '' rokhlinBase T A n ⊆
      ⋃ q : ℕ, disjointed (fun j ↦ T.symm^[j] ⁻¹' A) (q * n + i) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨⟨q, hq⟩, hxn⟩ := mem_rokhlinBase_iff.1 hx
  exact mem_iUnion.2 ⟨q, iterate_mem_disjointed hq fun j hj hji ↦ hxn j hj (by omega)⟩

private theorem pairwiseDisjoint_image_rokhlinBase (n : ℕ) :
    (Iio n).PairwiseDisjoint fun i ↦ T^[i] '' rokhlinBase T A n := by
  intro i hi i' hi' hii'
  refine (Disjoint.mono (image_rokhlinBase_subset hi) (image_rokhlinBase_subset hi')) ?_
  simp only [disjoint_iUnion_left, disjoint_iUnion_right]
  intro q' q
  refine disjoint_disjointed _ fun h ↦ hii' ?_
  have := congrArg (· % n) h
  simp only [Nat.mul_add_mod_of_lt hi, Nat.mul_add_mod_of_lt hi'] at this
  exact this

/-- Every point that has visited `A` in backward time and does not visit `A` at the times
`1, …, n - 1` lies in the Rokhlin tower of height `n ≥ 1` over `A`. -/
private theorem mem_iUnion_image_rokhlinBase {n : ℕ} (hn : n ≠ 0) {x : X}
    (hx : ∃ k, T.symm^[k] x ∈ A) (hxn : ∀ j, 0 < j → j < n → T^[j] x ∉ A) :
    x ∈ ⋃ i < n, T^[i] '' rokhlinBase T A n := by
  obtain ⟨k, hk⟩ : ∃ k, x ∈ disjointed (fun j ↦ T.symm^[j] ⁻¹' A) k := by
    rw [← mem_iUnion, iUnion_disjointed]
    exact mem_iUnion.2 hx
  have hmod : k % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
  have hl : LeftInverse T T.symm := T.apply_symm_apply
  refine mem_iUnion₂.2 ⟨k % n, hmod, T.symm^[k % n] x, mem_rokhlinBase_iff.2 ⟨⟨k / n, ?_⟩,
    symm_iterate_notMem hk hxn (Nat.mod_le k n)⟩, hl.iterate _ x⟩
  rw [mem_disjointed_symm_iterate_preimage_iff] at hk ⊢
  have hsplit : k / n * n + k % n = k := Nat.div_add_mod' k n
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [← iterate_add_apply, hsplit]
    exact hk.1
  · rw [← iterate_add_apply]
    exact hk.2 _ (by omega)

end TauCeti

open TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X} {A : Set X}

namespace MeasurableEquiv

/-- The *orbit saturation* of `s` under `T`: the set `⋃ k : ℤ, T^(-k) s` of the points whose orbit
meets `s`. It is also the union of the images `T^k s`, `k : ℤ`. -/
def orbitSaturation (T : X ≃ᵐ X) (s : Set X) : Set X :=
  ⋃ k : ℤ, (T.toEquiv ^ k) ⁻¹' s

@[simp]
theorem mem_orbitSaturation_iff {s : Set X} {x : X} :
    x ∈ T.orbitSaturation s ↔ ∃ k : ℤ, (T.toEquiv ^ k) x ∈ s := by
  simp [orbitSaturation]

/-- A point lies in the orbit saturation of `s` iff it visits `s` in forward or backward time. -/
theorem mem_orbitSaturation_iff_exists_iterate {s : Set X} {x : X} :
    x ∈ T.orbitSaturation s ↔ ∃ k : ℕ, T^[k] x ∈ s ∨ T.symm^[k] x ∈ s := by
  simp only [mem_orbitSaturation_iff]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact ⟨n, .inl (by simpa [Equiv.Perm.coe_pow] using hk)⟩
    · exact ⟨n, .inr (by
        simpa [zpow_neg, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.inv_def] using hk)⟩
  · rintro ⟨n, hn | hn⟩
    · exact ⟨n, by simpa [Equiv.Perm.coe_pow] using hn⟩
    · exact ⟨-n, by simpa [zpow_neg, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.inv_def] using hn⟩

/-- A point lies in the orbit saturation of `s` iff its forward orbit meets the forward orbit of a
point of `s`. -/
private theorem mem_orbitSaturation_iff_exists_iterate_eq {s : Set X} {x : X} :
    x ∈ T.orbitSaturation s ↔ ∃ y ∈ s, ∃ a b, T^[a] x = T^[b] y := by
  have hl : LeftInverse T.symm T := T.symm_apply_apply
  have hr : LeftInverse T T.symm := T.apply_symm_apply
  rw [mem_orbitSaturation_iff_exists_iterate]
  constructor
  · rintro ⟨k, hk | hk⟩
    · exact ⟨_, hk, k, 0, rfl⟩
    · exact ⟨_, hk, 0, k, (hr.iterate k x).symm⟩
  · rintro ⟨y, hy, a, b, h⟩
    have h' : T.symm^[b] (T^[a] x) ∈ s := by rwa [h, hl.iterate b]
    rcases le_total b a with hba | hab
    · exact ⟨a - b, .inl (by rwa [hl.iterate_iterate_of_le hba] at h')⟩
    · exact ⟨b - a, .inr (by rwa [hl.iterate_iterate_of_ge hab] at h')⟩

/-- The orbit saturation of a measurable set is measurable. -/
theorem measurableSet_orbitSaturation {s : Set X} (hs : MeasurableSet s) :
    MeasurableSet (T.orbitSaturation s) := by
  have : T.orbitSaturation s = ⋃ k : ℕ, (T^[k] ⁻¹' s ∪ T.symm^[k] ⁻¹' s) := by
    ext x
    simp [mem_orbitSaturation_iff_exists_iterate, -mem_orbitSaturation_iff]
  rw [this]
  exact .iUnion fun k ↦ (T.measurable.iterate k hs).union (T.symm.measurable.iterate k hs)

/-- A set `A` is a *complete section* of `T` for `μ` when its orbit saturation `⋃ k : ℤ, T^k A`
is conull. -/
def IsCompleteSection (T : X ≃ᵐ X) (μ : Measure X) (A : Set X) : Prop :=
  ∀ᵐ x ∂μ, x ∈ T.orbitSaturation A

/-- `A` is a complete section iff almost every point visits `A` in forward or backward time. -/
theorem isCompleteSection_iff :
    T.IsCompleteSection μ A ↔ ∀ᵐ x ∂μ, ∃ k : ℕ, T^[k] x ∈ A ∨ T.symm^[k] x ∈ A := by
  simp only [IsCompleteSection, mem_orbitSaturation_iff_exists_iterate]

/-- From countably many measurable sets none of whose points returns to the set at the times
`1, …, N - 1`, keep on each orbit the points of the first set that the orbit meets. The result is
a measurable set with the same separation property whose orbit saturation contains all the given
sets. -/
private theorem exists_separated_subset_orbitSaturation {N : ℕ} {C : ℕ → Set X}
    (hC : ∀ m, MeasurableSet (C m)) (hsep : ∀ m, ∀ x ∈ C m, ∀ j ∈ Ioo 0 N, T^[j] x ∉ C m) :
    ∃ E, MeasurableSet E ∧ (∀ x ∈ E, ∀ j ∈ Ioo 0 N, T^[j] x ∉ E) ∧
      ⋃ m, C m ⊆ T.orbitSaturation E := by
  classical
  refine ⟨⋃ m, C m \ T.orbitSaturation (⋃ i < m, C i),
    .iUnion fun m ↦ (hC m).diff (measurableSet_orbitSaturation (.iUnion fun i ↦ .iUnion
      fun _ ↦ hC i)), fun y hy j hj hTy ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [mem_iUnion, Set.mem_sdiff] at hy hTy
    obtain ⟨m, hym, hyo⟩ := hy
    obtain ⟨m', hTm, hTo⟩ := hTy
    rcases lt_trichotomy m m' with h | rfl | h
    · exact hTo <| mem_orbitSaturation_iff_exists_iterate_eq.2
        ⟨y, mem_iUnion₂.2 ⟨m, h, hym⟩, 0, j, rfl⟩
    · exact hsep m y hym j hj hTm
    · exact hyo <| mem_orbitSaturation_iff_exists_iterate_eq.2
        ⟨T^[j] y, mem_iUnion₂.2 ⟨m', h, hTm⟩, j, 0, rfl⟩
  -- The orbit of `x` meets some `C m`; take the least such `m` and a point `z` of `C m` on it.
  have hP : ∃ m, ∃ z ∈ C m, ∃ a b, T^[a] x = T^[b] z := by
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    exact ⟨m, x, hm, 0, 0, rfl⟩
  obtain ⟨z, hz, a, b, hab⟩ := Nat.find_spec hP
  refine mem_orbitSaturation_iff_exists_iterate_eq.2
    ⟨z, mem_iUnion.2 ⟨Nat.find hP, hz, fun hzo ↦ ?_⟩, a, b, hab⟩
  obtain ⟨w, hw, c, d, hcd⟩ := mem_orbitSaturation_iff_exists_iterate_eq.1 hzo
  obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hw
  refine Nat.find_min hP hi ⟨w, hwi, c + a, b + d, ?_⟩
  rw [iterate_add_apply, hab, ← iterate_add_apply, add_comm c b, iterate_add_apply, hcd,
    ← iterate_add_apply]

/-- In a countably separated measurable space, the points that do not return to themselves at the
times `1, …, N - 1` are covered by countably many measurable sets none of whose points returns to
the set at these times. -/
private theorem exists_separated_cover [MeasurableSpace.CountablySeparated X] (T : X ≃ᵐ X)
    (N : ℕ) : ∃ C : ℕ → Set X, (∀ m, MeasurableSet (C m)) ∧
      (∀ m, ∀ x ∈ C m, ∀ j ∈ Ioo 0 N, T^[j] x ∉ C m) ∧
      ∀ x, (∀ j ∈ Ioo 0 N, T^[j] x ≠ x) → x ∈ ⋃ m, C m := by
  obtain ⟨S, hSm, hS⟩ := exists_seq_separating X MeasurableSet.empty univ
  -- The separating sets and their complements.
  set U : ℕ ⊕ ℕ → Set X := Sum.elim S fun n ↦ (S n)ᶜ
  have hUm (p : ℕ ⊕ ℕ) : MeasurableSet (U p) := by
    cases p with
    | inl n => exact hSm n
    | inr n => exact (hSm n).compl
  have hU {x y : X} (h : x ≠ y) : ∃ p, x ∈ U p ∧ y ∉ U p := by
    by_contra! h'
    refine h (hS x trivial y trivial fun n ↦ ⟨fun hx ↦ h' (.inl n) hx, fun hy ↦ ?_⟩)
    by_contra hx
    exact h' (.inr n) hx hy
  -- For `u : Fin N → ℕ ⊕ ℕ`, the points `x` with `x ∈ U (u j)` and `T^[j] x ∉ U (u j)`.
  set D : (Fin N → ℕ ⊕ ℕ) → Set X := fun u ↦
    ⋂ j : Fin N, ⋂ (_ : 0 < (j : ℕ)), U (u j) \ T^[j] ⁻¹' U (u j)
  have hD {u : Fin N → ℕ ⊕ ℕ} {x : X} :
      x ∈ D u ↔ ∀ j : Fin N, 0 < (j : ℕ) → x ∈ U (u j) ∧ T^[j] x ∉ U (u j) := by
    simp [D]
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin N → ℕ ⊕ ℕ)
  refine ⟨D ∘ e, fun m ↦ .iInter fun j ↦ .iInter fun _ ↦
      (hUm _).diff (T.measurable.iterate _ (hUm _)), fun m x hx j hj hTx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hD.1 hx ⟨j, hj.2⟩ hj.1).2 (hD.1 hTx ⟨j, hj.2⟩ hj.1).1
  · have hsep (j : Fin N) : ∃ p, 0 < (j : ℕ) → x ∈ U p ∧ T^[j] x ∉ U p := by
      by_cases hj : 0 < (j : ℕ)
      · obtain ⟨p, hp⟩ := hU (hx j ⟨hj, j.isLt⟩).symm
        exact ⟨p, fun _ ↦ hp⟩
      · exact ⟨.inl 0, fun h ↦ absurd h hj⟩
    choose u hu using hsep
    obtain ⟨m, rfl⟩ := he u
    exact mem_iUnion.2 ⟨m, hD.2 hu⟩

/-- **Separated complete sections.** Let `T` be a measurable equivalence of a countably separated
measurable space (for instance a standard Borel space), and `N : ℕ`. There is a measurable set `A`
none of whose points returns to `A` at the times `1, …, N - 1` and which meets the orbit of every
point `x` with `T^[j] x ≠ x` for `0 < j < N`: such `x` lie in the orbit saturation of `A`. -/
theorem exists_separated_completeSection [MeasurableSpace.CountablySeparated X] (T : X ≃ᵐ X)
    (N : ℕ) : ∃ A, MeasurableSet A ∧ (∀ x ∈ A, ∀ j ∈ Ioo 0 N, T^[j] x ∉ A) ∧
      ∀ x, (∀ j ∈ Ioo 0 N, T^[j] x ≠ x) → x ∈ T.orbitSaturation A := by
  obtain ⟨C, hCm, hCsep, hCcover⟩ := exists_separated_cover T N
  obtain ⟨E, hEm, hEsep, hEsat⟩ := exists_separated_subset_orbitSaturation hCm hCsep
  exact ⟨E, hEm, hEsep, fun x hx ↦ hEsat (hCcover x hx)⟩

end MeasurableEquiv

namespace MeasureTheory.MeasurePreserving

/-- **The Rokhlin lemma from a set visited in backward time.** Let `T` preserve `μ`, and let
almost every point visit the measurable set `A` in backward time. Then for every `n ≥ 1` there is
a measurable base `B` of a Rokhlin tower of height `n`: the sets `T^[i] '' B`, `i < n`, are
pairwise disjoint, and their union misses a set of measure at most `(n - 1) μ(A)`. No ergodicity,
aperiodicity or finiteness of `μ` is needed. -/
theorem exists_rokhlinTower (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hvisit : ∀ᵐ x ∂μ, ∃ k, T.symm^[k] x ∈ A) {n : ℕ} (hn : n ≠ 0) :
    ∃ B, MeasurableSet B ∧ (Iio n).PairwiseDisjoint (fun i ↦ T^[i] '' B) ∧
      μ (⋃ i < n, T^[i] '' B)ᶜ ≤ (n - 1) * μ A := by
  refine ⟨rokhlinBase T A n, measurableSet_rokhlinBase hA n,
    pairwiseDisjoint_image_rokhlinBase n, ?_⟩
  -- The tower misses only points without backward visits and points that visit `A` at one of
  -- the times `1, …, n - 1`.
  have hsub : (⋃ i < n, T^[i] '' rokhlinBase T A n)ᶜ ⊆
      {x | ¬∃ k, T.symm^[k] x ∈ A} ∪ ⋃ i ∈ Finset.Ioo 0 n, T^[i] ⁻¹' A := by
    intro x hx
    rw [mem_union, or_iff_not_imp_right, mem_ofPred_eq]
    exact fun hxn hk ↦ hx <| mem_iUnion_image_rokhlinBase hn hk fun j hj hjn hjA ↦
      hxn <| mem_iUnion₂.2 ⟨j, Finset.mem_Ioo.2 ⟨hj, hjn⟩, hjA⟩
  calc μ (⋃ i < n, T^[i] '' rokhlinBase T A n)ᶜ
      ≤ μ {x | ¬∃ k, T.symm^[k] x ∈ A} + μ (⋃ i ∈ Finset.Ioo 0 n, T^[i] ⁻¹' A) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ 0 + ∑ i ∈ Finset.Ioo 0 n, μ (T^[i] ⁻¹' A) :=
        add_le_add (ae_iff.1 hvisit).le (measure_biUnion_finset_le _ _)
    _ = (n - 1) * μ A := by
        simp_rw [(hT.iterate _).measure_preimage hA.nullMeasurableSet]
        simp [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul, ENNReal.natCast_sub]

/-- For a finite measure, almost every point visiting `A` in forward time also visits `A` in
backward time. This is Poincaré recurrence for `T.symm`. -/
theorem ae_exists_symm_iterate_mem_of_exists_iterate_mem [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : NullMeasurableSet A μ) :
    ∀ᵐ x ∂μ, (∃ k, T^[k] x ∈ A) → ∃ k, T.symm^[k] x ∈ A := by
  have hrec := hT.symm.conservative.ae_mem_imp_frequently_image_mem hA
  have hl : LeftInverse T.symm T := T.symm_apply_apply
  have hk (k : ℕ) : ∀ᵐ x ∂μ, T^[k] x ∈ A → ∃ j, T.symm^[j] x ∈ A := by
    filter_upwards [(hT.iterate k).quasiMeasurePreserving.ae hrec] with x hx hxA
    obtain ⟨m, hkm, hm⟩ := (frequently_atTop.1 (hx hxA)) k
    refine ⟨m - k, ?_⟩
    rwa [hl.iterate_iterate_of_ge hkm] at hm
  filter_upwards [ae_all_iff.2 hk] with x hx ⟨k, hkx⟩ using hx k hkx

/-- For a finite measure, almost every point visits a complete section `A` in backward time. -/
theorem ae_exists_symm_iterate_mem [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : NullMeasurableSet A μ) (hcs : T.IsCompleteSection μ A) :
    ∀ᵐ x ∂μ, ∃ k, T.symm^[k] x ∈ A := by
  filter_upwards [T.isCompleteSection_iff.1 hcs,
    hT.ae_exists_symm_iterate_mem_of_exists_iterate_mem hA] with x ⟨k, hk⟩ hx
  exact hk.elim (fun h ↦ hx ⟨k, h⟩) fun h ↦ ⟨k, h⟩

/-- For a finite measure, the forward saturation `⋃ n, T^[n] ⁻¹' A` of a null-measurable
complete section `A` has full measure. -/
theorem measure_iUnion_preimage_iterate_eq_measure_univ_of_isCompleteSection [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : NullMeasurableSet A μ)
    (hcs : T.IsCompleteSection μ A) :
    μ (⋃ n, T^[n] ⁻¹' A) = μ univ := by
  have hcs' : T.symm.IsCompleteSection μ A := by
    refine MeasurableEquiv.isCompleteSection_iff.2 ?_
    filter_upwards [MeasurableEquiv.isCompleteSection_iff.1 hcs] with x ⟨k, hk⟩
    exact ⟨k, by simpa only [MeasurableEquiv.symm_symm, or_comm] using hk⟩
  have h := hT.symm.ae_exists_symm_iterate_mem hA hcs'
  simp only [MeasurableEquiv.symm_symm] at h
  refine measure_congr (ae_eq_univ.2 (measure_eq_zero_iff_ae_notMem.2 ?_))
  filter_upwards [h] with x ⟨k, hk⟩ hx
  exact hx (mem_iUnion.2 ⟨k, hk⟩)

/-- **Small complete sections.** Let `T` preserve `μ` on a countably separated measurable space
(for instance a standard Borel space), and let `T` be aperiodic: for every `n ≥ 1` the points
with `T^[n] x = x` form a null set. Then for every `N` there is a measurable set `A` with
`N μ(A) ≤ μ(X)` that is a complete section of `T`. -/
theorem exists_completeSection_mul_measure_le [MeasurableSpace.CountablySeparated X]
    (hT : MeasurePreserving T μ μ) (haperiodic : ∀ n, 0 < n → μ {x | T^[n] x = x} = 0) (N : ℕ) :
    ∃ A, MeasurableSet A ∧ N * μ A ≤ μ univ ∧ T.IsCompleteSection μ A := by
  obtain ⟨E, hEm, hEsep, hEcs⟩ := T.exists_separated_completeSection N
  refine ⟨E, hEm, not_lt.1 fun hlt ↦ ?_, ?_⟩
  · obtain ⟨x, hx, j, hj, hjx⟩ :=
      hT.exists_mem_iterate_mem_of_measure_univ_lt_mul_measure hEm.nullMeasurableSet hlt
    exact hEsep x hx j hj hjx
  · have hper : ∀ᵐ x ∂μ, ∀ n, 0 < n → T^[n] x ≠ x := by
      refine ae_all_iff.2 fun n ↦ ?_
      by_cases hn : 0 < n
      · exact measure_eq_zero_iff_ae_notMem.1 (haperiodic n hn) |>.mono fun x hx _ ↦ hx
      · exact .of_forall fun x h ↦ absurd h hn
    exact hper.mono fun x hx ↦ hEcs x fun j hj ↦ hx j hj.1

/-- **Small complete sections.** Let `T` preserve a finite measure `μ` on a countably separated
measurable space (for instance a standard Borel space), and let `T` be aperiodic: for every
`n ≥ 1` the points with `T^[n] x = x` form a null set. Then for every `ε > 0` there is a measurable
set `A` with `μ(A) < ε` that is a complete section of `T`. -/
theorem exists_small_completeSection [IsFiniteMeasure μ] [MeasurableSpace.CountablySeparated X]
    (hT : MeasurePreserving T μ μ) (haperiodic : ∀ n, 0 < n → μ {x | T^[n] x = x} = 0)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ A, MeasurableSet A ∧ μ A < ε ∧ T.IsCompleteSection μ A := by
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hε (measure_ne_top μ univ)
  obtain ⟨A, hAm, hAN, hAcs⟩ := hT.exists_completeSection_mul_measure_le haperiodic N
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by
    rintro h
    simp [h] at hN
  -- `N μ(A) ≤ μ(X) < N ε`, so `μ(A) < ε`.
  exact ⟨A, hAm, (ENNReal.mul_lt_mul_iff_right hN0 (ENNReal.natCast_ne_top N)).1
    (hAN.trans_lt hN), hAcs⟩

/-- **The Rokhlin lemma.** Let `T` preserve a finite measure `μ` on a countably separated
measurable space (for instance a standard Borel space), and let `T` be aperiodic: for every
`n ≥ 1` the points with `T^[n] x = x` form a null set. Then for every `n ≥ 1` and `ε > 0` there is
a measurable base `B` of a Rokhlin tower of height `n`: the sets `T^[i] '' B`, `i < n`, are
pairwise disjoint, and their union misses a set of measure less than `ε`. -/
theorem exists_rokhlinTower_of_aperiodic [IsFiniteMeasure μ] [MeasurableSpace.CountablySeparated X]
    (hT : MeasurePreserving T μ μ) (haperiodic : ∀ n, 0 < n → μ {x | T^[n] x = x} = 0) {n : ℕ}
    (hn : n ≠ 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ B, MeasurableSet B ∧ (Iio n).PairwiseDisjoint (fun i ↦ T^[i] '' B) ∧
      μ (⋃ i < n, T^[i] '' B)ᶜ < ε := by
  obtain ⟨A, hAm, hAε, hAcs⟩ :=
    hT.exists_small_completeSection haperiodic (ENNReal.div_pos hε (ENNReal.natCast_ne_top n)).ne'
  obtain ⟨B, hBm, hBdisj, hBcompl⟩ :=
    hT.exists_rokhlinTower hAm (hT.ae_exists_symm_iterate_mem hAm.nullMeasurableSet hAcs) hn
  refine ⟨B, hBm, hBdisj, hBcompl.trans_lt ?_⟩
  -- `(n - 1) μ(A) ≤ n μ(A) < n (ε / n) = ε`.
  calc ((n : ℝ≥0∞) - 1) * μ A ≤ μ A * n := by rw [mul_comm]; gcongr; exact tsub_le_self
    _ < ε := ENNReal.mul_lt_of_lt_div hAε

end MeasureTheory.MeasurePreserving

namespace Ergodic

/-- **The Rokhlin lemma for ergodic systems.** Let `T` be an ergodic measurable equivalence of a
finite measure space and `A` a measurable set of positive measure. Then for every `n ≥ 1` there is
a measurable base `B` of a Rokhlin tower of height `n`: the sets `T^[i] '' B`, `i < n`, are
pairwise disjoint, and their union misses a set of measure at most `(n - 1) μ(A)`. -/
theorem exists_rokhlinTower [IsFiniteMeasure μ] (hT : Ergodic T μ) (hA : MeasurableSet A)
    (hA0 : μ A ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ B, MeasurableSet B ∧ (Iio n).PairwiseDisjoint (fun i ↦ T^[i] '' B) ∧
      μ (⋃ i < n, T^[i] '' B)ᶜ ≤ (n - 1) * μ A := by
  -- `T.symm` is ergodic, so almost every point visits `A` in backward time.
  have hP : MeasurableSet (⋃ k, T.symm^[k] ⁻¹' A) :=
    .iUnion fun k ↦ T.symm.measurable.iterate k hA
  have hfull : μ (⋃ k, T.symm^[k] ⁻¹' A)ᶜ = 0 := by
    rw [measure_compl hP (measure_ne_top _ _),
      hT.symm.measure_iUnion_preimage_iterate_eq_measure_univ hA hA0, tsub_self]
  have hvisit : ∀ᵐ x ∂μ, ∃ k, T.symm^[k] x ∈ A := by
    filter_upwards [mem_ae_iff.2 hfull] with x hx
    exact mem_iUnion.1 hx
  exact hT.toMeasurePreserving.exists_rokhlinTower hA hvisit hn

end Ergodic
