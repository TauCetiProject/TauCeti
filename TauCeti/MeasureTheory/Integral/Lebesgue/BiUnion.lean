/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Lebesgue integrals over a union

The Lebesgue integral over the union of finitely many sets is at most the sum of the integrals over
the sets, without any disjointness or measurability assumption. This is the finite form of
`MeasureTheory.lintegral_iUnion_le`, and the subadditive counterpart of
`MeasureTheory.lintegral_biUnion_finset`. It is how a local estimate on finitely many open sets
covering a compact space becomes a global one. In the other direction, the sum of Lebesgue
integrals over disjoint right intervals at separated points is bounded by the integral over the
enclosing interval, and the integrals over the consecutive intervals `(a (k + 1), a k]` of an
antitone sequence add up to the integral over their union. For any pairwise almost everywhere
disjoint family of null-measurable sets, countable or not, the integrals over the sets add up to at
most the integral over their union. For a monotone sequence `t`, the
integrals over the overlapping intervals `[t j, t (j + k + 1))` add up to at most `k + 1` times
the integral over their union, since each point lies in at most `k + 1` of them.

The same subadditivity bounds an integral by a weighted countable cover. Let `(S i)` be a countable
family of sets with weights `w i`, and suppose almost every point `x` of a set `s` lies in some
`S i` with `f x · ρ (S i) ≤ w i`. The integral of `f` over the points of `S i` where that bound
holds is at most `w i` (`TauCeti.setLIntegral_le_of_measure_le_of_forall_mul_le`), whether or not
`S i` is null, and these points cover almost all of `s`, so `∫_s f dρ ≤ ∑ᵢ w i`. No measurability
of `f`, `s` or the `S i` is needed.

Bounds on pieces also add up. If almost all of `s` is covered by countably many sets `A i ∩ C i`,
with the `A i` null-measurable and pairwise almost everywhere disjoint, then bounds of
`κ · μ (A i ∩ C i)` by the integrals of `g` over the `A i` add up to a bound of `κ · μ s` by the
integral of `g` over the union of the `A i`. Similarly, if measure-preserving maps `T i` from `μ`
to `ν` pull back a `ν`-null-measurable set `B` to pairwise `μ`-almost everywhere disjoint sets on
which `f ≥ a i` almost everywhere, then `(∑ᵢ a i) * ν B ≤ ∫ f dμ`, with no countability or
measurability assumption on the index type or `f`
(`MeasureTheory.tsum_mul_measure_le_lintegral_of_measurePreserving`).

## Main statements

* `TauCeti.lintegral_biUnion_finset_le`: `∫_{⋃ b ∈ s, t b} f ≤ ∑ b ∈ s, ∫_{t b} f`.
* `TauCeti.setLIntegral_le_tsum_of_ae_exists_mul_measure_le`: the bound `∫_s f dρ ≤ ∑ᵢ w i` by a
  weighted countable cover.
* `TauCeti.mul_measure_le_setLIntegral_iUnion`: the bound `κ * μ s ≤ ∫_{⋃ i, A i} g` from the bounds
  `κ * μ (A i ∩ C i) ≤ ∫_{A i} g` on the pieces of a countable cover.
* `MeasureTheory.tsum_mul_measure_le_lintegral_of_measurePreserving`: the bound
  `(∑ᵢ a i) * ν B ≤ ∫ f dμ` from measure-preserving maps `T i` with pairwise `μ`-a.e. disjoint
  preimages `T i ⁻¹' B` of a `ν`-null-measurable set `B` on which `f ≥ a i` almost everywhere.
* `TauCeti.tsum_setLIntegral_le_setLIntegral_iUnion₀`: `∑ᵢ ∫_{s i} f ≤ ∫_{⋃ i, s i} f` for a
  pairwise almost everywhere disjoint family of null-measurable sets, countable or not.
* `TauCeti.sum_lintegral_Ioc_of_antitone`: `∑_{k < K} ∫_{(a (k + 1), a k]} g = ∫_{(a K, a 0]} g`
  for an antitone sequence `a`.
* `Monotone.sum_setLIntegral_Ico_le`:
  `∑_{j < n} ∫_{[t j, t (j + k + 1))} g ≤ (k + 1) ∫_{[t 0, t (n + k))} g` for a monotone
  sequence `t`.

## Provenance

The argument of `MeasureTheory.tsum_mul_measure_le_lintegral_of_measurePreserving` is adapted from
`New.tsum_mul_measure_le_lintegral` in `src/Lib/Adelic/TraceFormula/KernelBound.lean` of
[riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6`
(Apache 2.0, descended from [grh-lean](https://github.com/lsernau/grh-lean)).
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The Lebesgue integral over a finite union is at most the sum of the integrals over the sets. -/
theorem lintegral_biUnion_finset_le (s : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ a in ⋃ b ∈ s, t b, f a ∂μ ≤ ∑ b ∈ s, ∫⁻ a in t b, f a ∂μ := by
  rw [← iUnion_subtype (· ∈ s) fun b ↦ t b]
  refine (lintegral_iUnion_le _ _).trans_eq ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort s fun b ↦ ∫⁻ a in t b, f a ∂μ

/-- **Integrals over a weighted countable cover.** Let `(S i)` be a countable family of sets with
weights `w i`. If almost every `x ∈ s` lies in some `S i` with `f x · μ (S i) ≤ w i`, then
`∫_s f dμ ≤ ∑ᵢ w i`. -/
theorem setLIntegral_le_tsum_of_ae_exists_mul_measure_le {ι : Type*} [Countable ι] {s : Set α}
    {f : α → ℝ≥0∞} {S : ι → Set α} {w : ι → ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, x ∈ s → ∃ i, x ∈ S i ∧ f x * μ (S i) ≤ w i) :
    ∫⁻ x in s, f x ∂μ ≤ ∑' i, w i := by
  -- The points of `S i` where the bound holds cover almost all of `s`.
  let T (i : ι) : Set α := {x | x ∈ S i ∧ f x * μ (S i) ≤ w i}
  have h_cover : s ≤ᵐ[μ] ⋃ i, T i :=
    h.mono fun x hx hxs ↦ mem_iUnion.2 (hx hxs)
  calc ∫⁻ x in s, f x ∂μ
    _ ≤ ∫⁻ x in ⋃ i, T i, f x ∂μ := lintegral_mono_set' h_cover
    _ ≤ ∑' i, ∫⁻ x in T i, f x ∂μ := lintegral_iUnion_le T f
    _ ≤ ∑' i, w i := tsum_le_tsum fun i ↦
        setLIntegral_le_of_measure_le_of_forall_mul_le (measure_mono fun _ hx ↦ hx.1)
          fun _ hx ↦ hx.2

/-- If almost all of `s` is covered by countably many sets `A i ∩ C i`, with the `A i`
null-measurable and pairwise a.e. disjoint, then bounds for `κ * μ (A i ∩ C i)` by the integrals of
`g` over the `A i` add up to a bound for `κ * μ s` by the integral of `g` over the union of the
`A i`. No measurability of `s`, `g` or the `C i` is needed. -/
theorem mul_measure_le_setLIntegral_iUnion {ι : Type*} [Countable ι] {κ : ℝ≥0∞} {g : α → ℝ≥0∞}
    {A C : ι → Set α} {s : Set α} (hA : ∀ i, NullMeasurableSet (A i) μ)
    (hd : Pairwise (Function.onFun (AEDisjoint μ) A))
    (hs : ∀ᵐ x ∂μ, x ∈ s → ∃ i, x ∈ A i ∧ x ∈ C i)
    (h : ∀ i, κ * μ (A i ∩ C i) ≤ ∫⁻ x in A i, g x ∂μ) :
    κ * μ s ≤ ∫⁻ x in ⋃ i, A i, g x ∂μ :=
  calc κ * μ s ≤ κ * ∑' i, μ (A i ∩ C i) := by
        gcongr
        exact (measure_mono_ae (hs.mono fun x hx hxs ↦ mem_iUnion.2 (hx hxs))).trans
          (measure_iUnion_le _)
    _ = ∑' i, κ * μ (A i ∩ C i) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' i, ∫⁻ x in A i, g x ∂μ := tsum_le_tsum h
    _ = ∫⁻ x in ⋃ i, A i, g x ∂μ := (lintegral_iUnion₀ hA hd g).symm

/-- The integrals over the sets of a pairwise a.e. disjoint family of null-measurable sets add up to
at most the integral over the union of the family. The family need not be countable; for a countable
family equality holds, by `MeasureTheory.lintegral_iUnion₀`. -/
theorem tsum_setLIntegral_le_setLIntegral_iUnion₀ {ι : Type*} {s : ι → Set α}
    (hs : ∀ i, NullMeasurableSet (s i) μ) (hd : Pairwise (Function.onFun (AEDisjoint μ) s))
    (f : α → ℝ≥0∞) : ∑' i, ∫⁻ x in s i, f x ∂μ ≤ ∫⁻ x in ⋃ i, s i, f x ∂μ := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun t ↦ ?_
  rw [← lintegral_biUnion_finset₀ (hd.set_pairwise _) fun i _ ↦ hs i]
  exact lintegral_mono_set (iUnion₂_subset_iUnion _ _)

/-- The Lebesgue integrals over the consecutive intervals `(a (k + 1), a k]`, `k < K`, of an
antitone sequence `a` add up to the integral over `(a K, a 0]`. -/
theorem sum_lintegral_Ioc_of_antitone [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
    [OpensMeasurableSpace α] (g : α → ℝ≥0∞) {a : ℕ → α} (ha : Antitone a) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∫⁻ x in Ioc (a (k + 1)) (a k), g x ∂μ =
      ∫⁻ x in Ioc (a K) (a 0), g x ∂μ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, ← Ioc_union_Ioc_eq_Ioc (ha K.le_succ) (ha K.zero_le),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), add_comm]

/-- For a monotone sequence `t`, the integrals of a nonnegative function over the intervals
`[t j, t (j + k + 1))`, `j < n`, add up to at most `k + 1` times its integral over
`[t 0, t (n + k))`, since each point lies in at most `k + 1` of the intervals. -/
theorem _root_.Monotone.sum_setLIntegral_Ico_le [LinearOrder α] [TopologicalSpace α]
    [ClosedIciTopology α] [OpensMeasurableSpace α] {t : ℕ → α} (ht : Monotone t) (k n : ℕ)
    (g : α → ℝ≥0∞) :
    ∑ j ∈ Finset.range n, ∫⁻ x in Ico (t j) (t (j + k + 1)), g x ∂μ ≤
      (k + 1) * ∫⁻ x in Ico (t 0) (t (n + k)), g x ∂μ := by
  calc ∑ j ∈ Finset.range n, ∫⁻ x in Ico (t j) (t (j + k + 1)), g x ∂μ
      = ∫⁻ x, g x ∂Measure.sum fun j : Fin n ↦ μ.restrict (Ico (t j) (t (j + k + 1))) := by
        rw [lintegral_sum_measure, tsum_fintype, Fin.sum_univ_eq_sum_range
          (fun j ↦ ∫⁻ x in Ico (t j) (t (j + k + 1)), g x ∂μ)]
    _ ≤ ∫⁻ x, g x ∂((k + 1 : ℕ) • μ.restrict (⋃ j : Fin n, Ico (t j) (t (j + k + 1)))) :=
        lintegral_mono' (Measure.sum_restrict_le (fun _ ↦ measurableSet_Ico) fun y ↦
          (encard_le_encard_of_injOn (f := Fin.val) (fun _ hi ↦ hi) Fin.val_injective.injOn).trans
            (by exact_mod_cast ht.encard_setOf_mem_Ico_le k y)) le_rfl
    _ ≤ _ := by
      rw [lintegral_smul_measure, nsmul_eq_mul]
      push_cast
      gcongr
      exact iUnion_subset fun j ↦ Ico_subset_Ico (ht (Nat.zero_le _)) (ht (by omega))

end TauCeti

namespace Finset

open MeasureTheory
open scoped ENNReal

/-- The right intervals of width `δ` at separated points in `[a, b]` have total
nonnegative integral at most that of `[a, b + δ]`. -/
theorem sum_lintegral_Ioc_add_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {a b δ : ℝ} (hx : ∀ i ∈ s, x i ∈ Set.Icc a b)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i - x j|) (g : ℝ → ℝ≥0∞) {μ : Measure ℝ} :
    ∑ i ∈ s, ∫⁻ t in Set.Ioc (x i) (x i + δ), g t ∂μ ≤ ∫⁻ t in Set.Icc a (b + δ), g t ∂μ := by
  have hd : (↑s : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioc (x i) (x i + δ)) := by
    intro i hi j hj hij
    rcases le_abs.mp (hsep i hi j hj hij) with h | h
    · exact (Set.Ioc_disjoint_Ioc_of_le (by linarith)).symm
    · exact Set.Ioc_disjoint_Ioc_of_le (by linarith)
  rw [← lintegral_biUnion_finset hd (fun _ _ ↦ measurableSet_Ioc)]
  exact lintegral_mono_set (Set.iUnion₂_subset fun i hi ↦
    Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (hx i hi).1 (add_le_add_left (hx i hi).2 δ)))

end Finset

namespace MeasureTheory

open scoped ENNReal

/-- **Sums over a.e. disjoint preimages against an integral.** Let the maps `T i : α → β` carry the
measure `μ` to `ν`, and let the preimages `T i ⁻¹' B` of a `ν`-null-measurable set `B` be pairwise
`μ`-almost everywhere disjoint. If for every `i` the function `f` is at least `a i` almost
everywhere on `T i ⁻¹' B`, then `(∑ᵢ a i) * ν B ≤ ∫ f dμ`. The function `f` need not be measurable,
and the index type need not be countable. -/
theorem tsum_mul_measure_le_lintegral_of_measurePreserving {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {T : ι → α → β}
    (hT : ∀ i, MeasurePreserving (T i) μ ν) {B : Set β} (hB : NullMeasurableSet B ν)
    (h_disjoint : Pairwise (Function.onFun (AEDisjoint μ) fun i ↦ T i ⁻¹' B)) {a : ι → ℝ≥0∞}
    {f : α → ℝ≥0∞} (h_le : ∀ i, ∀ᵐ x ∂μ, T i x ∈ B → a i ≤ f x) :
    (∑' i, a i) * ν B ≤ ∫⁻ x, f x ∂μ := by
  have hB' (i : ι) : NullMeasurableSet (T i ⁻¹' B) μ := hB.preimage (hT i).quasiMeasurePreserving
  calc (∑' i, a i) * ν B
      = ∑' i, a i * μ (T i ⁻¹' B) := by
        rw [← ENNReal.tsum_mul_right]
        simp_rw [(hT _).measure_preimage hB]
    _ ≤ ∑' i, ∫⁻ x in T i ⁻¹' B, f x ∂μ :=
        tsum_le_tsum fun i ↦ TauCeti.mul_measure_le_setLIntegral_ae₀ (hB' i) (h_le i)
    _ ≤ ∫⁻ x in ⋃ i, T i ⁻¹' B, f x ∂μ :=
        TauCeti.tsum_setLIntegral_le_setLIntegral_iUnion₀ hB' h_disjoint f
    _ ≤ ∫⁻ x, f x ∂μ := setLIntegral_le_lintegral _ _

end MeasureTheory
