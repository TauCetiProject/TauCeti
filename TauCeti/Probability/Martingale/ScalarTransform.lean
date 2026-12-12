/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Partition
import TauCeti.MeasureTheory.MeasurableSpace.Atom
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.Order.Setoid.Partition.Split

/-!
# Scalar martingale transforms and one-split refinements

For scalar multipliers `v` and a process `f` indexed by `ℕ`, the scalar transform is

`scalarTransform v f n = v₀ f₀ + ∑_{j < n} v_{j+1} (f_{j+1} - f_j)`

(`TauCeti.scalarTransform`). When `v` is predictable this is the martingale transform of `f` by
`v`, the basic object of the Burkholder theory of martingale transforms.

A sequence of finite partitions is *one-split* (`TauCeti.OneSplitPartitions`) when each refines
the previous one and has exactly one more part, so that each step splits a single part into two.
The main result, `MeasureTheory.Martingale.exists_oneSplitPartitions_scalarTransform`, refines a
martingale with respect to a filtration by finite σ-algebras into a martingale along a one-split
sequence of partitions. The original martingale and its scalar transform by a predictable
multiplier are recovered exactly, almost everywhere, at an increasing sequence of selected times.
The new multiplier is constant on the whole space at every time after the initial one, and each
of its values is a value of the original multiplier. If the initial multiplier is constant, the
refinement starts from the trivial partition.

The `Lᵖ` distance between two scalar transforms is bounded by the distances between their
initial terms and transformed increments (`TauCeti.eLpNorm_scalarTransform_sub_le`), and one-split
partitions are carried along measurable embeddings (`TauCeti.OneSplitPartitions.image`).

`TauCeti.exists_scalarTransform_ae_eq_of_monotone` preserves scalar transforms under a monotone
refinement of finitely many observation times. One assignment of old indices to refined steps
works for all coefficient functions, including deterministic signs and phases.

For filtrations by finite σ-algebras, testing an inequality for martingale transforms therefore
reduces to martingales in which a single atom splits at each step, the multipliers after the
initial one are constant scalars, and the initial multiplier is constant on the parts of the
initial partition (a constant scalar when the original initial multiplier is constant).

## Implementation notes

The atoms of each level of the filtration are split into the atoms of the next level one at a
time, along the chains of single splits of `Setoid.IsPartition.exists_isSplit_chain`. The refined
martingale is the average of the terminal value over the part containing a point
(`TauCeti.partitionAverage`). The predictable multiplier is constant on each atom being split, so
its value there is the constant multiplier of that step.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer (2016), Section 3.6, pp. 256–259.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

variable {Ω E 𝕜 : Type*}

section ScalarTransform

variable [AddCommGroup E] [SMul 𝕜 E]

/-- The scalar transform of a process `f` by multipliers `v` at time `n`:
`v₀ f₀ + ∑_{j < n} v_{j+1} (f_{j+1} - f_j)`. For a predictable `v` this is the martingale
transform of `f` by `v`. -/
def scalarTransform (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  v 0 ω • f 0 ω + ∑ j ∈ Finset.range n, v (j + 1) ω • (f (j + 1) ω - f j ω)

theorem scalarTransform_apply (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    scalarTransform v f n ω =
      v 0 ω • f 0 ω + ∑ j ∈ Finset.range n, v (j + 1) ω • (f (j + 1) ω - f j ω) :=
  (rfl)

@[simp]
theorem scalarTransform_zero (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (ω : Ω) :
    scalarTransform v f 0 ω = v 0 ω • f 0 ω := by
  simp [scalarTransform_apply]

theorem scalarTransform_succ (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    scalarTransform v f (n + 1) ω =
      scalarTransform v f n ω + v (n + 1) ω • (f (n + 1) ω - f n ω) := by
  simp only [scalarTransform_apply, Finset.sum_range_succ, add_assoc]

/-- The scalar transform at a later time adds the transformed increments in between. -/
theorem scalarTransform_eq_add_sum_Ico (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) {a b : ℕ} (hab : a ≤ b)
    (ω : Ω) :
    scalarTransform v f b ω =
      scalarTransform v f a ω + ∑ j ∈ Finset.Ico a b, v (j + 1) ω • (f (j + 1) ω - f j ω) := by
  simp only [scalarTransform_apply, add_assoc, Finset.sum_range_add_sum_Ico _ hab]

/-- The scalar transform commutes with precomposition by a map `e`. -/
theorem scalarTransform_comp_apply {Ω' : Type*} (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (e : Ω' → Ω)
    (n : ℕ) (x : Ω') :
    scalarTransform (fun j ↦ v j ∘ e) (fun j ↦ f j ∘ e) n x = scalarTransform v f n (e x) := by
  simp only [scalarTransform_apply, Function.comp_apply]

/-- The scalar transform depends only on the coefficients through the terminal time. -/
theorem scalarTransform_congr_coeff {v w : ℕ → Ω → 𝕜} (f : ℕ → Ω → E) {n : ℕ}
    (h : ∀ i ≤ n, v i = w i) : scalarTransform v f n = scalarTransform w f n := by
  ext ω
  simp only [scalarTransform_apply, h 0 (Nat.zero_le n)]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [h (i + 1) (Nat.succ_le_iff.mpr (Finset.mem_range.mp hi))]

end ScalarTransform

/-- The scalar transform with all coefficients equal to one recovers the original process. -/
@[simp]
theorem scalarTransform_one [AddCommGroup E] [Monoid 𝕜] [MulAction 𝕜 E]
    (f : ℕ → Ω → E) (n : ℕ) : scalarTransform (fun _ _ ↦ (1 : 𝕜)) f n = f n := by
  ext ω
  simp only [scalarTransform_apply, one_smul]
  exact (Finset.eq_sum_range_sub (fun k ↦ f k ω) n).symm

section TimeRefinement

variable [AddCommGroup E] [DistribSMul 𝕜 E] {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- A monotone refinement of finitely many observation times admits one assignment of old
indices to new increments that preserves every scalar transform at the observation times.
In particular, deterministic coefficients remain deterministic, and every new coefficient is an
old one. The assignment is independent of the coefficients.

Repeated observation times are allowed. The initial coefficient is repeated through `t 0`, so
no condition on `t 0` or on the initial value is needed. No predictability assertion is made for
arbitrary multiplier functions. -/
theorem exists_scalarTransform_ae_eq_of_monotone {n : ℕ}
    {t : Fin (n + 1) → ℕ} (ht : Monotone t) {f g : ℕ → Ω → E}
    (hfg : ∀ j : Fin (n + 1), f j =ᵐ[μ] g (t j)) :
    ∃ σ : ℕ → Fin (n + 1), ∀ v : ℕ → Ω → 𝕜, ∀ j : Fin (n + 1),
      scalarTransform v f j =ᵐ[μ] scalarTransform (fun i => v (σ i)) g (t j) := by
  classical
  -- Assign an increment to the first observation at or after its time.
  let idx (i : ℕ) : Fin (n + 1) := sInf {j | i ≤ t j}
  have hfirst (i : ℕ) (hi : i ≤ t 0) : idx i = 0 :=
    le_antisymm (sInf_le hi) (Fin.zero_le _)
  have hblock (k : ℕ) (hk : k < n) (i : ℕ) (hki : t ⟨k, by omega⟩ < i)
      (hik : i ≤ t ⟨k + 1, by omega⟩) : idx i = ⟨k + 1, by omega⟩ := by
    refine le_antisymm (sInf_le hik) (le_sInf fun j hj => ?_)
    have hkj : k < j := by
      by_contra h
      have hjk : j ≤ ⟨k, by omega⟩ := Nat.le_of_not_gt h
      have := ht hjk
      exact (not_lt_of_ge (hj.trans this)) hki
    exact hkj
  refine ⟨idx, fun v => ?_⟩
  let w (i : ℕ) := v (idx i)
  have hadd (a b : ℕ) (hab : a ≤ b) (c : Ω → 𝕜)
      (hc : ∀ i ∈ Finset.Ico a b, w (i + 1) = c) (ω : Ω) :
      scalarTransform w g b ω = scalarTransform w g a ω + c ω • (g b ω - g a ω) := by
    have hs : (∑ i ∈ Finset.Ico a b, w (i + 1) ω • (g (i + 1) ω - g i ω)) =
        c ω • (g b ω - g a ω) := by
      calc
        _ = ∑ i ∈ Finset.Ico a b, c ω • (g (i + 1) ω - g i ω) :=
          Finset.sum_congr rfl (fun i hi => by rw [hc i hi])
        _ = _ := by rw [← Finset.smul_sum, Finset.sum_Ico_sub (fun i => g i ω) hab]
    rw [scalarTransform_eq_add_sum_Ico w g hab, hs]
  have hzero (ω : Ω) : scalarTransform w g (t 0) ω = v 0 ω • g (t 0) ω := by
    rw [hadd 0 (t 0) (Nat.zero_le _) (v 0) (fun i hi => by
      simp only [w, hfirst (i + 1) (by have := Finset.mem_Ico.mp hi; omega), Fin.val_zero]),
      scalarTransform_zero]
    simp only [w, hfirst 0 (Nat.zero_le _), Fin.val_zero, ← smul_add, add_sub_cancel]
  intro j
  induction j using Fin.induction with
  | zero =>
    filter_upwards [hfg 0] with ω hω
    simp only [Fin.val_zero] at hω
    simpa only [Fin.val_zero, scalarTransform_zero, hω] using (hzero ω).symm
  | succ j ih =>
    filter_upwards [ih, hfg j.castSucc, hfg j.succ] with ω hω h₀ h₁
    simp only [Fin.val_succ, Fin.val_castSucc] at *
    rcases j with ⟨j, hj⟩
    simp only [Fin.succ_mk, Fin.castSucc_mk] at *
    have hle : t ⟨j, by omega⟩ ≤ t ⟨j + 1, by omega⟩ := ht (Nat.le_succ j)
    have hc (i : ℕ) (hi : i ∈ Finset.Ico (t ⟨j, by omega⟩) (t ⟨j + 1, by omega⟩)) :
        w (i + 1) = v (j + 1) := by
      simp only [w, hblock j hj (i + 1)
        (by have := Finset.mem_Ico.mp hi; omega)
        (by have := Finset.mem_Ico.mp hi; omega), Fin.val_mk]
    rw [scalarTransform_succ, hadd _ _ hle _ hc, hω, h₀, h₁]

end TimeRefinement

/-- The scalar transform vanishes at a point where every level of the process vanishes. -/
theorem scalarTransform_apply_eq_zero [AddCommGroup E] [SMulZeroClass 𝕜 E] (v : ℕ → Ω → 𝕜)
    {f : ℕ → Ω → E} {ω : Ω} (hf : ∀ k, f k ω = 0) (n : ℕ) : scalarTransform v f n ω = 0 := by
  simp [scalarTransform_apply, hf]

section Lp

open scoped ENNReal

variable [NormedAddCommGroup E] [SMul 𝕜 E] {m : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ≥0∞}

/-- For `1 ≤ p`, the `Lᵖ` distance between two scalar transforms at time `n` is at most the
distance between their initial terms plus the distances between their transformed increments up
to time `n`. -/
theorem eLpNorm_scalarTransform_sub_le (hp : 1 ≤ p) (v w : ℕ → Ω → 𝕜) (f g : ℕ → Ω → E) (n : ℕ) :
    eLpNorm (scalarTransform v f n - scalarTransform w g n) p μ ≤
      eLpNorm (v 0 • f 0 - w 0 • g 0) p μ + ∑ j ∈ Finset.range n,
        eLpNorm (v (j + 1) • (f (j + 1) - f j) - w (j + 1) • (g (j + 1) - g j)) p μ := by
  induction n with
  | zero =>
    have h : scalarTransform v f 0 - scalarTransform w g 0 = v 0 • f 0 - w 0 • g 0 := by
      funext ω
      simp
    simp [h]
  | succ n ih =>
    have h : scalarTransform v f (n + 1) - scalarTransform w g (n + 1) =
        (scalarTransform v f n - scalarTransform w g n) +
          (v (n + 1) • (f (n + 1) - f n) - w (n + 1) • (g (n + 1) - g n)) := by
      funext ω
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply', scalarTransform_succ]
      abel
    rw [h, Finset.sum_range_succ, ← add_assoc]
    exact (eLpNorm_add_le hp).trans (add_le_add_left ih _)

end Lp

section OneSplit

variable [MeasurableSpace Ω]

/-- `P 0, …, P N` are finite partitions of `s` into nonempty measurable sets, each refining the
previous one and having exactly one more part. Thus each step splits one part into two and keeps
the others. The values `P j` for `j > N` are not constrained. -/
structure OneSplitPartitions (s : Set Ω) (N : ℕ) (P : ℕ → Finset (Set Ω)) : Prop where
  measurableSet_of_mem : ∀ j ≤ N, ∀ A ∈ P j, MeasurableSet A
  nonempty_of_mem : ∀ j ≤ N, ∀ A ∈ P j, A.Nonempty
  subset_of_mem : ∀ j ≤ N, ∀ A ∈ P j, A ⊆ s
  existsUnique_mem : ∀ j ≤ N, ∀ ω ∈ s, ∃! A, A ∈ P j ∧ ω ∈ A
  card_succ : ∀ j < N, (P (j + 1)).card = (P j).card + 1
  exists_superset_of_mem : ∀ j < N, ∀ A ∈ P (j + 1), ∃ B ∈ P j, A ⊆ B

/-- One-split partitions of `s` are carried by a measurable embedding `e` to one-split partitions
of `e '' s`. -/
theorem OneSplitPartitions.image {Ω' : Type*} [MeasurableSpace Ω'] [DecidableEq (Set Ω)]
    {e : Ω' → Ω} (he : MeasurableEmbedding e) {s : Set Ω'} {N : ℕ} {P : ℕ → Finset (Set Ω')}
    (hP : OneSplitPartitions s N P) :
    OneSplitPartitions (e '' s) N fun j ↦ (P j).image (e '' ·) where
  measurableSet_of_mem j hj A hA := by
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
    exact he.measurableSet_image' (hP.measurableSet_of_mem j hj A' hA')
  nonempty_of_mem j hj A hA := by
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
    exact (hP.nonempty_of_mem j hj A' hA').image e
  subset_of_mem j hj A hA := by
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
    exact image_mono (hP.subset_of_mem j hj A' hA')
  existsUnique_mem j hj ω hω := by
    obtain ⟨x, hx, rfl⟩ := hω
    obtain ⟨A, ⟨hA, hxA⟩, huniq⟩ := hP.existsUnique_mem j hj x hx
    refine ⟨e '' A, ⟨Finset.mem_image_of_mem _ hA, mem_image_of_mem e hxA⟩, ?_⟩
    rintro B ⟨hB, hxB⟩
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.1 hB
    rw [huniq B' ⟨hB', he.injective.mem_set_image.1 hxB⟩]
  card_succ j hj := by
    simp only [Finset.card_image_of_injective _ (image_injective.2 he.injective),
      hP.card_succ j hj]
  exists_superset_of_mem j hj A hA := by
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨B, hB, hAB⟩ := hP.exists_superset_of_mem j hj A' hA'
    exact ⟨e '' B, Finset.mem_image_of_mem _ hB, image_mono hAB⟩

/-! ### Chains of splits between two finite partitions -/

/-- Local shorthand: `P` is a partition of the whole space (`Setoid.IsPartition`) into measurable
sets. -/
private def IsPartition (P : Finset (Set Ω)) : Prop :=
  (∀ A ∈ P, MeasurableSet A) ∧ Setoid.IsPartition (P : Set (Set Ω))

/-- A partition `P` is joined to any partition `Q` refining it by a chain of single splits of
measurable partitions. If `u` is constant on the parts of `P`, it is constant on each set being
split, with value `a i` at step `i`. -/
private theorem exists_split_chain [Zero 𝕜] {P Q : Finset (Set Ω)} (hP : IsPartition P)
    (hQ : IsPartition Q) (hQP : ∀ A ∈ Q, ∃ B ∈ P, A ⊆ B) {u : Ω → 𝕜}
    (hu : ∀ A ∈ P, ∀ x ∈ A, ∀ y ∈ A, u x = u y) :
    ∃ (L : ℕ) (R : ℕ → Finset (Set Ω)) (S : ℕ → Set Ω) (a : ℕ → 𝕜), R 0 = P ∧ R L = Q ∧
      (∀ i ≤ L, IsPartition (R i)) ∧ (∀ i < L, IsSplit (R i) (R (i + 1)) (S i)) ∧
      ∀ i < L, a i ∈ range u ∧ ∀ x ∈ S i, u x = a i := by
  classical
  obtain ⟨L, R, S, hR0, hRL, hRpart, hRstep, hRP, hQR⟩ := hP.2.exists_isSplit_chain hQ.2 hQP
  -- the set split at step `i` is a nonempty part of `R i`, inside a part of `P`
  have hS (i : ℕ) (hi : i < L) : (S i).Nonempty ∧ ∃ B ∈ P, S i ⊆ B :=
    ⟨Setoid.nonempty_of_mem_partition (hRpart i hi.le) (hRstep i hi).mem,
      hRP i hi.le _ (hRstep i hi).mem⟩
  refine ⟨L, R, S, fun i => if h : i < L then u (hS i h).1.some else 0, hR0, hRL,
    fun i hi => ⟨fun A hA => ?_, hRpart i hi⟩, hRstep, fun i hi => ?_⟩
  · -- a part of `R i` is a union of parts of the measurable refinement `Q`
    exact Finpartition.measurableSet_of_mem_of_le (P := (hRpart i hi).finpartition)
      (Q := hQ.2.finpartition) hQ.1 (hQR i hi) hA
  · obtain ⟨B, hB, hSB⟩ := (hS i hi).2
    simp only [hi, ↓reduceDIte]
    exact ⟨⟨_, rfl⟩, fun x hx => hu B hB x (hSB hx) _ (hSB (hS i hi).1.some_mem)⟩

/-- Appending a chain of single splits `R'` to a chain `R` that ends where `R'` starts. -/
private theorem split_chain_append {N L : ℕ} {R R' R'' : ℕ → Finset (Set Ω)}
    {S S' S'' : ℕ → Set Ω} (hR : ∀ i ≤ N, IsPartition (R i))
    (hRs : ∀ i < N, IsSplit (R i) (R (i + 1)) (S i)) (hR' : ∀ i ≤ L, IsPartition (R' i))
    (hR's : ∀ i < L, IsSplit (R' i) (R' (i + 1)) (S' i)) (hlow : ∀ i ≤ N, R'' i = R i)
    (hhigh : ∀ j, R'' (N + j) = R' j) (hSlow : ∀ i < N, S'' i = S i)
    (hShigh : ∀ j, S'' (N + j) = S' j) :
    (∀ i ≤ N + L, IsPartition (R'' i)) ∧ ∀ i < N + L, IsSplit (R'' i) (R'' (i + 1)) (S'' i) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hiN : i ≤ N
    · exact hlow i hiN ▸ hR i hiN
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hiN)
      exact hhigh j ▸ hR' j (by omega)
  · by_cases hiN : i < N
    · rw [hlow i hiN.le, hlow (i + 1) hiN, hSlow i hiN]
      exact hRs i hiN
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hiN)
      rw [hhigh j, add_assoc, hhigh (j + 1), hShigh j]
      exact hR's j (by omega)

/-- Chains of single splits through a sequence of refining partitions `Q 0, …, Q K`, reached at
the times `t 0, …, t K`. The steps between `t k` and `t (k + 1)` split sets on which `u k` is
constant, with value `c i` at step `i`. -/
private theorem exists_split_chain_stages [Zero 𝕜] (Q : ℕ → Finset (Set Ω)) (u : ℕ → Ω → 𝕜)
    (K : ℕ) (hQ : ∀ k ≤ K, IsPartition (Q k))
    (hQQ : ∀ k < K, ∀ A ∈ Q (k + 1), ∃ B ∈ Q k, A ⊆ B)
    (hu : ∀ k < K, ∀ A ∈ Q k, ∀ x ∈ A, ∀ y ∈ A, u k x = u k y) :
    ∃ (N : ℕ) (R : ℕ → Finset (Set Ω)) (S : ℕ → Set Ω) (c : ℕ → 𝕜) (t : ℕ → ℕ),
      Monotone t ∧ t 0 = 0 ∧ t K = N ∧ (∀ k ≤ K, R (t k) = Q k) ∧
      (∀ i ≤ N, IsPartition (R i)) ∧ (∀ i < N, IsSplit (R i) (R (i + 1)) (S i)) ∧
      (∀ k < K, ∀ i, t k ≤ i → i < t (k + 1) → ∀ x ∈ S i, u k x = c i) ∧
      ∀ i < N, ∃ k < K, c i ∈ range (u k) := by
  induction K with
  | zero =>
    exact ⟨0, fun _ => Q 0, fun _ => ∅, fun _ => 0, fun _ => 0, monotone_const, rfl, rfl,
      fun k hk => by rw [Nat.le_zero.1 hk], fun _ _ => hQ 0 le_rfl, by simp, by simp, by simp⟩
  | succ K ih =>
    obtain ⟨N, R, S, c, t, ht, ht0, htK, hRt, hRpart, hRstep, hstage, hrange⟩ :=
      ih (fun k hk => hQ k (by omega)) (fun k hk => hQQ k (by omega))
        (fun k hk => hu k (by omega))
    -- append a chain from `Q K` to `Q (K + 1)`, starting at time `N`
    obtain ⟨L, R', S', a, hR'0, hR'L, hR'part, hR'step, ha⟩ :=
      exists_split_chain (hQ K (by omega)) (hQ (K + 1) le_rfl) (hQQ K (by omega))
        (hu K (by omega))
    have hRN : R N = R' 0 := by rw [hR'0, ← htK, hRt K le_rfl]
    have htN {k : ℕ} (hk : k ≤ K) : t k ≤ N := htK ▸ ht hk
    have hlow (i : ℕ) (hi : i ≤ N) : (if i < N then R i else R' (i - N)) = R i := by
      rcases hi.lt_or_eq with hi | rfl
      · simp [hi]
      · simp [hRN]
    obtain ⟨hpart, hsplit⟩ := split_chain_append hRpart hRstep hR'part hR'step hlow
      (fun j => by simp) (S'' := fun i => if i < N then S i else S' (i - N))
      (fun i hi => by simp [hi]) (fun j => by simp)
    refine ⟨N + L, _, _, fun i => if i < N then c i else a (i - N),
      fun k => if k ≤ K then t k else N + L, fun k k' hkk' => ?_, by simp [ht0], by simp,
      fun k hk => ?_, hpart, hsplit, fun k hk i hki hik x hx => ?_, fun i hi => ?_⟩
    · dsimp only
      split_ifs with h h'
      exacts [ht hkk', (htN h).trans (Nat.le_add_right N L), by omega, le_rfl]
    · by_cases hkK : k ≤ K
      · simp only [hkK, ↓reduceIte]
        rw [hlow _ (htN hkK), hRt k hkK]
      · obtain rfl : k = K + 1 := by omega
        simp [hR'L]
    · have hkK' : k ≤ K := by omega
      simp only [hkK', ↓reduceIte] at hki
      by_cases hkK : k < K
      · have hk1K : k + 1 ≤ K := by omega
        simp only [hk1K, ↓reduceIte] at hik
        have hiN : i < N := hik.trans_le (htN (by omega))
        simp only [hiN, ↓reduceIte] at hx ⊢
        exact hstage k hkK i hki hik x hx
      · obtain rfl : k = K := by omega
        simp only [Nat.not_succ_le_self, ↓reduceIte] at hik
        have hiN : ¬i < N := by omega
        simp only [hiN, ↓reduceIte] at hx ⊢
        exact (ha (i - N) (by omega)).2 x hx
    · by_cases hiN : i < N
      · obtain ⟨k, hk, hck⟩ := hrange i hiN
        exact ⟨k, by omega, by simpa [hiN] using hck⟩
      · exact ⟨K, by omega, by simpa [hiN] using (ha (i - N) (by omega)).1⟩

omit [MeasurableSpace Ω] in
/-- The measurable atoms of a finite sub-σ-algebra form a finite measurable partition. -/
private theorem isPartition_atoms {m G : MeasurableSpace Ω} (hG : G ≤ m)
    (h : {s : Set Ω | MeasurableSet[G] s}.Finite) :
    @IsPartition Ω m (finite_range_measurableAtom h).toFinset := by
  refine ⟨fun A hA => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (Set.Finite.mem_toFinset _).1 hA
    exact hG _ (measurableSet_measurableAtom_of_finite h x)
  · rw [Set.Finite.coe_toFinset]
    exact isPartition_range_measurableAtom

/-- The trivial partition of a nonempty space. -/
private theorem isPartition_singleton_univ [Nonempty Ω] : IsPartition ({univ} : Finset (Set Ω)) :=
  ⟨fun _ hA => Finset.mem_singleton.1 hA ▸ MeasurableSet.univ,
    Finpartition.isPartition_parts (Finpartition.indiscrete univ_nonempty.ne_empty)⟩

omit [MeasurableSpace Ω] in
/-- The atoms of the levels `F 0, …, F n` of a filtration by finite σ-algebras, extended by the
atoms of `F n` after time `n`. They form finite measurable partitions refining each other, and
each part is a measurable atom of its level. -/
private theorem exists_atom_partitions {m : MeasurableSpace Ω} {F : Filtration ℕ m} {n : ℕ}
    (hfin : ∀ j ≤ n, {A : Set Ω | MeasurableSet[F j] A}.Finite) :
    ∃ At : ℕ → Finset (Set Ω), (∀ k, IsPartition (At k)) ∧
      (∀ k, ∀ A ∈ At (k + 1), ∃ B ∈ At k, A ⊆ B) ∧
      ∀ k ≤ n, ∀ A ∈ At k, MeasurableSet[F k] A ∧ ∃ z, A = @measurableAtom Ω (F k) z := by
  have hfin' (k : ℕ) : {s : Set Ω | MeasurableSet[F (min k n)] s}.Finite :=
    hfin _ (min_le_right k n)
  refine ⟨fun k => (finite_range_measurableAtom (hfin' k)).toFinset,
    fun k => isPartition_atoms (F.le _) (hfin' k), fun k A hA => ?_, fun k hk A hA => ?_⟩
  · obtain ⟨z, rfl⟩ := (Set.Finite.mem_toFinset _).1 hA
    exact ⟨_, (Set.Finite.mem_toFinset _).2 ⟨z, rfl⟩,
      measurableAtom_subset_of_le (F.mono (min_le_min_right n k.le_succ)) z⟩
  · obtain ⟨z, rfl⟩ := (Set.Finite.mem_toFinset _).1 hA
    rw [min_eq_left hk]
    exact ⟨measurableSet_measurableAtom_of_finite (hfin k hk) z, z, rfl⟩

end OneSplit

section Refinement

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {m : MeasurableSpace Ω} {μ : Measure Ω}

variable [NormedField 𝕜] [Module 𝕜 E]

omit [NormedSpace ℝ E] in
/-- If across each stage `[t k, t (k + 1))` of a refinement the new multipliers act on the
increments of `g` as `v k` does, and `g` recovers `f` at the end of each stage, then the scalar
transforms agree at the ends of the stages. -/
private theorem scalarTransform_ae_eq_of_stages {v w : ℕ → Ω → 𝕜} {f g : ℕ → Ω → E}
    {t : ℕ → ℕ} {n : ℕ} (ht : Monotone t) (ht0 : t 0 = 0) (hw0 : w 0 = v 0)
    (hstep : ∀ k ≤ n, ∀ i, t k ≤ i → i < t (k + 1) → ∀ ω,
      w (i + 1) ω • (g (i + 1) ω - g i ω) = v k ω • (g (i + 1) ω - g i ω))
    (hfg : ∀ k ≤ n, f k =ᵐ[μ] g (t (k + 1))) :
    ∀ k ≤ n, scalarTransform v f k =ᵐ[μ] scalarTransform w g (t (k + 1)) := by
  -- across stage `k` the transform of `g` increases by `v k` times the increment of `g`
  have hadd (k : ℕ) (hk : k ≤ n) (ω : Ω) : scalarTransform w g (t (k + 1)) ω =
      scalarTransform w g (t k) ω + v k ω • (g (t (k + 1)) ω - g (t k) ω) := by
    rw [scalarTransform_eq_add_sum_Ico w g (ht k.le_succ) ω, Finset.sum_congr rfl
      fun i hi => hstep k hk i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2 ω,
      ← Finset.smul_sum, Finset.sum_Ico_sub (fun i => g i ω) (ht k.le_succ)]
  intro k hk
  induction k with
  | zero =>
    filter_upwards [hfg 0 hk] with ω hω
    rw [hadd 0 hk ω, ht0, scalarTransform_zero, scalarTransform_zero, hw0, ← smul_add,
      add_sub_cancel, hω]
  | succ k ih =>
    filter_upwards [ih (by omega), hfg k (by omega), hfg (k + 1) hk] with ω h₁ h₂ h₃
    rw [scalarTransform_succ, hadd (k + 1) hk ω, h₁, h₂, h₃]

/-- On a part `A` of a measurable finite partition, the partition average of `h` is constant and
has the same integral over `A` as `h`. -/
private theorem partitionAverage_const_setIntegral [IsFiniteMeasure μ] [CompleteSpace E]
    {P : Finset (Set Ω)} (hP : IsPartition P) {A : Set Ω} (hA : A ∈ P) (h : Ω → E) :
    (∃ x, ∀ ω ∈ A, partitionAverage μ P h ω = x) ∧
      ∫ ω in A, partitionAverage μ P h ω ∂μ = ∫ ω in A, h ω ∂μ :=
  ⟨⟨_, fun _ hω => partitionAverage_eq_of_mem hP.2.pairwiseDisjoint hA hω h⟩,
    setIntegral_partitionAverage hP.2.pairwiseDisjoint hA (hP.1 A hA) (measure_ne_top μ A) h⟩

/-- A chain of single splits of measurable partitions of the whole space is a
`TauCeti.OneSplitPartitions` of `univ`. -/
private theorem oneSplitPartitions_univ {N : ℕ} {R : ℕ → Finset (Set Ω)} {S : ℕ → Set Ω}
    (hR : ∀ i ≤ N, IsPartition (R i)) (hRs : ∀ i < N, IsSplit (R i) (R (i + 1)) (S i)) :
    OneSplitPartitions univ N R :=
  ⟨fun j hj => (hR j hj).1, fun j hj _ hA => Setoid.nonempty_of_mem_partition (hR j hj).2 hA,
    fun _ _ _ _ => subset_univ _, fun j hj ω _ => (hR j hj).2.2 ω, fun j hj => (hRs j hj).card_eq,
    fun j hj => (hRs j hj).exists_superset⟩

/-- The refinement theorem for a martingale `f`, given the partitions `Q 0, …, Q (n + 1)` that it
passes through: `Q (k + 1)` consists of sets of the `k`-th level on which `f k` is constant, and
`v k` is constant on the parts of `Q k`. -/
private theorem exists_oneSplitPartitions_of_stages [IsFiniteMeasure μ] [CompleteSpace E]
    {F : Filtration ℕ m} {f : ℕ → Ω → E} (hf : Martingale f F μ) {n : ℕ} {v : ℕ → Ω → 𝕜}
    (Q : ℕ → Finset (Set Ω)) (hQ : ∀ k ≤ n + 1, IsPartition (Q k))
    (hQQ : ∀ k ≤ n, ∀ A ∈ Q (k + 1), ∃ B ∈ Q k, A ⊆ B)
    (hvQ : ∀ k ≤ n, ∀ A ∈ Q k, ∀ x ∈ A, ∀ y ∈ A, v k x = v k y)
    (hQ0 : ∀ A ∈ Q 0, MeasurableSet[F 0] A)
    (hfQ : ∀ k ≤ n, ∀ A ∈ Q (k + 1), MeasurableSet[F k] A ∧ ∀ x ∈ A, ∀ y ∈ A, f k x = f k y) :
    ∃ (N : ℕ) (P : ℕ → Finset (Set Ω)) (g : ℕ → Ω → E) (w : ℕ → Ω → 𝕜)
      (t : Fin (n + 1) → ℕ), P 0 = Q 0 ∧ OneSplitPartitions univ N P ∧ Monotone t ∧
      t (Fin.last n) = N ∧
      (∀ j ≤ N, ∀ A ∈ P j, (∃ x, ∀ ω ∈ A, g j ω = x) ∧
        ∫ ω in A, g j ω ∂μ = ∫ ω in A, g N ω ∂μ) ∧
      (∀ A ∈ P 0, ∃ c : 𝕜, (∃ k ≤ n, c ∈ range (v k)) ∧ ∀ ω ∈ A, w 0 ω = c) ∧
      (∀ j < N, ∃ c : 𝕜, (∃ k ≤ n, c ∈ range (v k)) ∧ w (j + 1) = fun _ => c) ∧
      (∀ j : Fin (n + 1), f j =ᵐ[μ] g (t j) ∧
        scalarTransform v f j =ᵐ[μ] scalarTransform w g (t j)) ∧
      (f 0 =ᵐ[μ] 0 → g 0 =ᵐ[μ] 0) := by
  -- Join the `Q k` by a chain `R` of single splits, reaching `Q k` at time `t k`. The refined
  -- process `g` averages `f n` over the parts of `R`, and the new multiplier `w` is the constant
  -- value of `v k` on the set split at each step of stage `k`. Then `g` recovers `f k` at the end
  -- of stage `k`, and `g` only changes on the split set, where `w` acts as `v k`; so the scalar
  -- transforms agree at the ends of the stages (`scalarTransform_ae_eq_of_stages`).
  obtain ⟨N, R, S, c, t, ht, ht0, htK, hRt, hRpart, hRstep, hstage, hrange⟩ :=
    exists_split_chain_stages Q v (n + 1) hQ (fun k hk => hQQ k (by omega))
      (fun k hk => hvQ k (by omega))
  have hR0 : R 0 = Q 0 := by simpa [ht0] using hRt 0 (by omega)
  -- the refined process averages the terminal value over the part containing a point
  set g : ℕ → Ω → E := fun i => partitionAverage μ (R i) (f n) with hg
  set w : ℕ → Ω → 𝕜 := fun i ω => if i = 0 then v 0 ω else c (i - 1) with hw
  have hfg (k : ℕ) (hk : k ≤ n) : f k =ᵐ[μ] g (t (k + 1)) := by
    simp only [hg, hRt (k + 1) (by omega)]
    exact (partitionAverage_ae_eq (hQ (k + 1) (by omega)).2 (hQ (k + 1) (by omega)).1
      (fun A hA => (hfQ k hk A hA).2)
      fun A hA => (hf.setIntegral_eq hk (hfQ k hk A hA).1).symm).symm
  have hfN : f n =ᵐ[μ] g N := htK ▸ hfg n le_rfl
  have hstep (k : ℕ) (hk : k ≤ n) (i : ℕ) (hki : t k ≤ i) (hik : i < t (k + 1)) (ω : Ω) :
      w (i + 1) ω • (g (i + 1) ω - g i ω) = v k ω • (g (i + 1) ω - g i ω) := by
    have hiN : i < N := hik.trans_le (htK ▸ ht (by omega))
    by_cases hω : ω ∈ S i
    · simp only [hw, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hstage k (by omega) i hki hik ω hω]
    · -- outside the set split at step `i`, the refined process does not change
      simp only [hg]
      rw [partitionAverage_eq_of_isSplit (hRpart i hiN.le).2 (hRpart (i + 1) hiN).2.pairwiseDisjoint
        (hRstep i hiN) hω, sub_self, smul_zero, smul_zero]
  have htransform := scalarTransform_ae_eq_of_stages ht ht0 (by simp [hw]) hstep hfg
  -- on each part of `R j`, `g j` is constant and has the same integral as `f n`, hence as `g N`
  have hgR (j : ℕ) (hj : j ≤ N) (A : Set Ω) (hA : A ∈ R j) :
      (∃ x, ∀ ω ∈ A, g j ω = x) ∧ ∫ ω in A, g j ω ∂μ = ∫ ω in A, g N ω ∂μ :=
    have h := partitionAverage_const_setIntegral (μ := μ) (hRpart j hj) hA (f n)
    ⟨h.1, h.2.trans (setIntegral_congr_ae ((hRpart j hj).1 A hA) (hfN.mono fun ω hω _ => hω))⟩
  refine ⟨N, R, g, w, fun j => t (j + 1), hR0, oneSplitPartitions_univ hRpart hRstep,
    fun a b hab => ht (Nat.succ_le_succ (Fin.le_def.1 hab)), by simp [htK], hgR, fun A hA => ?_,
    fun j hj => ?_, fun j => ⟨hfg j j.is_le, htransform j j.is_le⟩, fun hf0 => ?_⟩
  · rw [hR0] at hA
    obtain ⟨y, hy⟩ := Setoid.nonempty_of_mem_partition (hQ 0 (by omega)).2 hA
    exact ⟨v 0 y, ⟨0, Nat.zero_le n, y, rfl⟩, fun ω hω => by
      simpa [hw] using hvQ 0 (Nat.zero_le n) A hA ω hω y hy⟩
  · obtain ⟨k, hk, hck⟩ := hrange j hj
    exact ⟨c j, ⟨k, by omega, hck⟩, by funext ω; simp [hw]⟩
  · simp only [hg, hR0]
    refine partitionAverage_ae_eq (hQ 0 (by omega)).2 (hQ 0 (by omega)).1
      (fun _ _ _ _ _ _ => rfl) fun A hA => ?_
    rw [← hf.setIntegral_eq (Nat.zero_le n) (hQ0 A hA)]
    exact setIntegral_congr_ae ((hQ 0 (by omega)).1 A hA) (hf0.mono fun ω hω _ => hω)

omit [NormedSpace ℝ E] [Module 𝕜 E] in
/-- The partitions passed through by the refinement: the trivial partition if the initial
multiplier is constant and the atoms of the initial level otherwise, followed by the atoms of the
levels up to `n`. -/
private theorem exists_stage_partitions [Nonempty Ω] {F : Filtration ℕ m} {f : ℕ → Ω → E}
    (hf : StronglyAdapted F f) {n : ℕ} (hfin : ∀ j ≤ n, {A : Set Ω | MeasurableSet[F j] A}.Finite)
    {v : ℕ → Ω → 𝕜} (hv0 : StronglyMeasurable[F 0] (v 0))
    (hv : ∀ j < n, StronglyMeasurable[F j] (v (j + 1))) :
    ∃ Q : ℕ → Finset (Set Ω), ((∃ c : 𝕜, v 0 = fun _ => c) → Q 0 = {univ}) ∧
      (∀ k ≤ n + 1, IsPartition (Q k)) ∧ (∀ k ≤ n, ∀ A ∈ Q (k + 1), ∃ B ∈ Q k, A ⊆ B) ∧
      (∀ k ≤ n, ∀ A ∈ Q k, ∀ x ∈ A, ∀ y ∈ A, v k x = v k y) ∧
      (∀ A ∈ Q 0, MeasurableSet[F 0] A) ∧
      ∀ k ≤ n, ∀ A ∈ Q (k + 1), MeasurableSet[F k] A ∧ ∀ x ∈ A, ∀ y ∈ A, f k x = f k y := by
  classical
  obtain ⟨At, hpart, hrefine, hatom⟩ := exists_atom_partitions hfin
  set Q₀ : Finset (Set Ω) := if ∃ c : 𝕜, v 0 = fun _ => c then {univ} else At 0 with hQ₀
  refine ⟨fun k => if k = 0 then Q₀ else At (k - 1), fun hc => by simp [hQ₀, hc],
    fun k _ => ?_, fun k hk A hA => ?_, fun k hk A hA => ?_, fun A hA => ?_,
    fun k hk A hA => ?_⟩
  · by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte, hQ₀]
      split_ifs
      · exact isPartition_singleton_univ
      · exact hpart 0
    · simp only [hk0, ↓reduceIte]
      exact hpart _
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hA
    rcases k with _ | k
    · simp only [↓reduceIte, hQ₀]
      split_ifs
      · exact ⟨univ, Finset.mem_singleton_self _, subset_univ _⟩
      · exact ⟨A, hA, subset_rfl⟩
    · simpa using hrefine k A hA
  · intro x hx y hy
    rcases k with _ | k
    · simp only [↓reduceIte, hQ₀] at hA
      split_ifs at hA with hc
      · obtain ⟨c, hc⟩ := hc
        simp [hc]
      · obtain ⟨-, z, rfl⟩ := hatom 0 (Nat.zero_le n) A hA
        rw [hv0.eq_of_mem_measurableAtom hx, hv0.eq_of_mem_measurableAtom hy]
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hA
      obtain ⟨-, z, rfl⟩ := hatom k (by omega) A hA
      rw [(hv k (by omega)).eq_of_mem_measurableAtom hx,
        (hv k (by omega)).eq_of_mem_measurableAtom hy]
  · simp only [↓reduceIte, hQ₀] at hA
    split_ifs at hA
    · rw [Finset.mem_singleton.1 hA]
      exact MeasurableSet.univ
    · exact (hatom 0 (Nat.zero_le n) A hA).1
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hA
    obtain ⟨hA, z, rfl⟩ := hatom k hk A hA
    exact ⟨hA, fun x hx y hy => by
      rw [(hf k).eq_of_mem_measurableAtom hx, (hf k).eq_of_mem_measurableAtom hy]⟩

end Refinement

end TauCeti

open TauCeti

variable {Ω E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedField 𝕜] [Module 𝕜 E] {m : MeasurableSpace Ω} [Nonempty Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] {F : Filtration ℕ m} {f : ℕ → Ω → E} {n : ℕ} {v : ℕ → Ω → 𝕜}

/-- **One-split refinement of a martingale transform.** Let `f` be a martingale for a filtration
whose levels up to `n` are finite σ-algebras, and let `v` be a predictable scalar multiplier.
Then there are partitions `P 0, …, P N` of the space, each splitting one part of the previous one,
a process `g` that is constant on the parts of `P j` and is a martingale along them, multipliers
`w` and increasing times `t 0 ≤ ⋯ ≤ t n = N` with the following properties:

* `f j = g (t j)` almost everywhere, and the scalar transforms of `f` by `v` and of `g` by `w`
  agree almost everywhere at the times `j` and `t j`;
* `w 0` is constant on the parts of `P 0`, and every later `w (j + 1)` is a constant function;
  each of these constants is a value of `v k` for some `k ≤ n`;
* if `f 0 = 0` almost everywhere then `g 0 = 0` almost everywhere, and if `v 0` is constant then
  `P 0` is the trivial partition `{univ}`. -/
theorem MeasureTheory.Martingale.exists_oneSplitPartitions_scalarTransform
    (hf : Martingale f F μ) (hfin : ∀ j ≤ n, {A : Set Ω | MeasurableSet[F j] A}.Finite)
    (hv0 : StronglyMeasurable[F 0] (v 0)) (hv : ∀ j < n, StronglyMeasurable[F j] (v (j + 1))) :
    ∃ (N : ℕ) (P : ℕ → Finset (Set Ω)) (g : ℕ → Ω → E) (w : ℕ → Ω → 𝕜)
      (t : Fin (n + 1) → ℕ), OneSplitPartitions univ N P ∧ Monotone t ∧ t (Fin.last n) = N ∧
      (∀ j ≤ N, ∀ A ∈ P j, (∃ x, ∀ ω ∈ A, g j ω = x) ∧
        ∫ ω in A, g j ω ∂μ = ∫ ω in A, g N ω ∂μ) ∧
      (∀ A ∈ P 0, ∃ c : 𝕜, (∃ k ≤ n, c ∈ Set.range (v k)) ∧ ∀ ω ∈ A, w 0 ω = c) ∧
      (∀ j < N, ∃ c : 𝕜, (∃ k ≤ n, c ∈ Set.range (v k)) ∧ w (j + 1) = fun _ => c) ∧
      (∀ j : Fin (n + 1), f j =ᵐ[μ] g (t j) ∧
        scalarTransform v f j =ᵐ[μ] scalarTransform w g (t j)) ∧
      (f 0 =ᵐ[μ] 0 → g 0 =ᵐ[μ] 0) ∧ ((∃ c : 𝕜, v 0 = fun _ => c) → (P 0).card = 1) := by
  obtain ⟨Q, hQuniv, hQ, hQQ, hvQ, hQ0, hfQ⟩ := exists_stage_partitions hf.1 hfin hv0 hv
  obtain ⟨N, P, g, w, t, hP0, hP, ht, htN, hg, hw0, hw, htransform, hg0⟩ :=
    exists_oneSplitPartitions_of_stages hf Q hQ hQQ hvQ hQ0 hfQ
  exact ⟨N, P, g, w, t, hP, ht, htN, hg, hw0, hw, htransform, hg0, fun hc => by
    rw [hP0, hQuniv hc, Finset.card_singleton]⟩
