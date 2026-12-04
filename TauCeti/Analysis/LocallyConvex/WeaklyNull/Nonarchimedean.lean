/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import TauCeti.Topology.MetricSpace.SphericallyComplete
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Analysis.LocallyConvex.HahnBanach.Nonarchimedean

/-!
# Weakly null sequences are null over a spherically complete field

Let `K` be a spherically complete nonarchimedean field and `V` a locally convex `K`-space whose
topology is given by nonarchimedean seminorms. A sequence `v` in `V` tends to `0` as soon as
`ℓ (v n) → 0` for every continuous linear functional `ℓ`: the *nonarchimedean Schur property*.
Over `ℝ` or `ℂ` this fails already in a Hilbert space, where an orthonormal sequence is weakly
null; here every such space has it. It lets one test convergence of a sequence, for
instance of the vectors of a locally analytic representation, against continuous linear forms.

It suffices to show `q (v n) → 0` for one continuous nonarchimedean seminorm `q`. If not, then
`c ≤ q (v n)` for infinitely many `n` and some `c > 0`, and a gliding hump extracts from these
terms an infinite family which is orthogonal for `q`: the seminorm of every finite combination
`∑ aᵢ • v i` is at least each `‖aᵢ‖ * q (v i)`. Indeed, the span of finitely many orthogonal
terms carries coordinate functionals bounded by `q`, extended to `V` by the nonarchimedean
Hahn–Banach theorem; these tend to `0` along `v`, so late terms of size at least `c` are
orthogonal to the span. An affine combination of an orthogonal family of terms of size at least
`c` has seminorm at least `c`, so the Hahn–Banach theorem gives one continuous functional equal to
`1` on the whole family, contradicting weak convergence to `0`. Spherical completeness of `K`
enters only through the Hahn–Banach theorem.

## Main results

* `Seminorm.tendsto_zero_of_forall_tendsto_strongDual_of_isNonarchimedean`: along a weakly null
  sequence, every continuous nonarchimedean seminorm tends to `0`.
* `WithSeminorms.tendsto_nhds_zero_iff_forall_strongDual_of_isNonarchimedean`: in a locally
  convex space defined by nonarchimedean seminorms over a spherically complete field, a sequence
  tends to `0` if and only if it is weakly null.
* `TauCeti.tendsto_nhds_zero_iff_forall_strongDual_of_sphericallyComplete`: the same statement
  for ultrametric seminormed spaces.

## References

* G. Dospinescu and A.-C. Le Bras, *Revêtements du demi-plan de Drinfeld et correspondance de
  Langlands p-adique*, Ann. of Math. 186 (2017), Lemme 5.10.
* C. Perez-Garcia and W. H. Schikhof, *Locally Convex Spaces over Non-Archimedean Valued
  Fields*, Cambridge Studies in Advanced Mathematics 119, Cambridge University Press, 2010.
-/

public section

open Filter Set Submodule Topology

namespace Seminorm

variable {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V] {q : Seminorm K V}

/-- If `w` is at least as close to `0` as to every point of a submodule `F`, then adding a
multiple of `w` to a point `z` of `F` does not decrease either seminorm. -/
private theorem max_le_apply_smul_add (hq : IsNonarchimedean q) {F : Submodule K V} {w : V}
    (hw : ∀ z ∈ F, q w ≤ q (w - z)) (a : K) {z : V} (hz : z ∈ F) :
    max (‖a‖ * q w) (q z) ≤ q (a • w + z) := by
  have h₁ : ‖a‖ * q w ≤ q (a • w + z) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have : a • w + z = a • (w - (-a⁻¹) • z) := by
      rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ ha, neg_smul, one_smul, sub_neg_eq_add]
    rw [this, map_smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hw _ (F.smul_mem _ hz)) (norm_nonneg a)
  refine max_le h₁ ?_
  calc q z = q ((a • w + z) + -(a • w)) := by rw [add_neg_cancel_comm]
    _ ≤ max (q (a • w + z)) (q (-(a • w))) := hq _ _
    _ = max (q (a • w + z)) (‖a‖ * q w) := by rw [map_neg_eq_map, map_smul_eq_mul]
    _ ≤ q (a • w + z) := max_le le_rfl h₁

/-- Adjoining to a `q`-orthogonal family `v` on `A` a vector `v n` at least as close to `0` as to
every point of the span keeps the family orthogonal. -/
private theorem orthogonal_insert (hq : IsNonarchimedean q) {v : ℕ → V} {A : Set ℕ}
    (hA : ∀ l ∈ Finsupp.supported K K A, ∀ i,
      ‖l i‖ * q (v i) ≤ q (Finsupp.linearCombination K v l))
    {n : ℕ} (hn : ∀ z ∈ span K (v '' A), q (v n) ≤ q (v n - z)) :
    ∀ l ∈ Finsupp.supported K K (insert n A), ∀ i,
      ‖l i‖ * q (v i) ≤ q (Finsupp.linearCombination K v l) := by
  intro l hl i
  have hl' : l.erase n ∈ Finsupp.supported K K A := by
    rw [Finsupp.mem_supported] at hl ⊢
    intro j hj
    rw [Finset.mem_coe, Finsupp.support_erase, Finset.mem_erase] at hj
    exact (Set.mem_insert_iff.1 (hl hj.2)).resolve_left hj.1
  have hz : Finsupp.linearCombination K v (l.erase n) ∈ span K (v '' A) :=
    (Finsupp.mem_span_image_iff_linearCombination K).2 ⟨_, hl', rfl⟩
  have hsplit : Finsupp.linearCombination K v l =
      l n • v n + Finsupp.linearCombination K v (l.erase n) := by
    conv_lhs => rw [← Finsupp.single_add_erase n l]
    rw [map_add, Finsupp.linearCombination_single]
  have hmax := max_le_apply_smul_add hq hn (l n) hz
  rw [hsplit]
  rcases eq_or_ne i n with rfl | hi
  · exact (le_max_left _ _).trans hmax
  · rw [← Finsupp.erase_ne hi]
    exact (hA _ hl' i).trans ((le_max_right _ _).trans hmax)

variable [IsUltrametricDist K] [TauCeti.SphericallyCompleteSpace K] [TopologicalSpace V]
  [IsTopologicalAddGroup V]

/-- A term `v j` of a `q`-orthogonal family on `T` with `q (v j) ≠ 0` has a coordinate functional:
a continuous functional equal to `1` at `v j`, vanishing at the other terms, and bounded by
`q / q (v j)`. -/
private theorem exists_coordinate (hq : IsNonarchimedean q) (hqc : Continuous q) {v : ℕ → V}
    {T : Set ℕ} (hT : ∀ l ∈ Finsupp.supported K K T, ∀ i,
      ‖l i‖ * q (v i) ≤ q (Finsupp.linearCombination K v l))
    {j : ℕ} (hj : j ∈ T) (hpos : 0 < q (v j)) :
    ∃ ℓ : StrongDual K V, (∀ i ∈ T, i ≠ j → ℓ (v i) = 0) ∧ ℓ (v j) = 1 ∧
      ∀ x, ‖ℓ x‖ * q (v j) ≤ q x := by
  have hdist (u : V) (hu : u ∈ span K (v '' (T \ {j}))) : q (v j) ≤ q (u - v j) := by
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hu
    have hm : l - Finsupp.single j 1 ∈ Finsupp.supported K K T :=
      sub_mem (Finsupp.supported_mono sdiff_subset hl) (Finsupp.single_mem_supported K 1 hj)
    have hlj : l j = 0 := Finsupp.notMem_support_iff.1 fun h ↦ ((Finsupp.mem_supported _ _).1 hl
      (Finset.mem_coe.2 h)).2 rfl
    simpa [hlj] using hT _ hm j
  obtain ⟨ℓ, hℓU, hℓ1, hℓq⟩ :=
    (span K (v '' (T \ {j}))).exists_strongDual_eq_zero_apply_eq_one_norm_le_of_isNonarchimedean
      hq hqc hpos hdist
  refine ⟨ℓ, fun i hi hij ↦ hℓU _ (subset_span ⟨i, ⟨hi, hij⟩, rfl⟩), hℓ1, fun x ↦ ?_⟩
  rw [mul_comm]
  exact (le_inv_mul_iff₀ hpos).1 (hℓq x)

/-- Along a weakly null sequence, the late terms `v n` with `c ≤ q (v n)` are at least as close to
`0` as to every point of the span of a finite `q`-orthogonal family of terms of positive
seminorm. -/
private theorem eventually_le_apply_sub (hq : IsNonarchimedean q) (hqc : Continuous q)
    {v : ℕ → V} (hv : ∀ ℓ : StrongDual K V, Tendsto (fun n ↦ ℓ (v n)) atTop (𝓝 0))
    {T : Finset ℕ} (hT : ∀ l ∈ Finsupp.supported K K (T : Set ℕ), ∀ i,
      ‖l i‖ * q (v i) ≤ q (Finsupp.linearCombination K v l))
    (hpos : ∀ j ∈ T, 0 < q (v j)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, c ≤ q (v n) → ∀ z ∈ span K (v '' T), q (v n) ≤ q (v n - z) := by
  choose! ℓ hℓ0 hℓ1 hℓq using fun j (hj : j ∈ T) ↦
    exists_coordinate hq hqc hT (Finset.mem_coe.2 hj) (hpos j hj)
  -- The coordinate functionals give a projection `P` onto the span with `q (P x) ≤ q x`.
  let P : V →ₗ[K] V := ∑ j ∈ T, (ℓ j : V →ₗ[K] K).smulRight (v j)
  have hP (x : V) : P x = ∑ j ∈ T, ℓ j x • v j := by simp [P]
  have hPle (x : V) {M : ℝ} (hM : 0 ≤ M) (h : ∀ j ∈ T, ‖ℓ j x‖ * q (v j) ≤ M) :
      q (P x) ≤ M := by
    rw [hP]
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simpa using hM
    obtain ⟨j, hj, hle⟩ := hq.finset_image_add_of_nonempty (fun j ↦ ℓ j x • v j) hne
    exact hle.trans ((map_smul_eq_mul q _ _).trans_le (h j hj))
  have hPz : span K (v '' T) ≤ LinearMap.eqLocus P LinearMap.id := by
    refine span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_eqLocus, LinearMap.id_apply, hP,
      Finset.sum_eq_single i (fun j hj hji ↦ by rw [hℓ0 j hj i hi hji.symm, zero_smul])
        (fun h ↦ absurd hi h), hℓ1 i hi, one_smul]
  have hev : ∀ᶠ n in atTop, ∀ j ∈ T, ‖ℓ j (v n)‖ * q (v j) ≤ c / 2 := by
    refine (T.eventually_all).2 fun j _ ↦ ?_
    have h := ((hv (ℓ j)).norm.mul_const (q (v j)))
    rw [norm_zero, zero_mul] at h
    exact h.eventually (ge_mem_nhds (half_pos hc))
  filter_upwards [hev] with n hn hcn z hz
  by_contra! hlt
  -- Both `P (v n)` and `P (v n - z)` are smaller than `v n`, hence so is `z = P z`.
  have hPn : q (P (v n)) < q (v n) :=
    (hPle _ (half_pos hc).le hn).trans_lt ((half_lt_self hc).trans_le hcn)
  have hPd : q (P (v n - z)) < q (v n) :=
    (hPle _ (apply_nonneg q _) fun j hj ↦ hℓq j hj _).trans_lt hlt
  have hzlt : q z < q (v n) := by
    have hz' : z = P (v n) + -P (v n - z) := by
      rw [map_sub, LinearMap.mem_eqLocus.1 (hPz hz), LinearMap.id_apply]
      abel
    calc q z = q (P (v n) + -P (v n - z)) := by rw [← hz']
      _ ≤ max (q (P (v n))) (q (-P (v n - z))) := hq _ _
      _ < q (v n) := max_lt hPn (by rwa [map_neg_eq_map])
  have hvn : q (v n) ≤ max (q (v n - z)) (q z) := by simpa using hq (v n - z) z
  exact lt_irrefl _ (hvn.trans_lt (max_lt hlt hzlt))

/-- A `q`-orthogonal family `v` on `A` whose terms have seminorm at least `c > 0` admits a
continuous functional equal to `1` at every term. -/
private theorem exists_strongDual_apply_eq_one (hq : IsNonarchimedean q) (hqc : Continuous q)
    {v : ℕ → V} {A : Set ℕ} (hA : ∀ l ∈ Finsupp.supported K K A, ∀ i,
      ‖l i‖ * q (v i) ≤ q (Finsupp.linearCombination K v l))
    {c : ℝ} (hc : 0 < c) (hcA : ∀ j ∈ A, c ≤ q (v j)) {j₀ : ℕ} (hj₀ : j₀ ∈ A) :
    ∃ ℓ : StrongDual K V, ∀ j ∈ A, ℓ (v j) = 1 := by
  -- Separate `v j₀` from the span of the differences `v j - v j₀`.
  have hdist (u : V) (hu : u ∈ span K ((fun j ↦ v j - v j₀) '' A)) : c ≤ q (u - v j₀) := by
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hu
    let s : K := l.sum fun _ a ↦ a
    let m := l - Finsupp.single j₀ (1 + s)
    have hm : m ∈ Finsupp.supported K K A :=
      sub_mem hl (Finsupp.single_mem_supported K _ hj₀)
    have hlc : Finsupp.linearCombination K (fun j ↦ v j - v j₀) l - v j₀ =
        Finsupp.linearCombination K v m := by
      have h : Finsupp.linearCombination K (fun j ↦ v j - v j₀) l =
          Finsupp.linearCombination K v l - s • v j₀ := by
        simp only [Finsupp.linearCombination_apply, smul_sub, Finset.sum_sub_distrib, s,
          Finsupp.sum, Finset.sum_smul]
      rw [h, map_sub, Finsupp.linearCombination_single, add_smul, one_smul]
      abel
    -- The coefficients of `m` sum to `-1`, so one of them has norm at least `1`.
    have hsum : ∑ i ∈ m.support, m i = -1 := by
      have h : m.sum (fun _ a ↦ a) = -1 := by
        simp only [m, s]
        rw [Finsupp.sum_sub_index (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
        ring
      exact h
    have hne : m.support.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h
      rw [h, Finset.sum_empty] at hsum
      exact zero_ne_one (neg_eq_zero.1 hsum.symm).symm
    obtain ⟨i, hi, hle⟩ :=
      (IsUltrametricDist.isNonarchimedean_norm (R := K)).finset_image_add_of_nonempty
        (fun i ↦ m i) hne
    rw [hsum, norm_neg, norm_one] at hle
    rw [hlc]
    calc c ≤ q (v i) := hcA i ((Finsupp.mem_supported _ _).1 hm (Finset.mem_coe.2 hi))
      _ ≤ ‖m i‖ * q (v i) := le_mul_of_one_le_left (apply_nonneg q _) hle
      _ ≤ q (Finsupp.linearCombination K v m) := hA m hm i
  obtain ⟨ℓ, hℓU, hℓ1, -⟩ :=
    exists_strongDual_eq_zero_apply_eq_one_norm_le_of_isNonarchimedean _ hq hqc hc hdist
  refine ⟨ℓ, fun j hj ↦ ?_⟩
  have h := hℓU _ (subset_span ⟨j, hj, rfl⟩)
  rwa [map_sub, hℓ1, sub_eq_zero] at h

/-- **Gliding hump.** If `c ≤ q (v n)` for infinitely many terms of a weakly null sequence, then
some unbounded set `A` of such indices carries a `q`-orthogonal family. -/
private theorem exists_orthogonal_unbounded (hq : IsNonarchimedean q) (hqc : Continuous q)
    {v : ℕ → V} (hv : ∀ ℓ : StrongDual K V, Tendsto (fun n ↦ ℓ (v n)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hfreq : ∃ᶠ n in atTop, c ≤ q (v n)) :
    ∃ A : Set ℕ, (∀ N, ∃ j ∈ A, N ≤ j) ∧ (∀ j ∈ A, c ≤ q (v j)) ∧
      ∀ l ∈ Finsupp.supported K K A, ∀ i,
        ‖l i‖ * q (v i) ≤ q (Finsupp.linearCombination K v l) := by
  let Good : Finset ℕ → Prop := fun T ↦ (∀ l ∈ Finsupp.supported K K (T : Set ℕ), ∀ i,
      ‖l i‖ * q (v i) ≤ q (Finsupp.linearCombination K v l)) ∧ ∀ j ∈ T, c ≤ q (v j)
  have hstep (T : Finset ℕ) (hT : Good T) (N : ℕ) : ∃ n, N ≤ n ∧ c ≤ q (v n) ∧
      ∀ z ∈ span K (v '' T), q (v n) ≤ q (v n - z) := by
    have hev := eventually_le_apply_sub hq hqc hv hT.1 (fun j hj ↦ hc.trans_le (hT.2 j hj)) hc
    obtain ⟨n, ⟨hcn, hn⟩, hNn⟩ :=
      ((hfreq.and_eventually hev).and_eventually (eventually_ge_atTop N)).exists
    exact ⟨n, hNn, hcn, hn hcn⟩
  choose! g hg using hstep
  -- Add, at stage `k`, a term of index at least `k` orthogonal to the terms chosen so far.
  let S : ℕ → Finset ℕ := fun k ↦ Nat.rec (motive := fun _ ↦ Finset ℕ) ∅
    (fun k T ↦ insert (g T k) T) k
  have hS (k : ℕ) : S (k + 1) = insert (g (S k) k) (S k) := rfl
  have hgood (k : ℕ) : Good (S k) := by
    induction k with
    | zero =>
      refine ⟨fun l hl i ↦ ?_, by simp [S]⟩
      have hl0 : l = 0 := by simpa [S] using hl
      simp [hl0]
    | succ k ih =>
      obtain ⟨-, hck, horth⟩ := hg _ ih k
      rw [hS]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [Finset.coe_insert]
        exact orthogonal_insert hq ih.1 horth
      · rcases Finset.mem_insert.1 hj with rfl | hj
        exacts [hck, ih.2 j hj]
  have hmono : Monotone fun k ↦ (S k : Set ℕ) :=
    monotone_nat_of_le_succ fun k ↦ by
      rw [hS, Finset.coe_insert]
      exact subset_insert _ _
  refine ⟨⋃ k, (S k : Set ℕ), fun N ↦ ⟨g (S N) N, mem_iUnion.2 ⟨N + 1, ?_⟩,
    (hg _ (hgood N) N).1⟩, fun j hj ↦ ?_, fun l hl i ↦ ?_⟩
  · rw [hS, Finset.coe_insert]
    exact mem_insert _ _
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hj
    exact (hgood k).2 j hk
  · obtain ⟨k, hk⟩ := hmono.directed_le.exists_mem_subset_of_finset_subset_biUnion
      ((Finsupp.mem_supported _ _).1 hl)
    exact (hgood k).1 l ((Finsupp.mem_supported _ _).2 hk) i

/-- **Nonarchimedean Schur property**, seminorm form: over a spherically complete field, a
continuous nonarchimedean seminorm tends to `0` along every weakly null sequence. -/
theorem tendsto_zero_of_forall_tendsto_strongDual_of_isNonarchimedean (q : Seminorm K V)
    (hq_na : IsNonarchimedean q) (hq_cont : Continuous q) {v : ℕ → V}
    (hv : ∀ ℓ : StrongDual K V, Tendsto (fun n ↦ ℓ (v n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ q (v n)) atTop (𝓝 0) := by
  by_contra h
  obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 h
  obtain ⟨c, hc, hball⟩ := Metric.mem_nhds_iff.1 hs
  have hfreq' : ∃ᶠ n in atTop, c ≤ q (v n) := hfreq.mono fun n hn ↦ by
    by_contra! hlt
    exact hn (hball (by simpa [abs_of_nonneg (apply_nonneg q _)] using hlt))
  obtain ⟨A, hAunb, hcA, hA⟩ := exists_orthogonal_unbounded hq_na hq_cont hv hc hfreq'
  obtain ⟨j₀, hj₀, -⟩ := hAunb 0
  obtain ⟨ℓ, hℓ⟩ := exists_strongDual_apply_eq_one hq_na hq_cont hA hc hcA hj₀
  have hsmall : ∀ᶠ n in atTop, ‖ℓ (v n)‖ < 1 := by
    have h := (hv ℓ).norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  obtain ⟨j, hjA, hNj⟩ := hAunb N
  have h1 := hN j hNj
  rw [hℓ j hjA, norm_one] at h1
  exact lt_irrefl _ h1

end Seminorm

namespace WithSeminorms

variable {K V ι : Type*} [NormedField K] [IsUltrametricDist K]
  [TauCeti.SphericallyCompleteSpace K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
  {p : SeminormFamily K V ι}

/-- **Nonarchimedean Schur property**: in a locally convex space defined by a family of
nonarchimedean seminorms over a spherically complete field, a sequence tends to `0` if and only if
every continuous linear functional tends to `0` along it. -/
theorem tendsto_nhds_zero_iff_forall_strongDual_of_isNonarchimedean (hp : WithSeminorms p)
    (hp_na : ∀ i, IsNonarchimedean (p i)) {v : ℕ → V} :
    Tendsto v atTop (𝓝 0) ↔ ∀ ℓ : StrongDual K V, Tendsto (fun n ↦ ℓ (v n)) atTop (𝓝 0) := by
  have : IsTopologicalAddGroup V := hp.isTopologicalAddGroup
  refine ⟨fun h ℓ ↦ ?_, fun h ↦ ?_⟩
  · have hℓ := (ℓ.continuous.tendsto 0).comp h
    rw [map_zero] at hℓ
    exact hℓ
  rw [hp.tendsto_nhds v 0]
  intro i ε hε
  simpa using ((p i).tendsto_zero_of_forall_tendsto_strongDual_of_isNonarchimedean (hp_na i)
    (hp.continuous_seminorm i) h).eventually (gt_mem_nhds hε)

end WithSeminorms

namespace TauCeti

/-- **Nonarchimedean Schur property** for seminormed spaces: in an ultrametric seminormed space
over a spherically complete field, a sequence tends to `0` if and only if it is weakly null. -/
theorem tendsto_nhds_zero_iff_forall_strongDual_of_sphericallyComplete {K V : Type*}
    [NormedField K] [IsUltrametricDist K] [SphericallyCompleteSpace K] [SeminormedAddCommGroup V]
    [NormedSpace K V] [IsUltrametricDist V] {v : ℕ → V} :
    Tendsto v atTop (𝓝 0) ↔ ∀ ℓ : StrongDual K V, Tendsto (fun n ↦ ℓ (v n)) atTop (𝓝 0) :=
  (norm_withSeminorms K V).tendsto_nhds_zero_iff_forall_strongDual_of_isNonarchimedean
    fun _ ↦ IsUltrametricDist.isNonarchimedean_norm

end TauCeti
