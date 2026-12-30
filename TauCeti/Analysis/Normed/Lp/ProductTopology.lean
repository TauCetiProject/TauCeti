/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Logic.Function.Extend
import TauCeti.Topology.Algebra.Monoid

/-!
# Comparison of the `lp` topology and the product topology

For `1 ≤ p ≤ ∞`, the coercion `(↑) : lp E p → ∀ i, E i` is continuous, so the `lp` norm topology
is always at least as fine as the subspace topology induced from the Tychonoff product topology
(`lp.topologicalSpace_le_induced_coe`).

When only finitely many fibres `E i` are nontrivial, every family lies in `lp E p`
(`lp.memℓp_of_finite_nontrivial`), and the coercion is a homeomorphism
(`lp.homeomorphPi`) and continuous linear equivalence (`lp.continuousLinearEquivPi`), so the two
topologies coincide. When the fibres are normed spaces over a common nontrivially normed field `𝕜`
and infinitely many fibres are nontrivial, there is a sequence in `lp E p` (for any `p : ℝ≥0∞`)
converging coordinatewise to `0` while staying of norm at least `1`
(`lp.exists_tendsto_pi_zero_and_norm_ge_one`), showing that for `1 ≤ p ≤ ∞` the `lp` topology is
strictly finer than the induced product topology. Separately, choosing vectors of norm at least
`n` on infinitely many distinct nontrivial fibres produces a family outside `lp E p` for every
`p : ℝ≥0∞`, so the coercion is not surjective (`lp.surjective_coe_iff`). These infinite-fibre
obstructions and exact characterizations require a common nontrivially normed field and fail for
general normed additive groups.

## Main declarations

* `lp.memℓp_of_finite_nontrivial`: if only finitely many fibres are nontrivial, every family lies
  in `lp E p`.
* `lp.topologicalSpace_le_induced_coe`: for `1 ≤ p ≤ ∞`, the `lp` topology is at least as fine as
  the induced product topology.
* `lp.homeomorphPi`, `lp.continuousLinearEquivPi`: for `1 ≤ p ≤ ∞`, the coercion as a
  homeomorphism and continuous linear equivalence when only finitely many fibres are nontrivial.
* `lp.surjective_coe_of_finite_nontrivial`: if only finitely many fibres are nontrivial, the
  coercion is surjective for every `p : ℝ≥0∞`.
* `lp.exists_tendsto_pi_zero_and_norm_ge_one`: for normed spaces over a common nontrivially normed
  field and any `p : ℝ≥0∞`, a coordinatewise-null sequence in `lp E p` of norm at least `1` when
  infinitely many fibres are nontrivial.
* `lp.isInducing_coe_iff`, `lp.topologicalSpace_lt_induced_coe_iff`: for `1 ≤ p ≤ ∞` and normed
  spaces over a common nontrivially normed field, exact characterizations of when the `lp` topology
  agrees with or is strictly finer than the induced product topology.
* `lp.surjective_coe_iff`: for every `p : ℝ≥0∞` and normed spaces over a common nontrivially
  normed field, the coercion is surjective iff only finitely many fibres are nontrivial.
-/

public section

open Filter Topology
open scoped ENNReal lp

namespace lp

section Basic

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}

/-- If only finitely many fibres `E i` are nontrivial, every coordinate family lies in `lp E p`. -/
theorem memℓp_of_finite_nontrivial (hfin : {i | Nontrivial (E i)}.Finite) (x : ∀ i, E i) :
    Memℓp x p :=
  (memℓp_zero_iff.mpr (hfin.subset fun i hi ↦ ⟨⟨x i, 0, hi⟩⟩)).of_exponent_ge bot_le

/-- For `1 ≤ p ≤ ∞`, the `lp` topology is at least as fine as the subspace topology induced by the
coercion to the product `∀ i, E i`. -/
theorem topologicalSpace_le_induced_coe [Fact (1 ≤ p)] :
    (inferInstance : TopologicalSpace (lp E p)) ≤
      TopologicalSpace.induced ((↑) : lp E p → ∀ i, E i) inferInstance :=
  lp.uniformContinuous_coe.continuous.le_induced

/-- When only finitely many fibres are nontrivial, the coercion `lp E p → ∀ i, E i` is a
homeomorphism. -/
noncomputable def homeomorphPi [Fact (1 ≤ p)] (hfin : {i | Nontrivial (E i)}.Finite) :
    lp E p ≃ₜ ∀ i, E i where
  toFun f := (f : ∀ i, E i)
  invFun x := ⟨x, memℓp_of_finite_nontrivial hfin x⟩
  left_inv _ := lp.ext rfl
  right_inv _ := rfl
  continuous_toFun := lp.uniformContinuous_coe.continuous
  continuous_invFun := by
    classical
    have hsum : (fun x : ∀ i, E i ↦ (⟨x, memℓp_of_finite_nontrivial hfin x⟩ : lp E p)) =
        fun x ↦ ∑ i ∈ hfin.toFinset, lp.single p i (x i) := by
      funext x
      apply lp.ext
      funext j
      simp only [FunLike.coe_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]
      split_ifs with hj
      · rfl
      · exact (not_nontrivial_iff_subsingleton.mp (by simpa using hj)).elim _ _
    rw [hsum]
    exact continuous_finsetSum _ fun i _ ↦ (lp.isometry_single (E := E) (p := p) i).continuous.comp
      (continuous_apply i)

/-- Applying `lp.homeomorphPi` returns the underlying coordinate family. -/
@[simp]
theorem homeomorphPi_apply [Fact (1 ≤ p)] (hfin : {i | Nontrivial (E i)}.Finite) (f : lp E p) :
    homeomorphPi hfin f = (f : ∀ i, E i) :=
  (rfl)

/-- Evaluating the inverse of `lp.homeomorphPi` returns the given coordinate. -/
@[simp]
theorem homeomorphPi_symm_apply [Fact (1 ≤ p)] (hfin : {i | Nontrivial (E i)}.Finite)
    (x : ∀ i, E i) (i : ι) : (homeomorphPi (p := p) hfin).symm x i = x i :=
  (rfl)

/-- When only finitely many fibres are nontrivial, the coercion `lp E p → ∀ i, E i` is a
continuous linear equivalence. -/
noncomputable def continuousLinearEquivPi (𝕜 : Type*) [NormedRing 𝕜]
    [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)] [Fact (1 ≤ p)]
    (hfin : {i | Nontrivial (E i)}.Finite) : lp E p ≃L[𝕜] ∀ i, E i where
  __ := homeomorphPi hfin
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Applying `lp.continuousLinearEquivPi` returns the underlying coordinate family. -/
@[simp]
theorem continuousLinearEquivPi_apply (𝕜 : Type*) [NormedRing 𝕜]
    [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)] [Fact (1 ≤ p)]
    (hfin : {i | Nontrivial (E i)}.Finite) (f : lp E p) :
    continuousLinearEquivPi 𝕜 hfin f = (f : ∀ i, E i) :=
  (rfl)

/-- Evaluating the inverse of `lp.continuousLinearEquivPi` returns the given coordinate. -/
@[simp]
theorem continuousLinearEquivPi_symm_apply (𝕜 : Type*) [NormedRing 𝕜]
    [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)] [Fact (1 ≤ p)]
    (hfin : {i | Nontrivial (E i)}.Finite) (x : ∀ i, E i) (i : ι) :
    (continuousLinearEquivPi 𝕜 (p := p) hfin).symm x i = x i :=
  (rfl)

/-- When only finitely many fibres are nontrivial, the coercion `lp E p → ∀ i, E i` is
surjective. -/
theorem surjective_coe_of_finite_nontrivial (hfin : {i | Nontrivial (E i)}.Finite) :
    Function.Surjective ((↑) : lp E p → ∀ i, E i) :=
  fun x ↦ ⟨⟨x, memℓp_of_finite_nontrivial hfin x⟩, rfl⟩

end Basic

section Characterizations

variable (𝕜 : Type*) {ι : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {p : ℝ≥0∞}

include 𝕜 in
/-- Select an embedding `f : ℕ ↪ ι` into the nontrivial fibres and vectors `w n : E (f n)` with
`r n ≤ ‖w n‖`. -/
private theorem exists_embedding_norm_ge (hinf : {i | Nontrivial (E i)}.Infinite)
    (r : ℕ → ℝ) : ∃ (f : ℕ ↪ ι) (w : ∀ n, E (f n)), ∀ n, r n ≤ ‖w n‖ := by
  let f : ℕ ↪ ι := (Set.Infinite.natEmbedding _ hinf).trans (Function.Embedding.subtype _)
  have hw (n : ℕ) : ∃ w : E (f n), r n ≤ ‖w‖ := by
    have : Nontrivial (E (f n)) := (Set.Infinite.natEmbedding _ hinf n).property
    obtain ⟨w, hlt⟩ := NormedSpace.exists_lt_norm 𝕜 (E (f n)) (r n)
    exact ⟨w, hlt.le⟩
  choose w hw using hw
  exact ⟨f, w, hw⟩

include 𝕜 in
/-- For normed spaces over a common nontrivially normed field `𝕜` and any exponent `p : ℝ≥0∞`,
when infinitely many fibres are nontrivial there is a sequence in `lp E p` converging
coordinatewise to `0` whose terms all have `lp` norm at least `1`. -/
theorem exists_tendsto_pi_zero_and_norm_ge_one (hinf : {i | Nontrivial (E i)}.Infinite) :
    ∃ u : ℕ → lp E p, Tendsto (fun n ↦ (u n : ∀ i, E i)) atTop (𝓝 0) ∧ ∀ n, 1 ≤ ‖u n‖ := by
  classical
  obtain ⟨f, w, hw⟩ := exists_embedding_norm_ge 𝕜 hinf (fun _ ↦ 1)
  let x : ∀ i, E i := f.injective.piExtend w 0
  refine ⟨fun n ↦ lp.single p (f n) (w n), ?_, fun n ↦ ?_⟩
  · have ht := (TauCeti.tendsto_single_cofinite x).comp
      (f.injective.tendsto_cofinite.mono_left atTop_le_cofinite)
    refine ht.congr fun n ↦ ?_
    simp [x, lp.coeFn_single]
  · rcases eq_or_ne p 0 with rfl | hp
    · rw [lp.norm_eq_card_dsupport]
      have hne : w n ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hw n))
      have hs : (lp.memℓp (lp.single 0 (f n) (w n))).finite_dsupport.toFinset = {f n} := by
        ext j
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton,
          lp.coeFn_single]
        by_cases hj : j = f n
        · subst hj
          simp [hne]
        · simp [hj]
      rw [hs]
      simp
    · rw [lp.norm_single (pos_iff_ne_zero.mpr hp)]
      exact hw n

include 𝕜 in
/-- For `1 ≤ p ≤ ∞` and normed spaces over a common nontrivially normed field `𝕜`, the coercion
`lp E p → ∀ i, E i` is inducing if and only if only finitely many fibres are nontrivial. -/
theorem isInducing_coe_iff [Fact (1 ≤ p)] :
    Topology.IsInducing ((↑) : lp E p → ∀ i, E i) ↔ {i | Nontrivial (E i)}.Finite := by
  refine ⟨fun hind ↦ ?_, fun hfin ↦ (homeomorphPi (p := p) hfin).isInducing⟩
  by_contra hinf
  obtain ⟨u, hu, hnorm⟩ := exists_tendsto_pi_zero_and_norm_ge_one 𝕜 (p := p) hinf
  have ht : Tendsto u atTop (𝓝 0) :=
    hind.tendsto_nhds_iff.mpr (by simpa only [Function.comp_def, FunLike.coe_zero] using hu)
  have hzero : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by simpa using ht.norm
  obtain ⟨n, hn⟩ := (hzero.eventually (gt_mem_nhds zero_lt_one)).exists
  exact (hnorm n).not_gt hn

include 𝕜 in
/-- For `1 ≤ p ≤ ∞` and normed spaces over a common nontrivially normed field `𝕜`, the `lp`
topology is strictly finer than the induced product topology if and only if infinitely many fibres
are nontrivial. -/
theorem topologicalSpace_lt_induced_coe_iff [Fact (1 ≤ p)] :
    (inferInstance : TopologicalSpace (lp E p)) <
      TopologicalSpace.induced ((↑) : lp E p → ∀ i, E i) inferInstance ↔
      {i | Nontrivial (E i)}.Infinite := by
  rw [lt_iff_le_and_ne, and_iff_right topologicalSpace_le_induced_coe, ne_eq,
    ← Topology.isInducing_iff, isInducing_coe_iff 𝕜, Set.Infinite]

include 𝕜 in
/-- For any exponent `p : ℝ≥0∞` and normed spaces over a common nontrivially normed field `𝕜`,
the coercion `lp E p → ∀ i, E i` is surjective if and only if only finitely many fibres are
nontrivial. -/
theorem surjective_coe_iff :
    Function.Surjective ((↑) : lp E p → ∀ i, E i) ↔ {i | Nontrivial (E i)}.Finite := by
  refine ⟨fun hsurj ↦ ?_, surjective_coe_of_finite_nontrivial⟩
  by_contra hinf
  obtain ⟨f, w, hw⟩ := exists_embedding_norm_ge 𝕜 hinf (fun n ↦ (n : ℝ))
  obtain ⟨y, hy⟩ := hsurj (f.injective.piExtend w 0)
  obtain ⟨C, hC⟩ := memℓp_infty_iff.mp (y.memℓp.of_exponent_ge le_top)
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hle : (n : ℝ) ≤ C := calc
    (n : ℝ) ≤ ‖w n‖ := hw n
    _ = ‖f.injective.piExtend w 0 (f n)‖ := by rw [f.injective.piExtend_apply]
    _ = ‖y (f n)‖ := by rw [congrFun hy (f n)]
    _ ≤ C := hC (Set.mem_range_self (f n))
  exact hn.not_ge hle

end Characterizations

end lp
