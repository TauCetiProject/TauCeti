/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Comparison of the `lp` topology and the product topology

For `1 ≤ p ≤ ∞`, the coercion `(↑) : lp E p → ∀ i, E i` is continuous, so the `lp` norm topology
is always at least as fine as the subspace topology induced from the Tychonoff product topology
(`lp.topologicalSpace_le_induced_coe`).

When only finitely many fibres `E i` are nontrivial, every family lies in `lp E p`
(`lp.memℓp_of_finite_nontrivial`), and the coercion is a homeomorphism
(`lp.homeomorphPi`) and continuous linear equivalence (`lp.continuousLinearEquivPi`), so the two
topologies coincide. When infinitely many fibres are nontrivial, there is a sequence in `lp E p`
converging coordinatewise to `0` while staying of norm at least `1`
(`lp.exists_tendsto_pi_zero_and_norm_ge_one`), so the `lp` topology is strictly finer than the
induced product topology and the coercion is not surjective.

## Main declarations

* `lp.memℓp_of_finite_nontrivial`: if only finitely many fibres are nontrivial, every family lies
  in `lp E p`.
* `lp.topologicalSpace_le_induced_coe`: the `lp` topology is at least as fine as the induced
  product topology.
* `lp.homeomorphPi`, `lp.continuousLinearEquivPi`: the coercion as a homeomorphism and continuous
  linear equivalence when only finitely many fibres are nontrivial.
* `lp.exists_tendsto_pi_zero_and_norm_ge_one`: a coordinatewise-null sequence in `lp E p` of norm
  at least `1` when infinitely many fibres are nontrivial.
* `lp.isInducing_coe_iff`, `lp.isEmbedding_coe_iff`, `lp.topologicalSpace_eq_induced_coe_iff`,
  `lp.topologicalSpace_lt_induced_coe_iff`, `lp.surjective_coe_iff`: exact characterizations in
  terms of finiteness of `{i | Nontrivial (E i)}`.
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
      rw [FunLike.coe_sum, Finset.sum_apply]
      by_cases hj : j ∈ hfin.toFinset
      · rw [Finset.sum_eq_single j
          (fun i _ hij ↦ lp.single_apply_ne p i (x i) hij.symm)
          (fun h ↦ absurd hj h), lp.single_apply_self]
        rfl
      · rw [Finset.sum_eq_zero fun i hi ↦
          lp.single_apply_ne p i (x i) (fun h : j = i ↦ hj (h ▸ hi))]
        have hsub : Subsingleton (E j) :=
          not_nontrivial_iff_subsingleton.mp (by simpa using hj)
        exact hsub.elim _ _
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
inducing. -/
theorem isInducing_coe_of_finite_nontrivial [Fact (1 ≤ p)]
    (hfin : {i | Nontrivial (E i)}.Finite) :
    Topology.IsInducing ((↑) : lp E p → ∀ i, E i) :=
  (homeomorphPi (p := p) hfin).isInducing

/-- When only finitely many fibres are nontrivial, the coercion `lp E p → ∀ i, E i` is a
topological embedding. -/
theorem isEmbedding_coe_of_finite_nontrivial [Fact (1 ≤ p)]
    (hfin : {i | Nontrivial (E i)}.Finite) :
    Topology.IsEmbedding ((↑) : lp E p → ∀ i, E i) :=
  (homeomorphPi (p := p) hfin).isEmbedding

/-- When only finitely many fibres are nontrivial, the coercion `lp E p → ∀ i, E i` is
surjective. -/
theorem surjective_coe_of_finite_nontrivial (hfin : {i | Nontrivial (E i)}.Finite) :
    Function.Surjective ((↑) : lp E p → ∀ i, E i) :=
  fun x ↦ ⟨⟨x, memℓp_of_finite_nontrivial hfin x⟩, rfl⟩

/-- When only finitely many fibres are nontrivial, the `lp` topology agrees with the induced
product topology. -/
theorem topologicalSpace_eq_induced_coe_of_finite_nontrivial [Fact (1 ≤ p)]
    (hfin : {i | Nontrivial (E i)}.Finite) :
    (inferInstance : TopologicalSpace (lp E p)) =
      TopologicalSpace.induced ((↑) : lp E p → ∀ i, E i) inferInstance :=
  (isInducing_coe_of_finite_nontrivial hfin).eq_induced

end Basic

section Characterizations

variable (𝕜 : Type*) {ι : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Choose a vector of norm at least `r` in a nontrivial normed space over a nontrivially normed
field. -/
private theorem exists_norm_ge (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [hF : Nontrivial F] (r : ℝ) : ∃ w : F, r ≤ ‖w‖ := by
  obtain ⟨v, hv⟩ := @exists_ne F hF 0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (r / ‖v‖)
  refine ⟨c • v, ?_⟩
  rw [norm_smul]
  exact ((div_lt_iff₀ hv_pos).mp hc).le

include 𝕜 in
/-- When infinitely many fibres are nontrivial, there is a sequence in `lp E p` converging
coordinatewise to `0` whose terms all have `lp` norm at least `1`. -/
theorem exists_tendsto_pi_zero_and_norm_ge_one (hinf : {i | Nontrivial (E i)}.Infinite) :
    ∃ u : ℕ → lp E p, Tendsto (fun n ↦ (u n : ∀ i, E i)) atTop (𝓝 0) ∧ ∀ n, 1 ≤ ‖u n‖ := by
  classical
  let f : ℕ ↪ ι := (Set.Infinite.natEmbedding _ hinf).trans (Function.Embedding.subtype _)
  have hf (n : ℕ) : Nontrivial (E (f n)) := (Set.Infinite.natEmbedding _ hinf n).property
  have hw (n : ℕ) : ∃ w : E (f n), 1 ≤ ‖w‖ := @exists_norm_ge 𝕜 _ (E (f n)) _ _ (hf n) 1
  choose w hw using hw
  refine ⟨fun n ↦ lp.single p (f n) (w n), ?_, fun n ↦ ?_⟩
  · refine tendsto_pi_nhds.mpr fun j ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    by_cases hj : ∃ n, f n = j
    · obtain ⟨n₀, hn₀⟩ := hj
      filter_upwards [eventually_gt_atTop n₀] with n hn
      have hne : j ≠ f n := fun h ↦ hn.ne' (f.injective (h.symm.trans hn₀.symm))
      exact (lp.single_apply_ne p (f n) (w n) hne).symm
    · filter_upwards with n
      have hne : j ≠ f n := fun h ↦ hj ⟨n, h.symm⟩
      exact (lp.single_apply_ne p (f n) (w n) hne).symm
  · rw [lp.norm_single (zero_lt_one.trans_le Fact.out)]
    exact hw n

include 𝕜 in
/-- The coercion `lp E p → ∀ i, E i` is inducing if and only if only finitely many fibres are
nontrivial. -/
theorem isInducing_coe_iff :
    Topology.IsInducing ((↑) : lp E p → ∀ i, E i) ↔ {i | Nontrivial (E i)}.Finite := by
  refine ⟨fun hind ↦ ?_, isInducing_coe_of_finite_nontrivial⟩
  by_contra hinf
  obtain ⟨u, hu, hnorm⟩ := exists_tendsto_pi_zero_and_norm_ge_one 𝕜 (p := p) hinf
  have ht : Tendsto u atTop (𝓝 0) :=
    hind.tendsto_nhds_iff.mpr (by simpa only [Function.comp_def, FunLike.coe_zero] using hu)
  have hzero : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by simpa using ht.norm
  obtain ⟨n, hn⟩ := (hzero.eventually (gt_mem_nhds zero_lt_one)).exists
  exact (hnorm n).not_gt hn

include 𝕜 in
/-- The coercion `lp E p → ∀ i, E i` is a topological embedding if and only if only finitely many
fibres are nontrivial. -/
theorem isEmbedding_coe_iff :
    Topology.IsEmbedding ((↑) : lp E p → ∀ i, E i) ↔ {i | Nontrivial (E i)}.Finite :=
  ⟨fun h ↦ (isInducing_coe_iff 𝕜).mp h.isInducing, isEmbedding_coe_of_finite_nontrivial⟩

include 𝕜 in
/-- The `lp` topology agrees with the induced product topology if and only if only finitely many
fibres are nontrivial. -/
theorem topologicalSpace_eq_induced_coe_iff :
    (inferInstance : TopologicalSpace (lp E p)) =
      TopologicalSpace.induced ((↑) : lp E p → ∀ i, E i) inferInstance ↔
      {i | Nontrivial (E i)}.Finite :=
  ⟨fun h ↦ (isInducing_coe_iff 𝕜).mp ⟨h⟩, topologicalSpace_eq_induced_coe_of_finite_nontrivial⟩

include 𝕜 in
/-- The `lp` topology is strictly finer than the induced product topology if and only if infinitely
many fibres are nontrivial. -/
theorem topologicalSpace_lt_induced_coe_iff :
    (inferInstance : TopologicalSpace (lp E p)) <
      TopologicalSpace.induced ((↑) : lp E p → ∀ i, E i) inferInstance ↔
      {i | Nontrivial (E i)}.Infinite := by
  rw [lt_iff_le_and_ne, and_iff_right topologicalSpace_le_induced_coe, ne_eq,
    topologicalSpace_eq_induced_coe_iff 𝕜, Set.Infinite]

include 𝕜 in
/-- The coercion `lp E p → ∀ i, E i` is surjective if and only if only finitely many fibres are
nontrivial. -/
theorem surjective_coe_iff :
    Function.Surjective ((↑) : lp E p → ∀ i, E i) ↔ {i | Nontrivial (E i)}.Finite := by
  refine ⟨fun hsurj ↦ ?_, surjective_coe_of_finite_nontrivial⟩
  by_contra hinf
  classical
  let f : ℕ ↪ ι := (Set.Infinite.natEmbedding _ hinf).trans (Function.Embedding.subtype _)
  have hf (n : ℕ) : Nontrivial (E (f n)) := (Set.Infinite.natEmbedding _ hinf n).property
  have hw (n : ℕ) : ∃ w : E (f n), (n : ℝ) ≤ ‖w‖ :=
    @exists_norm_ge 𝕜 _ (E (f n)) _ _ (hf n) n
  choose w hw using hw
  let x : ∀ i, E i := fun i ↦
    if h : ∃ n, f n = i then h.choose_spec ▸ w h.choose else 0
  obtain ⟨y, hy⟩ := hsurj x
  obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
  have hy_eval : y (f n) = w n := by
    have hxy : y (f n) = x (f n) := congrFun hy (f n)
    rw [hxy]
    have hex : ∃ m, f m = f n := ⟨n, rfl⟩
    simp only [x, dite_eq_left hex]
    have haux (m : ℕ) (hfm : f m = f n) : hfm ▸ w m = w n := by
      have hm : m = n := f.injective hfm
      subst hm
      rfl
    exact haux hex.choose hex.choose_spec
  have hle : (n : ℝ) ≤ ‖y‖ :=
    (hw n).trans <| by
      rw [← hy_eval]
      exact lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' y (f n)
  exact hn.not_ge hle

end Characterizations

end lp
