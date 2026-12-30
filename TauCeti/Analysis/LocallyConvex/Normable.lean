/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Topology.Algebra.Module.Equiv.Pi

/-!
# Normability of topological vector spaces and Tychonoff products

A topological vector space `E` over a normed field `𝕜` is normable (`IsNormableSpace 𝕜 E`) when
its topology is induced by a single `𝕜`-seminorm. For a `T₀` space this is equivalent to carrying
a `NormedSpace 𝕜` structure inducing the given topology
(`IsNormableSpace.toNormedAddCommGroup`,
`TauCeti.isNormableSpace_iff_exists_continuousLinearEquiv`).

For a dependent Tychonoff product `∀ i, E i` of `T₀` topological vector spaces over a
nontrivially normed field `𝕜`, the product topology is normable if and only if only finitely many
factors are nontrivial and every factor is normable (`TauCeti.isNormableSpace_pi_iff`):

* necessity of normability of each factor comes from the coordinate inclusion
  `LinearMap.single 𝕜 E i`, which is a topological embedding;
* necessity of finiteness of the nontrivial indices comes from the fact that the unit ball of any
  defining seminorm contains a basic product neighbourhood of `0`, which constrains only finitely
  many coordinates and therefore contains an entire coordinate line for every remaining index;
* sufficiency discards the subsingleton factors via
  `ContinuousLinearEquiv.piRestrictOfSubsingleton` and applies Mathlib's finite-product instance.

## Main declarations

* `IsNormableSpace.of_subsingleton`: every subsingleton topological vector space is normable.
* `IsNormableSpace.toNormedAddCommGroup`: a `T₀` normable space carries a `NormedAddCommGroup`
  structure inducing its topology.
* `ContinuousLinearEquiv.isNormableSpace_iff`: normability is invariant under continuous
  semilinear equivalences.
* `TauCeti.isNormableSpace_iff_exists_continuousLinearEquiv`: a `T₀` space is normable iff it is
  continuously linearly equivalent to a normed space in the same universe.
* `TauCeti.isNormableSpace_pi_iff`, `TauCeti.isNormableSpace_pi_iff_finite_nontrivial`:
  characterizations of when a Tychonoff product is normable.
* `TauCeti.isNormableSpace_fun_iff`, `TauCeti.not_isNormableSpace_fun_of_infinite`: the
  constant-fibre specialization.
-/

public section

open Filter Topology

universe u

namespace IsNormableSpace

/-- Every subsingleton topological vector space is normable, via the zero seminorm. -/
theorem of_subsingleton (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [Subsingleton E] : IsNormableSpace 𝕜 E :=
  ⟨0, ⟨Subsingleton.elim _ _⟩⟩

/-- A `T₀` normable space can be endowed with a `NormedAddCommGroup` structure defining the same
topology. -/
noncomputable abbrev toNormedAddCommGroup (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [T0Space E] [IsNormableSpace 𝕜 E] :
    NormedAddCommGroup E :=
  letI : SeminormedAddCommGroup E := IsNormableSpace.toSeminormedAddCommGroup 𝕜 E
  NormedAddCommGroup.ofSeparation fun x hx ↦
    (Metric.inseparable_iff.mpr (by simpa [dist_zero_right] using hx)).eq

end IsNormableSpace

namespace ContinuousLinearEquiv

/-- Normability is invariant under continuous semilinear equivalences. -/
theorem isNormableSpace_iff {𝕜 𝕜₂ E F : Type*} [NormedField 𝕜] [NormedField 𝕜₂]
    {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₁ : 𝕜₂ →+* 𝕜} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    [RingHomIsometric σ₁₂] [RingHomIsometric σ₂₁]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F]
    (e : E ≃SL[σ₁₂] F) : IsNormableSpace 𝕜 E ↔ IsNormableSpace 𝕜₂ F :=
  ⟨fun _ ↦ e.symm.isNormableSpace, fun _ ↦ e.isNormableSpace⟩

end ContinuousLinearEquiv

namespace TauCeti

/-- A `T₀` topological vector space over a normed field is normable if and only if it is
continuously linearly equivalent to a normed space in the same universe. -/
theorem isNormableSpace_iff_exists_continuousLinearEquiv (𝕜 : Type*) (E : Type u)
    [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T0Space E] :
    IsNormableSpace 𝕜 E ↔
      ∃ (N : Type u) (_ : NormedAddCommGroup N) (_ : NormedSpace 𝕜 N), Nonempty (E ≃L[𝕜] N) := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _, _, ⟨e⟩⟩ ↦ e.isNormableSpace⟩
  let : NormedAddCommGroup E := IsNormableSpace.toNormedAddCommGroup 𝕜 E
  let : NormedSpace 𝕜 E := IsNormableSpace.toNormedSpace 𝕜 E
  exact ⟨E, inferInstance, inferInstance, ⟨ContinuousLinearEquiv.refl 𝕜 E⟩⟩

/-- Each coordinate factor of a normable product space is normable. -/
theorem isNormableSpace_of_pi (𝕜 : Type*) {ι : Type*} {E : ι → Type*}
    [NormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] [IsNormableSpace 𝕜 (∀ i, E i)] (i : ι) :
    IsNormableSpace 𝕜 (E i) := by
  classical
  let f : E i →ₗ[𝕜] ∀ j, E j := LinearMap.single 𝕜 E i
  have hf_cont : Continuous f := by
    refine continuous_pi fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      simpa [f] using continuous_id'
    · simpa [f, Pi.single_eq_of_ne hji] using (continuous_const : Continuous fun _ : E i ↦
        (0 : E j))
  have hf_ind : Topology.IsInducing f :=
    Topology.IsInducing.of_comp hf_cont (continuous_apply i) (by
      have hcomp : (fun x : ∀ j, E j ↦ x i) ∘ f = id := funext fun x ↦ by simp [f]
      rw [hcomp]
      exact .id)
  exact hf_ind.isNormableSpace

/-- A product of normable spaces with only finitely many nontrivial factors is normable. -/
theorem isNormableSpace_pi_of_finite_nontrivial (𝕜 : Type*) {ι : Type*} {E : ι → Type*}
    [NormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsNormableSpace 𝕜 (E i)]
    (hfin : {i | Nontrivial (E i)}.Finite) : IsNormableSpace 𝕜 (∀ i, E i) := by
  have : Finite {i // Nontrivial (E i)} := hfin.to_subtype
  exact (ContinuousLinearEquiv.piRestrictOfSubsingleton 𝕜 (fun i ↦ Nontrivial (E i))
    fun i hi ↦ not_nontrivial_iff_subsingleton.mp hi).isNormableSpace

/-- If a Tychonoff product of `T₀` topological vector spaces over a nontrivially normed field is
normable, then only finitely many factors are nontrivial. -/
theorem finite_nontrivial_of_isNormableSpace_pi (𝕜 : Type*) {ι : Type*} {E : ι → Type*}
    [NontriviallyNormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, T0Space (E i)]
    [h : IsNormableSpace 𝕜 (∀ i, E i)] : {i | Nontrivial (E i)}.Finite := by
  classical
  obtain ⟨p, hp⟩ := h.withSeminorms'
  have : IsTopologicalAddGroup (∀ i, E i) := hp.isTopologicalAddGroup
  have : T2Space (∀ i, E i) := inferInstance
  have hball : p.ball 0 1 ∈ 𝓝 (0 : ∀ i, E i) := by
    have hm := hp.hasBasis_zero_ball.mem_of_mem (i := (Finset.univ, (1 : ℝ))) zero_lt_one
    simpa only [Finset.sup_const Finset.univ_nonempty] using hm
  rw [nhds_pi, Filter.mem_pi'] at hball
  obtain ⟨F, U, hU, hsub⟩ := hball
  refine F.finite_toSet.subset fun j hj ↦ ?_
  by_contra hjF
  obtain ⟨v, hv⟩ := @exists_ne (E j) hj 0
  let x : ∀ i, E i := Pi.single j v
  have hmem (c : 𝕜) : c • x ∈ p.ball 0 1 := hsub fun i hi ↦ by
    have hij : i ≠ j := fun h ↦ hjF (h ▸ hi)
    simpa [x, Pi.single_eq_of_ne hij] using mem_of_mem_nhds (hU i)
  have hbound (c : 𝕜) : ‖c‖ * p x < 1 := by
    have hlt := hmem c
    rw [Seminorm.mem_ball_zero, map_smul_eq_mul] at hlt
    exact hlt
  have hpx : p x = 0 := by
    by_contra hne
    have hpos : 0 < p x := lt_of_le_of_ne (apply_nonneg p x) (Ne.symm hne)
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (p x)⁻¹
    have hge : 1 ≤ ‖c‖ * p x := (inv_lt_iff_one_lt_mul₀ hpos).mp hc |>.le
    exact (hbound c).not_ge hge
  have hx0 : x = 0 := by
    by_contra hne
    obtain ⟨_, hne'⟩ := hp.separating_of_T1 x hne
    exact hne' hpx
  have : x j = 0 := congrFun hx0 j
  simp only [x, Pi.single_eq_same] at this
  exact hv this

/-- **Normability of a Tychonoff product.** A product of `T₀` topological vector spaces over a
nontrivially normed field is normable if and only if only finitely many factors are nontrivial and
every factor is normable. -/
theorem isNormableSpace_pi_iff (𝕜 : Type*) {ι : Type*} {E : ι → Type*}
    [NontriviallyNormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, T0Space (E i)] :
    IsNormableSpace 𝕜 (∀ i, E i) ↔
      {i | Nontrivial (E i)}.Finite ∧ ∀ i, IsNormableSpace 𝕜 (E i) :=
  ⟨fun _ ↦ ⟨finite_nontrivial_of_isNormableSpace_pi 𝕜, isNormableSpace_of_pi 𝕜⟩,
    fun ⟨hfin, _⟩ ↦ isNormableSpace_pi_of_finite_nontrivial 𝕜 hfin⟩

/-- A Tychonoff product of `T₀` normable spaces over a nontrivially normed field is normable if
and only if only finitely many factors are nontrivial. -/
theorem isNormableSpace_pi_iff_finite_nontrivial (𝕜 : Type*) {ι : Type*} {E : ι → Type*}
    [NontriviallyNormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, T0Space (E i)] [∀ i, IsNormableSpace 𝕜 (E i)] :
    IsNormableSpace 𝕜 (∀ i, E i) ↔ {i | Nontrivial (E i)}.Finite :=
  ⟨fun _ ↦ finite_nontrivial_of_isNormableSpace_pi 𝕜, isNormableSpace_pi_of_finite_nontrivial 𝕜⟩

/-- A product of copies of a nontrivial `T₀` normable space over a nontrivially normed field is
normable if and only if the index type is finite. -/
theorem isNormableSpace_fun_iff (𝕜 ι E : Type*) [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T0Space E]
    [IsNormableSpace 𝕜 E] [Nontrivial E] :
    IsNormableSpace 𝕜 (ι → E) ↔ Finite ι := by
  rw [isNormableSpace_pi_iff_finite_nontrivial 𝕜]
  have huniv : {(_ : ι) | Nontrivial E} = Set.univ := Set.eq_univ_of_forall fun _ ↦ inferInstance
  rw [huniv, Set.finite_univ_iff]

/-- A product of infinitely many copies of a nontrivial `T₀` topological vector space over a
nontrivially normed field is not normable. -/
theorem not_isNormableSpace_fun_of_infinite (𝕜 ι E : Type*) [NontriviallyNormedField 𝕜]
    [Infinite ι] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T0Space E]
    [Nontrivial E] : ¬ IsNormableSpace 𝕜 (ι → E) := by
  intro _
  have hfin := finite_nontrivial_of_isNormableSpace_pi (E := fun _ : ι ↦ E) 𝕜
  have huniv : {(_ : ι) | Nontrivial E} = Set.univ := Set.eq_univ_of_forall fun _ ↦ inferInstance
  rw [huniv, Set.finite_univ_iff] at hfin
  exact not_finite ι

end TauCeti
