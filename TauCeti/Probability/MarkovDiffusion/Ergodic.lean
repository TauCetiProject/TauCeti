/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Orbit.LongTime
public import TauCeti.Probability.MarkovDiffusion.Conservative
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.Kernel
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space.MeanZero

/-!
# Ergodic diffusion triples and the long-time behaviour of the semigroup

Let `(E, μ, Γ)` be a diffusion triple with generator `L` on `L²(μ)`, closed Dirichlet form `ℰ` and
semigroup `P_t = e^{tL}`. Three descriptions of the invariant functions agree: for `u ∈ L²(μ)`,
* `u ∈ 𝒟(L)` and `L u = 0`;
* `u ∈ 𝒟(ℰ)` and `ℰ(u, u) = 0`
  (`TauCeti.DiffusionTriple.mem_graph_generator_zero_iff_closedDirichletForm`);
* `P_t u = u` for every `t ≥ 0` (`TauCeti.DiffusionTriple.mem_graph_generator_zero_iff_semigroup`).

The triple is **ergodic** (`TauCeti.DiffusionTriple.Ergodic`) when every such `u` is almost
everywhere constant [BGL, Definition 3.1.11]. A constant lies in `L²(μ)` only when it is `0` or `μ`
is finite, so when `μ` is infinite this says that `L u = 0` forces `u = 0`. Ergodicity can be tested
on the Dirichlet form or on the semigroup
(`TauCeti.DiffusionTriple.ergodic_iff_closedDirichletForm`,
`TauCeti.DiffusionTriple.ergodic_iff_semigroup`).

Since `P_t` is a symmetric contraction semigroup, `P_t u` converges in `L²(μ)` as `t → ∞` to the
orthogonal projection of `u` onto the invariant functions
(`TauCeti.DiffusionTriple.tendsto_semigroup_starProjection`). For an ergodic triple this gives the
long-time behaviour of [BGL, Proposition 3.1.13]: `P_t u → 0` when `μ` is infinite
(`TauCeti.DiffusionTriple.Ergodic.tendsto_semigroup_zero`), and `P_t u → ∫ u dμ` when `μ` is a
probability measure and `P_t 1 = 1` (`TauCeti.DiffusionTriple.Ergodic.tendsto_semigroup_const`).
Without `P_t 1 = 1` the second limit can fail: the Dirichlet heat semigroup on `(0, 1)` is ergodic
and tends to `0`.

## Main definitions

* `TauCeti.DiffusionTriple.Ergodic`: `L u = 0` implies that `u` is almost everywhere constant.

## Main statements

* `TauCeti.DiffusionTriple.mem_graph_generator_zero_iff_closedDirichletForm`,
  `TauCeti.DiffusionTriple.mem_graph_generator_zero_iff_semigroup`: the kernel of `L` is the set of
  functions of zero energy, and the set of invariant functions.
* `TauCeti.DiffusionTriple.ergodic_iff_closedDirichletForm`,
  `TauCeti.DiffusionTriple.ergodic_iff_semigroup`: ergodicity in terms of `ℰ` and of `P_t`.
* `TauCeti.DiffusionTriple.Ergodic.sub_const_mem_topologicalClosure_range_generator`:
  for an ergodic probability triple, every centered vector lies in the closure of the range of `L`.
* `TauCeti.DiffusionTriple.tendsto_semigroup_starProjection`: `P_t u` tends to the orthogonal
  projection of `u` onto the invariant functions.
* `TauCeti.DiffusionTriple.Ergodic.tendsto_semigroup_zero`,
  `TauCeti.DiffusionTriple.Ergodic.tendsto_semigroup_const`: the long-time behaviour of an ergodic
  triple.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: Definition 3.1.11 and
  Proposition 3.1.13.
-/

public section

noncomputable section

open MeasureTheory Filter TauCeti.Semigroups
open scoped InnerProductSpace NNReal Topology ENNReal

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E}

/-! ### The invariant functions -/

/-- **Invariant functions have zero energy.** `u ∈ 𝒟(L)` with `L u = 0` exactly when `u ∈ 𝒟(ℰ)` and
`ℰ(u, u) = 0`. -/
theorem mem_graph_generator_zero_iff_closedDirichletForm {u : Lp ℝ 2 T.μ} :
    (u, 0) ∈ T.generator.graph ↔
      ∃ hu : u ∈ T.closedDirichletForm.domain, T.closedDirichletForm.form ⟨u, hu⟩ ⟨u, hu⟩ = 0 := by
  rw [generator_def, ← LinearPMap.mem_ker_iff_mem_graph, LinearPMap.ker_neg,
    LinearPMap.mem_ker_iff_mem_graph,
    SemiboundedForm.mem_graph_operator_zero_iff isLowerBound_closedDirichletForm]

/-- **Invariant functions are the fixed points of the semigroup.** `u ∈ 𝒟(L)` with `L u = 0`
exactly when `P_t u = u` for every `t ≥ 0`. -/
theorem mem_graph_generator_zero_iff_semigroup {u : Lp ℝ 2 T.μ} :
    (u, 0) ∈ T.generator.graph ↔ ∀ t : ℝ≥0, T.semigroup t u = u := by
  rw [← semigroup_generator,
    ← StronglyContinuousSemigroup.mem_fixedSubmodule_iff_mem_graph_generator,
    StronglyContinuousSemigroup.mem_fixedSubmodule_iff]
  simp only [ContractionSemigroup.toStronglyContinuousSemigroup_apply]

/-! ### Ergodicity -/

variable (T) in
/-- A diffusion triple is **ergodic** when every `u ∈ 𝒟(L)` with `L u = 0` is almost everywhere
constant [BGL, Definition 3.1.11]. When `μ` is infinite the only constant in `L²(μ)` is `0`, so then
`L u = 0` forces `u = 0` (`TauCeti.DiffusionTriple.Ergodic.eq_zero_of_mem_graph`). -/
def Ergodic : Prop :=
  ∀ u : Lp ℝ 2 T.μ, (u, 0) ∈ T.generator.graph → ∃ c : ℝ, u =ᵐ[T.μ] fun _ ↦ c

/-- Unfolding `TauCeti.DiffusionTriple.Ergodic`. -/
theorem ergodic_iff :
    T.Ergodic ↔ ∀ u : Lp ℝ 2 T.μ, (u, 0) ∈ T.generator.graph → ∃ c : ℝ, u =ᵐ[T.μ] fun _ ↦ c :=
  Iff.rfl

/-- **Ergodicity through the Dirichlet form.** A diffusion triple is ergodic exactly when every
`u ∈ 𝒟(ℰ)` with `ℰ(u, u) = 0` is almost everywhere constant. -/
theorem ergodic_iff_closedDirichletForm :
    T.Ergodic ↔ ∀ u : Lp ℝ 2 T.μ, ∀ hu : u ∈ T.closedDirichletForm.domain,
      T.closedDirichletForm.form ⟨u, hu⟩ ⟨u, hu⟩ = 0 → ∃ c : ℝ, u =ᵐ[T.μ] fun _ ↦ c := by
  simp only [ergodic_iff, mem_graph_generator_zero_iff_closedDirichletForm, forall_exists_index]

/-- **Ergodicity through the semigroup.** A diffusion triple is ergodic exactly when every `u` with
`P_t u = u` for all `t ≥ 0` is almost everywhere constant. -/
theorem ergodic_iff_semigroup :
    T.Ergodic ↔ ∀ u : Lp ℝ 2 T.μ, (∀ t : ℝ≥0, T.semigroup t u = u) →
      ∃ c : ℝ, u =ᵐ[T.μ] fun _ ↦ c := by
  simp only [ergodic_iff, mem_graph_generator_zero_iff_semigroup]

/-- On an ergodic triple with infinite measure, `L u = 0` forces `u = 0`. -/
theorem Ergodic.eq_zero_of_mem_graph (hT : T.Ergodic) (hμ : T.μ Set.univ = ∞)
    {u : Lp ℝ 2 T.μ} (hu : (u, 0) ∈ T.generator.graph) : u = 0 := by
  obtain ⟨c, hc⟩ := hT u hu
  have hmem : MemLp (fun _ : E ↦ c) 2 T.μ := (Lp.memLp u).ae_eq hc
  obtain rfl : c = 0 := by
    simpa [memLp_const_iff ENNReal.ofNat_ne_top, hμ] using hmem
  exact Lp.eq_zero_iff_ae_eq_zero.2 hc

/-- Every centered vector is in the closure of the generator range on an ergodic
probability space, even if the semigroup does not preserve constants. -/
theorem Ergodic.sub_const_mem_topologicalClosure_range_generator [IsFiniteMeasure T.μ]
    (h : T.Ergodic)
    (f : Lp ℝ 2 T.μ) :
    f - Lp.const 2 T.μ (∫ x, f x ∂T.μ) ∈ T.generator.toFun.range.topologicalClosure := by
  have := T.isProbabilityMeasure_of_isFiniteMeasure ‹_›
  rw [← Submodule.orthogonal_orthogonal_eq_closure,
    T.isSelfAdjoint_generator.orthogonal_range_eq_ker]
  refine (Submodule.mem_orthogonal _ _).2 fun g hg ↦ ?_
  obtain ⟨c, hc⟩ := ergodic_iff.mp h g (T.generator.mem_ker_iff_mem_graph.mp hg)
  obtain rfl : g = Lp.const 2 T.μ c := Lp.ext (hc.trans (Lp.coeFn_const 2 T.μ c).symm)
  have hcenter := Measure.sub_const_integral_mem_meanZeroL2 (𝕜 := ℝ) f
  rw [Measure.meanZeroL2_def] at hcenter
  exact Submodule.inner_right_of_mem_orthogonal
    (LinearMap.mem_range_self (Lp.constₗ 2 T.μ ℝ) c)
    hcenter

/-! ### Long-time behaviour -/

/-- **Long-time behaviour of the semigroup.** `P_t u` converges in `L²(μ)` as `t → ∞` to the
orthogonal projection of `u` onto the invariant functions, the functions fixed by every `P_t`,
which are those with `L u = 0`
(`TauCeti.DiffusionTriple.mem_graph_generator_zero_iff_semigroup`). -/
theorem tendsto_semigroup_starProjection (u : Lp ℝ 2 T.μ) :
    Tendsto (fun t ↦ T.semigroup t u) atTop
      (𝓝 (T.semigroup.toStronglyContinuousSemigroup.fixedSubmodule.starProjection u)) :=
  T.semigroup.tendsto_atTop_starProjection_fixedSubmodule (isSelfAdjoint_semigroup T) u

/-- The long-time limit of `P_t u` is invariant: it lies in the kernel of `L`. -/
private theorem mem_graph_generator_starProjection (u : Lp ℝ 2 T.μ) :
    (T.semigroup.toStronglyContinuousSemigroup.fixedSubmodule.starProjection u, 0) ∈
      T.generator.graph :=
  mem_graph_generator_zero_iff_semigroup.2 <| by
    simpa only [StronglyContinuousSemigroup.mem_fixedSubmodule_iff,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
      Submodule.starProjection_apply_mem T.semigroup.toStronglyContinuousSemigroup.fixedSubmodule u

/-- **Long-time behaviour, infinite measure.** On an ergodic triple whose measure is infinite,
`P_t u → 0` in `L²(μ)` as `t → ∞` for every `u ∈ L²(μ)` [BGL, Proposition 3.1.13]. -/
theorem Ergodic.tendsto_semigroup_zero (hT : T.Ergodic) (hμ : T.μ Set.univ = ∞)
    (u : Lp ℝ 2 T.μ) : Tendsto (fun t ↦ T.semigroup t u) atTop (𝓝 0) := by
  have h := tendsto_semigroup_starProjection u
  rwa [hT.eq_zero_of_mem_graph hμ (mem_graph_generator_starProjection u)] at h

/-- **Long-time behaviour, finite measure.** On an ergodic triple whose measure is finite (hence a
probability measure) and whose semigroup is conservative, `P_t 1 = 1`, the semigroup converges to
the mean: `P_t u → ∫ u dμ` in `L²(μ)` as `t → ∞` for every `u ∈ L²(μ)`
[BGL, Proposition 3.1.13]. -/
theorem Ergodic.tendsto_semigroup_const [IsFiniteMeasure T.μ] (hT : T.Ergodic)
    (hcons : T.Conservative)
    (u : Lp ℝ 2 T.μ) :
    Tendsto (fun t ↦ T.semigroup t u) atTop (𝓝 (Lp.const 2 T.μ (∫ x, u x ∂T.μ))) := by
  have := T.isProbabilityMeasure_of_isFiniteMeasure ‹_›
  have h1 := conservative_iff_semigroup_const_one.1 hcons
  -- The limit `g` of `P_t u` is invariant, and `u - g` is orthogonal to the invariant function `1`.
  have h1K : Lp.const 2 T.μ (1 : ℝ) ∈ T.semigroup.toStronglyContinuousSemigroup.fixedSubmodule :=
    by simpa using h1
  have hlim := tendsto_semigroup_starProjection u
  have hinv := mem_graph_generator_starProjection u
  have horth := Submodule.inner_right_of_mem_orthogonal h1K
    (Submodule.sub_starProjection_mem_orthogonal u)
  generalize T.semigroup.toStronglyContinuousSemigroup.fixedSubmodule.starProjection u = g
    at hlim hinv horth
  -- By ergodicity `g` is a constant `c`, and orthogonality gives `c = ∫ g dμ = ∫ u dμ`.
  obtain ⟨c, hc⟩ := hT g hinv
  obtain rfl : g = Lp.const 2 T.μ c := Lp.ext (hc.trans (Lp.coeFn_const 2 T.μ c).symm)
  rw [inner_sub_right, L2.inner_const_one, L2.inner_const_one, sub_eq_zero,
    integral_congr_ae (Lp.coeFn_const 2 T.μ c)] at horth
  simp only [Function.const_apply, integral_const, probReal_univ, smul_eq_mul, one_mul] at horth
  rwa [horth]

end TauCeti.DiffusionTriple
