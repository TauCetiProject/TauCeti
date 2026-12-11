/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence
import TauCeti.Topology.Constructions.Pi

/-!
# Quasilocal functions of configurations

A real function `f` of the configurations `I → S` is *quasilocal* (`TauCeti.IsQuasilocalFun`)
when it is determined up to `ε` by finitely many spins: for every `ε > 0` there is a finite set
`Δ` of sites such that `|f ω - f η| ≤ ε` whenever `ω` and `η` agree on `Δ`. No structure on the
spin space `S` is needed. This is the regularity of Hamiltonians and of cylinder probabilities used
for Gibbs measures over a general measurable spin space. The uniformly quasilocal specifications
(`TauCeti.Specification.IsUniformlyQuasilocal`) are those whose cylinder probabilities are
quasilocal; they are stated on the full shift, which uses an arbitrary topology on `S` only to be
formed.

## Main statements

* `DependsOn.isQuasilocalFun`: a function of the spins in a finite set of sites is quasilocal.
* `TauCeti.IsQuasilocalFun.continuous`: over a discrete spin space a quasilocal function is
  continuous for the product topology. Conversely, over a finite discrete spin space every
  continuous function is quasilocal (`Continuous.isQuasilocalFun`), by compactness of the
  configuration space, so that there quasilocality is continuity
  (`TauCeti.isQuasilocalFun_iff_continuous`).
* `TauCeti.IsQuasilocalFun.continuous_integral_localConvergence`: the integral of a bounded
  measurable quasilocal function is continuous for local convergence (`TauCeti.localConvergence`),
  since such a function is a uniform limit of bounded measurable local functions.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Definition (2.20), Remark (2.21) and (2.22), p. 31, and Remark (4.3)(2), pp. 59–60.

## Related work

M. Cipollina's GibbsMeasure (`github.com/or4nge19/GibbsMeasure`) defines quasilocal functions on
`S → E` in the same `ε`–`Δ` form (`IsQuasilocalFun`, in
`GibbsMeasure/Specification/QuasilocalAlgebra.lean`). No code from that project is used.
-/

public section

open Set Topology

namespace TauCeti

variable {I S : Type*}

/-- A real function `f` of the configurations `I → S` is quasilocal when, for every `ε > 0`,
there is a finite set `Δ` of sites such that `f` moves by at most `ε` between configurations that
agree on `Δ`. -/
def IsQuasilocalFun (f : (I → S) → ℝ) : Prop :=
  ∀ ε > 0, ∃ Δ : Finset I, ∀ ω η : I → S, (∀ i ∈ Δ, ω i = η i) → |f ω - f η| ≤ ε

theorem isQuasilocalFun_iff {f : (I → S) → ℝ} :
    IsQuasilocalFun f ↔
      ∀ ε > 0, ∃ Δ : Finset I, ∀ ω η : I → S, (∀ i ∈ Δ, ω i = η i) → |f ω - f η| ≤ ε :=
  Iff.rfl

/-- A function of the spins in a finite set of sites is quasilocal. -/
theorem _root_.DependsOn.isQuasilocalFun {f : (I → S) → ℝ} {s : Set I} (hs : s.Finite)
    (hf : DependsOn f s) : IsQuasilocalFun f := fun ε hε ↦
  ⟨hs.toFinset, fun ω η h ↦ by
    rw [hf fun i hi ↦ h i (hs.mem_toFinset.2 hi), sub_self, abs_zero]
    exact hε.le⟩

/-- Over a discrete spin space, a quasilocal function is continuous for the product topology: it
moves by at most `ε` on the open set of configurations agreeing with a given one on a large enough
finite set. -/
theorem IsQuasilocalFun.continuous [TopologicalSpace S] [DiscreteTopology S]
    {f : (I → S) → ℝ} (hf : IsQuasilocalFun f) : Continuous f := by
  refine Metric.continuous_iff'.2 fun ω ε hε ↦ ?_
  obtain ⟨Δ, hΔ⟩ := hf (ε / 2) (half_pos hε)
  have hev : ∀ i ∈ Δ, ∀ᶠ η : I → S in 𝓝 ω, η i = ω i := fun i _ ↦
    (continuous_apply i).continuousAt.eventually_mem ((isOpen_discrete {ω i}).mem_nhds rfl)
  filter_upwards [(Δ.eventually_all).2 hev] with η hη
  rw [Real.dist_eq]
  exact (hΔ η ω hη).trans_lt (half_lt_self hε)

/-- Over a finite discrete spin space, a continuous function of the configurations is
quasilocal: the configuration space is compact, so finitely many of the open sets on which `f`
moves by less than `ε / 2`, each a set of configurations with prescribed spins on a finite set,
cover it. -/
theorem _root_.Continuous.isQuasilocalFun [TopologicalSpace S] [DiscreteTopology S] [Finite S]
    {f : (I → S) → ℝ} (hf : Continuous f) : IsQuasilocalFun f := by
  intro ε hε
  -- `f` moves by less than `ε / 2` on the configurations agreeing with `ω` on `Δ ω`
  have hloc (ω : I → S) :
      ∃ Δ : Finset I, ∀ η : I → S, (∀ i ∈ Δ, η i = ω i) → |f η - f ω| < ε / 2 := by
    obtain ⟨Δ, hΔ⟩ := exists_finset_forall_mem_of_mem_nhds
      (hf.continuousAt (x := ω) (Metric.ball_mem_nhds (f ω) (half_pos hε)))
    refine ⟨Δ, fun η hη ↦ ?_⟩
    have hmem := hΔ η hη
    rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at hmem
  choose Δ hΔ using hloc
  -- finitely many of the open sets `{η | ∀ i ∈ Δ ω, η i = ω i}` cover the compact space `I → S`
  obtain ⟨F, hF⟩ := exists_finset_forall_exists_mem_set_pi Δ (fun ω i ↦ {ω i})
    fun ω i _ ↦ ⟨isOpen_discrete _, mem_singleton _⟩
  classical
  refine ⟨F.biUnion Δ, fun ω η h ↦ ?_⟩
  obtain ⟨ω₀, hω₀F, hω₀⟩ := hF ω
  have hω : ∀ i ∈ Δ ω₀, ω i = ω₀ i := fun i hi ↦ mem_singleton_iff.1 (hω₀ i hi)
  have hη : ∀ i ∈ Δ ω₀, η i = ω₀ i := fun i hi ↦
    (h i (Finset.mem_biUnion.2 ⟨ω₀, hω₀F, hi⟩)).symm.trans (hω i hi)
  calc |f ω - f η| ≤ |f ω - f ω₀| + |f ω₀ - f η| := abs_sub_le _ _ _
    _ = |f ω - f ω₀| + |f η - f ω₀| := by rw [abs_sub_comm (f ω₀)]
    _ ≤ ε := by linarith [hΔ ω₀ ω hω, hΔ ω₀ η hη]

/-- Over a finite discrete spin space, quasilocality of a function of the configurations is
continuity for the product topology. -/
theorem isQuasilocalFun_iff_continuous [TopologicalSpace S] [DiscreteTopology S] [Finite S]
    {f : (I → S) → ℝ} : IsQuasilocalFun f ↔ Continuous f :=
  ⟨IsQuasilocalFun.continuous, Continuous.isQuasilocalFun⟩

section LocalConvergence

open MeasureTheory Function

variable [MeasurableSpace S]

/-- **Integrals of quasilocal functions are continuous.** For a bounded measurable quasilocal
function `f` of the configurations, the integral `μ ↦ ∫ f dμ` is continuous for local
convergence on the probability measures on any set `X` of configurations. -/
theorem IsQuasilocalFun.continuous_integral_localConvergence {X : Set (I → S)}
    {f : (I → S) → ℝ} (hf : IsQuasilocalFun f) (hfm : Measurable f) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) :
    Continuous[localConvergence X, _] fun μ : ProbabilityMeasure X ↦
      ∫ ω, f ω.val ∂(μ : Measure X) := by
  classical
  refine @continuous_iff_continuousAt _ _ (localConvergence X) _ _ |>.2 fun μ ↦ ?_
  obtain ⟨ξ⟩ := nonempty_of_isProbabilityMeasure (μ : Measure X)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨Δ, hΔ⟩ := isQuasilocalFun_iff.1 hf (ε / 3) (by positivity)
  -- `g` freezes the spins outside `Δ` at `ξ`: a bounded measurable local function, which is
  -- within `ε / 3` of `f`
  let g : (Δ → S) → ℝ := fun x ↦ f (updateFinset ξ.val Δ x)
  have hint (ν : ProbabilityMeasure X) {h : (I → S) → ℝ} (hhm : Measurable h)
      (hh : ∀ ω, |h ω| ≤ C) : Integrable (fun ω : X ↦ h ω.val) (ν : Measure X) :=
    .of_bound (hhm.comp measurable_subtypeVal).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hh _))
  have hclose (ν : ProbabilityMeasure X) :
      dist (∫ ω, g (Δ.restrict ω.val) ∂(ν : Measure X)) (∫ ω, f ω.val ∂(ν : Measure X)) ≤
        ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (hint ν (h := fun x ↦ g (Δ.restrict x))
      ((hfm.comp measurable_updateFinset).comp (Finset.measurable_restrict Δ)) fun _ ↦ hC _)
      (hint ν hfm hC)]
    refine (norm_integral_le_of_norm_le_const (C := ε / 3) (ae_of_all _ fun ω ↦ ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    exact hΔ _ _ fun i hi ↦ by simp [updateFinset, hi]
  have hg := Metric.tendsto_nhds.1 (@Continuous.tendsto _ _ (localConvergence X) _ _
    (_root_.TauCeti.continuous_integral_localConvergence (X := X) (g := g)
      (hfm.comp measurable_updateFinset) fun _ ↦ hC _) μ) (ε / 3) (by positivity)
  filter_upwards [hg] with ν hν
  have h₁ := hclose ν
  have h₂ := hclose μ
  rw [dist_comm] at h₁
  linarith [dist_triangle4 (∫ ω, f ω.val ∂(ν : Measure X))
    (∫ ω, g (Δ.restrict ω.val) ∂(ν : Measure X)) (∫ ω, g (Δ.restrict ω.val) ∂(μ : Measure X))
    (∫ ω, f ω.val ∂(μ : Measure X))]

end LocalConvergence

end TauCeti
