/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Update
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Topology.Algebra.Ring.Real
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
* `TauCeti.isQuasilocalFun_finsetSum`, `TauCeti.IsQuasilocalFun.const_mul`: the quasilocal
  functions are closed under finite sums and constant multiples, and under uniform limits
  (`TauCeti.IsQuasilocalFun.of_forall_exists_abs_sub_le`).
* `TauCeti.IsQuasilocalFun.exists_abs_sub_updateFinset_le`: a quasilocal function is uniformly
  approximated by freezing all spins outside a finite set.
* `TauCeti.IsQuasilocalFun.continuous`: over a discrete spin space a quasilocal function is
  continuous for the product topology. Conversely, over a finite discrete spin space every
  continuous function is quasilocal (`Continuous.isQuasilocalFun`), by compactness of the
  configuration space, so that there quasilocality is continuity
  (`TauCeti.isQuasilocalFun_iff_continuous`).

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Definition (2.20), Remark (2.21) and (2.22), p. 31.

## Related work

The local approximation by freezing spins is adapted from B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), `MSSS/Lattice/Gibbs/Existence.lean`.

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

/-- **Local approximation of a quasilocal function.** For a quasilocal function `f`, a
configuration `ζ` and `δ > 0`, there is a finite set `Δ` such that `f` is uniformly within `δ` of
the function that replaces the spins off `Δ` by those of `ζ`. -/
theorem IsQuasilocalFun.exists_abs_sub_updateFinset_le [DecidableEq I] {f : (I → S) → ℝ}
    (hf : IsQuasilocalFun f) (ζ : I → S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Δ : Finset I, ∀ ω : I → S, |f ω - f (Function.updateFinset ζ Δ (Δ.restrict ω))| ≤ δ := by
  obtain ⟨Δ, hΔ⟩ := isQuasilocalFun_iff.1 hf δ hδ
  exact ⟨Δ, fun ω ↦ hΔ _ _ fun i hi ↦ by simp [Function.updateFinset, hi]⟩

/-- A function of the spins in a finite set of sites is quasilocal. -/
theorem _root_.DependsOn.isQuasilocalFun {f : (I → S) → ℝ} {s : Set I} (hs : s.Finite)
    (hf : DependsOn f s) : IsQuasilocalFun f := fun ε hε ↦
  ⟨hs.toFinset, fun ω η h ↦ by
    rw [hf fun i hi ↦ h i (hs.mem_toFinset.2 hi), sub_self, abs_zero]
    exact hε.le⟩

/-- A constant function is quasilocal. -/
theorem isQuasilocalFun_const (c : ℝ) : IsQuasilocalFun fun _ : I → S ↦ c := fun ε hε ↦
  ⟨∅, fun _ _ _ ↦ by simpa using hε.le⟩

/-- The sum of two quasilocal functions is quasilocal. -/
theorem IsQuasilocalFun.add {f g : (I → S) → ℝ} (hf : IsQuasilocalFun f)
    (hg : IsQuasilocalFun g) : IsQuasilocalFun fun ω ↦ f ω + g ω := by
  intro ε hε
  obtain ⟨Δ, hΔ⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨Δ', hΔ'⟩ := hg (ε / 2) (half_pos hε)
  classical
  refine ⟨Δ ∪ Δ', fun ω η h ↦ ?_⟩
  have h₁ := hΔ ω η fun i hi ↦ h i (Finset.mem_union_left _ hi)
  have h₂ := hΔ' ω η fun i hi ↦ h i (Finset.mem_union_right _ hi)
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith)

/-- A constant multiple of a quasilocal function is quasilocal. -/
theorem IsQuasilocalFun.const_mul {f : (I → S) → ℝ} (hf : IsQuasilocalFun f) (c : ℝ) :
    IsQuasilocalFun fun ω ↦ c * f ω := by
  intro ε hε
  obtain ⟨Δ, hΔ⟩ := hf (ε / (|c| + 1)) (by positivity)
  refine ⟨Δ, fun ω η h ↦ ?_⟩
  rw [← mul_sub, abs_mul]
  calc |c| * |f ω - f η| ≤ (|c| + 1) * (ε / (|c| + 1)) :=
        mul_le_mul (by linarith) (hΔ ω η h) (abs_nonneg _) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- A finite sum of quasilocal functions is quasilocal. -/
theorem isQuasilocalFun_finsetSum {ι : Type*} (s : Finset ι) {f : ι → (I → S) → ℝ}
    (hf : ∀ i ∈ s, IsQuasilocalFun (f i)) : IsQuasilocalFun fun ω ↦ ∑ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQuasilocalFun_const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A uniform limit of quasilocal functions is quasilocal: `f` is quasilocal as soon as it is
uniformly within every `ε > 0` of some quasilocal function. -/
theorem IsQuasilocalFun.of_forall_exists_abs_sub_le {f : (I → S) → ℝ}
    (h : ∀ ε > 0, ∃ g, IsQuasilocalFun g ∧ ∀ ω, |f ω - g ω| ≤ ε) : IsQuasilocalFun f := by
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h (ε / 3) (by positivity)
  obtain ⟨Δ, hΔ⟩ := hg (ε / 3) (by positivity)
  refine ⟨Δ, fun ω η hωη ↦ ?_⟩
  have h₁ := abs_le.1 (hfg ω)
  have h₂ := abs_le.1 (hfg η)
  have h₃ := abs_le.1 (hΔ ω η hωη)
  exact abs_le.2 ⟨by linarith, by linarith⟩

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

end TauCeti
