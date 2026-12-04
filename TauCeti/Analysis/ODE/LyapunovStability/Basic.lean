/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Transform

/-!
# Forward solutions and Lyapunov stability

`TauCeti.forwardSolutions` uses `IsIntegralCurveOn` to describe trajectories of
`x′ = f x` from a prescribed initial point on nonnegative time.
Restarting a forward solution at a nonnegative time gives a forward solution
from the point reached at that time. Every complete integral curve with the prescribed initial
value belongs to the forward-solution set. When `f` is Lipschitz near each point of one of them,
in particular when it is continuously differentiable there, two forward solutions from the same
point agree at all nonnegative times (`TauCeti.eqOn_of_mem_forwardSolutions_of_lipschitzOnWith`,
`TauCeti.eqOn_of_mem_forwardSolutions_of_contDiffAt`). `TauCeti.IsLyapunovStable` requires
existence and uniform closeness of forward solutions from sufficiently close initial points.
`TauCeti.isLyapunovStable_iff` characterizes this predicate.
`TauCeti.IsLyapunovStable.eq_of_mem_forwardSolutions` shows that forward solutions from a
stable point are constant, and `TauCeti.IsLyapunovStable.eq_zero` shows it is an equilibrium.
`TauCeti.IsAsymptoticallyStable` and `TauCeti.IsGloballyAsymptoticallyStable` add convergence
of forward solutions from nearby initial points and from all initial points, respectively.
`TauCeti.IsGloballyAsymptoticallyStable.isAsymptoticallyStable` derives local asymptotic
stability from the global condition.
-/

public section

open Filter
open scoped Pointwise Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curves `γ` starting at `x` that solve `γ' = f ∘ γ` on `Set.Ici 0`.
No equation is imposed at negative times. -/
def forwardSolutions (f : E → E) (x : E) : Set (ℝ → E) :=
  {γ | γ 0 = x ∧ IsIntegralCurveOn γ (fun _ ↦ f) (Set.Ici 0)}

variable {f : E → E} {x : E} {γ : ℝ → E}

/-- Membership in `forwardSolutions f x` means having initial value `x` and being an
integral curve of `f` on `Set.Ici 0`. -/
@[simp]
theorem mem_forwardSolutions_iff :
    γ ∈ forwardSolutions f x ↔ γ 0 = x ∧ IsIntegralCurveOn γ (fun _ ↦ f) (Set.Ici 0) :=
  Iff.rfl

/-- Restarting a forward solution at a nonnegative time `s` gives a forward solution
starting at `γ s`. -/
theorem comp_add_mem_forwardSolutions (hγ : γ ∈ forwardSolutions f x) {s : ℝ} (hs : 0 ≤ s) :
    (fun t ↦ γ (t + s)) ∈ forwardSolutions f (γ s) := by
  have hcurve : IsIntegralCurveOn γ (fun _ ↦ f) (Set.Ici 0) :=
    (mem_forwardSolutions_iff.mp hγ).2
  have hsubset : Set.Ici (0 : ℝ) ⊆ -s +ᵥ Set.Ici (0 : ℝ) := by
    intro t ht
    simpa only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, Set.mem_Ici]
      using add_nonneg hs (Set.mem_Ici.mp ht)
  exact mem_forwardSolutions_iff.mpr ⟨by simp only [zero_add], (hcurve.comp_add s).mono hsubset⟩

/-- A complete integral curve of the autonomous field `f` with initial value `x` is a
forward solution from `x`. -/
theorem mem_forwardSolutions_of_isIntegralCurve (hγ : IsIntegralCurve γ (fun _ ↦ f))
    (h₀ : γ 0 = x) : γ ∈ forwardSolutions f x :=
  mem_forwardSolutions_iff.mpr ⟨h₀, hγ.isIntegralCurveOn _⟩

/-- Two forward solutions of `x′ = f x` from the same point agree at every nonnegative time,
provided `f` is Lipschitz on a neighbourhood of each point the first one passes through then.
Their values at negative times are unconstrained. -/
theorem eqOn_of_mem_forwardSolutions_of_lipschitzOnWith {δ : ℝ → E}
    (hγ : γ ∈ forwardSolutions f x) (hδ : δ ∈ forwardSolutions f x)
    (hf : ∀ t ≥ 0, ∃ K, ∃ U ∈ 𝓝 (γ t), LipschitzOnWith K f U) :
    Set.EqOn γ δ (Set.Ici 0) := by
  obtain ⟨hγ₀, hγc⟩ := mem_forwardSolutions_iff.mp hγ
  obtain ⟨hδ₀, hδc⟩ := mem_forwardSolutions_iff.mp hδ
  refine isPreconnected_Ici.ode_eqOn (V := fun p ↦ f p.2) (fun t ht ↦ ?_) Set.self_mem_Ici
    (hγ₀.trans hδ₀.symm) hγc hδc
  obtain ⟨K, U, hU, hK⟩ := hf t (Set.mem_Ici.mp ht)
  exact ⟨K, Set.univ ×ˢ U, prod_mem_nhds Filter.univ_mem hU, fun _ ↦ hK.mono fun _ hy ↦ hy.2⟩

/-- Two forward solutions of `x′ = f x` from the same point agree at every nonnegative time,
provided `f` is continuously differentiable at each point the first one passes through then;
in particular for a `C¹` field. -/
theorem eqOn_of_mem_forwardSolutions_of_contDiffAt {δ : ℝ → E}
    (hγ : γ ∈ forwardSolutions f x) (hδ : δ ∈ forwardSolutions f x)
    (hf : ∀ t ≥ 0, ContDiffAt ℝ 1 f (γ t)) :
    Set.EqOn γ δ (Set.Ici 0) :=
  eqOn_of_mem_forwardSolutions_of_lipschitzOnWith hγ hδ fun t ht ↦
    (hf t ht).exists_lipschitzOnWith

/-- A point `x₀` is Lyapunov stable for `f` if, for every `ε > 0`, all sufficiently close
initial points admit forward solutions and every such solution stays within distance
`ε` of `x₀` at all nonnegative times. See Teschl, *Ordinary Differential Equations and
Dynamical Systems*, §6.5. -/
def IsLyapunovStable (f : E → E) (x₀ : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, dist x x₀ < δ →
    (forwardSolutions f x).Nonempty ∧
      ∀ γ ∈ forwardSolutions f x, ∀ t ≥ 0, dist (γ t) x₀ < ε

-- Keep this out of the simp set so simplification does not expand stability into quantifiers.
/-- Lyapunov stability means nearby initial points admit forward solutions and every
such solution remains within the prescribed distance for all nonnegative times. -/
theorem isLyapunovStable_iff :
    IsLyapunovStable f x ↔ ∀ ε > 0, ∃ δ > 0, ∀ y, dist y x < δ →
      (forwardSolutions f y).Nonempty ∧
        ∀ γ ∈ forwardSolutions f y, ∀ t ≥ 0, dist (γ t) x < ε :=
  Iff.rfl

/-- Every forward solution from a Lyapunov stable point `x` equals `x` at each
nonnegative time. -/
theorem IsLyapunovStable.eq_of_mem_forwardSolutions (h : IsLyapunovStable f x)
    (hγ : γ ∈ forwardSolutions f x) {t : ℝ} (ht : 0 ≤ t) : γ t = x := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := isLyapunovStable_iff.mp h ε hε
  have hxx : dist x x < δ := by simpa only [dist_self]
  exact ((hclose x hxx).2 γ hγ t ht).le

/-- A Lyapunov stable point `x` of `f` is an equilibrium: `f x = 0`. -/
theorem IsLyapunovStable.eq_zero (h : IsLyapunovStable f x) : f x = 0 := by
  obtain ⟨δ, hδ, hnear⟩ := isLyapunovStable_iff.mp h 1 zero_lt_one
  have hex : (forwardSolutions f x).Nonempty := (hnear x (by simpa only [dist_self])).1
  obtain ⟨γ, hγ⟩ := hex
  have hzero : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hderiv : HasDerivWithinAt γ (f x) (Set.Ici 0) 0 := by
    obtain ⟨hinit, hcurve⟩ := mem_forwardSolutions_iff.mp hγ
    simpa only [hinit] using hcurve 0 hzero
  have hderiv_zero : HasDerivWithinAt γ 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Set.Ici 0) x).congr_of_mem
      (fun _ ht ↦ h.eq_of_mem_forwardSolutions hγ (Set.mem_Ici.mp ht)) hzero
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ hderiv hderiv_zero

/-- A point `x₀` is asymptotically stable for `f` if it is Lyapunov stable and, from every
initial point in some ball of positive radius about `x₀`, a forward solution exists and every
forward solution tends to `x₀` as time tends to infinity. See Teschl, *Ordinary Differential
Equations and Dynamical Systems*, §6.5. -/
def IsAsymptoticallyStable (f : E → E) (x₀ : E) : Prop :=
  IsLyapunovStable f x₀ ∧ ∃ δ > 0, ∀ x, dist x x₀ < δ →
    (forwardSolutions f x).Nonempty ∧ ∀ γ ∈ forwardSolutions f x, Tendsto γ atTop (𝓝 x₀)

/-- A point `x₀` is globally asymptotically stable for `f` if it is Lyapunov stable, a forward
solution exists from every initial point, and every forward solution tends to `x₀` as time
tends to infinity. See Sontag, *Mathematical Control Theory*, Definition 5.5.2. -/
def IsGloballyAsymptoticallyStable (f : E → E) (x₀ : E) : Prop :=
  IsLyapunovStable f x₀ ∧ ∀ x,
    (forwardSolutions f x).Nonempty ∧ ∀ γ ∈ forwardSolutions f x, Tendsto γ atTop (𝓝 x₀)

-- Keep this out of the simp set so simplification does not expand stability into quantifiers.
/-- Local asymptotic stability is equivalent to Lyapunov stability together with a neighborhood
where forward solutions exist and all converge to the equilibrium. -/
theorem isAsymptoticallyStable_iff :
    IsAsymptoticallyStable f x ↔ IsLyapunovStable f x ∧ ∃ δ > 0, ∀ y, dist y x < δ →
      (forwardSolutions f y).Nonempty ∧ ∀ γ ∈ forwardSolutions f y, Tendsto γ atTop (𝓝 x) :=
  Iff.rfl

-- Keep this out of the simp set so simplification does not expand stability into quantifiers.
/-- Global asymptotic stability means Lyapunov stability together with existence of forward
solutions from every initial point and convergence of every such solution. -/
theorem isGloballyAsymptoticallyStable_iff :
    IsGloballyAsymptoticallyStable f x ↔ IsLyapunovStable f x ∧ ∀ y,
      (forwardSolutions f y).Nonempty ∧ ∀ γ ∈ forwardSolutions f y, Tendsto γ atTop (𝓝 x) :=
  Iff.rfl

/-- An asymptotically stable point is Lyapunov stable. -/
theorem IsAsymptoticallyStable.isLyapunovStable (h : IsAsymptoticallyStable f x) :
    IsLyapunovStable f x :=
  (isAsymptoticallyStable_iff.mp h).1

/-- Near an asymptotically stable point `x`, forward solutions exist and all tend to `x`
as time tends to infinity. -/
theorem IsAsymptoticallyStable.exists_tendsto (h : IsAsymptoticallyStable f x) :
    ∃ δ > 0, ∀ y, dist y x < δ →
      (forwardSolutions f y).Nonempty ∧ ∀ γ ∈ forwardSolutions f y, Tendsto γ atTop (𝓝 x) :=
  (isAsymptoticallyStable_iff.mp h).2

/-- A globally asymptotically stable point is Lyapunov stable. -/
theorem IsGloballyAsymptoticallyStable.isLyapunovStable
    (h : IsGloballyAsymptoticallyStable f x) : IsLyapunovStable f x :=
  (isGloballyAsymptoticallyStable_iff.mp h).1

/-- If `x` is globally asymptotically stable, a forward solution exists from every point `y`. -/
theorem IsGloballyAsymptoticallyStable.nonempty_forwardSolutions
    (h : IsGloballyAsymptoticallyStable f x) (y : E) : (forwardSolutions f y).Nonempty :=
  ((isGloballyAsymptoticallyStable_iff.mp h).2 y).1

/-- Every forward solution tends to the globally asymptotically stable point `x` as time
tends to infinity. -/
theorem IsGloballyAsymptoticallyStable.tendsto (h : IsGloballyAsymptoticallyStable f x)
    {y : E} (hγ : γ ∈ forwardSolutions f y) : Tendsto γ atTop (𝓝 x) :=
  ((isGloballyAsymptoticallyStable_iff.mp h).2 y).2 γ hγ

/-- Global asymptotic stability implies local asymptotic stability. -/
theorem IsGloballyAsymptoticallyStable.isAsymptoticallyStable
    (h : IsGloballyAsymptoticallyStable f x) : IsAsymptoticallyStable f x :=
  isAsymptoticallyStable_iff.mpr
    ⟨h.isLyapunovStable, 1, zero_lt_one, fun y _ ↦
      (isGloballyAsymptoticallyStable_iff.mp h).2 y⟩

end TauCeti
