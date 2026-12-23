/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.Exp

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
`TauCeti.isLyapunovStable_iff` characterizes this predicate, and
`TauCeti.not_isLyapunovStable_iff` characterizes its failure by nearby initial points
with no forward solution or a solution reaching a fixed distance at a positive time.
`TauCeti.IsLyapunovStable.eq_of_mem_forwardSolutions` shows that forward solutions from a
stable point are constant, and `TauCeti.IsLyapunovStable.eq_zero` shows it is an equilibrium.
`TauCeti.IsAsymptoticallyStable` and `TauCeti.IsGloballyAsymptoticallyStable` add convergence
of forward solutions from nearby initial points and from all initial points, respectively.
`TauCeti.IsGloballyAsymptoticallyStable.isAsymptoticallyStable` derives local asymptotic
stability from the global condition.
`TauCeti.IsExponentiallyStable` asks instead for a bound `C e^(-α t) dist x x₀` with `α > 0` on
the distance of every forward solution from a nearby initial point `x`, and
`TauCeti.IsExponentiallyStable.isAsymptoticallyStable` shows that it implies asymptotic stability.
`IsIntegralCurveOn.antitoneOn_comp_of_fderiv_apply_nonpos` shows that a function whose derivative
`fderiv ℝ V x (f x)` along `f` is nonpositive does not increase along a solution of `x′ = f x`.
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

-- Keep this out of the simp set so simplification does not expand instability into quantifiers.
/-- Failure of `IsLyapunovStable f x` means there is a fixed positive radius `ε`
such that arbitrarily close initial points admit no forward solution or admit one
reaching distance at least `ε` from `x` at a positive time. See Sontag,
*Mathematical Control Theory*, Definition 5.8.6. -/
theorem not_isLyapunovStable_iff :
    ¬ IsLyapunovStable f x ↔ ∃ ε > 0, ∀ δ > 0, ∃ y, dist y x < δ ∧
      (forwardSolutions f y = ∅ ∨
        ∃ γ ∈ forwardSolutions f y, ∃ t > 0, ε ≤ dist (γ t) x) := by
  rw [isLyapunovStable_iff]
  constructor
  · intro h
    push +distrib Not at h
    obtain ⟨ε, hε, hescape⟩ := h
    refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
    -- Starting inside the escape radius rules out escape at time zero.
    have hmin : 0 < min δ ε := lt_min hδ hε
    obtain ⟨y, hy, hfailure⟩ := (hescape (min δ ε)).resolve_left (not_le_of_gt hmin)
    refine ⟨y, hy.trans_le (min_le_left _ _), ?_⟩
    rcases hfailure with hnone | ⟨γ, hγ, t, ht, hfar⟩
    · exact .inl hnone
    · have ht_pos : 0 < t := by
        rcases ht.eq_or_lt with rfl | ht_pos
        · rw [(mem_forwardSolutions_iff.mp hγ).1] at hfar
          exact (not_lt_of_ge hfar (hy.trans_le (min_le_right _ _))).elim
        · exact ht_pos
      exact .inr ⟨γ, hγ, t, ht_pos, hfar⟩
  · rintro ⟨ε, hε, hescape⟩ hstable
    obtain ⟨δ, hδ, hclose⟩ := hstable ε hε
    obtain ⟨y, hy, hnone | ⟨γ, hγ, t, ht, hfar⟩⟩ := hescape δ hδ
    · exact Set.not_nonempty_iff_eq_empty.mpr hnone (hclose y hy).1
    · exact not_lt_of_ge hfar ((hclose y hy).2 γ hγ t ht.le)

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

/-- A point `x₀` is exponentially stable for `f` if there are a radius `δ > 0`, a constant `C`
and a rate `α > 0` such that from every initial point `x` within `δ` of `x₀` a forward solution
exists and every forward solution `γ` satisfies `dist (γ t) x₀ ≤ C * exp (-(α * t)) * dist x x₀`
at all nonnegative times `t`. No sign is imposed on `C`. See Teschl, *Ordinary Differential
Equations and Dynamical Systems*, §6.5. -/
def IsExponentiallyStable (f : E → E) (x₀ : E) : Prop :=
  ∃ δ > 0, ∃ C α : ℝ, 0 < α ∧ ∀ x, dist x x₀ < δ →
    (forwardSolutions f x).Nonempty ∧
      ∀ γ ∈ forwardSolutions f x, ∀ t ≥ 0, dist (γ t) x₀ ≤ C * Real.exp (-(α * t)) * dist x x₀

-- Keep this out of the simp set so simplification does not expand stability into quantifiers.
/-- Exponential stability means that, from every initial point `y` in some ball about `x`,
forward solutions exist and all of them satisfy one exponential bound
`C * exp (-(α * t)) * dist y x` with `α > 0`. -/
theorem isExponentiallyStable_iff :
    IsExponentiallyStable f x ↔ ∃ δ > 0, ∃ C α : ℝ, 0 < α ∧ ∀ y, dist y x < δ →
      (forwardSolutions f y).Nonempty ∧
        ∀ γ ∈ forwardSolutions f y, ∀ t ≥ 0, dist (γ t) x ≤ C * Real.exp (-(α * t)) * dist y x :=
  Iff.rfl

/-- An exponentially stable point is Lyapunov stable. -/
theorem IsExponentiallyStable.isLyapunovStable (h : IsExponentiallyStable f x) :
    IsLyapunovStable f x := by
  obtain ⟨δ, hδ, C, α, hα, hsol⟩ := isExponentiallyStable_iff.mp h
  refine isLyapunovStable_iff.mpr fun ε hε ↦
    ⟨min δ (ε / (|C| + 1)), lt_min hδ (by positivity), fun y hy ↦ ?_⟩
  obtain ⟨hne, hbound⟩ := hsol y (hy.trans_le (min_le_left _ _))
  refine ⟨hne, fun γ hγ t ht ↦ ?_⟩
  have hexp : Real.exp (-(α * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα.le ht))
  have hC : C * Real.exp (-(α * t)) ≤ |C| + 1 :=
    calc C * Real.exp (-(α * t)) ≤ |C| * Real.exp (-(α * t)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hexp (abs_nonneg C)
      _ ≤ |C| + 1 := by linarith
  have hd : (|C| + 1) * dist y x < ε :=
    (lt_div_iff₀' (by positivity)).mp (hy.trans_le (min_le_right _ _))
  calc dist (γ t) x ≤ C * Real.exp (-(α * t)) * dist y x := hbound γ hγ t ht
    _ ≤ (|C| + 1) * dist y x := mul_le_mul_of_nonneg_right hC dist_nonneg
    _ < ε := hd

/-- An exponentially stable point is asymptotically stable. -/
theorem IsExponentiallyStable.isAsymptoticallyStable (h : IsExponentiallyStable f x) :
    IsAsymptoticallyStable f x := by
  obtain ⟨δ, hδ, C, α, hα, hsol⟩ := isExponentiallyStable_iff.mp h
  refine isAsymptoticallyStable_iff.mpr ⟨h.isLyapunovStable, δ, hδ, fun y hy ↦ ?_⟩
  obtain ⟨hne, hbound⟩ := hsol y hy
  refine ⟨hne, fun γ hγ ↦ tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-(α * t)) * dist y x) atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
    simpa only [Function.comp_def, id, mul_zero, zero_mul] using
      (hexp.const_mul C).mul_const (dist y x)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    ((eventually_ge_atTop 0).mono fun t ht ↦ hbound γ hγ t ht) hlim

end TauCeti

namespace IsIntegralCurveOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {V : E → ℝ}
  {γ : ℝ → E} {s : Set ℝ}

/-- A function `V` whose derivative `fderiv ℝ V (γ t) (f (γ t))` along `f` is nonpositive at the
interior times of a convex set `s` does not increase along a solution `γ` of `x′ = f x` on `s`,
provided `V` is differentiable at every point `γ t` with `t ∈ s`. -/
theorem antitoneOn_comp_of_fderiv_apply_nonpos (hγ : IsIntegralCurveOn γ (fun _ ↦ f) s)
    (hs : Convex ℝ s) (hV : ∀ t ∈ s, DifferentiableAt ℝ V (γ t))
    (hdec : ∀ t ∈ interior s, fderiv ℝ V (γ t) (f (γ t)) ≤ 0) :
    AntitoneOn (V ∘ γ) s := by
  have hd : ∀ t ∈ s, HasDerivWithinAt (V ∘ γ) (fderiv ℝ V (γ t) (f (γ t))) s t := fun t ht ↦
    (hV t ht).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
  exact antitoneOn_of_hasDerivWithinAt_nonpos hs (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) hdec

end IsIntegralCurveOn
