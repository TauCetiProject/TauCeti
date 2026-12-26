/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.ODE.RungeKutta.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.Taylor.LipschitzDeriv

/-!
# The order of a Runge–Kutta method

A Runge–Kutta method has order `p` when one step of it reproduces the exact solution up to an
error `O(h ^ (p + 1))`. This file states that notion for an arbitrary Butcher tableau, explicit
or implicit, in the two forms used by the order theory of Runge–Kutta methods:

* `TauCeti.ButcherTableau.HasAutonomousOrder p`: for every smooth autonomous field `f` on
  `ℝ^d`, of any dimension `d`, every solution `u` of `u' = f(u)` near `0` and every *stage
  branch* `k`, a family of stage vectors `k h` for the steps `h` near `0` that is continuous at
  `h = 0`, the local error `u h - (u 0 + h • ∑ i, b i • k h i)` is `O(h ^ (p + 1))`;
* `TauCeti.ButcherTableau.HasLocalOrder p`: the same for every smooth non-autonomous field
  `f t y`, at every initial time `t₀`.

The stage equations of an implicit tableau may have several solutions, or none, for a given
step; quantifying over continuous stage branches avoids any choice of solution. A branch that is
continuous at `h = 0` takes the value `f(t₀, u t₀)` there in every stage, and the branch through
that point is the one along which the order is meant. The dimension is arbitrary, since for
scalar equations some order conditions coincide, from order four on for autonomous ones.

The two notions are related through the row-sum condition `c i = ∑ j, A i j`: under it, a
non-autonomous equation `y' = f(t, y)` becomes the autonomous system `(t, y)' = (1, f(t, y))`,
whose Runge–Kutta step reproduces the non-autonomous one, so the local and the autonomous orders
coincide.

## Main declarations

* `TauCeti.ButcherTableau.HasAutonomousOrder`: order `p` on smooth autonomous systems.
* `TauCeti.ButcherTableau.HasLocalOrder`: order `p` on smooth non-autonomous systems.

## Main results

* `TauCeti.ButcherTableau.HasAutonomousOrder.mono`, `TauCeti.ButcherTableau.HasLocalOrder.mono`:
  both orders are antitone in `p`.
* `TauCeti.ButcherTableau.hasAutonomousOrder_zero`, `TauCeti.ButcherTableau.hasLocalOrder_zero`:
  every tableau has order `0`.
* `TauCeti.ButcherTableau.HasAutonomousOrder.isBigO`: autonomous order `p` gives the local error
  bound `O(h ^ (p + 1))` for smooth autonomous fields on every finite-dimensional real normed
  space, not only on `ℝ^d`.
* `TauCeti.ButcherTableau.HasLocalOrder.hasAutonomousOrder`: local order implies autonomous
  order.
* `TauCeti.ButcherTableau.eventually_hasDerivAt_autonomous`,
  `TauCeti.ButcherTableau.isStage_autonomous_iff`: the solutions and, under `c i = ∑ j, A i j`,
  the stages of the autonomous system `(t, y)' = (1, f(t, y))`.
* `TauCeti.ButcherTableau.hasLocalOrder_iff_hasAutonomousOrder`: under `c i = ∑ j, A i j` the
  local and the autonomous order coincide.
* `TauCeti.ButcherTableau.hasLocalOrder_one_iff`,
  `TauCeti.ButcherTableau.hasAutonomousOrder_one_iff`: a tableau has order `1`, in either sense,
  exactly when its weights sum to `1`, whatever its nodes.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Section II.1, (1.9), p. 134, for the autonomous form of a
  non-autonomous system and the condition `c = A 𝟙`; Section II.7, p. 207, for the order of
  implicit methods.
* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer, 2006,
  Section III.1.1, p. 51.
-/

public section

open Asymptotics Filter Function
open scoped ContDiff Topology

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- A tableau has **autonomous order** at least `p` when, for every smooth autonomous field `f`
on `ℝ^d`, of any dimension `d`, every solution `u` of `u' = f(u)` near `0` and every stage branch
`k`, continuous at `h = 0` and solving the stage equations from `u 0` for the steps `h` near `0`,
the local error `u h - (u 0 + h • ∑ i, b i • k h i)` is `O(h ^ (p + 1))` as `h → 0`. -/
def HasAutonomousOrder (p : ℕ) : Prop :=
  ∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℝ → Fin s → EuclideanSpace ℝ (Fin d)),
    ContDiff ℝ ∞ f → (∀ᶠ t in 𝓝 0, HasDerivAt u (f (u t)) t) → ContinuousAt k 0 →
    (∀ᶠ h in 𝓝 0, T.IsStage (fun _ ↦ f) 0 (u 0) h (k h)) →
    (fun h ↦ u h - (u 0 + h • ∑ i, T.b i • k h i)) =O[𝓝 0] fun h ↦ h ^ (p + 1)

/-- A tableau has **local order** at least `p` when, for every smooth non-autonomous field `f`
on `ℝ^d`, of any dimension `d`, every initial time `t₀`, every solution `u` of
`u' = f(t, u)` near `t₀` and every stage branch `k`, continuous at `h = 0` and solving the stage
equations from `(t₀, u t₀)` for the steps `h` near `0`, the local error
`u (t₀ + h) - (u t₀ + h • ∑ i, b i • k h i)` is `O(h ^ (p + 1))` as `h → 0`. -/
def HasLocalOrder (p : ℕ) : Prop :=
  ∀ (d : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℝ → Fin s → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ),
    ContDiff ℝ ∞ (uncurry f) → (∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t) →
    ContinuousAt k 0 → (∀ᶠ h in 𝓝 0, T.IsStage f t₀ (u t₀) h (k h)) →
    (fun h ↦ u (t₀ + h) - (u t₀ + h • ∑ i, T.b i • k h i)) =O[𝓝 0] fun h ↦ h ^ (p + 1)

variable {T}

theorem hasAutonomousOrder_iff {p : ℕ} :
    T.HasAutonomousOrder p ↔
      ∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (u : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℝ → Fin s → EuclideanSpace ℝ (Fin d)),
        ContDiff ℝ ∞ f → (∀ᶠ t in 𝓝 0, HasDerivAt u (f (u t)) t) → ContinuousAt k 0 →
        (∀ᶠ h in 𝓝 0, T.IsStage (fun _ ↦ f) 0 (u 0) h (k h)) →
        (fun h ↦ u h - (u 0 + h • ∑ i, T.b i • k h i)) =O[𝓝 0] fun h ↦ h ^ (p + 1) :=
  Iff.rfl

theorem hasLocalOrder_iff {p : ℕ} :
    T.HasLocalOrder p ↔
      ∀ (d : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (u : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℝ → Fin s → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ),
        ContDiff ℝ ∞ (uncurry f) → (∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t) →
        ContinuousAt k 0 → (∀ᶠ h in 𝓝 0, T.IsStage f t₀ (u t₀) h (k h)) →
        (fun h ↦ u (t₀ + h) - (u t₀ + h • ∑ i, T.b i • k h i)) =O[𝓝 0] fun h ↦ h ^ (p + 1) :=
  Iff.rfl

/-! ### Monotonicity and order zero -/

/-- Autonomous order is antitone in `p`. -/
theorem HasAutonomousOrder.mono {p q : ℕ} (hT : T.HasAutonomousOrder p) (hqp : q ≤ p) :
    T.HasAutonomousOrder q := fun d f u k hf hu hk hstage ↦
  (hT d f u k hf hu hk hstage).trans (isBigO_pow_pow_nhds_zero_of_le (by omega))

/-- Local order is antitone in `p`. -/
theorem HasLocalOrder.mono {p q : ℕ} (hT : T.HasLocalOrder p) (hqp : q ≤ p) :
    T.HasLocalOrder q := fun d f u k t₀ hf hu hk hstage ↦
  (hT d f u k t₀ hf hu hk hstage).trans (isBigO_pow_pow_nhds_zero_of_le (by omega))

/-- **Local order implies autonomous order**: an autonomous field is a non-autonomous one that
does not depend on time, with the same solutions and stage equations. -/
theorem HasLocalOrder.hasAutonomousOrder {p : ℕ} (hT : T.HasLocalOrder p) :
    T.HasAutonomousOrder p := by
  intro d f u k hf hu hk hstage
  have hf' : ContDiff ℝ ∞ (uncurry fun _ : ℝ ↦ f) := by
    simpa [uncurry_def, comp_def] using hf.comp contDiff_snd
  simpa using hT d (fun _ ↦ f) u k 0 hf' hu hk hstage

/-- A weighted sum `∑ i, a i • k h i` of the stages of a branch continuous at `h = 0` tends to
its value at `h = 0`. -/
private theorem tendsto_sum_smul_of_continuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℝ → Fin s → E} (hk : ContinuousAt k 0) (a : Fin s → ℝ) :
    Tendsto (fun h ↦ ∑ i, a i • k h i) (𝓝 0) (𝓝 (∑ i, a i • k 0 i)) :=
  tendsto_finsetSum _ fun i _ ↦ (continuousAt_pi.1 hk i).tendsto.const_smul (a i)

/-- For a branch continuous at `h = 0`, the increment `h • ∑ i, a i • k h i` is `O(h)`. -/
private theorem isBigO_smul_sum_smul_of_continuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℝ → Fin s → E} (hk : ContinuousAt k 0) (a : Fin s → ℝ) :
    (fun h ↦ h • ∑ i, a i • k h i) =O[𝓝 0] fun h ↦ h := by
  simpa using (isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).smul
    ((tendsto_sum_smul_of_continuousAt hk a).isBigO_one ℝ)

/-- Every tableau has local order `0`: the solution and the step both move by `O(h)`. -/
@[simp]
theorem hasLocalOrder_zero : T.HasLocalOrder 0 := by
  intro d f u k t₀ _ hu hk _
  have hsol : (fun h ↦ u (t₀ + h) - u t₀) =O[𝓝 0] fun h ↦ h := by
    simpa [comp_def] using hu.self_of_nhds.isBigO_sub.comp_tendsto
      ((continuous_const_add t₀).tendsto' 0 t₀ (add_zero t₀))
  simpa [sub_add_eq_sub_sub] using hsol.sub (isBigO_smul_sum_smul_of_continuousAt hk T.b)

/-- Every tableau has autonomous order `0`. -/
@[simp]
theorem hasAutonomousOrder_zero : T.HasAutonomousOrder 0 :=
  hasLocalOrder_zero.hasAutonomousOrder

/-! ### Autonomous order on finite-dimensional spaces -/

/-- **Autonomous order on any finite-dimensional space.** If a tableau has autonomous order `p`,
then for every smooth autonomous field `f` on a finite-dimensional real normed space, every
solution `u` near `0` and every stage branch `k` continuous at `0`, the local error is
`O(h ^ (p + 1))`. The space is identified with `ℝ^d` by a continuous linear equivalence, which
carries fields, solutions and stage branches to fields, solutions and stage branches. -/
theorem HasAutonomousOrder.isBigO {p : ℕ} (hT : T.HasAutonomousOrder p) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : F → F} {u : ℝ → F}
    {k : ℝ → Fin s → F} (hf : ContDiff ℝ ∞ f) (hu : ∀ᶠ t in 𝓝 0, HasDerivAt u (f (u t)) t)
    (hk : ContinuousAt k 0) (hstage : ∀ᶠ h in 𝓝 0, T.IsStage (fun _ ↦ f) 0 (u 0) h (k h)) :
    (fun h ↦ u h - (u 0 + h • ∑ i, T.b i • k h i)) =O[𝓝 0] fun h ↦ h ^ (p + 1) := by
  let e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have H := hT _ (fun z ↦ e (f (e.symm z))) (fun t ↦ e (u t)) (fun h i ↦ e (k h i))
    (e.contDiff.comp (hf.comp e.symm.contDiff))
    (hu.mono fun t ht ↦ by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact e.hasFDerivAt.comp_hasDerivAt t ht)
    (continuousAt_pi.2 fun i ↦ e.continuous.continuousAt.comp (continuousAt_pi.1 hk i))
    (hstage.mono fun h hh ↦ isStage_iff.2 fun i ↦ by
      rw [isStage_iff.1 hh i]
      simp only [← map_smul, ← map_sum, ← map_add, ContinuousLinearEquiv.symm_apply_apply])
  refine (((e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) →L[ℝ] F).isBigO_comp _ _).trans
    H).congr_left fun h ↦ ?_
  simp only [ContinuousLinearEquiv.coe_coe, map_sub, map_add, map_smul, map_sum,
    ContinuousLinearEquiv.symm_apply_apply]

/-! ### Local and autonomous order -/

/-- **The autonomous form of a non-autonomous equation.** If `u' = f(t, u)` near `t₀`, the curve
`τ ↦ (t₀ + τ, u (t₀ + τ))` solves the autonomous system `(t, y)' = (1, f(t, y))` near `0`. -/
theorem eventually_hasDerivAt_autonomous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {u : ℝ → E} {t₀ : ℝ} (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), HasDerivAt (fun τ ↦ (t₀ + τ, u (t₀ + τ)))
      ((1 : ℝ), uncurry f (t₀ + τ, u (t₀ + τ))) τ := by
  have : Tendsto (t₀ + ·) (𝓝 (0 : ℝ)) (𝓝 t₀) :=
    (continuous_const_add t₀).tendsto' 0 t₀ (add_zero t₀)
  filter_upwards [this.eventually hu] with τ hτ
  exact ((hasDerivAt_id τ).const_add t₀).prodMk (hτ.comp_const_add t₀ τ)

/-- **The stages of the autonomous form.** Under the row-sum condition `c i = ∑ j, A i j`, the
vectors `(1, k i)` solve the stage equations of the autonomous system `(t, y)' = (1, f(t, y))` from
`(t, y)` exactly when the `k i` solve those of `y' = f(t, y)`. -/
theorem isStage_autonomous_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : ∀ i, T.c i = ∑ j, T.A i j) {f : ℝ → E → E} {t t' h : ℝ} {y : E} {k : Fin s → E} :
    T.IsStage (fun _ z ↦ ((1 : ℝ), uncurry f z)) t' (t, y) h (fun i ↦ ((1 : ℝ), k i)) ↔
      T.IsStage f t y h k := by
  have hz (i : Fin s) : (t, y) + h • ∑ j, T.A i j • ((1 : ℝ), k j) =
      (t + T.c i * h, y + h • ∑ j, T.A i j • k j) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, hc i, mul_comm]
  simp only [isStage_iff, hz, uncurry_apply_pair, Prod.mk.injEq, true_and]

/-- **Autonomous order implies local order under the row-sum condition.** If `c i = ∑ j, A i j`
for every stage, the non-autonomous equation `y' = f(t, y)` becomes the autonomous system
`(t, y)' = (1, f(t, y))`, whose Runge–Kutta step reproduces the non-autonomous step. -/
theorem HasAutonomousOrder.hasLocalOrder (hc : ∀ i, T.c i = ∑ j, T.A i j) {p : ℕ}
    (hT : T.HasAutonomousOrder p) : T.HasLocalOrder p := by
  intro d f u k t₀ hf hu hk hstage
  have H := hT.isBigO (f := fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ((1 : ℝ), uncurry f z))
    (u := fun τ ↦ (t₀ + τ, u (t₀ + τ))) (k := fun h i ↦ ((1 : ℝ), k h i))
    (contDiff_const.prodMk hf) (eventually_hasDerivAt_autonomous hu)
    (continuousAt_pi.2 fun i ↦ continuousAt_const.prodMk (continuousAt_pi.1 hk i))
    (hstage.mono fun h hh ↦ (isStage_autonomous_iff hc).2 (by simpa using hh))
  simpa [Prod.snd_sum] using
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).isBigO_comp _ _ |>.trans H

/-- **Local and autonomous order coincide under the row-sum condition** `c i = ∑ j, A i j`.
Without it, local order still implies autonomous order (`HasLocalOrder.hasAutonomousOrder`). -/
theorem hasLocalOrder_iff_hasAutonomousOrder (hc : ∀ i, T.c i = ∑ j, T.A i j) (p : ℕ) :
    T.HasLocalOrder p ↔ T.HasAutonomousOrder p :=
  ⟨HasLocalOrder.hasAutonomousOrder, HasAutonomousOrder.hasLocalOrder hc⟩

/-! ### Order one -/

/-- If the weights sum to `1`, the tableau has local order `1`. The solution moves by
`h • f(t₀, u t₀) + O(h ^ 2)`, and each stage of a continuous branch is `f(t₀, u t₀) + O(h)`. -/
private theorem hasLocalOrder_one_of_sum_eq_one (hb : ∑ i, T.b i = 1) : T.HasLocalOrder 1 := by
  intro d f u k t₀ hf hu hk hstage
  set z₀ : ℝ × EuclideanSpace ℝ (Fin d) := (t₀, u t₀)
  have hg : (fun z ↦ uncurry f z - uncurry f z₀) =O[𝓝 z₀] fun z ↦ z - z₀ :=
    ((hf.differentiable (by simp)).differentiableAt).hasFDerivAt.isBigO_sub
  have hu₀ := hu.self_of_nhds
  -- The slope `f r (u r)` of the solution differs from its value at `t₀` by `O(r - t₀)`.
  have hslope : (fun r ↦ f r (u r) - f t₀ (u t₀)) =O[𝓝 t₀] fun r ↦ r - t₀ := by
    have hZ : Tendsto (fun r ↦ (r, u r)) (𝓝 t₀) (𝓝 z₀) :=
      (continuousAt_id.prodMk hu₀.continuousAt).tendsto
    refine (hg.comp_tendsto hZ).trans <|
      ((isBigO_refl (fun r ↦ r - t₀) (𝓝 t₀)).prod_left hu₀.isBigO_sub).congr_left fun r ↦ ?_
    simp [z₀]
  -- Each stage of the branch differs from `f t₀ (u t₀)` by `O(h)`.
  have hstage' (i : Fin s) : (fun h ↦ f t₀ (u t₀) - k h i) =O[𝓝 0] fun h ↦ h := by
    have hV := tendsto_sum_smul_of_continuousAt hk (T.A i)
    have hZ : Tendsto (fun h ↦ (t₀ + T.c i * h, u t₀ + h • ∑ j, T.A i j • k h j)) (𝓝 0)
        (𝓝 z₀) := by
      refine Tendsto.prodMk_nhds ?_ ?_
      · exact (continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 t₀
          (by simp)
      · simpa using tendsto_const_nhds.add (tendsto_id.smul hV)
    have hlin : (fun h ↦ (t₀ + T.c i * h, u t₀ + h • ∑ j, T.A i j • k h j) - z₀) =O[𝓝 0]
        fun h ↦ h := by
      simp only [z₀, Prod.mk_sub_mk, add_sub_cancel_left]
      refine (isBigO_const_mul_self (T.c i) _ _).prod_left ?_
      exact isBigO_smul_sum_smul_of_continuousAt hk (T.A i)
    refine ((hg.comp_tendsto hZ).trans hlin).neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [hstage] with h hh
    rw [isStage_iff.1 hh i]
    simp [z₀]
  have hstep : (fun h ↦ h • ∑ i, T.b i • (f t₀ (u t₀) - k h i)) =O[𝓝 0] fun h ↦ h ^ 2 := by
    have : (fun h ↦ ∑ i, T.b i • (f t₀ (u t₀) - k h i)) =O[𝓝 0] fun h ↦ h :=
      IsBigO.fun_sum fun i _ ↦ (hstage' i).const_smul_left (T.b i)
    simpa [sq] using (isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).smul this
  refine ((isBigO_add_sub_sub_smul_sq hu hslope).add hstep).congr_left fun h ↦ ?_
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hb, one_smul]
  abel

/-- If a tableau has autonomous order `1`, its weights sum to `1`: on the constant field `1` on
`ℝ`, with the solution `u t = t`, the local error is `h (1 - ∑ i, b i)`. -/
private theorem sum_eq_one_of_hasAutonomousOrder_one (hT : T.HasAutonomousOrder 1) :
    ∑ i, T.b i = 1 := by
  have H := hT.isBigO (f := fun _ : ℝ ↦ (1 : ℝ)) (u := id) (k := fun _ _ ↦ 1) contDiff_const
    (Eventually.of_forall hasDerivAt_id) continuousAt_const
    (Eventually.of_forall fun _ ↦ isStage_iff.2 fun _ ↦ rfl)
  have H' : (fun h : ℝ ↦ (1 - ∑ i, T.b i) * h) =o[𝓝 0] fun h ↦ h :=
    (H.congr_left fun h ↦ by simp only [id, smul_eq_mul, mul_one, zero_add]; ring).trans_isLittleO
      (isLittleO_pow_id one_lt_two)
  by_contra hne
  refine isLittleO_irrefl ?_ ((isLittleO_const_mul_left_iff (sub_ne_zero.2 (Ne.symm hne))).1 H')
  exact (eventually_mem_nhdsWithin.frequently (f := 𝓝[≠] (0 : ℝ))).filter_mono
    nhdsWithin_le_nhds

/-- **Order one.** A tableau has local order `1` exactly when its weights sum to `1`, whatever its
nodes. -/
theorem hasLocalOrder_one_iff : T.HasLocalOrder 1 ↔ ∑ i, T.b i = 1 :=
  ⟨fun hT ↦ sum_eq_one_of_hasAutonomousOrder_one hT.hasAutonomousOrder,
    hasLocalOrder_one_of_sum_eq_one⟩

/-- **Order one.** A tableau has autonomous order `1` exactly when its weights sum to `1`. -/
theorem hasAutonomousOrder_one_iff : T.HasAutonomousOrder 1 ↔ ∑ i, T.b i = 1 :=
  ⟨sum_eq_one_of_hasAutonomousOrder_one, fun hb ↦
    (hasLocalOrder_one_of_sum_eq_one hb).hasAutonomousOrder⟩

end ButcherTableau

end TauCeti
