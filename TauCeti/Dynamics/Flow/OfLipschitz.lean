/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.ODE.InitialCondition
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Calculus.Taylor.LipschitzDeriv
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# The flow of a globally Lipschitz vector field

A vector field whose solutions may blow up in finite time generates no flow: the group law
`φ (t₁ + t₂) = φ t₁ ∘ φ t₂` needs solutions defined for all time. A globally Lipschitz vector
field on a Banach space has them, by `ODE.globalSolution`, and this file assembles them into a
`Flow ℝ E`.

The group law is uniqueness of solutions applied to the time-translated orbit, the identity law is
the initial condition, and the joint continuity required by `Flow` is
`ODE.continuous_globalSolution`.

## Main declarations

* `TauCeti.flowOfLipschitz`: the flow of a globally Lipschitz vector field on a Banach space.
* `ODE.measurableEmbedding_globalSolution`: its time-`t` maps are measurable embeddings.
* `TauCeti.contDiff_flowOfLipschitz` and `TauCeti.contDiff_flowOfLipschitz_apply`: a globally
  `C^n` field has a `C^n` flow, jointly and at each fixed time, for every `n : ℕ∞`.
* `TauCeti.hasDerivAt_flowOfLipschitz` and `TauCeti.isIntegralCurve_flowOfLipschitz`: its
  orbits solve the differential equation.
* `TauCeti.eq_flowOfLipschitz`: every global solution is an orbit of the flow.
* `TauCeti.eq_flowOfLipschitz_of_forall_isIntegralCurve`: every flow whose orbits are integral
  curves of the field is this one.
* `TauCeti.contDiff_flowOfLipschitz_param`: the flows of a jointly Lipschitz, jointly `C^n` family
  of vector fields are jointly `C^n` in the parameter, the time and the initial condition.
* `TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn`: the corresponding uniqueness statement for a
  solution on any time set containing the interval between zero and the chosen time.
* `TauCeti.isIntegralCurve_flowOfLipschitz_sub` and
  `TauCeti.flowOfLipschitz_eq_add_of_isIntegralCurveOn`: read in the displacement from a base
  point `x`, the orbits are exactly the solutions of the recentred equation `y' = v (x + y)`.
* `TauCeti.flowOfLipschitz_congr`: it does not depend on the chosen Lipschitz bound.
* `ContinuousLinearMap.map_flowOfLipschitz_eq`: intertwining fields along an orbit segment
  intertwines the flows at its endpoint.
* `TauCeti.flowOfLipschitz_apply_eq_of_eqOn`: flows of two Lipschitz fields agree at time `t` on
  `y` when the fields agree along the orbit segment from `0` to `t`.
* `TauCeti.forall_flowOfLipschitz_eq_self_iff`: the rest points of the flow are the zeros of the
  vector field.
* `TauCeti.flowOfLipschitz_eq_self_of_vectorField_flow_eq_zero`: an orbit that meets a rest point
  is constant.
* `TauCeti.norm_flowOfLipschitz_sub_le`: a bound `M` on the vector field bounds the displacement
  of the time-`t` map by `M |t|`.
* `TauCeti.flowOfLipschitz_apply_eq_add_smul`: where the vector field is the constant `c` along the
  segment from `x` to `x + t • c`, the time-`t` map translates `x` by `t • c`.
* `TauCeti.lipschitzWith_flowOfLipschitz`, `TauCeti.norm_fderiv_flowOfLipschitz_le`: the time-`t`
  map is `exp (K |t|)`-Lipschitz, and its `fderiv` has norm at most `exp (K |t|)`.
* `TauCeti.norm_flowOfLipschitz_sub_sub_le`, `TauCeti.lipschitzWith_flowOfLipschitz_sub_id`,
  `TauCeti.norm_fderiv_flowOfLipschitz_sub_id_le`:
  the displacement `x ↦ φₜ x - x` is `(exp (K |t|) - 1)`-Lipschitz, so the time-`t` map is within
  `exp (K |t|) - 1` of the identity in derivative. This is Grönwall's inequality for the difference
  of two orbits and their initial points.
* `TauCeti.flowOfLipschitz_eq_add_integral`: orbits satisfy the integral equation.
* `TauCeti.flowOfLipschitz_sub_sub_smul_isBigO`: the first-order expansion
  `φₜ y = y + t • v y + O(t²)`, for a merely Lipschitz field.

## References

* J. Dieudonné, *Foundations of Modern Analysis*, Academic Press, 1969, Chapter X.
-/

public section

open Asymptotics Filter Set Topology
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : E → E} {K : ℝ≥0}

/-- **The flow of a globally Lipschitz vector field** on a Banach space: the time-`t` map sends an
initial point to the value at time `t` of the unique global solution of `γ' = v ∘ γ` through it. -/
noncomputable def flowOfLipschitz (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) : Flow ℝ E where
  toFun t x := ODE.globalSolution v hv x t
  cont' := ODE.continuous_globalSolution v hv
  map_add' t₁ t₂ x := by
    simpa [add_comm] using ODE.globalSolution_add v hv x t₂ t₁
  map_zero' x := ODE.globalSolution_zero v hv x

@[simp]
theorem flowOfLipschitz_apply (hv : LipschitzWith K v) (t : ℝ) (x : E) :
    flowOfLipschitz v hv t x = ODE.globalSolution v hv x t := (rfl)

/-- The time-`t` map of a globally Lipschitz vector field on a Banach space is a measurable
embedding, since it is a homeomorphism: the time-`(-t)` map inverts it. -/
theorem _root_.ODE.measurableEmbedding_globalSolution [MeasurableSpace E] [BorelSpace E]
    (hv : LipschitzWith K v) (t : ℝ) : MeasurableEmbedding fun x ↦ ODE.globalSolution v hv x t := by
  have h : (fun x ↦ ODE.globalSolution v hv x t) = (flowOfLipschitz v hv).toHomeomorph t :=
    funext fun x ↦ by rw [Flow.toHomeomorph_apply, flowOfLipschitz_apply]
  rw [h]
  exact ((flowOfLipschitz v hv).toHomeomorph t).measurableEmbedding

/-- **Independence of the Lipschitz bound.** Two Lipschitz witnesses for the same vector field,
with possibly different constants, produce the same flow. -/
theorem flowOfLipschitz_congr {K' : ℝ≥0} (hv : LipschitzWith K v) (hv' : LipschitzWith K' v) :
    flowOfLipschitz v hv = flowOfLipschitz v hv' :=
  Flow.ext fun t x ↦ congrFun (ODE.globalSolution_congr v hv hv' x) t

/-- **A globally Lipschitz `C^n` vector field has a `C^n` global flow**, jointly in time and the
initial condition, for every `n : ℕ∞`. -/
theorem contDiff_flowOfLipschitz (n : ℕ∞) (v : E → E) (hv : LipschitzWith K v)
    (hvs : ContDiff ℝ n v) :
    ContDiff ℝ n (Function.uncurry (flowOfLipschitz v hv)) := by
  refine contDiff_iff_forall_nat_le.2 fun m hm ↦ ?_
  cases m with
  | zero => exact contDiff_zero.2 (flowOfLipschitz v hv).cont'
  | succ m =>
    convert (ODE.contDiff_globalSolution (n := m) v hv
      (by exact_mod_cast hvs.of_le (by exact_mod_cast hm))).comp
      (contDiff_snd.prodMk contDiff_fst) using 1
    · push_cast; rfl
    funext p
    rw [Function.comp_apply, Function.uncurry_apply_pair, flowOfLipschitz_apply]

/-- At each fixed time, the flow of a globally Lipschitz `C^n` vector field is `C^n` in the initial
condition, for every `n : ℕ∞`. -/
theorem contDiff_flowOfLipschitz_apply (n : ℕ∞) (v : E → E) (hv : LipschitzWith K v)
    (hvs : ContDiff ℝ n v) (t : ℝ) :
    ContDiff ℝ n (flowOfLipschitz v hv t) :=
  (contDiff_flowOfLipschitz n v hv hvs).comp (contDiff_const.prodMk contDiff_id)

/-- Every orbit of the flow solves the differential equation. -/
theorem hasDerivAt_flowOfLipschitz (hv : LipschitzWith K v) (x : E) (t : ℝ) :
    HasDerivAt (fun t ↦ flowOfLipschitz v hv t x) (v (flowOfLipschitz v hv t x)) t :=
  ODE.hasDerivAt_globalSolution v hv x t

/-- Every orbit of the flow is an integral curve of the vector field. -/
theorem isIntegralCurve_flowOfLipschitz (hv : LipschitzWith K v) (x : E) :
    IsIntegralCurve (fun t ↦ flowOfLipschitz v hv t x) fun _ y ↦ v y :=
  ODE.isIntegralCurve_globalSolution v hv x

/-- **Every global solution is an orbit** of the flow, namely the one through its initial value. -/
theorem eq_flowOfLipschitz (hv : LipschitzWith K v) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (v (γ t)) t) (t : ℝ) : γ t = flowOfLipschitz v hv t (γ 0) :=
  congrFun (ODE.eq_globalSolution v hv hγ) t

/-- A flow whose orbits are integral curves of a Lipschitz field is the flow of that field. -/
theorem eq_flowOfLipschitz_of_forall_isIntegralCurve (hv : LipschitzWith K v)
    {φ : _root_.Flow ℝ E} (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ v) :
    φ = flowOfLipschitz v hv :=
  _root_.Flow.ext fun t x ↦ by
    simpa only [φ.map_zero_apply] using eq_flowOfLipschitz hv (γ := fun t ↦ φ t x) (hφ x) t

/-- **The flows of a family of fields are jointly `C^n`.** Let `v (p, ·)` be vector fields on `E`,
jointly Lipschitz and jointly `C^n` in the parameter `p` and the point. Then their flows are jointly
`C^n` in the parameter, the time and the initial condition. The hypothesis `hvp` only fixes the
Lipschitz bound through which the flows are stated, see `TauCeti.flowOfLipschitz_congr`. -/
theorem contDiff_flowOfLipschitz_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {n : ℕ∞} {K' : ℝ≥0} {v : P × E → E} (hv : LipschitzWith K v)
    (hvs : ContDiff ℝ n v) (hvp : ∀ p, LipschitzWith K' fun x ↦ v (p, x)) :
    ContDiff ℝ n fun q : P × ℝ × E ↦
      flowOfLipschitz (fun x ↦ v (q.1, x)) (hvp q.1) q.2.1 q.2.2 := by
  -- The flows are the second component of the flow of the field `(0, v)` on `P × E`.
  have hw : LipschitzWith (max 0 K) fun q : P × E ↦ ((0 : P), v q) :=
    (LipschitzWith.const 0).prodMk hv
  have hflow (q : P × ℝ × E) : flowOfLipschitz _ hw q.2.1 (q.1, q.2.2) =
      (q.1, flowOfLipschitz (fun x ↦ v (q.1, x)) (hvp q.1) q.2.1 q.2.2) := by
    simpa only [Flow.map_zero_apply] using (eq_flowOfLipschitz hw
      (γ := fun t ↦ (q.1, flowOfLipschitz (fun x ↦ v (q.1, x)) (hvp q.1) t q.2.2))
      (fun t ↦ (hasDerivAt_const t q.1).prodMk
        (hasDerivAt_flowOfLipschitz (hvp q.1) q.2.2 t)) q.2.1).symm
  have h : ContDiff ℝ n fun q : P × ℝ × E ↦ (flowOfLipschitz _ hw q.2.1 (q.1, q.2.2)).2 :=
    contDiff_snd.comp ((contDiff_flowOfLipschitz n _ hw (contDiff_const.prodMk hvs)).comp
      (f := fun q : P × ℝ × E ↦ (q.2.1, (q.1, q.2.2))) (by fun_prop))
  simpa only [hflow] using h

/-- **Uniqueness on a time set.** An integral curve on a set containing the interval between zero
and `t` agrees at `t` with the globally Lipschitz flow through its value at zero. -/
theorem eq_flowOfLipschitz_of_isIntegralCurveOn (hv : LipschitzWith K v) {γ : ℝ → E}
    {s : Set ℝ} (hγ : IsIntegralCurveOn γ (fun _ y ↦ v y) s) {t : ℝ}
    (hst : uIcc 0 t ⊆ s) :
    γ t = flowOfLipschitz v hv t (γ 0) := by
  have hγ' := hγ.mono hst
  let η : ℝ → E := fun s ↦ flowOfLipschitz v hv s (γ 0)
  have hη : IsIntegralCurve η (fun _ y ↦ v y) := isIntegralCurve_flowOfLipschitz hv (γ 0)
  have hinit : γ 0 = η 0 := by simp only [η, _root_.Flow.map_zero_apply]
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hγ'
    have heq := ODE_solution_unique (a := 0) (b := t) (v := fun _ y ↦ v y)
      (fun _ ↦ hv) hγ'.continuousOn
      (fun s hs ↦ (hγ' s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      hη.continuous.continuousOn (fun s _ ↦ (hη s).hasDerivWithinAt) hinit
    exact heq ⟨ht, le_rfl⟩
  · rw [uIcc_of_ge ht] at hγ'
    have heq := ODE_solution_unique_of_mem_Icc_left (a := t) (b := 0)
      (v := fun _ y ↦ v y) (s := fun _ ↦ univ) (K := K)
      (fun _ _ ↦ hv.lipschitzOnWith) hγ'.continuousOn
      (fun s hs ↦ (hγ' s ⟨hs.1.le, hs.2⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hs))
      (fun _ _ ↦ mem_univ _) hη.continuous.continuousOn
      (fun s _ ↦ (hη s).hasDerivWithinAt) (fun _ _ ↦ mem_univ _) hinit
    exact heq ⟨le_rfl, ht⟩

/-- A continuous linear map intertwining two Lipschitz fields along the orbit segment from
zero to `t` intertwines their flows at time `t`. -/
theorem _root_.ContinuousLinearMap.map_flowOfLipschitz_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (P : E →L[ℝ] F) (hv : LipschitzWith K v)
    {w : F → F} {K' : ℝ≥0} (hw : LipschitzWith K' w) (x : E) (t : ℝ)
    (h : ∀ s ∈ uIcc 0 t, w (P (flowOfLipschitz v hv s x)) = P (v (flowOfLipschitz v hv s x))) :
    P (flowOfLipschitz v hv t x) = flowOfLipschitz w hw t (P x) := by
  simp only [flowOfLipschitz_apply] at h ⊢
  exact ODE.map_globalSolution P hv hw x t h

/-- An orbit of the flow, read in the displacement from a base point `x`, is an integral curve of
the recentred field `w ↦ v (x + w)`. -/
theorem isIntegralCurve_flowOfLipschitz_sub (hv : LipschitzWith K v) (x y : E) :
    IsIntegralCurve (fun t ↦ flowOfLipschitz v hv t y - x) fun _ w ↦ v (x + w) := fun t ↦ by
  simpa only [add_sub_cancel] using (isIntegralCurve_flowOfLipschitz hv y t).sub_const x

/-- **Uniqueness for the recentred equation.** A solution `y` of `y' = v (x + y)` on an
order-connected time set containing `0` and `t` is, at `t`, the orbit of the flow through
`x + y 0`, read in the displacement from `x`. -/
theorem flowOfLipschitz_eq_add_of_isIntegralCurveOn (hv : LipschitzWith K v) {x : E} {s : Set ℝ}
    (hs : s.OrdConnected) (h0 : 0 ∈ s) {y : ℝ → E}
    (hy : IsIntegralCurveOn y (fun _ w ↦ v (x + w)) s) {t : ℝ} (ht : t ∈ s) :
    flowOfLipschitz v hv t (x + y 0) = x + y t :=
  (eq_flowOfLipschitz_of_isIntegralCurveOn hv (γ := fun t ↦ x + y t)
    (fun τ hτ ↦ (hy τ hτ).const_add x) (hs.uIcc_subset h0 ht)).symm

/-- **The rest points of the flow are the zeros of the vector field.** -/
theorem forall_flowOfLipschitz_eq_self_iff (hv : LipschitzWith K v) (x : E) :
    (∀ t, flowOfLipschitz v hv t x = x) ↔ v x = 0 := by
  refine ⟨fun h ↦ ?_, fun h t ↦ ?_⟩
  · have h1 : HasDerivAt (fun t ↦ flowOfLipschitz v hv t x)
        (v (flowOfLipschitz v hv 0 x)) 0 :=
      hasDerivAt_flowOfLipschitz hv x 0
    have h2 : HasDerivAt (fun t : ℝ ↦ flowOfLipschitz v hv t x) 0 0 :=
      (hasDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (.of_forall h)
    have h3 := h1.unique h2
    rwa [h 0] at h3
  · have hconst : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ x) (v ((fun _ : ℝ ↦ x) s)) s := fun s ↦ by
      simpa [h] using hasDerivAt_const s x
    simpa using (eq_flowOfLipschitz hv hconst t).symm

/-- **An orbit through a rest point is constant.** If the flow carries `x` at some time `s` to a
zero of the vector field, then the flow fixes `x` at every time. -/
theorem flowOfLipschitz_eq_self_of_vectorField_flow_eq_zero (hv : LipschitzWith K v) {x : E}
    {s : ℝ} (hs : v (flowOfLipschitz v hv s x) = 0) (t : ℝ) : flowOfLipschitz v hv t x = x := by
  have hrest := (forall_flowOfLipschitz_eq_self_iff hv _).2 hs
  -- Flowing the rest point back for time `s` returns to `x`, so `x` is that rest point.
  have hx : flowOfLipschitz v hv s x = x := by
    have h := hrest (-s)
    rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at h
    exact h.symm
  calc flowOfLipschitz v hv t x = flowOfLipschitz v hv t (flowOfLipschitz v hv s x) := by rw [hx]
    _ = flowOfLipschitz v hv s x := hrest t
    _ = x := hx


/-- **Flows agree where the fields agree.** If the Lipschitz fields `v` and `w` coincide along the
orbit segment `{ψ_τ y | τ ∈ [[0, t]]}` of the flow `ψ` of `w`, then the flow of `v` sends `y` at
time `t` to the same point. -/
theorem flowOfLipschitz_apply_eq_of_eqOn {w : E → E} {K' : ℝ≥0} (hv : LipschitzWith K v)
    (hw : LipschitzWith K' w) {y : E} {t : ℝ}
    (h : ∀ τ ∈ uIcc 0 t, v (flowOfLipschitz w hw τ y) = w (flowOfLipschitz w hw τ y)) :
    flowOfLipschitz v hv t y = flowOfLipschitz w hw t y := by
  exact ((ContinuousLinearMap.id ℝ E).map_flowOfLipschitz_eq hw hv y t h).symm

/-- **Displacement bound.** If the vector field is bounded by `M`, the time-`t` map moves no point
by more than `M |t|`. -/
theorem norm_flowOfLipschitz_sub_le (hv : LipschitzWith K v) {M : ℝ} (hM : ∀ z, ‖v z‖ ≤ M)
    (t : ℝ) (x : E) : ‖flowOfLipschitz v hv t x - x‖ ≤ M * |t| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ flowOfLipschitz v hv s x)
    (fun s _ ↦ (hasDerivAt_flowOfLipschitz hv x s).hasDerivWithinAt) (fun s _ ↦ hM _)
    (mem_univ 0) (mem_univ t)
  simpa using h

/-- **Flow along a constant field.** If the vector field equals `c` along the segment
`{x + τ • c | τ ∈ [[0, t]]}`, then the time-`t` map sends `x` to `x + t • c`. -/
theorem flowOfLipschitz_apply_eq_add_smul (hv : LipschitzWith K v) {x c : E} {t : ℝ}
    (hc : ∀ τ ∈ uIcc 0 t, v (x + τ • c) = c) : flowOfLipschitz v hv t x = x + t • c := by
  have hγ : IsIntegralCurveOn (fun τ : ℝ ↦ x + τ • c) (fun _ y ↦ v y) (uIcc 0 t) :=
    fun τ hτ ↦ by
      simp only [hc τ hτ]
      exact (((hasDerivAt_id τ).smul_const c).const_add x).hasDerivWithinAt.congr_deriv (by simp)
  have h := eq_flowOfLipschitz_of_isIntegralCurveOn hv hγ le_rfl
  simp only [zero_smul, add_zero] at h
  exact h.symm

/-- **The time-`t` map of the flow of a `K`-Lipschitz vector field is `exp (K |t|)`-Lipschitz.** -/
theorem lipschitzWith_flowOfLipschitz (hv : LipschitzWith K v) (t : ℝ) :
    LipschitzWith (Real.exp (K * |t|)).toNNReal (flowOfLipschitz v hv t) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [flowOfLipschitz_apply, flowOfLipschitz_apply,
      Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
    exact ODE.dist_globalSolution_le v hv a b t

/-- **A bound on the derivative of the flow.** For a `K`-Lipschitz vector field, `fderiv` of the
time-`t` map of the flow has norm at most `exp (K |t|)`. The field need not be differentiable, so
this is a bound on Lean's `fderiv`, which is `0` where the time-`t` map is not differentiable; where
it is differentiable (e.g. for a `C¹` field), it bounds the genuine derivative. -/
theorem norm_fderiv_flowOfLipschitz_le (hv : LipschitzWith K v) (x : E) (t : ℝ) :
    ‖fderiv ℝ (flowOfLipschitz v hv t) x‖ ≤ Real.exp (K * |t|) := by
  simpa [Real.coe_toNNReal _ (Real.exp_pos _).le] using
    norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_flowOfLipschitz hv t) (x₀ := x)

/-- **The displacements of two orbits are close.** For a `K`-Lipschitz vector field, the
displacements `φₜ a - a` and `φₜ b - b` of the time-`t` map differ by at most
`(exp (K |t|) - 1) ‖a - b‖`. -/
theorem norm_flowOfLipschitz_sub_sub_le (hv : LipschitzWith K v) (t : ℝ) (a b : E) :
    ‖(flowOfLipschitz v hv t a - a) - (flowOfLipschitz v hv t b - b)‖ ≤
      (Real.exp (K * |t|) - 1) * ‖a - b‖ := by
  rw [mul_comm]
  -- The difference `f s` of the two displacements has derivative `v (φₛ a) - v (φₛ b)`, bounded by
  -- `K ‖f s‖ + K ‖a - b‖` since `φₛ a - φₛ b = f s + (a - b)`; then apply Grönwall from time `0`.
  set f : ℝ → E := fun s ↦ (flowOfLipschitz v hv s a - a) - (flowOfLipschitz v hv s b - b)
  have hbound (s : ℝ) : ‖v (flowOfLipschitz v hv s a) - v (flowOfLipschitz v hv s b)‖ ≤
      K * ‖f s‖ + K * ‖a - b‖ := by
    rw [← dist_eq_norm, ← mul_add]
    refine (hv.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [dist_eq_norm]
    exact (congrArg norm (by simp [f]; abel)).trans_le (norm_add_le (f s) (a - b))
  have h := norm_le_gronwallBound_of_norm_derivWithin_le (f := f) (t₀ := 0) (δ := 0)
    (a := min 0 t) (b := max 0 t) ⟨min_le_left _ _, le_max_left _ _⟩
    (fun s _ ↦ (((hasDerivAt_flowOfLipschitz hv a s).sub_const a).fun_sub
      ((hasDerivAt_flowOfLipschitz hv b s).sub_const b)).hasDerivWithinAt)
    (by simp [f]) (fun s _ ↦ hbound s) t ⟨min_le_right _ _, le_max_right _ _⟩
  refine (h.trans_eq (by rw [sub_zero])).trans_eq ?_
  by_cases hK : (K : ℝ) = 0
  · simp [hK, gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 hK, zero_mul, zero_add, mul_div_cancel_left₀ _ hK]

/-- **The time-`t` map of the flow is close to the identity.** For a `K`-Lipschitz vector field,
the displacement `x ↦ φₜ x - x` of the time-`t` map is `(exp (K |t|) - 1)`-Lipschitz. In
particular it tends to a constant map in the Lipschitz sense as `K |t| → 0`. -/
theorem lipschitzWith_flowOfLipschitz_sub_id (hv : LipschitzWith K v) (t : ℝ) :
    LipschitzWith (Real.exp (K * |t|) - 1).toNNReal (fun x ↦ flowOfLipschitz v hv t x - x) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 (Real.one_le_exp (by positivity))), dist_eq_norm,
      dist_eq_norm]
    exact norm_flowOfLipschitz_sub_sub_le hv t a b

/-- **The derivative of the time-`t` map is close to the identity.** For a `K`-Lipschitz vector
field, wherever the time-`t` map of the flow is differentiable (everywhere for a `C¹` field), its
derivative differs from the identity by at most `exp (K |t|) - 1` in operator norm. -/
theorem norm_fderiv_flowOfLipschitz_sub_id_le (hv : LipschitzWith K v) {x : E} {t : ℝ}
    (hx : DifferentiableAt ℝ (flowOfLipschitz v hv t) x) :
    ‖fderiv ℝ (flowOfLipschitz v hv t) x - ContinuousLinearMap.id ℝ E‖ ≤
      Real.exp (K * |t|) - 1 := by
  have h := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_flowOfLipschitz_sub_id hv t) (x₀ := x)
  have hd : HasFDerivAt (fun y ↦ flowOfLipschitz v hv t y - y)
      (fderiv ℝ (flowOfLipschitz v hv t) x - ContinuousLinearMap.id ℝ E) x :=
    hx.hasFDerivAt.sub (hasFDerivAt_id x)
  rwa [hd.fderiv, Real.coe_toNNReal _ (sub_nonneg.2 (Real.one_le_exp (by positivity)))] at h

/-- **The integral equation of the flow**: `φₜ y = y + ∫₀ᵗ v (φ_τ y) dτ`. -/
theorem flowOfLipschitz_eq_add_integral (hv : LipschitzWith K v) (y : E) (t : ℝ) :
    flowOfLipschitz v hv t y = y + ∫ τ in (0 : ℝ)..t, v (flowOfLipschitz v hv τ y) := by
  simpa only [flowOfLipschitz_apply] using ODE.globalSolution_eq_integral v hv y t

/-- **First-order expansion of the flow.** For a Lipschitz vector field `v`,
`φₜ y = y + t • v y + O(t²)` as `t → 0`; no smoothness of `v` is needed, since the velocity
`v (φₜ y)` of the orbit is Lipschitz in `t` near `0`. -/
theorem flowOfLipschitz_sub_sub_smul_isBigO (hv : LipschitzWith K v) (y : E) :
    (fun t ↦ flowOfLipschitz v hv t y - y - t • v y) =O[𝓝 0] fun t ↦ t ^ 2 := by
  have hd := hasDerivAt_flowOfLipschitz hv y
  have hw' : (fun t ↦ v (flowOfLipschitz v hv t y) - v (flowOfLipschitz v hv 0 y)) =O[𝓝 0]
      fun t ↦ t - 0 :=
    (isBigO_of_le' (c := K) (𝓝 0) fun t ↦ by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hv.dist_le_mul _ _).trans (hd 0).isBigO_sub
  simpa using isBigO_add_sub_sub_smul_sq (Eventually.of_forall hd) hw'

end TauCeti
