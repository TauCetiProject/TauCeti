/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Locality
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Hitting times of transverse sections

Let `v` be a `C^n` vector field (`n ≥ 1`) on a boundaryless manifold `M` modelled on a Banach
space, and suppose the flow carries `p` to `q = flowOf v T p` at time `T`. A local transverse
section through `q` is described by a function `g : M → ℝ`, `C^n` near `q`, whose derivative along
the field does not vanish at `q`: `dg_q (v q) ≠ 0`. Nearby points `z` reach the level `{g = g q}`
at a time close to `T`, and this time depends `C^n` on `z`.

`TauCeti.flowHittingTime v g T p` is this **hitting-time branch**. It is the implicit function of
the equation `g (flowOf v t z) = g q` in the unknown `t`, read in the extended chart at `p`; the
implicit function theorem applies because the derivative of the left side in `t` at `(T, p)` is
`dg_q (v q)` (`TauCeti.hasDerivAt_comp_flowOf`). It has the value `T` at `p`
(`TauCeti.flowHittingTime_self`), is `C^n` at `p` (`TauCeti.contMDiffAt_flowHittingTime`), and the
flow at time `flowHittingTime v g T p z` carries every `z` near `p` into the level
(`TauCeti.eventually_flowHittingTime`). Near `(T, p)` it is the only solution of the equation
(`TauCeti.eventually_eq_flowHittingTime_iff`), so any other hitting time continuous at `p` with
the value `T` agrees with it near `p` (`TauCeti.eventuallyEq_flowHittingTime`). The induced
transition `TauCeti.flowTransition v g T p`, which sends `z` to
`flowOf v (flowHittingTime v g T p z) z`, maps a neighbourhood of `p` to the level of `g` through
`q` and is `C^n` at `p` (`TauCeti.contMDiffAt_flowTransition`).

Outside the `C¹` transverse hitting hypotheses the chosen time is constant
(`TauCeti.flowHittingTime_eq_const_or_transverse`). The time is always `C¹` at the base
point. At higher orders only the regularity of the field and level function is needed. The
constant time need not take nearby points into the level. For the transition itself, regularity
also requires the flow to be defined at the base time and point.

These are the local hitting times and transition maps between transverse sections of a periodic
orbit: restricting `z` to a section through `p` gives the transition map between the sections,
and taking `q = p` and `T` a period gives a local return branch near `T`. This branch need not be
the Poincaré first return map: `T` may be a multiple of the primitive period, and earlier
intersections with the section are not excluded.

Hitting times and transitions depend only on the field near the trajectory segment from `p` to
`flowOf v T p`. If a `C¹` field `w` agrees with `v` on an open set containing it, the hitting times
and transitions agree near `p` (`TauCeti.flowHittingTime_eventuallyEq_of_eqOn`,
`TauCeti.flowTransition_eventuallyEq_of_eqOn`), since by `TauCeti.eventually_flowOf_eq_of_eqOn`
their flows agree near `(T, p)`.

## Main definitions

* `TauCeti.flowHittingTime v g T p`: the hitting time of the level of `g` through `flowOf v T p`,
  for points near `p` and times near `T`.
* `TauCeti.flowTransition v g T p`: the transition `z ↦ flowOf v (flowHittingTime v g T p z) z`
  to that level.

## Main results

* `TauCeti.contMDiffAt_flowHittingTime` gives `C^n` regularity of the chosen time.
  `TauCeti.contMDiffAt_one_flowHittingTime` gives `C¹` regularity unconditionally.
* `TauCeti.eventually_mem_flowDomain_flowHittingTime` gives nearby flow-domain membership
  even without a transverse hit.
* `TauCeti.eventually_flowHittingTime`: the flow at the hitting time lands in the level.
* `TauCeti.eventually_eq_flowHittingTime_iff`: local uniqueness of the hitting time.
* `TauCeti.eventuallyEq_flowHittingTime`: uniqueness of the germ of continuous hitting times.
* `TauCeti.flowTransition_eq_flowOf_or_transverse` reduces the transition to the fixed-time
  flow when the transverse hitting hypotheses fail.
* `TauCeti.contMDiffAt_flowTransition` gives `C^n` regularity of the transition.
  `TauCeti.contMDiffAt_one_flowTransition` allows arbitrary level functions.
* `TauCeti.flowHittingTime_eventuallyEq_of_eqOn`, `TauCeti.flowTransition_eventuallyEq_of_eqOn`:
  hitting times and transitions depend only on the field near the trajectory segment.

## References

* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §1
  (transversal sections and the Poincaré map).
* M. W. Hirsch, S. Smale, R. L. Devaney, *Differential Equations, Dynamical Systems, and an
  Introduction to Chaos*, 3rd ed., Academic Press 2013, Section 10.3.
-/

public section

noncomputable section

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {g : M → ℝ} {T : ℝ} {p : M}

/-- The hypotheses under which the hitting time is the implicit function: a `C¹` field, a flow
time `T` defined at `p`, and a `C¹` function whose derivative along the field at `flowOf v T p`
does not vanish. -/
private def HittingData (v : (x : M) → TangentSpace I x) (g : M → ℝ) (T : ℝ) (p : M) : Prop :=
  CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) ∧ (T, p) ∈ flowDomain v ∧
    ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v T p) ∧ mvfderiv I g (flowOf v T p) (v (flowOf v T p)) ≠ 0

/-- The equation of the hitting time read in the extended chart at `p`: the value of `g` after
flowing for time `u.2` from the point with coordinates `u.1`. -/
private def chartLevel (v : (x : M) → TangentSpace I x) (g : M → ℝ) (p : M) (u : E × ℝ) : ℝ :=
  g (flowOf v u.2 ((extChartAt I p).symm u.1))

omit [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
private theorem chartLevel_extChartAt {z : M} (hz : z ∈ (extChartAt I p).source) (t : ℝ) :
    chartLevel v g p (extChartAt I p z, t) = g (flowOf v t z) := by
  simp only [chartLevel, (extChartAt I p).left_inv hz]

omit [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
private theorem chartLevel_self (v : (x : M) → TangentSpace I x) (g : M → ℝ) (T : ℝ) (p : M) :
    chartLevel v g p (extChartAt I p p, T) = g (flowOf v T p) :=
  chartLevel_extChartAt (mem_extChartAt_source p) T

/-- The equation of the hitting time is `C^n` in chart coordinates and time. -/
private theorem contDiffAt_chartLevel {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hv : CMDiff n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hT : (T, p) ∈ flowDomain v)
    (hg : ContMDiffAt I 𝓘(ℝ) n g (flowOf v T p)) :
    ContDiffAt ℝ n (chartLevel v g p) (extChartAt I p p, T) := by
  rw [← contMDiffAt_iff_contDiffAt]
  have htarget : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
    mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I n (extChartAt I p).symm (extChartAt I p p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt htarget
  have hflow := contMDiffAt_flowOf_comp (z := (extChartAt I p p, T)) (τ := Prod.snd)
    (f := fun u ↦ (extChartAt I p).symm u.1) hn hv contDiffAt_snd.contMDiffAt
    (hsymm.comp_of_eq contDiffAt_fst.contMDiffAt rfl) (by simpa only [extChartAt_to_inv] using hT)
  exact hg.comp_of_eq hflow (by simp)

/-- The derivative of the equation of the hitting time in the time variable is the derivative of
`g` along the field. -/
private theorem fderiv_chartLevel_comp_inr (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hT : (T, p) ∈ flowDomain v) (hg : ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v T p)) :
    fderiv ℝ (chartLevel v g p) (extChartAt I p p, T) ∘L .inr ℝ E ℝ =
      (1 : ℝ →L[ℝ] ℝ).smulRight (mvfderiv I g (flowOf v T p) (v (flowOf v T p))) := by
  have hdiff : DifferentiableAt ℝ (chartLevel v g p) (extChartAt I p p, T) :=
    (contDiffAt_chartLevel le_rfl hv hT hg).differentiableAt one_ne_zero
  have h₁ := hdiff.hasFDerivAt.comp T (hasFDerivAt_prodMk_right (extChartAt I p p) T)
  have h₂ : HasDerivAt (fun t ↦ chartLevel v g p (extChartAt I p p, t))
      (mvfderiv I g (flowOf v T p) (v (flowOf v T p))) T := by
    simpa [chartLevel] using hasDerivAt_comp_flowOf hv hT (hg.mdifferentiableAt one_ne_zero)
  exact h₁.unique (hasDerivAt_iff_hasFDerivAt.mp h₂)

private theorem isInvertible_fderiv_chartLevel (h : HittingData v g T p) :
    (fderiv ℝ (chartLevel v g p) (extChartAt I p p, T) ∘L .inr ℝ E ℝ).IsInvertible := by
  rw [fderiv_chartLevel_comp_inr h.1 h.2.1 h.2.2.1]
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h.2.2.2), ?_⟩
  ext
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply,
    Units.val_mk0, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    one_mul, one_smul]

open Classical in
/-- **The hitting time of a transverse section.** Let `v` be a `C¹` vector field whose flow carries
`p` to `q = flowOf v T p`, and let `g` be `C¹` at `q` with `dg_q (v q) ≠ 0`, so that the level
`{g = g q}` is a local section through `q` transverse to `v`. Then `flowHittingTime v g T p z` is,
for `z` near `p`, the time near `T` at which the trajectory of `z` meets this level. It is the
implicit function of `g (flowOf v t z) = g q`, read in the extended chart at `p`.

Outside these hypotheses it is the constant `T`. -/
def flowHittingTime (v : (x : M) → TangentSpace I x) (g : M → ℝ) (T : ℝ) (p : M) : M → ℝ :=
  if h : HittingData v g T p then
    fun z ↦ (contDiffAt_chartLevel le_rfl h.1 h.2.1 h.2.2.1).implicitFunction one_ne_zero
      (isInvertible_fderiv_chartLevel h) (extChartAt I p z)
  else fun _ ↦ T

/-- Either the chosen time is constant or the field and level function satisfy the hypotheses
for a transverse hit at the endpoint. -/
theorem flowHittingTime_eq_const_or_transverse :
    flowHittingTime v g T p = (fun _ ↦ T) ∨
      CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) ∧ (T, p) ∈ flowDomain v ∧
        ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v T p) ∧
          mvfderiv I g (flowOf v T p) (v (flowOf v T p)) ≠ 0 := by
  by_cases h : HittingData v g T p
  · exact .inr h
  · exact .inl (by simp only [flowHittingTime, h, dite_false])

private theorem flowHittingTime_of_hittingData (h : HittingData v g T p) :
    flowHittingTime v g T p = fun z ↦
      (contDiffAt_chartLevel le_rfl h.1 h.2.1 h.2.2.1).implicitFunction one_ne_zero
        (isInvertible_fderiv_chartLevel h) (extChartAt I p z) := by
  simp only [flowHittingTime, h, dite_true]

/-- The hitting time of the section through `flowOf v T p` is `T` at `p`. -/
@[simp]
theorem flowHittingTime_self (v : (x : M) → TangentSpace I x) (g : M → ℝ) (T : ℝ) (p : M) :
    flowHittingTime v g T p p = T := by
  by_cases h : HittingData v g T p
  · rw [flowHittingTime_of_hittingData h]
    exact ContDiffAt.implicitFunction_apply_self (u := (extChartAt I p p, T)) _ _ _
  · simp [flowHittingTime, h]

/-- **The transition at the chosen time.** For a transverse hit, the transition carries
nearby points into the level of `g` through `flowOf v T p`. Outside the hitting hypotheses
it is the fixed-time map `flowOf v T`. -/
def flowTransition (v : (x : M) → TangentSpace I x) (g : M → ℝ) (T : ℝ) (p : M) (z : M) : M :=
  flowOf v (flowHittingTime v g T p z) z

theorem flowTransition_def (v : (x : M) → TangentSpace I x) (g : M → ℝ) (T : ℝ) (p : M) :
    flowTransition v g T p = fun z ↦ flowOf v (flowHittingTime v g T p z) z :=
  (rfl)

theorem flowTransition_apply (v : (x : M) → TangentSpace I x) (g : M → ℝ) (T : ℝ) (p z : M) :
    flowTransition v g T p z = flowOf v (flowHittingTime v g T p z) z :=
  (rfl)

/-- The transition to the section through `flowOf v T p` carries `p` to `flowOf v T p`. -/
@[simp]
theorem flowTransition_self (v : (x : M) → TangentSpace I x) (g : M → ℝ) (T : ℝ) (p : M) :
    flowTransition v g T p p = flowOf v T p := by
  rw [flowTransition_apply, flowHittingTime_self]

/-- A transition agrees with the fixed-time flow unless the endpoint is a transverse hit. -/
theorem flowTransition_eq_flowOf_or_transverse :
    flowTransition v g T p = flowOf v T ∨
      CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) ∧ (T, p) ∈ flowDomain v ∧
        ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v T p) ∧
          mvfderiv I g (flowOf v T p) (v (flowOf v T p)) ≠ 0 := by
  refine (flowHittingTime_eq_const_or_transverse (v := v) (g := g) (T := T)
    (p := p)).imp_left fun ht ↦ ?_
  rw [flowTransition_def, ht]

section Hypotheses

variable (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hT : (T, p) ∈ flowDomain v)
  (hg : ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v T p))
  (hgv : mvfderiv I g (flowOf v T p) (v (flowOf v T p)) ≠ 0)
include hv hT hg hgv

/-- **Local uniqueness of the hitting time.** Near `(T, p)`, the trajectory of `z` is in the level
of `g` through `flowOf v T p` at time `t` exactly when `t` is the hitting time of `z`. -/
theorem eventually_eq_flowHittingTime_iff :
    ∀ᶠ x in 𝓝 (T, p),
      g (flowOf v x.1 x.2) = g (flowOf v T p) ↔ x.1 = flowHittingTime v g T p x.2 := by
  have h : HittingData v g T p := ⟨hv, hT, hg, hgv⟩
  have hchart := (contDiffAt_chartLevel le_rfl hv hT hg).eventually_apply_eq_iff_implicitFunction
    one_ne_zero (isInvertible_fderiv_chartLevel h)
  have hchartAt : ContinuousAt (fun x : ℝ × M ↦ extChartAt I p x.2) (T, p) :=
    (continuousAt_extChartAt p).comp_of_eq continuousAt_snd rfl
  have hcont : ContinuousAt (fun x : ℝ × M ↦ (extChartAt I p x.2, x.1)) (T, p) :=
    hchartAt.prodMk continuousAt_fst
  filter_upwards [hcont.preimage_mem_nhds hchart,
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) p)] with x hx hsrc
  rw [mem_preimage] at hsrc
  rw [mem_preimage, mem_ofPred_eq, chartLevel_self, chartLevel_extChartAt hsrc] at hx
  rw [flowHittingTime_of_hittingData h, eq_comm (a := x.1)]
  exact hx

/-- **Uniqueness of the hitting time.** A function `τ`, continuous at `p` with `τ p = T`, whose
flow carries every point near `p` into the level of `g` through `flowOf v T p`, agrees with the
hitting time near `p`. -/
theorem eventuallyEq_flowHittingTime {τ : M → ℝ} (hτ : ContinuousAt τ p) (hτp : τ p = T)
    (hτg : ∀ᶠ z in 𝓝 p, g (flowOf v (τ z) z) = g (flowOf v T p)) :
    τ =ᶠ[𝓝 p] flowHittingTime v g T p := by
  have hcont : Tendsto (fun z ↦ (τ z, z)) (𝓝 p) (𝓝 (T, p)) := by
    simpa only [hτp, id_eq] using (hτ.prodMk continuousAt_id).tendsto
  filter_upwards [hcont.eventually (eventually_eq_flowHittingTime_iff hv hT hg hgv), hτg]
    with z hz hzg
  exact hz.1 hzg

end Hypotheses

section Smooth

variable {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
  (hv : CMDiff n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hT : (T, p) ∈ flowDomain v)
  (hg : ContMDiffAt I 𝓘(ℝ) n g (flowOf v T p))
include hn hv hg

/-- **The chosen time is `C^n`.** For a `C^n` field and a level function `C^n` at the base
endpoint, the chosen time is `C^n` at `p`. Outside the transverse hitting hypotheses it is
constant, including when `(T, p)` is outside the flow domain. -/
theorem contMDiffAt_flowHittingTime : ContMDiffAt I 𝓘(ℝ) n (flowHittingTime v g T p) p := by
  rcases flowHittingTime_eq_const_or_transverse (v := v) (g := g) (T := T) (p := p) with
    h | ⟨hv₁, hT, hg₁, hgv⟩
  · rw [h]
    exact contMDiffAt_const
  have hchart := contDiffAt_chartLevel hn hv hT hg
  have hn0 : ((n : ℕ∞) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  have hinv := isInvertible_fderiv_chartLevel ⟨hv₁, hT, hg₁, hgv⟩
  -- The `C^n` implicit function of the same equation is a hitting time continuous at `p`, so it
  -- agrees with `flowHittingTime` near `p`.
  set τ : M → ℝ := fun z ↦ hchart.implicitFunction hn0 hinv (extChartAt I p z)
  have hτ : ContMDiffAt I 𝓘(ℝ) n τ p :=
    (hchart.contDiffAt_implicitFunction hn0 hinv).contMDiffAt.comp p contMDiffAt_extChartAt
  refine hτ.congr_of_eventuallyEq (eventuallyEq_flowHittingTime hv₁ hT hg₁ hgv hτ.continuousAt
    (hchart.implicitFunction_apply_self (u := (extChartAt I p p, T)) hn0 hinv) ?_).symm
  filter_upwards [(continuousAt_extChartAt p).preimage_mem_nhds
      (hchart.eventually_apply_implicitFunction hn0 hinv),
    extChartAt_source_mem_nhds (I := I) p] with z hzlevel hsrc
  rwa [mem_preimage, mem_ofPred_eq, chartLevel_self, chartLevel_extChartAt hsrc] at hzlevel

include hT in
/-- **The transition is `C^n`.** Flowing each point near `p` for its chosen time is a `C^n` map
at `p`, with value `flowOf v T p` there. This includes the constant-time case. -/
theorem contMDiffAt_flowTransition : ContMDiffAt I I n (flowTransition v g T p) p := by
  rw [flowTransition_def]
  exact contMDiffAt_flowOf_comp hn hv (contMDiffAt_flowHittingTime hn hv hg)
    contMDiffAt_id (by simpa using hT)

end Smooth

section Continuous

/-- The chosen time is always `C¹` at `p`: either it is constant or its defining data have
the necessary regularity. -/
theorem contMDiffAt_one_flowHittingTime : ContMDiffAt I 𝓘(ℝ) 1 (flowHittingTime v g T p) p := by
  rcases flowHittingTime_eq_const_or_transverse (v := v) (g := g) (T := T) (p := p) with
    h | ⟨hv, _, hg, _⟩
  · rw [h]
    exact contMDiffAt_const
  · exact contMDiffAt_flowHittingTime le_rfl hv hg

/-- The chosen time is continuous at `p`, including when the transverse hit is undefined. -/
theorem continuousAt_flowHittingTime : ContinuousAt (flowHittingTime v g T p) p :=
  contMDiffAt_one_flowHittingTime.continuousAt

/-- The chosen time is differentiable at `p`, including the constant branch. -/
theorem mdifferentiableAt_flowHittingTime :
    MDifferentiableAt I 𝓘(ℝ) (flowHittingTime v g T p) p :=
  contMDiffAt_one_flowHittingTime.mdifferentiableAt one_ne_zero

/-- Pairing the hitting time with the base point tends to `(T, p)` at `p`. -/
theorem tendsto_flowHittingTime_prodMk :
    Tendsto (fun z ↦ (flowHittingTime v g T p z, z)) (𝓝 p) (𝓝 (T, p)) := by
  simpa only [flowHittingTime_self, id_eq] using
    ((continuousAt_flowHittingTime (I := I) (v := v) (g := g)).prodMk continuousAt_id).tendsto

variable (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hT : (T, p) ∈ flowDomain v)
include hv hT

/-- For a `C¹` field, the flow is defined at the chosen time for every nearby initial point
provided it is defined at `(T, p)`. -/
theorem eventually_mem_flowDomain_flowHittingTime :
    ∀ᶠ z in 𝓝 p, (flowHittingTime v g T p z, z) ∈ flowDomain v :=
  (tendsto_flowHittingTime_prodMk (g := g)).eventually ((isOpen_flowDomain hv).mem_nhds hT)

/-- The transition of a `C¹` field is `C¹` at `p` whenever the base flow is defined, regardless
of the level function. -/
theorem contMDiffAt_one_flowTransition : ContMDiffAt I I 1 (flowTransition v g T p) p := by
  rw [flowTransition_def]
  exact contMDiffAt_flowOf_comp le_rfl hv contMDiffAt_one_flowHittingTime
    contMDiffAt_id (by simpa using hT)

/-- The transition of a `C¹` field is continuous at `p`. -/
theorem continuousAt_flowTransition : ContinuousAt (flowTransition v g T p) p :=
  (contMDiffAt_one_flowTransition hv hT).continuousAt

/-- The transition of a `C¹` field is differentiable at `p`. -/
theorem mdifferentiableAt_flowTransition : MDifferentiableAt I I (flowTransition v g T p) p :=
  (contMDiffAt_one_flowTransition hv hT).mdifferentiableAt one_ne_zero

/-- **The flow at the hitting time lands in the section.** If the level at the base endpoint
is transverse to the field, the flow at the chosen time of every nearby point is defined and
lands in that level. -/
theorem eventually_flowHittingTime (hg : ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v T p))
    (hgv : mvfderiv I g (flowOf v T p) (v (flowOf v T p)) ≠ 0) :
    ∀ᶠ z in 𝓝 p, (flowHittingTime v g T p z, z) ∈ flowDomain v ∧
      g (flowOf v (flowHittingTime v g T p z) z) = g (flowOf v T p) := by
  have hτ := tendsto_flowHittingTime_prodMk (v := v) (g := g) (T := T) (p := p)
  filter_upwards [eventually_mem_flowDomain_flowHittingTime (g := g) hv hT,
    hτ.eventually (eventually_eq_flowHittingTime_iff hv hT hg hgv)] with z hz hz'
  exact ⟨hz, hz'.2 rfl⟩

end Continuous

section Locality

variable {w : (x : M) → TangentSpace I x} {U : Set M}
  (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hw : CMDiff 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M))) (hU : IsOpen U) (hvw : EqOn w v U)
  (hT : (T, p) ∈ flowDomain v) (hTU : MapsTo (fun s ↦ flowOf v s p) (uIcc 0 T) U)
include hv hw hU hvw hT hTU

/-- **Hitting times depend only on the field near the trajectory.** If `C¹` fields `w` and `v`
agree on an open set containing the trajectory of `p` under `v` from time `0` to time `T`, then
the hitting times agree near `p` for every level function, including the constant-time fallback. -/
theorem flowHittingTime_eventuallyEq_of_eqOn :
    flowHittingTime w g T p =ᶠ[𝓝 p] flowHittingTime v g T p := by
  have hflow := eventually_flowOf_eq_of_eqOn hv hU hvw hT hTU
  obtain ⟨hTw, hpw⟩ := hflow.self_of_nhds
  have hwq : w (flowOf v T p) = v (flowOf v T p) := hvw (hTU right_mem_uIcc)
  by_cases h : ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v T p) ∧
      mvfderiv I g (flowOf v T p) (v (flowOf v T p)) ≠ 0
  case neg =>
    have ht := (flowHittingTime_eq_const_or_transverse (v := v) (g := g) (T := T)
      (p := p)).resolve_right fun hv ↦ h hv.2.2
    have ht' := (flowHittingTime_eq_const_or_transverse (v := w) (g := g) (T := T)
      (p := p)).resolve_right fun hw ↦ h (by rw [hpw, hwq] at hw; exact hw.2.2)
    exact EventuallyEq.of_eq (ht'.trans ht.symm)
  obtain ⟨hg, hgv⟩ := h
  refine (eventuallyEq_flowHittingTime hw hTw (by rwa [hpw]) (by rwa [hpw, hwq])
    continuousAt_flowHittingTime (flowHittingTime_self ..) ?_).symm
  filter_upwards [eventually_flowHittingTime hv hT hg hgv,
    (tendsto_flowHittingTime_prodMk (I := I) (v := v) (g := g)).eventually hflow] with z hz hzw
  rw [hzw.2, hz.2, hpw]

/-- **Transitions depend only on the field near the trajectory.** If `C¹` fields `w` and `v`
agree on an open set containing the trajectory of `p` under `v` from time `0` to time `T`, then
the transitions agree near `p` for every level function. -/
theorem flowTransition_eventuallyEq_of_eqOn :
    flowTransition w g T p =ᶠ[𝓝 p] flowTransition v g T p := by
  filter_upwards [flowHittingTime_eventuallyEq_of_eqOn (g := g) hv hw hU hvw hT hTU,
    (tendsto_flowHittingTime_prodMk (I := I) (v := v) (g := g)).eventually
      (eventually_flowOf_eq_of_eqOn hv hU hvw hT hTU)] with z hz hzw
  rw [flowTransition_apply, flowTransition_apply, hz]
  exact hzw.2

end Locality

end TauCeti
