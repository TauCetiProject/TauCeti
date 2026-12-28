/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.HittingTime
import TauCeti.Geometry.Manifold.MFDeriv.Slice

/-!
# Transitions between transverse sections and conjugacy of return germs

Let `v` be a `C¹` vector field on a boundaryless Banach manifold. A local transverse
section through a point `q` is a level of a function `g`, `C¹` at `q`, with `dg_q (v q) ≠ 0`. If the
flow carries `p` to `q` at time `T`, the transition `TauCeti.flowTransition v g T p` flows each
point near `p` for its hitting time `TauCeti.flowHittingTime v g T p` into the section through `q`.

This file proves that these germs compose as the flow does. Hitting times add along a trajectory
(`TauCeti.flowHittingTime_add_flowHittingTime_eventuallyEq`): flowing from near `p` to the section
through `q` and then on to a section through `r = flowOf v T' q` is the transition from `p` to the
section through `r` at time `T + T'` (`TauCeti.flowTransition_comp_eventuallyEq`). The time-`0`
transition to the section through `p` fixes nearby points in that section
(`TauCeti.eventually_flowTransition_zero`), so the transition from the section through `p` to the
section through `q` is invertible on these sections, with inverse the reverse transition at time
`-T` (`TauCeti.eventually_flowTransition_neg_flowTransition`,
`TauCeti.eventually_flowTransition_flowTransition_neg`). A transition is also constant along the
base trajectory for sufficiently small times from the base point
(`TauCeti.eventually_flowTransition_flowOf`). All these identities are local, on germs at the
indicated points.

For any level function, the transition differential is the fixed-time differential plus
a multiple of the velocity at the endpoint. For a transverse target section, the transition
kills the initial velocity to first order and its differential lands in the tangent space
of the section. In particular, at time zero it projects onto this tangent space along the
velocity. The reverse differential is a left inverse on the tangent space of a transverse
source section even when the intermediate level is arbitrary.

If moreover `p` returns to itself at time `T₀`, then `flowTransition v g T₀ p` is a local return
branch of the section through `p`, and likewise at `q`. The transition `h` from the section through
`p` to that through `q` conjugates these return germs: `h ∘ P_p = P_q ∘ h` near `p`
(`TauCeti.flowTransition_semiconj_eventuallyEq`), so `P_q = h ∘ P_p ∘ h⁻¹` on the section through
`q` (`TauCeti.flowTransition_eventuallyEq_comp`). For `k ≠ 0` the `k`-fold iterate of the branch at
time `T₀` is the return branch at time `k * T₀` (`TauCeti.flowTransition_iterate_eventuallyEq`), and
`h` conjugates every iterate (`TauCeti.flowTransition_comp_iterate_eventuallyEq`). Hence
the return germs of a periodic orbit at different sections and base points are locally conjugate,
so their derivatives on the tangent spaces of the sections are conjugate.

The composition law also covers arbitrary intermediate levels. In general, only the
final section must be transverse. If the second leg returns to the intermediate point and
both legs use the same level function, even this assumption drops
(`TauCeti.flowTransition_comp_eventuallyEq_of_flowOf_eq`). In particular the positive-iterate
law holds for arbitrary levels. For a transverse final section at `q`, the reverse transition
`k` gives the factorization `P_q = h ∘ P_p ∘ k` on a neighbourhood of `q` even when `k` and
`P_p` use different level functions at `p`.

None of these statements assumes that `T₀` is the least period or that the return branch is the
first return to the section.

A variation `w` of `v` supported in a flow box around an arc of the trajectory from `p` to
`q = flowOf w T₁ p` changes a transition only across that box: if `w = v` on an open set
containing the trajectory of `v` from `q` onwards, so in particular near `q`, the transition of
`w` at time `T₁ + T₂` is the transition of `w` across the box followed by the unchanged transition
of `v` from the section through `q` (`TauCeti.flowTransition_eventuallyEq_comp_of_eqOn`), and its
derivative factors accordingly (`TauCeti.mfderiv_flowTransition_eq_comp_of_eqOn`). For a closed
orbit of `v` through `p` and a variation `w` agreeing with `v` along the orbit (so that
`q = flowOf v T₁ p`), that trajectory returns to `p`, so the box lies around an interior arc of
the orbit from `p` to `q`, and `w = v` near `p`, near `q` and near the arc from `q` back to `p`.
This is how the return map of a closed orbit is modified by flow-box variations in the proof of
the Kupka–Smale theorem.

## Main results

* `TauCeti.flowHittingTime_add_flowHittingTime_eventuallyEq`: hitting times add.
* `TauCeti.flowTransition_comp_eventuallyEq`: transitions compose.
* `TauCeti.eventually_flowTransition_flowOf`: a transition is constant along the trajectory
  through its base point for sufficiently small flow times if the target level is transverse.
* `TauCeti.mfderiv_flowTransition_apply`: the derivative of a transition in terms of the hitting
  time and the flow.
* `TauCeti.ker_mfderiv_flowTransition_le_span`: for any target level the derivative can kill
  only multiples of the field. Thus `TauCeti.mfderiv_flowTransition_injOn` needs only a
  nonvanishing directional derivative of the source level.
* `TauCeti.mfderiv_flowTransition_apply_eq_zero`, `TauCeti.mvfderiv_comp_mfderiv_flowTransition`:
  the derivative of a transition to a transverse section kills the velocity and takes values in
  the tangent space of the section.
* `TauCeti.mfderiv_flowTransition_comp`: derivatives of transitions compose.
* `TauCeti.mfderiv_flowTransition_zero_apply` gives the projection onto the tangent space of a
  transverse section along the field, and the identity when the denominator vanishes.
* `TauCeti.mfderiv_flowTransition_neg_apply_mfderiv_flowTransition`: on the tangent space of the
  source section, the derivative of the reverse transition is a left inverse.
* `TauCeti.eventually_flowTransition_neg_flowTransition`,
  `TauCeti.eventually_flowTransition_flowTransition_neg`: the reverse transition is the inverse of
  the transition between two sections.
* `TauCeti.flowTransition_semiconj_eventuallyEq`, `TauCeti.flowTransition_eventuallyEq_comp`:
  transitions intertwine return germs and give a conjugacy between transverse sections.
* `TauCeti.flowTransition_iterate_eventuallyEq`,
  `TauCeti.eventually_flowTransition_iterate_eq`,
  `TauCeti.flowTransition_comp_iterate_eventuallyEq`: iterates of return germs.
* `TauCeti.flowTransition_eventuallyEq_comp_of_eqOn`,
  `TauCeti.mfderiv_flowTransition_eq_comp_of_eqOn`: a transition of `w` whose last leg runs
  where `w = v` factors through the transition of `v` along that leg.

## References

* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §1
  (the Poincaré maps of a closed orbit at different sections are conjugate), §§3–4 (local
  perturbations of closed orbits in the proof of the Kupka–Smale theorem).
-/

public section

noncomputable section

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {g g' : M → ℝ} {T T' T₀ : ℝ} {p q r : M}

variable (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))

section Composition

variable (hT : (T, p) ∈ flowDomain v) (hq : flowOf v T p = q)
  (hT' : (T', q) ∈ flowDomain v) (hr : flowOf v T' q = r)
  (hg' : ContMDiffAt I 𝓘(ℝ) 1 g' r) (hg'v : mvfderiv I g' r (v r) ≠ 0)
include hv hT hq hT' hr hg' hg'v

/-- **Hitting times add along a trajectory.** If the flow carries `p` to `q` at time `T` and `q` to
`r` at time `T'`, then for `z` near `p`, the chosen time for an arbitrary level at `q` plus the
hitting time from there of a section through `r` is the hitting time of the section through `r`
at time `T + T'`. -/
theorem flowHittingTime_add_flowHittingTime_eventuallyEq :
    (fun z ↦ flowHittingTime v g T p z + flowHittingTime v g' T' q (flowTransition v g T p z))
      =ᶠ[𝓝 p] flowHittingTime v g' (T + T') p := by
  subst hq hr
  obtain ⟨hTT', hflow⟩ := flowOf_add hv hT hT'
  have hh := continuousAt_flowTransition (g := g) hv hT
  have hcont : ContinuousAt
      (fun z ↦ flowHittingTime v g T p z +
        flowHittingTime v g' T' (flowOf v T p) (flowTransition v g T p z)) p :=
    continuousAt_flowHittingTime.add
      (continuousAt_flowHittingTime.comp_of_eq hh (flowTransition_self ..))
  have hh' : Tendsto (flowTransition v g T p) (𝓝 p) (𝓝 (flowOf v T p)) := by
    simpa only [flowTransition_self] using hh.tendsto
  refine eventuallyEq_flowHittingTime hv hTT' (hflow ▸ hg') (hflow ▸ hg'v) hcont
    (by simp) ?_
  filter_upwards [eventually_mem_flowDomain_flowHittingTime (g := g) hv hT,
    hh'.eventually (eventually_flowHittingTime hv hT' hg' hg'v)] with z hz hz'
  rw [flowTransition_apply] at hz' ⊢
  rw [← (flowOf_add hv hz hz'.1).2, hz'.2, hflow]

/-- **Transitions compose.** If the flow carries `p` to `q` at time `T` and `q` to `r` at time
`T'`, then the transition from near `p` for any level at `q`, followed by the transition from
near `q` to a transverse section through `r`, agrees locally with the direct transition at time
`T + T'`. -/
theorem flowTransition_comp_eventuallyEq :
    flowTransition v g' T' q ∘ flowTransition v g T p =ᶠ[𝓝 p] flowTransition v g' (T + T') p := by
  have hh' := (continuousAt_flowTransition (g := g) hv hT).tendsto
  rw [flowTransition_self, hq] at hh'
  filter_upwards [
    flowHittingTime_add_flowHittingTime_eventuallyEq (g := g) hv hT hq hT' hr hg' hg'v,
    eventually_mem_flowDomain_flowHittingTime (g := g) hv hT,
    hh'.eventually (eventually_flowHittingTime hv hT' (by rwa [hr]) (by rwa [hr]))]
    with z hadd hz hz'
  rw [comp_apply, flowTransition_apply v g' T' q, flowTransition_apply v g' (T + T') p, ← hadd]
  rw [flowTransition_apply v g T p] at hz' ⊢
  exact (flowOf_add hv hz hz'.1).2

end Composition

/-- At time zero the transition is the identity unless the field and level are `C¹` and
transverse at the base point. -/
theorem flowTransition_zero_eq_id_or_transverse :
    flowTransition v g 0 p = id ∨
      CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) ∧
        ContMDiffAt I 𝓘(ℝ) 1 g p ∧ mvfderiv I g p (v p) ≠ 0 := by
  rcases flowTransition_eq_flowOf_or_transverse (v := v) (g := g) (T := 0) (p := p) with
    h | ⟨hv, _, hg, hgv⟩
  · left
    funext z
    rw [h, flowOf_zero, id_eq]
  · rw [flowOf_zero] at hg hgv
    exact .inr ⟨hv, hg, hgv⟩

/-- The time-zero transition fixes nearby points on the base level. In the constant-time
case it fixes every point, even without differentiability or transversality. -/
theorem eventually_flowTransition_zero :
    ∀ᶠ z in 𝓝 p, g z = g p → flowTransition v g 0 p z = z := by
  rcases flowTransition_zero_eq_id_or_transverse (v := v) (g := g) (p := p) with
    h | ⟨hv, hg, hgv⟩
  · exact Eventually.of_forall fun z _ ↦ congrFun h z
  have huniq := eventually_eq_flowHittingTime_iff (g := g) hv (mem_flowDomain_zero (hv p))
    (by rwa [flowOf_zero]) (by rwa [flowOf_zero])
  have hpair : Tendsto (fun z : M ↦ ((0 : ℝ), z)) (𝓝 p) (𝓝 (0, p)) :=
    (continuous_const.prodMk continuous_id).tendsto p
  filter_upwards [hpair.eventually huniq] with z hz hzg
  have htime : 0 = flowHittingTime v g 0 p z := hz.1 (by rw [flowOf_zero, flowOf_zero, hzg])
  rw [flowTransition_apply, ← htime, flowOf_zero]

include hv

/-- When the second leg is a return to the intermediate point `q` and both transitions
use the same level function, composition holds without transversality. All three times
are then selected using the same endpoint data. -/
theorem flowTransition_comp_eventuallyEq_of_flowOf_eq (hT : (T, p) ∈ flowDomain v)
    (hq : flowOf v T p = q) (hT' : (T', q) ∈ flowDomain v) (hr : flowOf v T' q = q) :
    flowTransition v g T' q ∘ flowTransition v g T p =ᶠ[𝓝 p] flowTransition v g (T + T') p := by
  by_cases h : ContMDiffAt I 𝓘(ℝ) 1 g q ∧ mvfderiv I g q (v q) ≠ 0
  · exact flowTransition_comp_eventuallyEq hv hT hq hT' hr h.1 h.2
  have hconst {t : ℝ} {x : M} (hx : flowOf v t x = q) :
      flowTransition v g t x = flowOf v t := by
    have hc := (flowTransition_eq_flowOf_or_transverse (v := v) (g := g) (T := t) (p := x))
    rw [hx] at hc
    exact hc.resolve_right fun hd ↦ h hd.2.2
  have hsum : flowOf v (T + T') p = q := by
    subst hq
    exact (flowOf_add hv hT hT').2.symm.trans hr
  rw [hconst hq, hconst hr, hconst hsum]
  exact flowOf_comp_eventuallyEq hv hT hq hT'

/-- **Local constancy along a trajectory.** For `s` near `0`, the point
`flowOf v s p` is carried to `flowOf v T p` by the transition. -/
theorem eventually_flowTransition_flowOf (hT : (T, p) ∈ flowDomain v)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v T p))
    (hgv : mvfderiv I g (flowOf v T p) (v (flowOf v T p)) ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), flowTransition v g T p (flowOf v s p) = flowOf v T p := by
  have hγ : Tendsto (fun s ↦ flowOf v s p) (𝓝 0) (𝓝 p) := by
    simpa only [flowOf_zero v p] using
      (mdifferentiableAt_flowOf hv (mem_flowDomain_zero (hv p))).continuousAt.tendsto
  have hsub : Tendsto (fun s : ℝ ↦ T - s) (𝓝 0) (𝓝 T) := by
    simpa only [sub_zero, id_eq] using
      (tendsto_const_nhds (x := T)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hpair : Tendsto (fun s ↦ (T - s, flowOf v s p)) (𝓝 0) (𝓝 (T, p)) := hsub.prodMk_nhds hγ
  have hzero : Tendsto (fun s : ℝ ↦ (s, p)) (𝓝 0) (𝓝 (0, p)) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  filter_upwards [hpair.eventually ((isOpen_flowDomain hv).mem_nhds hT),
    hzero.eventually ((isOpen_flowDomain hv).mem_nhds (mem_flowDomain_zero (hv p))),
    hpair.eventually (eventually_eq_flowHittingTime_iff hv hT hg hgv)] with s hsT hs hiff
  have hflow : flowOf v (T - s) (flowOf v s p) = flowOf v T p := by
    rw [(flowOf_add hv hs hsT).2, add_sub_cancel]
  rw [flowTransition_apply, ← hiff.1 (by rw [hflow]), hflow]

section Inverse

variable (hT : (T, p) ∈ flowDomain v) (hq : flowOf v T p = q) (hg : ContMDiffAt I 𝓘(ℝ) 1 g p)
  (hgv : mvfderiv I g p (v p) ≠ 0) (hg' : ContMDiffAt I 𝓘(ℝ) 1 g' q)
  (hg'v : mvfderiv I g' q (v q) ≠ 0)
include hT hq

include hg hgv in
/-- **The reverse transition is a left inverse.** If the flow carries `p` to `q` at time `T`, the
transition for an arbitrary level at `q`, followed by the reverse
transition at time `-T` back to the section through `p`, is the identity on the section through
`p` near `p`. -/
theorem eventually_flowTransition_neg_flowTransition :
    ∀ᶠ z in 𝓝 p, g z = g p → flowTransition v g (-T) q (flowTransition v g' T p z) = z := by
  subst hq
  have hneg := neg_mem_flowDomain_flowOf hv hT
  have hback := flowOf_neg_flowOf hv hT
  have hcomp := flowTransition_comp_eventuallyEq (g := g') hv hT rfl hneg hback hg hgv
  rw [add_neg_cancel] at hcomp
  filter_upwards [hcomp, eventually_flowTransition_zero (v := v) (g := g) (p := p)]
    with z hz hz0 hzg
  exact hz.trans (hz0 hzg)

include hg' hg'v in
/-- **The reverse transition is a right inverse.** If the flow carries `p` to `q` at time `T`, the
reverse transition at time `-T` for any level function at `p`, followed by
the transition back to the section through `q`, is the identity on the section through `q`
near `q`. -/
theorem eventually_flowTransition_flowTransition_neg :
    ∀ᶠ w in 𝓝 q, g' w = g' q → flowTransition v g' T p (flowTransition v g (-T) q w) = w := by
  subst hq
  have hneg := neg_mem_flowDomain_flowOf hv hT
  have hback := flowOf_neg_flowOf hv hT
  simpa only [neg_neg] using
    eventually_flowTransition_neg_flowTransition (g' := g) hv hneg hback hg' hg'v

end Inverse

section Return

variable (hT : (T, p) ∈ flowDomain v) (hq : flowOf v T p = q) (hP : (T₀, p) ∈ flowDomain v)
  (hp : flowOf v T₀ p = p)
  (hg' : ContMDiffAt I 𝓘(ℝ) 1 g' q) (hg'v : mvfderiv I g' q (v q) ≠ 0)

include hP hp in
/-- **Iterates of a return germ.** If `p` returns to itself at time `T₀`, then for `k ≠ 0` the
`k`-fold iterate of the transition at time `T₀` agrees near `p` with the transition at time
`k * T₀` for the same level function, including the constant-time case. -/
theorem flowTransition_iterate_eventuallyEq {k : ℕ} (hk : k ≠ 0) :
    (flowTransition v g T₀ p)^[k] =ᶠ[𝓝 p] flowTransition v g (k * T₀) p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  clear hk
  induction k with
  | zero =>
    simp only [zero_add, iterate_one, Nat.cast_one, one_mul]
    rfl
  | succ k ih =>
    obtain ⟨hkP, hkp⟩ := flowOf_natCast_mul_of_flowOf_eq hv hP hp (k + 1)
    have hmul : ((k + 1 + 1 : ℕ) : ℝ) * T₀ = ((k + 1 : ℕ) : ℝ) * T₀ + T₀ := by
      push_cast
      ring
    rw [iterate_succ', hmul]
    exact (ih.fun_comp _).trans <|
      flowTransition_comp_eventuallyEq_of_flowOf_eq hv hkP hkp hP hp

include hP hp in
/-- On the base level the iterate formula holds even for `k = 0`, since the time-zero
transition fixes nearby points on that level. -/
theorem eventually_flowTransition_iterate_eq (k : ℕ) :
    ∀ᶠ z in 𝓝 p, g z = g p →
      (flowTransition v g T₀ p)^[k] z = flowTransition v g (k * T₀) p z := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Nat.cast_zero, zero_mul, iterate_zero, id_eq]
    filter_upwards [eventually_flowTransition_zero (v := v) (g := g) (p := p)] with z hz h
    exact (hz h).symm
  filter_upwards [flowTransition_iterate_eventuallyEq (g := g) hv hP hp hk] with z hz _
  exact hz

include hT hq hP hp hg' hg'v

/-- **Transitions intertwine return germs.** If the flow carries `p` to `q` at time `T` and `p`
returns to itself at time `T₀`, the transition `h` to a transverse section through `q` intertwines
the time-`T₀` transitions `P_p` and `P_q`, for any choice of level function at `p`:
`h ∘ P_p = P_q ∘ h` near `p`. -/
theorem flowTransition_semiconj_eventuallyEq :
    flowTransition v g' T p ∘ flowTransition v g T₀ p =ᶠ[𝓝 p]
      flowTransition v g' T₀ q ∘ flowTransition v g' T p := by
  obtain ⟨hQ, hq'⟩ := hq ▸ flowOf_flowOf_of_flowOf_eq hv hP hp
  refine (flowTransition_comp_eventuallyEq (g := g) hv hP hp hT hq hg' hg'v).trans ?_
  rw [add_comm]
  exact (flowTransition_comp_eventuallyEq (g := g') hv hT hq hQ hq' hg' hg'v).symm

/-- **Factorization of a return germ.** If the flow carries `p` to `q` at time `T` and `p` returns
to itself at time `T₀`, the return branch `P_q` to a transverse section at `q` factors on a whole
neighborhood of `q` as `h ∘ P_p ∘ k`. Here `h` is the transition to that section. The transition
`P_p` at time `T₀` and the reverse transition `k` can use independent level functions at `p`. -/
theorem flowTransition_eventuallyEq_comp {g₀ : M → ℝ} :
    flowTransition v g' T₀ q =ᶠ[𝓝 q]
      flowTransition v g' T p ∘ flowTransition v g T₀ p ∘ flowTransition v g₀ (-T) q := by
  have hback : flowOf v (-T) q = p := hq ▸ flowOf_neg_flowOf hv hT
  have hneg : (-T, q) ∈ flowDomain v := hq ▸ neg_mem_flowDomain_flowOf hv hT
  have hk := (continuousAt_flowTransition (g := g₀) hv hneg).tendsto
  rw [flowTransition_self, hback] at hk
  obtain ⟨hsum, he⟩ := flowOf_add hv hP (t := T) (by rwa [hp])
  have hsumq : flowOf v (T₀ + T) p = q := by rw [← he, hp, hq]
  have hmain := flowTransition_comp_eventuallyEq (g := g₀) hv hneg hback hsum hsumq hg' hg'v
  rw [neg_add_cancel_comm_assoc] at hmain
  exact ((flowTransition_comp_eventuallyEq (g := g) hv hP hp hT hq hg' hg'v).comp_tendsto
    hk |>.trans hmain).symm

/-- **Transitions intertwine iterates.** If the flow carries `p` to `q` at time
`T` and `p` returns to itself at time `T₀`, then for every `k` the transition `h` to a transverse
section through `q` satisfies `h ∘ P_p^[k] = P_q^[k] ∘ h` near `p`, where `P_p` and `P_q` are the
time-`T₀` transitions, with arbitrary level function at `p`. -/
theorem flowTransition_comp_iterate_eventuallyEq (k : ℕ) :
    flowTransition v g' T p ∘ (flowTransition v g T₀ p)^[k] =ᶠ[𝓝 p]
      (flowTransition v g' T₀ q)^[k] ∘ flowTransition v g' T p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh := (continuousAt_flowTransition (g := g) hv hP).tendsto
    rw [flowTransition_self, hp] at hh
    rw [iterate_succ, iterate_succ, ← comp_assoc]
    exact (ih.comp_tendsto hh).trans
      ((flowTransition_semiconj_eventuallyEq hv hT hq hP hp hg' hg'v).fun_comp _)

end Return

section Locality

variable {w : (x : M) → TangentSpace I x} {U : Set M} {T₁ T₂ : ℝ}
  (hw : CMDiff 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M))) (hU : IsOpen U) (hvw : EqOn w v U)
  (hT₁ : (T₁, p) ∈ flowDomain w) (hq : flowOf w T₁ p = q)
  (hT₂ : (T₂, q) ∈ flowDomain v) (hTU : MapsTo (fun s ↦ flowOf v s q) (uIcc 0 T₂) U)
  (hg : ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v T₂ q))
  (hgv : mvfderiv I g (flowOf v T₂ q) (v (flowOf v T₂ q)) ≠ 0)
include hw hU hvw hT₁ hq hT₂ hTU hg hgv

/-- **A transition whose last leg runs where the fields agree.** Let `v` and `w` be `C¹` fields.
Let `w` carry `p` to `q` at time `T₁` and agree with `v` on an open set containing the trajectory
of `q` under `v` from `0` to `T₂`. Then near `p` the transition of `w` at time `T₁ + T₂` to a
section through `flowOf v T₂ q` is the transition of `w` for any level at `q` followed by the
transition of `v` from there.

For a closed orbit of `v` through `p` with return time `T₁ + T₂`, and a variation `w` of `v`
agreeing with `v` on the orbit and supported in a flow box around an interior arc of the orbit
from `p` to `q`, disjoint from a neighbourhood of the arc from `q` back to `p` (so `w = v` near
`p` and near `q`), this expresses the return germ of `w` as the transition of `w` across the box
followed by the unchanged transition of `v` back to the section through `p`. -/
theorem flowTransition_eventuallyEq_comp_of_eqOn :
    flowTransition w g (T₁ + T₂) p =ᶠ[𝓝 p] flowTransition v g T₂ q ∘ flowTransition w g' T₁ p := by
  obtain ⟨hT₂w, hrw⟩ := hv.contMDiffOn.flowOf_eq_of_eqOn hU hvw hT₂ hTU
  have hwr : w (flowOf v T₂ q) = v (flowOf v T₂ q) := hvw (hTU right_mem_uIcc)
  have hh : Tendsto (flowTransition w g' T₁ p) (𝓝 p) (𝓝 q) := by
    simpa only [flowTransition_self, hq] using
      (continuousAt_flowTransition (g := g') hw hT₁).tendsto
  refine (flowTransition_comp_eventuallyEq (g := g') hw hT₁ hq hT₂w hrw (hrw ▸ hg)
    (by rwa [hwr]) |>.symm).trans ?_
  exact (flowTransition_eventuallyEq_of_eqOn hv hw hU hvw hT₂ hTU).comp_tendsto hh

/-- **The derivative of a transition whose last leg runs where the fields agree.** Under the
hypotheses of `TauCeti.flowTransition_eventuallyEq_comp_of_eqOn`, the derivative at `p` of the
transition of `w` at time `T₁ + T₂` is the derivative of the transition of `w` for any level
at `q` followed by the derivative at `q` of the transition of `v` from there. For a closed
orbit of `v` this computes the linearized return map of a flow-box variation `w`. -/
theorem mfderiv_flowTransition_eq_comp_of_eqOn :
    mfderiv I I (flowTransition w g (T₁ + T₂) p) p =
      mfderiv I I (flowTransition v g T₂ q) q ∘L mfderiv I I (flowTransition w g' T₁ p) p := by
  have hh := mdifferentiableAt_flowTransition (g := g') hw hT₁
  have hh' := mdifferentiableAt_flowTransition (g := g) hv hT₂
  have hcomp :=
    flowTransition_eventuallyEq_comp_of_eqOn (g' := g') hv hw hU hvw hT₁ hq hT₂ hTU hg hgv
  ext u
  -- The cast between the tangent spaces at the two equal values of the maps is the identity.
  exact (DFunLike.congr_fun hcomp.mfderiv_eq u).trans
    (mfderiv_comp_apply_of_eq p hh' hh (by rw [flowTransition_self, hq]) u)

end Locality

/-! ### Differentials of transitions -/

/-- **The derivative of a transition.** For any level function, including the constant-time
case, the transition `z ↦ flowOf v (τ z) z` has derivative
`w ↦ dτ_p w • v (flowOf v T p) + DΦ_T w` at `p`, where `Φ_T = flowOf v T`. -/
theorem mfderiv_flowTransition_apply (hT : (T, p) ∈ flowDomain v) (w : TangentSpace I p) :
    mfderiv I I (flowTransition v g T p) p w =
      mvfderiv I (flowHittingTime v g T p) p w • v (flowOf v T p) +
        mfderiv I I (flowOf v T) p w := by
  have h := mfderiv_flowOf_comp_prodMk_apply hv
    (mdifferentiableAt_flowHittingTime (v := v) (g := g) (T := T) (p := p))
    mdifferentiableAt_id (by simpa using hT) w
  rw [mfderiv_id, ContinuousLinearMap.id_apply, id_eq, flowHittingTime_self] at h
  rw [flowTransition_def]
  exact h

/-- The kernel of a transition derivative is contained in the velocity line, for an
arbitrary target level. The fixed-time flow has injective differential and carries the
initial velocity to the final one. -/
theorem ker_mfderiv_flowTransition_le_span (hT : (T, p) ∈ flowDomain v) :
    LinearMap.ker (mfderiv I I (flowTransition v g T p) p).toLinearMap ≤ ℝ ∙ v p := by
  intro w hw
  have h := (mfderiv_flowTransition_apply (g := g) hv hT w).symm.trans (LinearMap.mem_ker.mp hw)
  refine Submodule.mem_span_singleton.2 ⟨-mvfderiv I (flowHittingTime v g T p) p w,
    (bijective_mfderiv_flowOf hv hT).1 ?_⟩
  rw [map_smul, mfderiv_flowOf_apply_self hv hT, neg_smul]
  exact (eq_neg_of_add_eq_zero_right h).symm

/-- **The derivative of a transition is injective on the kernel of a transverse differential.**
Only the nonvanishing of `dg_p(v p)` matters for the source level function. The target
level function is arbitrary. -/
theorem mfderiv_flowTransition_injOn (hT : (T, p) ∈ flowDomain v)
    (hgv : mvfderiv I g p (v p) ≠ 0) :
    InjOn (mfderiv I I (flowTransition v g' T p) p) {w | mvfderiv I g p w = 0} :=
  LinearMap.disjoint_ker_iff_injOn.mp
    ((isCompl_ker_mvfderiv_span_singleton hgv).disjoint.mono_right
      (ker_mfderiv_flowTransition_le_span (g := g') hv hT))

section TransverseTarget

variable (hT : (T, p) ∈ flowDomain v) (hg : ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v T p))
  (hgv : mvfderiv I g (flowOf v T p) (v (flowOf v T p)) ≠ 0)
include hT hg hgv

/-- **The derivative of a transition kills the field.** The transition to a section through
`flowOf v T p` is constant along the trajectory through `p` for small times from `p`, so its
derivative at `p` vanishes on the field `v p`. -/
theorem mfderiv_flowTransition_apply_eq_zero :
    mfderiv I I (flowTransition v g T p) p (v p) = 0 := by
  have hconst : flowTransition v g T p ∘ (fun s ↦ flowOf v s p) =ᶠ[𝓝 0]
      fun _ ↦ flowOf v T p :=
    eventually_flowTransition_flowOf hv hT hg hgv
  -- The velocity of the trajectory at time `0` is `v p`.
  have hvel : mfderiv 𝓘(ℝ) I (fun s ↦ flowOf v s p) 0 (1 : ℝ) = v p :=
    (mfderiv_flowOf_trajectory_zero_apply hv p 1).trans (one_smul ℝ (v p))
  have h := mfderiv_mfderiv_apply_eq_zero_of_comp_eventuallyEq_const
    (J := 𝓘(ℝ)) (I := I) (K := I) hconst (1 : ℝ)
  rw [flowOf_zero] at h
  -- Rewrite the input vector, leaving the trajectory derivative based at `flowOf v 0 p`.
  -- Its target tangent space and the one at `p` both unfold to the model space `E`.
  rw [← hvel]
  exact h

/-- **The derivative of a transition lands in the tangent space of the section.** The transition
carries a neighbourhood of `p` into the level of `g` through `flowOf v T p`, so the derivative of
`g` vanishes on the range of the derivative of the transition. -/
theorem mvfderiv_comp_mfderiv_flowTransition :
    mvfderiv I g (flowOf v T p) ∘L mfderiv I I (flowTransition v g T p) p = 0 := by
  have hconst : g ∘ flowTransition v g T p =ᶠ[𝓝 p] fun _ ↦ g (flowOf v T p) := by
    filter_upwards [eventually_flowHittingTime hv hT hg hgv] with z hz
    rw [comp_apply, flowTransition_apply]
    exact hz.2
  ext w
  have h := mfderiv_mfderiv_apply_eq_zero_of_comp_eventuallyEq_const
    (J := I) (I := I) (K := 𝓘(ℝ)) hconst w
  rw [← flowTransition_self v g T p, ContinuousLinearMap.comp_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, h, map_zero, zero_apply]

end TransverseTarget

/-- The derivative of a transition to a section through `q` takes values in the tangent space
`ker dg_q` of the section. This is `TauCeti.mvfderiv_comp_mfderiv_flowTransition` with the target
point `q = flowOf v T p` given as a separate variable. -/
theorem mvfderiv_mfderiv_flowTransition_apply_eq_zero (hT : (T, p) ∈ flowDomain v)
    (hq : flowOf v T p = q) (hg : ContMDiffAt I 𝓘(ℝ) 1 g q) (hgv : mvfderiv I g q (v q) ≠ 0)
    (w : TangentSpace I p) : mvfderiv I g q (mfderiv I I (flowTransition v g T p) p w) = 0 := by
  subst hq
  -- The transition lands at `flowTransition v g T p p`, propositionally equal to
  -- `flowOf v T p`. Composition acts by application once both tangent spaces unfold to `E`.
  exact DFunLike.congr_fun (mvfderiv_comp_mfderiv_flowTransition hv hT hg hgv) w

/-- **Derivatives of transitions compose.** If the flow carries `p` to `q` at time `T` and `q` to
`r` at time `T'`, then the derivative at `p` of the transition for any level at `q`, followed
by the derivative at `q` of the transition to a section through `r`, is the derivative at `p` of
the transition to the section through `r` at time `T + T'`. -/
theorem mfderiv_flowTransition_comp (hT : (T, p) ∈ flowDomain v) (hq : flowOf v T p = q)
    (hT' : (T', q) ∈ flowDomain v) (hr : flowOf v T' q = r) (hg' : ContMDiffAt I 𝓘(ℝ) 1 g' r)
    (hg'v : mvfderiv I g' r (v r) ≠ 0) :
    mfderiv I I (flowTransition v g' T' q) q ∘L mfderiv I I (flowTransition v g T p) p =
      mfderiv I I (flowTransition v g' (T + T') p) p := by
  subst r
  -- Apply the two-field formula with both fields equal to `v` on the whole manifold.
  exact (mfderiv_flowTransition_eq_comp_of_eqOn (g' := g) hv hv isOpen_univ
    (eqOn_refl _ _) hT hq hT' (mapsTo_univ _ _) hg' hg'v).symm

/-- **Derivative of the time-zero transition.** For `C¹` data and `dg_p (v p) ≠ 0`, this is
the projection onto `ker dg_p` along `v p`. If the denominator vanishes, the time is constant
zero, the derivative is the identity and the formula holds by division by zero. -/
theorem mfderiv_flowTransition_zero_apply (hg : ContMDiffAt I 𝓘(ℝ) 1 g p)
    (w : TangentSpace I p) :
    mfderiv I I (flowTransition v g 0 p) p w =
      w - (mvfderiv I g p w / mvfderiv I g p (v p)) • v p := by
  by_cases hgv : mvfderiv I g p (v p) = 0
  · have hid := (flowTransition_zero_eq_id_or_transverse (v := v) (g := g) (p := p)).resolve_right
      fun h ↦ h.2.2 hgv
    rw [hid, mfderiv_id, ContinuousLinearMap.id_apply, hgv, div_zero, zero_smul, sub_zero]
  have h0 := mem_flowDomain_zero (hv p)
  -- The derivative of the hitting time is read as a real number, so that it can scale `v p`.
  have hπ := mfderiv_flowTransition_apply (g := g) hv h0 w
  rw [mfderiv_flowOf_zero_apply_eq_self, flowOf_zero, add_comm] at hπ
  have hker := mvfderiv_mfderiv_flowTransition_apply_eq_zero hv h0 (flowOf_zero v p) hg hgv w
  rw [hπ, map_add, map_smul, smul_eq_mul] at hker
  have hτw : mvfderiv I (flowHittingTime v g 0 p) p w =
      -(mvfderiv I g p w / mvfderiv I g p (v p)) := by
    rw [← neg_div, eq_div_iff hgv]
    exact eq_neg_of_add_eq_zero_right hker
  rw [hπ, hτw, neg_smul, ← sub_eq_add_neg]

omit hv in
/-- The time-zero transition has identity derivative on the kernel of the level differential.
This includes the constant-time case. -/
theorem mfderiv_flowTransition_zero_apply_of_mvfderiv_eq_zero {w : TangentSpace I p}
    (hw : mvfderiv I g p w = 0) :
    mfderiv I I (flowTransition v g 0 p) p w = w := by
  rcases flowTransition_zero_eq_id_or_transverse (v := v) (g := g) (p := p) with
    h | ⟨hv, hg, _⟩
  · rw [h, mfderiv_id, ContinuousLinearMap.id_apply]
  · rw [mfderiv_flowTransition_zero_apply hv hg, hw, zero_div, zero_smul, sub_zero]

/-- **The derivative of the reverse transition is a left inverse on the section.** If the flow
carries `p` to `q` at time `T`, the derivative at `p` of the transition for an arbitrary level
at `q`, followed by the derivative at `q` of the reverse transition at time `-T` back to the section
`{g = g p}`, is the identity on the tangent space `ker dg_p` of that section. -/
theorem mfderiv_flowTransition_neg_apply_mfderiv_flowTransition
    (hT : (T, p) ∈ flowDomain v) (hq : flowOf v T p = q) (hg : ContMDiffAt I 𝓘(ℝ) 1 g p)
    (hgv : mvfderiv I g p (v p) ≠ 0) {w : TangentSpace I p}
    (hw : mvfderiv I g p w = 0) :
    mfderiv I I (flowTransition v g (-T) q) q (mfderiv I I (flowTransition v g' T p) p w) = w := by
  have hneg : (-T, q) ∈ flowDomain v := hq ▸ neg_mem_flowDomain_flowOf hv hT
  have hback : flowOf v (-T) q = p := hq ▸ flowOf_neg_flowOf hv hT
  have hcomp := DFunLike.congr_fun
    (mfderiv_flowTransition_comp (g := g') hv hT hq hneg hback hg hgv) w
  -- The intermediate tangent spaces at `flowTransition v g' T p p` and `q` coincide
  -- after unfolding to `E`, so evaluating the composite gives the nested application.
  rw [add_neg_cancel] at hcomp
  exact hcomp.trans (mfderiv_flowTransition_zero_apply_of_mvfderiv_eq_zero hw)

end TauCeti
