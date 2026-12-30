/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Lojasiewicz
import TauCeti.Analysis.Calculus.Lojasiewicz
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Order.Interval.Basic

/-!
# A uniform rate of exponential convergence near a compact subset of a level set

Let `f` be a function on a real Hilbert space and `K` a compact set on which `f = b` and near
which `f` is differentiable. One example is a compact piece of a Morse–Bott critical manifold.
Suppose that near each point `p` of `K` Łojasiewicz's gradient inequality holds with
exponent `1 / 2`,

`lam * |f x - f p| ≤ ‖∇ f x‖ ^ 2`,

with a constant `lam > 0` which may depend on `p`. For trajectories ending on `K`, only the
upper bound on `lam * (f x - f p)` is needed. For trajectories emanating from `K`, only the
bound on `lam * (f p - f x)` is needed. The two-sided inequality holds at a nondegenerate
critical point
(`TauCeti.IsNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_gradient_sq`) and, in product
coordinates, at a point of a Morse–Bott critical manifold with finite-dimensional normal directions
(`TauCeti.exists_mul_abs_sub_le_norm_fderiv_sq_of_ker_le`). By compactness one constant `lam`
then works on a whole neighbourhood of `K`, and this file shows that every negative gradient
trajectory which ends on `K` converges to its limit at the same exponential rate `κ = lam / 2`.
The rate does not depend on the trajectory: this is what allows exponential weights of one slope
`δ < κ` for all the trajectories of a compact family ending on `K` at once.

## The explicit estimate

Suppose `γ` and `f ∘ γ` are continuous on `[T, ∞)`. Only on `(T, ∞)` assume that `γ` solves
the negative gradient equation, that `f` is differentiable along `γ`, and that `f ≥ b` and
`lam * (f - b) ≤ ‖∇ f‖ ^ 2` hold there with `lam > 0`. For `t > T` the energy
`e(t) = f (γ t) - b` satisfies `e' = -‖∇ f (γ t)‖ ^ 2 ≤ -lam * e`, so Grönwall's inequality
gives `e(t) ≤ e(T) * exp (-(lam * (t - T)))`
(`IsIntegralCurveOn.sub_le_mul_exp_of_mul_sub_le_norm_gradient_sq`). The length of the trajectory
after time `t` is at most `2 * √(e(t) / lam)`, by the Łojasiewicz length bound
(`IsIntegralCurveOn.integral_Ioi_norm_gradient_le_of_lojasiewicz` with exponent `1 / 2`).
The trajectory converges to a point `p`
(`IsIntegralCurveOn.exists_tendsto_atTop_of_lojasiewicz`) with

`‖γ t - p‖ ≤ 2 * √(e(T) / lam) * exp (-(lam / 2 * (t - T)))`

(`IsIntegralCurveOn.exists_tendsto_atTop_and_norm_sub_le_mul_exp`). The constants depend only on
`lam` and the energy excess at time `T`.

## Trapping near a compact subset of a level set

A continuous trajectory on `[T, ∞)` with the equation and energy floor `b` on `(T, ∞)` stays
near `K` if it starts close enough and its initial energy excess is small enough. Indeed,
the displacement bound prevents a first exit from a thickening on which `f` is differentiable
and the forward inequality holds
(`IsIntegralCurveOn.mapsTo_thickening_of_mul_sub_le_norm_gradient_sq`). Hence
(`IsCompact.exists_forall_mapsTo_and_norm_sub_le_mul_exp`) there are `κ, C > 0` and a
neighbourhood `W` of `K` such that every continuous curve on `[T, ∞)` with `γ T ∈ W`
solving the negative gradient equation with `f ∘ γ ≥ b` on `(T, ∞)` stays in a prescribed
neighbourhood of `K` and converges to a point `p` with

`‖γ t - p‖ ≤ C * √(f (γ T) - b) * exp (-(κ * (t - T)))` for all `t ≥ T`.

A negative gradient trajectory converging to a point of `K` as `t → +∞` eventually enters
`W`, so the forward inequality gives a uniform exponential rate for all such trajectories
(`IsCompact.exists_pos_forall_norm_sub_le_mul_exp_atTop`). Reversing time and negating `f`
gives the corresponding rate as `t → -∞` under the backward inequality
(`IsCompact.exists_pos_forall_norm_sub_le_mul_exp_atBot`).

## Main results

* `IsIntegralCurveOn.sub_le_mul_exp_of_mul_sub_le_norm_gradient_sq`: exponential energy
  comparison under the forward inequality on the interior of a finite segment, assuming
  differentiability along the solution there and continuity of the energy up to the endpoints.
* `IsIntegralCurveOn.exists_tendsto_atTop_and_norm_sub_le_mul_exp`: exponential convergence with
  explicit constants depending on the positive square-gradient multiplier and initial energy
  excess, under the forward-ray hypotheses above.
* `IsIntegralCurveOn.mapsTo_thickening_of_mul_sub_le_norm_gradient_sq`: under the trapping
  hypotheses above, the displacement bound keeps the trajectory inside the thickening.
* `IsCompact.exists_forall_mapsTo_and_norm_sub_le_mul_exp`: under the forward square-gradient
  inequality near `K`, trajectories starting near `K` with energy at least `b` stay close and
  converge with uniform constants.
* `IsCompact.exists_pos_forall_norm_sub_le_mul_exp_atTop`,
  `IsCompact.exists_pos_forall_norm_sub_le_mul_exp_atBot`: one rate `κ > 0` of exponential
  convergence for trajectories ending on or emanating from `K`, assuming the corresponding
  signed square-gradient inequality near each point of `K`.

## References

* S. Łojasiewicz, *Une propriété topologique des sous-ensembles analytiques réels*, Les Équations
  aux Dérivées Partielles, CNRS, Paris, 1963, 87–89.
* L. Simon, *Asymptotics for a class of non-linear evolution equations, with applications to
  geometric problems*, Ann. of Math. **118** (1983), 525–571 (trapping by the Łojasiewicz length
  bound, and the exponential rate for the exponent `1 / 2`).
* F. Bourgeois, *A Morse–Bott approach to contact homology*, PhD thesis, Stanford, 2002,
  Chapter 4 (exponential convergence to Morse–Bott asymptotics).
-/

public section

open Filter Metric Set
open scoped Gradient Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {γ : ℝ → E} {T b lam : ℝ}

namespace IsIntegralCurveOn

section Explicit

/-- **Energy comparison on a finite segment.** Let `T ≤ t` and suppose the energy is continuous on
`[T, t]`. On `(T, t)` let `γ` solve the negative gradient equation, with `f` differentiable along
the trajectory and `lam * (f - b) ≤ ‖∇ f‖ ^ 2`. Then `f (γ t) - b` is bounded above by
its initial value times `exp (-(lam * (t - T)))`. No sign assumption on `lam` is needed. -/
theorem sub_le_mul_exp_of_mul_sub_le_norm_gradient_sq {t : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ioo T t))
    (hfc : ContinuousOn (f ∘ γ) (Icc T t))
    (hf : ∀ s ∈ Ioo T t, DifferentiableAt ℝ f (γ s))
    (hL : ∀ s ∈ Ioo T t, lam * (f (γ s) - b) ≤ ‖∇ f (γ s)‖ ^ 2) (ht : T ≤ t) :
    f (γ t) - b ≤ (f (γ T) - b) * Real.exp (-(lam * (t - T))) := by
  have h := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht
    (f := fun s ↦ f (γ s) - b) (f' := fun s ↦ -‖∇ f (γ s)‖ ^ 2) (q := fun _ ↦ -lam)
    (hfc.sub continuousOn_const) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ ((hγ.hasDerivWithinAt_comp_neg_gradient hs (hf s hs)).sub_const b).hasDerivAt
      (isOpen_Ioo.mem_nhds hs))
    (fun s hs ↦ by rw [neg_mul]; exact neg_le_neg (hL s hs))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_neg, mul_comm lam] using h

variable (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ioi T)) (hγc : ContinuousOn γ (Ici T))
include hγ hγc

/-- **Exponential convergence with explicit constants.** Suppose `γ` and its energy are continuous
on `[T, ∞)`. On `(T, ∞)` let `γ` solve the negative gradient equation, with `f` differentiable along
the trajectory, `f ≥ b` and `lam * (f - b) ≤ ‖∇ f‖ ^ 2` for some `lam > 0`. Then `γ` converges to
a point `p`, and `‖γ t - p‖ ≤ 2 * √((f (γ T) - b) / lam) * exp (-(lam / 2 * (t - T)))` for
every `t ≥ T`. -/
theorem exists_tendsto_atTop_and_norm_sub_le_mul_exp (hfc : ContinuousOn (f ∘ γ) (Ici T))
    (hf : ∀ t ∈ Ioi T, DifferentiableAt ℝ f (γ t))
    (hL : ∀ t ∈ Ioi T, lam * (f (γ t) - b) ≤ ‖∇ f (γ t)‖ ^ 2)
    (hlam : 0 < lam) (hb : ∀ t ∈ Ioi T, b ≤ f (γ t)) :
    ∃ p, Tendsto γ atTop (𝓝 p) ∧ ∀ t ∈ Ici T,
      ‖γ t - p‖ ≤ 2 * √((f (γ T) - b) / lam) * Real.exp (-(lam / 2 * (t - T))) := by
  have hsl : 0 < √lam := Real.sqrt_pos.2 hlam
  -- The inequality with exponent `1 / 2`, in the form of the Łojasiewicz length bound.
  obtain ⟨p, hp, hbound⟩ :=
    hγ.exists_tendsto_atTop_of_lojasiewicz (θ := 1 / 2) hfc hf hsl (by norm_num) hb
      (fun t ht _ ↦ TauCeti.sqrt_mul_rpow_le_of_mul_le_sq hlam.le (norm_nonneg _) (hL t ht)) hγc
  refine ⟨p, hp, fun t ht ↦ (hbound t ht).trans ?_⟩
  have he := (hγ.mono Ioo_subset_Ioi_self).sub_le_mul_exp_of_mul_sub_le_norm_gradient_sq
    (hfc.mono Icc_subset_Ici_self) (fun s hs ↦ hf s hs.1) (fun s hs ↦ hL s hs.1) ht
  -- The square root of the energy decays at half the rate of the energy.
  have hdecay : √(f (γ t) - b) ≤ √(f (γ T) - b) * Real.exp (-(lam / 2 * (t - T))) := by
    have hsq := (TauCeti.exp_neg_half_mul_sq lam (t - T)).symm
    calc √(f (γ t) - b) ≤ √((f (γ T) - b) * Real.exp (-(lam / 2 * (t - T))) ^ 2) :=
          Real.sqrt_le_sqrt (hsq ▸ he)
      _ = √(f (γ T) - b) * Real.exp (-(lam / 2 * (t - T))) := by
          rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_div' _ hlam.le]
  calc √(f (γ t) - b) / (√lam * (1 / 2)) = 2 / √lam * √(f (γ t) - b) := by
        field_simp
    _ ≤ 2 / √lam * (√(f (γ T) - b) * Real.exp (-(lam / 2 * (t - T)))) := by gcongr
    _ = 2 * (√(f (γ T) - b) / √lam) * Real.exp (-(lam / 2 * (t - T))) := by ring

/-- **Trapping by the Łojasiewicz displacement bound.** For `lam > 0`, let `f` be differentiable
and satisfy `lam * (f - b) ≤ ‖∇ f‖ ^ 2` on the `δ`-thickening of `K`. Suppose `γ` is continuous
on `[T, ∞)` and solves the negative gradient equation with `f ≥ b` on `(T, ∞)`. If `γ T` lies
in the `r`-thickening of `K` and `r + 2 * √((f (γ T) - b) / lam) ≤ δ`, then `γ` stays in the
`δ`-thickening. Until a first exit its distance to `γ T` is at most `2 * √((f (γ T) - b) / lam)`.
This is the single-trajectory counterpart of `Flow.dist_apply_le_of_infDist_lt` for flows. -/
theorem mapsTo_thickening_of_mul_sub_le_norm_gradient_sq {K : Set E} {r δ : ℝ} (hlam : 0 < lam)
    (hK : ∀ x ∈ thickening δ K, lam * (f x - b) ≤ ‖∇ f x‖ ^ 2 ∧ DifferentiableAt ℝ f x)
    (hb : ∀ t ∈ Ioi T, b ≤ f (γ t)) (hT : γ T ∈ thickening r K)
    (hr : r + 2 * √((f (γ T) - b) / lam) ≤ δ) : MapsTo γ (Ici T) (thickening δ K) := by
  set ρ := 2 * √((f (γ T) - b) / lam) with hρdef
  obtain ⟨z, hzK, hz⟩ := mem_thickening_iff.1 hT
  -- While the trajectory stays in the thickening, its distance to `γ T` is at most `ρ`.
  have hdisp : ∀ u ∈ Ici T, Icc T u ⊆ γ ⁻¹' thickening δ K → ‖γ u - γ T‖ ≤ ρ := by
    intro u hu hsub
    have hcont : ContinuousOn γ (Icc T u) := hγc.mono Icc_subset_Ici_self
    refine (norm_sub_le_of_lojasiewicz (θ := 1 / 2) (c := √lam) hu
      (hγ.mono Ioo_subset_Ioi_self)
      (fun s hs ↦ (hK _ (hsub hs)).2.continuousAt.comp_continuousWithinAt (hcont s hs))
      (fun s hs ↦ (hK _ (hsub (Ioo_subset_Icc_self hs))).2)
      (Real.sqrt_pos.2 hlam) (by norm_num) (fun htu ↦ hb u htu)
      (fun s hs _ ↦ TauCeti.sqrt_mul_rpow_le_of_mul_le_sq hlam.le (norm_nonneg _)
        (hK _ (hsub (Ioo_subset_Icc_self hs))).1) hcont).trans ?_
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      div_le_iff₀ (by positivity)]
    have hρ : ρ * (√lam * (1 / 2)) = √(f (γ T) - b) := by
      rw [hρdef, Real.sqrt_div' _ hlam.le]
      field_simp
    rw [hρ]
    linarith [Real.sqrt_nonneg (f (γ u) - b)]
  -- At a first exit time `s` the trajectory would be within `r + ρ ≤ δ` of `z ∈ K`.
  by_contra hcon
  rw [MapsTo] at hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hout⟩ := hcon
  have hstart : γ T ∈ thickening δ K :=
    thickening_mono (by linarith [show 0 ≤ ρ by positivity]) _ hT
  obtain ⟨s, _, hTs, hsout, _, hbefore⟩ := isOpen_thickening.exists_first_exit
    (hγc.mono Icc_subset_Ici_self) hstart
    ⟨t₁, ⟨ht₁, le_rfl⟩, hout⟩
  have hclose : γ s ∈ closedBall (γ T) ρ := by
    refine isClosed_closedBall.closure_subset (((hγc s hTs.le).mono
      Ico_subset_Ici_self).mem_closure (by rw [closure_Ico hTs.ne]; exact right_mem_Icc.2 hTs.le)
      fun u hu ↦ ?_)
    rw [mem_closedBall, dist_eq_norm]
    exact hdisp u hu.1 fun v hv ↦ hbefore v ⟨hv.1, hv.2.trans_lt hu.2⟩
  refine hsout (mem_thickening_iff.2 ⟨z, hzK, ?_⟩)
  rw [mem_closedBall] at hclose
  linarith [dist_triangle (γ s) (γ T) z]

end Explicit

end IsIntegralCurveOn

namespace IsCompact

variable {K : Set E}

/-- **Trapping and uniform exponential convergence.** Let `K` be compact with `f = b` on `K`
and `f` differentiable near `K`. For each `p ∈ K` suppose there is a `lam > 0` such that
`lam * (f x - f p) ≤ ‖∇ f x‖ ^ 2` near `p`. For each neighbourhood `U` of `K` there are `κ, C > 0`
and a neighbourhood `W` of `K` such that every continuous curve `γ` on `[T, ∞)` with `γ T ∈ W`
that solves the negative gradient equation with `f ∘ γ ≥ b` on `(T, ∞)` stays in `U` and converges
to a point `p` with `‖γ t - p‖ ≤ C * √(f (γ T) - b) * exp (-(κ * (t - T)))` for every `t ≥ T`. -/
theorem exists_forall_mapsTo_and_norm_sub_le_mul_exp (hK : IsCompact K) {U : Set E}
    (hU : U ∈ 𝓝ˢ K) (hfK : ∀ p ∈ K, f p = b) (hdiff : ∀ᶠ x in 𝓝ˢ K, DifferentiableAt ℝ f x)
    (hloj : ∀ p ∈ K, ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f x - f p) ≤ ‖∇ f x‖ ^ 2) :
    ∃ κ > 0, ∃ C > 0, ∃ W ∈ 𝓝ˢ K, ∀ {γ : ℝ → E} {T : ℝ},
      IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ioi T) → ContinuousOn γ (Ici T) → γ T ∈ W →
      (∀ t ∈ Ioi T, b ≤ f (γ t)) →
        MapsTo γ (Ici T) U ∧ ∃ p, Tendsto γ atTop (𝓝 p) ∧ ∀ t ∈ Ici T,
          ‖γ t - p‖ ≤ C * √(f (γ T) - b) * Real.exp (-(κ * (t - T))) := by
  -- One Łojasiewicz constant on a neighbourhood of `K`, by compactness.
  -- Take the positive part so that decreasing the multiplier preserves the bound.
  obtain ⟨lam, hlam, hloj⟩ := hK.exists_pos_eventually_nhdsSet_mul_le
    (g := fun x ↦ max (f x - b) 0) (h := fun x ↦ ‖∇ f x‖ ^ 2)
    (.of_forall fun _ ↦ le_max_right _ _) fun p hp ↦ by
      obtain ⟨l, hl, h⟩ := hloj p hp
      refine ⟨l, hl, h.mono fun x hx ↦ ?_⟩
      rw [mul_max_of_nonneg _ _ hl.le, mul_zero, ← hfK p hp]
      exact max_le hx (sq_nonneg _)
  have hsigned := hloj.mono fun _ hx ↦
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam.le).trans hx
  -- A thickening of `K` on which the inequality holds, `f` is differentiable and which lies in `U`.
  obtain ⟨δ, hδ, hδV⟩ := (Metric.hasBasis_nhdsSet_thickening hK).eventually_iff.mp
    ((hsigned.and hdiff).and hU)
  -- Reserve half the radius for the initial distance and half for the displacement bound.
  set ε : ℝ := lam * (δ / 4) ^ 2 with hεdef
  have hfε : {x | f x < b + ε} ∈ 𝓝ˢ K := mem_nhdsSet_iff_forall.2 fun p hp ↦
    ((hdiff.self_of_nhdsSet p hp).continuousAt.eventually_lt continuousAt_const
      (by rw [hfK p hp]; linarith [show 0 < ε by positivity]))
  refine ⟨lam / 2, by positivity, 2 / √lam, by positivity,
    thickening (δ / 2) K ∩ {x | f x < b + ε},
    inter_mem (thickening_mem_nhdsSet K (by positivity)) hfε, fun {γ T} hγ hγc hT hb ↦ ?_⟩
  have hTε : f (γ T) - b < ε := by
    have : f (γ T) < b + ε := hT.2
    linarith
  have hρ : 2 * √((f (γ T) - b) / lam) ≤ δ / 2 := by
    have : √((f (γ T) - b) / lam) ≤ √(ε / lam) := Real.sqrt_le_sqrt (by gcongr)
    rw [show ε / lam = (δ / 4) ^ 2 by rw [hεdef]; field_simp, Real.sqrt_sq (by positivity)] at this
    linarith
  have hV := fun t (ht : t ∈ Ici T) ↦ hδV (hγ.mapsTo_thickening_of_mul_sub_le_norm_gradient_sq
    hγc hlam (fun _ hx ↦ (hδV hx).1) hb hT.1 (by linarith) ht)
  refine ⟨fun t ht ↦ (hV t ht).2, ?_⟩
  obtain ⟨p, hp, hbound⟩ := hγ.exists_tendsto_atTop_and_norm_sub_le_mul_exp hγc
    (fun t ht ↦ (hV t ht).1.2.continuousAt.comp_continuousWithinAt (hγc t ht))
    (fun t ht ↦ (hV t ht.le).1.2)
    (fun t ht ↦ (hV t ht.le).1.1)
    hlam hb
  refine ⟨p, hp, fun t ht ↦ (hbound t ht).trans_eq ?_⟩
  rw [Real.sqrt_div' _ hlam.le]
  ring

/-- **A uniform rate at the positive end.** Let `K` be compact with `f = b` on `K` and `f`
differentiable near `K`. Suppose around each `p ∈ K` we have
`lam * (f x - f p) ≤ ‖∇ f x‖ ^ 2` for some `lam > 0`. There is one rate `κ > 0` such that every
negative gradient trajectory on `(a, ∞)` tending to `p ∈ K` at `+∞` satisfies
`‖γ t - p‖ ≤ C * exp (-(κ * t))` for all large `t`, with `C > 0` depending on `γ`. -/
theorem exists_pos_forall_norm_sub_le_mul_exp_atTop (hK : IsCompact K) (hfK : ∀ p ∈ K, f p = b)
    (hdiff : ∀ᶠ x in 𝓝ˢ K, DifferentiableAt ℝ f x)
    (hloj : ∀ p ∈ K, ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f x - f p) ≤ ‖∇ f x‖ ^ 2) :
    ∃ κ > 0, ∀ {γ : ℝ → E} {a : ℝ} {p : E}, IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ioi a) →
      p ∈ K → Tendsto γ atTop (𝓝 p) →
        ∃ C > 0, ∀ᶠ t in atTop, ‖γ t - p‖ ≤ C * Real.exp (-(κ * t)) := by
  obtain ⟨κ, hκ, C, hC, W, hW, htrap⟩ :=
    hK.exists_forall_mapsTo_and_norm_sub_le_mul_exp univ_mem hfK hdiff hloj
  refine ⟨κ, hκ, fun {γ a p} hγ hpK hp ↦ ?_⟩
  -- Choose a time after which the trajectory lies in `W`, where `f` is differentiable.
  have hWp : ∀ᶠ x in 𝓝 p, x ∈ W := mem_nhdsSet_iff_forall.1 hW p hpK
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hp.eventually
    (hWp.and (hdiff.filter_mono (nhds_le_nhdsSet hpK)))).and (eventually_gt_atTop a))
  have hγT : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ici T) :=
    hγ.mono fun _ ht ↦ (hT _ ht).2
  -- Along it `f` decreases to `f p = b`, so it stays above `b`.
  have hanti : AntitoneOn (f ∘ γ) (Ici T) :=
    hγT.antitoneOn_comp_neg_gradient (convex_Ici T) fun t ht ↦ (hT t ht).1.2
  have htend : Tendsto (fun t ↦ f (γ t)) atTop (𝓝 b) := by
    simpa [Function.comp_def, hfK p hpK] using
      (hdiff.self_of_nhdsSet p hpK).continuousAt.tendsto.comp hp
  have hb : ∀ t ∈ Ici T, b ≤ f (γ t) := fun t ht ↦ le_of_tendsto htend (by
    filter_upwards [eventually_ge_atTop t] with s hs using hanti ht (mem_Ici.2 (ht.trans hs)) hs)
  obtain ⟨-, q, hq, hbound⟩ := htrap (hγT.mono Ioi_subset_Ici_self) hγT.continuousOn
    (hT T le_rfl).1.1 fun t ht ↦ hb t ht.le
  obtain rfl := tendsto_nhds_unique hq hp
  refine ⟨C * √(f (γ T) - b) * Real.exp (κ * T) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  calc ‖γ t - q‖ ≤ C * √(f (γ T) - b) * Real.exp (-(κ * (t - T))) := hbound t ht
    _ = C * √(f (γ T) - b) * Real.exp (κ * T) * Real.exp (-(κ * t)) := by
        rw [TauCeti.exp_neg_mul_sub κ t T, ← mul_assoc]
    _ ≤ (C * √(f (γ T) - b) * Real.exp (κ * T) + 1) * Real.exp (-(κ * t)) := by
        gcongr
        linarith

/-- **A uniform rate at the negative end.** Let `K` be compact with `f = b` on `K` and `f`
differentiable near `K`. Suppose around each `p ∈ K` we have
`lam * (f p - f x) ≤ ‖∇ f x‖ ^ 2` for some `lam > 0`. There is one rate `κ > 0` such that every
negative gradient trajectory on `(-∞, a)` tending to `p ∈ K` at `-∞` satisfies
`‖γ t - p‖ ≤ C * exp (κ * t)` for all sufficiently negative `t`, with `C > 0` depending on `γ`.
Reversing time turns these trajectories into trajectories of `-f` ending on `K`. -/
theorem exists_pos_forall_norm_sub_le_mul_exp_atBot (hK : IsCompact K) (hfK : ∀ p ∈ K, f p = b)
    (hdiff : ∀ᶠ x in 𝓝ˢ K, DifferentiableAt ℝ f x)
    (hloj : ∀ p ∈ K, ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f p - f x) ≤ ‖∇ f x‖ ^ 2) :
    ∃ κ > 0, ∀ {γ : ℝ → E} {a : ℝ} {p : E}, IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Iio a) →
      p ∈ K → Tendsto γ atBot (𝓝 p) →
        ∃ C > 0, ∀ᶠ t in atBot, ‖γ t - p‖ ≤ C * Real.exp (κ * t) := by
  obtain ⟨κ, hκ, h⟩ := hK.exists_pos_forall_norm_sub_le_mul_exp_atTop (f := -f) (b := -b)
    (fun p hp ↦ by simp [hfK p hp]) (hdiff.mono fun _ hx ↦ hx.neg)
    fun p hp ↦ TauCeti.exists_mul_sub_le_norm_gradient_sq_neg_iff.mpr (hloj p hp)
  refine ⟨κ, hκ, fun {γ a p} hγ hpK hp ↦ ?_⟩
  obtain ⟨C, hC, hbound⟩ := h (γ := fun t ↦ γ (-t)) (by simpa using hγ.comp_neg_neg_gradient) hpK
    (hp.comp tendsto_neg_atTop_atBot)
  refine ⟨C, hC, ?_⟩
  filter_upwards [tendsto_neg_atBot_atTop.eventually hbound] with t ht
  simpa using ht

end IsCompact
