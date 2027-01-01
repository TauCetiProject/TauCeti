/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.ODE.LyapunovStability.Basic
public import TauCeti.Analysis.ODE.LyapunovStability.CompleteOrbit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.ODE.APrioriBound
import TauCeti.Analysis.ODE.Monotone
import TauCeti.Analysis.ODE.LyapunovStability.DirectMethod
import TauCeti.Analysis.ODE.LyapunovStability.InvariancePrinciple
import TauCeti.Topology.Maps.Proper.LocallyCompact

/-!
# Lyapunov's direct method: asymptotic stability

Let `f` be a continuously differentiable vector field on a finite-dimensional real normed space
`E`, and `V : E → ℝ` a function that vanishes at `x₀` and is positive at the other points of a
ball about `x₀`. Lyapunov's stability theorem `TauCeti.isLyapunovStable_of_lyapunov` makes `x₀`
Lyapunov stable when the derivative `fderiv ℝ V x (f x)` of `V` along `f` is nonpositive on the
ball. This file proves four theorems that conclude convergence of solutions to `x₀`.

* `TauCeti.isAsymptoticallyStable_of_lyapunov_of_completeOrbitSet_subset`: if the derivative of
  `V` along `f` is nonpositive on the ball away from `x₀`, and no point other than `x₀` lies on a
  solution defined for all real times that stays in the ball and keeps that derivative zero, then
  `x₀` is asymptotically stable (Krasovskii and LaSalle).
* `TauCeti.isAsymptoticallyStable_of_lyapunov`: if the derivative of `V` along `f` is negative at
  every point of the ball other than `x₀`, then `x₀` is asymptotically stable (Lyapunov).
* `TauCeti.isGloballyAsymptoticallyStable_of_lyapunov`: if `V` is differentiable and positive on
  all of `E` away from `x₀`, tends to infinity at infinity (it is *radially unbounded*), has
  nonpositive derivative along `f` away from `x₀`, and no point other than `x₀` lies on a solution
  defined for all real times along which that derivative stays zero, then `x₀` is globally
  asymptotically stable (Barbashin and Krasovskii). The last hypothesis holds when no forward
  solution keeping the derivative zero starts at a point other than `x₀`
  (`TauCeti.completeOrbitSet_subset_singleton`), and in particular when the derivative is
  negative away from `x₀`.
* `TauCeti.isGloballyAsymptoticallyStable_of_lyapunov_of_neg`: if `V` is radially unbounded,
  differentiable at `x₀`, and has negative derivative along `f` away from `x₀`, then `x₀` is
  globally asymptotically stable. Here `V` need not be assumed positive away from `x₀`: it has a
  global minimum, where its derivative vanishes, and that can only be `x₀`.

The first and the third follow from LaSalle's invariance principle in the form
`TauCeti.tendsto_of_completeOrbitSet_subset_singleton`: a bounded solution along which `V` does
not increase converges to `x₀` once no point other than `x₀`, in a closed set containing the
solution, lies on a complete solution inside that set keeping the derivative of `V` along `f`
zero. The second is the special case of the first in which that derivative vanishes on the
ball only at `x₀`, and the fourth is the corresponding case of the third. None of them assumes
that the derivative of `V` along `f` is nonpositive at `x₀` itself: `x₀` is a minimum of `V`, so
the derivative of `V` vanishes there.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, Theorems 6.14 and 6.15.
* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, second
  edition, Texts in Applied Mathematics 6, Springer, 1998, Remark 5.7.2, Theorem 17 and
  Lemma 5.7.8.
-/

public section

open Bornology Filter Metric Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {V : E → ℝ}
  {x₀ : E} {r : ℝ}

/-- If `V` vanishes at `x₀` and is positive at the other points of a ball about `x₀`, then `x₀`
is a local minimum of `V`, so the derivative of `V` vanishes at `x₀`. -/
private theorem fderiv_eq_zero_of_pos (hr : 0 < r) (hV₀ : V x₀ = 0)
    (hpos : ∀ x ∈ ball x₀ r, x ≠ x₀ → 0 < V x) : fderiv ℝ V x₀ = 0 := by
  refine IsLocalMin.fderiv_eq_zero (eventually_of_mem (ball_mem_nhds x₀ hr) fun y hy ↦ ?_)
  rcases eq_or_ne y x₀ with rfl | hne
  · exact le_rfl
  · exact hV₀ ▸ (hpos y hy hne).le

/-- **The local Krasovskii–LaSalle theorem.** Let `f` be a continuously differentiable vector
field on a finite-dimensional real normed space, and let `V` be differentiable on the ball of
radius `r > 0` about `x₀`, vanish at `x₀`, and be positive with nonpositive derivative
`fderiv ℝ V x (f x)` along `f` at the other points `x` of the ball. If no point other than `x₀`
lies on a solution defined for all real times that stays in the ball and along which the
derivative of `V` along `f` stays zero, then `x₀` is asymptotically stable.

See Teschl, *Ordinary Differential Equations and Dynamical Systems*, Theorem 6.14. -/
theorem isAsymptoticallyStable_of_lyapunov_of_completeOrbitSet_subset [FiniteDimensional ℝ E]
    (hf : ContDiff ℝ 1 f) (hr : 0 < r) (hV : DifferentiableOn ℝ V (ball x₀ r)) (hV₀ : V x₀ = 0)
    (hpos : ∀ x ∈ ball x₀ r, x ≠ x₀ → 0 < V x)
    (hdec : ∀ x ∈ ball x₀ r, x ≠ x₀ → fderiv ℝ V x (f x) ≤ 0)
    (hZ : completeOrbitSet f (ball x₀ r ∩ {x | fderiv ℝ V x (f x) = 0}) ⊆ {x₀}) :
    IsAsymptoticallyStable f x₀ := by
  have hdec' : ∀ x ∈ ball x₀ r, fderiv ℝ V x (f x) ≤ 0 := fun x hx ↦ by
    rcases eq_or_ne x x₀ with rfl | hne
    · simp [fderiv_eq_zero_of_pos hr hV₀ hpos]
    · exact hdec x hx hne
  have hst := isLyapunovStable_of_lyapunov hf hr hV hV₀ hpos hdec'
  -- Forward solutions from a small ball exist and stay in the closed ball of radius `r / 2`.
  obtain ⟨δ, hδ, hsol⟩ := isLyapunovStable_iff.1 hst (r / 2) (half_pos hr)
  refine isAsymptoticallyStable_iff.2 ⟨hst, δ, hδ, fun x hx ↦ ⟨(hsol x hx).1, fun γ hγ ↦ ?_⟩⟩
  have hmaps : MapsTo γ (Ici 0) (closedBall x₀ (r / 2)) := fun t ht ↦
    ball_subset_closedBall ((hsol x hx).2 γ hγ t ht)
  have hsub : closure (γ '' Ici 0) ⊆ ball x₀ r :=
    (isClosed_closedBall.closure_subset_iff.2 (image_subset_iff.2 hmaps)).trans
      (closedBall_subset_ball (half_lt_self hr))
  exact tendsto_of_completeOrbitSet_subset_singleton hf.locallyLipschitz
    (mem_forwardSolutions_iff.1 hγ).2 (isBounded_closedBall.subset (image_subset_iff.2 hmaps))
    (fun y hy ↦ hV.differentiableAt (isOpen_ball.mem_nhds (hsub hy)))
    (fun t ht ↦ hdec' _ (hsub (subset_closure (mem_image_of_mem γ ht)))) isClosed_closedBall
    hmaps ((completeOrbitSet_monotone f
      (inter_subset_inter_left _ (closedBall_subset_ball (half_lt_self hr)))).trans hZ)

/-- **Lyapunov's asymptotic stability theorem.** Let `f` be a continuously differentiable vector
field on a finite-dimensional real normed space, and let `V` be differentiable on the ball of
radius `r > 0` about `x₀`, vanish at `x₀`, and be positive with negative derivative
`fderiv ℝ V x (f x)` along `f` at the other points `x` of the ball. Then `x₀` is asymptotically
stable.

See Teschl, *Ordinary Differential Equations and Dynamical Systems*, Theorem 6.14. -/
theorem isAsymptoticallyStable_of_lyapunov [FiniteDimensional ℝ E] (hf : ContDiff ℝ 1 f)
    (hr : 0 < r) (hV : DifferentiableOn ℝ V (ball x₀ r)) (hV₀ : V x₀ = 0)
    (hpos : ∀ x ∈ ball x₀ r, x ≠ x₀ → 0 < V x)
    (hdec : ∀ x ∈ ball x₀ r, x ≠ x₀ → fderiv ℝ V x (f x) < 0) :
    IsAsymptoticallyStable f x₀ := by
  refine isAsymptoticallyStable_of_lyapunov_of_completeOrbitSet_subset hf hr hV hV₀ hpos
    (fun x hx hne ↦ (hdec x hx hne).le) fun y hy ↦ mem_singleton_iff.2 (by_contra fun hne ↦ ?_)
  -- A point of the ball where the derivative of `V` along `f` vanishes is `x₀`.
  obtain ⟨hyS, hyZ⟩ := completeOrbitSet_subset f _ hy
  exact (hdec y hyS hne).ne hyZ

/-- **The Barbashin–Krasovskii theorem.** Let `f` be a continuously differentiable vector field
on a finite-dimensional real normed space, and let `V` be differentiable, vanish at `x₀`, be
positive at every other point, tend to infinity at infinity, and have nonpositive derivative
`fderiv ℝ V x (f x)` along `f` at every `x ≠ x₀`. If no point other than `x₀` lies on a solution
defined for all real times along which the derivative of `V` along `f` stays zero, then `x₀` is
globally asymptotically stable. That hypothesis holds when no forward solution keeping the
derivative zero starts at a point other than `x₀` (`TauCeti.completeOrbitSet_subset_singleton`).

See Sontag, *Mathematical Control Theory*, Lemma 5.7.8 with Theorem 17 and Remark 5.7.2. -/
theorem isGloballyAsymptoticallyStable_of_lyapunov [FiniteDimensional ℝ E]
    (hf : ContDiff ℝ 1 f) (hV : Differentiable ℝ V) (hV₀ : V x₀ = 0)
    (hpos : ∀ x ≠ x₀, 0 < V x) (hV_tendsto : Tendsto V (cocompact E) atTop)
    (hdec : ∀ x ≠ x₀, fderiv ℝ V x (f x) ≤ 0)
    (hZ : completeOrbitSet f {x | fderiv ℝ V x (f x) = 0} ⊆ {x₀}) :
    IsGloballyAsymptoticallyStable f x₀ := by
  have hdec' : ∀ x, fderiv ℝ V x (f x) ≤ 0 := fun x ↦ by
    rcases eq_or_ne x x₀ with rfl | hne
    · simp [fderiv_eq_zero_of_pos one_pos hV₀ fun y _ ↦ hpos y]
    · exact hdec x hne
  have hst := isLyapunovStable_of_lyapunov hf one_pos hV.differentiableOn hV₀
    (fun x _ ↦ hpos x) fun x _ ↦ hdec' x
  -- By radial unboundedness, the sublevel sets of `V` are compact.
  have hK : ∀ c, IsCompact {y | V y ≤ c} := fun c ↦ by
    obtain ⟨K, hK, hsub⟩ := mem_cocompact'.1 (hV_tendsto.eventually (eventually_gt_atTop c))
    exact hK.of_isClosed_subset (isClosed_le hV.continuous continuous_const)
      fun y hy ↦ hsub (not_lt.2 hy)
  -- A solution from `x` on any interval of times `I` stays in the sublevel set of `V x`.
  have hle : ∀ {I : Set ℝ} {γ : ℝ → E}, IsIntegralCurveOn γ (fun _ ↦ f) I →
      ∀ t, 0 ≤ t → Icc 0 t ⊆ I → V (γ t) ≤ V (γ 0) := fun hγ t ht hI ↦
    (hγ.mono hI).antitoneOn_comp_of_fderiv_apply_nonpos (convex_Icc 0 t) (fun u _ ↦ hV _)
      (fun u _ ↦ hdec' _) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  refine isGloballyAsymptoticallyStable_iff.2 ⟨hst, fun x ↦ ⟨?_, fun γ hγ ↦ ?_⟩⟩
  · obtain ⟨γ, h₀, hγ⟩ := hf.exists_isIntegralCurveOn_Ici_of_isCompact (hK (V x))
      fun T _ γ hγ h₀ t ht ↦ (h₀ ▸ hle hγ t ht.1 (Icc_subset_Ico_right ht.2) :)
    exact ⟨γ, mem_forwardSolutions_iff.2 ⟨h₀, hγ⟩⟩
  · obtain ⟨h₀, hγc⟩ := mem_forwardSolutions_iff.1 hγ
    have hmaps : MapsTo γ (Ici 0) {y | V y ≤ V x} := fun t ht ↦
      (h₀ ▸ hle hγc t ht Icc_subset_Ici_self :)
    exact tendsto_of_completeOrbitSet_subset_singleton hf.locallyLipschitz hγc
      ((hK _).isBounded.subset (image_subset_iff.2 hmaps)) (fun y _ ↦ hV y)
      (fun t _ ↦ hdec' _) isClosed_univ (mapsTo_univ _ _)
      ((completeOrbitSet_monotone f inter_subset_right).trans hZ)

/-- **Lyapunov's global asymptotic stability theorem.** Let `f` be a continuously differentiable
vector field on a real normed space `E`. Let `V` be differentiable at `x₀`, tend to infinity along
`cocompact E` (for every `c`, `V > c` outside some compact set), and have negative derivative
`fderiv ℝ V x (f x)` along `f` at every `x ≠ x₀`. Then `x₀` is globally asymptotically stable.

If `E` is finite-dimensional, the growth hypothesis says that `V x → ∞` as `‖x‖ → ∞`. In general it
is stronger, and finite-dimensionality follows from it: the continuous function `V` is bounded
above near `x₀`, so a compact set contains a neighbourhood of `x₀`.

The usual hypotheses that `V` vanishes at `x₀` and is positive elsewhere are not needed: the others
make `x₀` the only global minimum of `V`. At the points `x ≠ x₀`, `V` is differentiable because its
derivative is not zero.

See Sontag, *Mathematical Control Theory*, Theorem 17 with Remark 5.7.2. -/
theorem isGloballyAsymptoticallyStable_of_lyapunov_of_neg (hf : ContDiff ℝ 1 f)
    (hV : DifferentiableAt ℝ V x₀) (hV_tendsto : Tendsto V (cocompact E) atTop)
    (hdec : ∀ x ≠ x₀, fderiv ℝ V x (f x) < 0) : IsGloballyAsymptoticallyStable f x₀ := by
  have hV' : Differentiable ℝ V := fun x ↦ by
    rcases eq_or_ne x x₀ with rfl | hne
    · exact hV
    · by_contra h
      simpa [fderiv_zero_of_not_differentiableAt h] using hdec x hne
  have : FiniteDimensional ℝ E := by
    have hV_proper : IsProperMap V := isProperMap_iff_tendsto_cocompact.2
      ⟨hV'.continuous, hV_tendsto.mono_right atTop_le_cocompact⟩
    have := hV_proper.weaklyLocallyCompactSpace
    exact .of_locallyCompactSpace ℝ
  -- A global minimum of `V` is a zero of its derivative, hence is `x₀`.
  have hmin : ∀ y, (∀ x, V y ≤ V x) → y = x₀ := fun y hy ↦ by_contra fun hne ↦ by
    have h₀ : fderiv ℝ V y = 0 := IsLocalMin.fderiv_eq_zero (.of_forall hy)
    simpa [h₀] using hdec y hne
  obtain ⟨y, hy⟩ := hV'.continuous.exists_forall_le hV_tendsto
  obtain rfl := hmin y hy
  refine isGloballyAsymptoticallyStable_of_lyapunov (V := fun x ↦ V x - V y) hf
    (hV'.sub_const _) (sub_self _) (fun x hx ↦ sub_pos.2 ((hy x).lt_of_ne fun h ↦ ?_))
    (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-V y) hV_tendsto)
    (fun x hx ↦ by simpa [fderiv_sub_const] using (hdec x hx).le) fun x hx ↦ by_contra fun hne ↦ ?_
  · exact hx (hmin x (h ▸ hy))
  · exact (hdec x hne).ne (by simpa [fderiv_sub_const] using completeOrbitSet_subset f _ hx)

end TauCeti
