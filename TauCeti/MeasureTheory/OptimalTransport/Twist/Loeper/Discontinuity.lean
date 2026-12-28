/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Twist.MaTrudingerWang
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.MeasureTheory.Measure.WithDensity.Smooth
import TauCeti.MeasureTheory.OptimalTransport.Disconnected.CSuperdifferential.Smooth
import TauCeti.MeasureTheory.OptimalTransport.Twist.Loeper.Subdifferential

/-!
# Failure of A3w yields discontinuous optimal maps

Let `U` be an open set of source points and `V` a set of target points in finite-dimensional real
inner product spaces, and let `c` be a cost of class `C⁴` on `U × interior V`, twisted on `V`,
nondegenerate on `U × interior V`, and bounded above on `U × K` for every compact
`K ⊆ interior V`. Loeper showed that the weak Ma–Trudinger–Wang condition (A3w) is necessary for
the regularity of optimal transport maps. In the form of the De Philippis–Figalli survey: if every
`c`-superdifferential is preconnected, then A3w holds (Theorem 4.6, (i) ⇒ (iv)), while a
disconnected one yields smooth positive densities whose optimal map is discontinuous (Theorem 4.5).
This file combines the two. If `c` fails A3w on `U × V`, there are a closed ball `Y ⊆ interior V`
and smooth positive probability densities on `U` and `Y` between which no optimal transport map is
continuous.

## Main statements

* `TauCeti.exists_contDiff_density_not_continuous_of_not_satisfiesWeakMTW` — failure of A3w yields
  smooth positive probability densities between which no optimal transport map is continuous.

## References

* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580, Theorems 4.5 and 4.6, p. 38.
* G. Loeper, *On the regularity of solutions of optimal transportation problems*, Acta Math. 202
  (2009), 241–283.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace TauCeti

/-- If `c` fails A3w on `U × V`, there are a closed ball `Y ⊆ interior V` and a real potential on
`U` one of whose `c`-superdifferential sections, for the cost restricted to `U × Y`, is not
preconnected. -/
private theorem exists_closedBall_not_isPreconnected_cSuperdifferential {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c : E × F → ℝ} {U : Set E} {V : Set F} (hU : IsOpen U)
    (hc : ContDiffOn ℝ 4 c (U ×ˢ interior V))
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (hnd : ∀ x ∈ U, ∀ y ∈ interior V,
      (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible)
    (h : ¬SatisfiesWeakMTW c U V) :
    ∃ y₀ : F, ∃ r > 0, closedBall y₀ r ⊆ interior V ∧ ∃ φ : E → ℝ, ∃ x₀ : U,
      ¬IsPreconnected {y : closedBall y₀ r | (x₀, y) ∈ cSuperdifferential
        (fun z : U × closedBall y₀ r ↦ c (z.1, z.2)) fun x : U ↦ (φ x : EReal)} := by
  by_contra! hcon
  refine h (satisfiesWeakMTW_iff.2 fun x hx y hy ξ η hηξ ↦ ?_)
  obtain ⟨s, hs, hsV⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  have hcs : ContDiffOn ℝ 4 c (U ×ˢ ball y s) := hc.mono (prod_mono_right hsV)
  have htws (x : E) (hx : x ∈ U) : InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) (ball y s) :=
    (htw x hx).mono (hsV.trans interior_subset)
  -- Any two points of a section over `ball y s` lie in the section over a smaller closed ball.
  have hA3 : SatisfiesWeakMTW c U (ball y s) := by
    refine satisfiesWeakMTW_of_isPreconnected_cSuperdifferential hU hcs htws
      (fun x hx y hy ↦ hnd x hx y (hsV (interior_subset hy))) fun _ _ _ φ _ x₀ ↦
        isPreconnected_of_forall_pair fun a ha b hb ↦ ?_
    obtain ⟨r, hr, hrs⟩ := exists_between (max_lt (mem_ball.1 a.property) (mem_ball.1 b.property))
    have hY : closedBall y r ⊆ ball y s := closedBall_subset_ball hrs
    have hpre := (hcon y r ((dist_nonneg.trans (le_max_left _ _)).trans_lt hr) (hY.trans hsV)
      φ x₀).image _ (continuous_inclusion hY).continuousOn
    simp only [mem_ofPred_eq, mk_mem_cSuperdifferential_coe_iff] at ha hb hpre ⊢
    refine ⟨_, image_subset_iff.2 fun _ ↦ id, ?_, ?_, hpre⟩
    · exact ⟨⟨a, ((le_max_left _ _).trans_lt hr).le⟩, ha, rfl⟩
    · exact ⟨⟨b, ((le_max_right _ _).trans_lt hr).le⟩, hb, rfl⟩
  -- The tensor at `(x, y)` is the same with respect to `ball y s` and to `V`.
  obtain ⟨L, hL⟩ := hnd x hx y hy
  have hO : IsOpen (U ×ˢ ball y s) := hU.prod isOpen_ball
  have hD : ContDiffAt ℝ 1 (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y :=
    ((ContDiffOn.fderiv_partial_of_isOpen (hcs.of_le (by norm_num)) hO).contDiffAt
      (hO.mem_nhds ⟨hx, mem_ball_self hs⟩)).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hyb : ball y s ∈ nhds y := ball_mem_nhds y hs
  rw [← mtwTensor_eq_of_mem_nhds (htws x hx) hyb (htw x hx) (mem_interior_iff_mem_nhds.1 hy)
    (hL ▸ hD.hasStrictFDerivAt_fderiv one_ne_zero)]
  exact hA3.mtwTensor_nonneg hx (mem_interior_iff_mem_nhds.2 hyb) hηξ

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {c : E × F → ℝ} {U : Set E}
  {V : Set F}

/-- **Failure of A3w yields smooth densities with a discontinuous optimal map** (De
Philippis–Figalli survey, Theorems 4.5 and 4.6, p. 38). Let `U` be open and let `c` be a cost of
class `C⁴` on `U × interior V`, twisted on `V`, nondegenerate on `U × interior V`, and bounded above
on `U × K` for every compact `K ⊆ interior V`. If `c` does not satisfy the weak Ma–Trudinger–Wang
condition on `U × V`, there are a closed ball `Y = closedBall y₀ r ⊆ interior V` of positive radius
and smooth positive functions `f` and `g` whose restrictions to `U` and `Y` are probability
densities, such that no Kantorovich-optimal transport map from `f dx` to `g dy` is continuous. The
cost is `c - m` on `U × Y`, for any constant `m` that makes it nonnegative; there is one exactly
when `c` is bounded below on `U × Y`.

Neither openness of `U` nor the upper bound on `c` can be dropped. The cost
`c (x, y) = -⟪x, y⟫ + x₁² y₂² / 2` on `ℝ² × ℝ²` is twisted, nondegenerate, and fails A3w at `x = 0`,
but `U = {0}` carries no probability density. On the unit disc `U`, the cost
`c (x, y) + 1 / (1 - ‖x‖²)` satisfies every other hypothesis; every transport map then has infinite
cost, hence is optimal, and some transport maps are continuous. -/
theorem exists_contDiff_density_not_continuous_of_not_satisfiesWeakMTW (hU : IsOpen U)
    (hc : ContDiffOn ℝ 4 c (U ×ˢ interior V))
    (hcb : ∀ K ⊆ interior V, IsCompact K → BddAbove (c '' (U ×ˢ K)))
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (hnd : ∀ x ∈ U, ∀ y ∈ interior V,
      (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible)
    (h : ¬SatisfiesWeakMTW c U V) :
    ∃ y₀ : F, ∃ r > 0, closedBall y₀ r ⊆ interior V ∧
      ∃ f : E → ℝ, ∃ g : F → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ (∀ x, 0 < f x) ∧
        (∀ y, 0 < g y) ∧
        IsProbabilityMeasure
          ((volume.comap ((↑) : U → E)).withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
        IsProbabilityMeasure
          ((volume.comap ((↑) : closedBall y₀ r → F)).withDensity fun y ↦ ENNReal.ofReal (g y)) ∧
        ∀ m : ℝ, (∀ x ∈ U, ∀ y ∈ closedBall y₀ r, m ≤ c (x, y)) → ∀ T : U → closedBall y₀ r,
          IsKantorovichOptimalTransportMap
            (fun p : U × closedBall y₀ r ↦ ENNReal.ofReal (c (p.1, p.2) - m))
            ((volume.comap ((↑) : U → E)).withDensity fun x ↦ ENNReal.ofReal (f x))
            ((volume.comap ((↑) : closedBall y₀ r → F)).withDensity
              fun y ↦ ENNReal.ofReal (g y)) T →
          ¬Continuous T := by
  obtain ⟨y₀, r, hr, hY, φ, x₀, hS⟩ :=
    exists_closedBall_not_isPreconnected_cSuperdifferential hU hc htw hnd h
  have hYK := isCompact_closedBall y₀ r
  have hYc : closedBall y₀ r ⊆ closure (interior (closedBall y₀ r)) :=
    (closure_ball y₀ hr.ne').ge.trans (closure_mono ball_subset_interior_closedBall)
  by_cases hbdd : BddBelow (c '' (U ×ˢ closedBall y₀ r))
  swap
  · -- No constant makes the cost nonnegative, so any smooth positive densities do.
    obtain ⟨f, hf, hfpos, hμ, -⟩ := exists_contDiff_density_subtype hU.measurableSet
      (hU.interior_eq.symm ▸ subset_closure) x₀ x₀ one_pos one_pos
    obtain ⟨g, hg, hgpos, hν, -⟩ := exists_contDiff_density_subtype hYK.measurableSet hYc
      ⟨y₀, mem_closedBall_self hr.le⟩ ⟨y₀, mem_closedBall_self hr.le⟩ one_pos one_pos
    exact ⟨y₀, r, hr, hY, f, g, hf, hg, hfpos, hgpos, hμ, hν, fun m hm ↦
      (hbdd ⟨m, forall_mem_image.2 fun z hz ↦ hm z.1 hz.1 z.2 hz.2⟩).elim⟩
  -- Subtracting its infimum `m₀` makes the cost nonnegative and does not change the section.
  set m₀ := sInf (c '' (U ×ˢ closedBall y₀ r))
  have hmem (z : U × closedBall y₀ r) : c (z.1, z.2) ∈ c '' (U ×ˢ closedBall y₀ r) :=
    mem_image_of_mem c ⟨z.1.property, z.2.property⟩
  have hm₀ (z : U × closedBall y₀ r) : m₀ ≤ c (z.1, z.2) := csInf_le hbdd (hmem z)
  obtain ⟨M, hM⟩ := hcb _ hY hYK
  obtain ⟨f, g, hf, hg, hfpos, hgpos, hμ, hν, hT⟩ :=
    exists_contDiff_density_not_continuous_of_not_isPreconnected hU hYK hYc
      (c := fun z : U × closedBall y₀ r ↦ c (z.1, z.2) - m₀) (φ := fun x : U ↦ (φ x : EReal))
      (x₀ := x₀) ((hc.continuousOn.comp_continuous
        (continuous_subtypeVal.prodMap continuous_subtypeVal)
          fun z ↦ ⟨z.1.property, hY z.2.property⟩).sub continuous_const)
      (fun z ↦ sub_nonneg.2 (hm₀ z))
      ⟨M - m₀, forall_mem_range.2 fun z ↦ sub_le_sub_right (hM (hmem z)) m₀⟩
      (by simpa only [mk_mem_cSuperdifferential_coe_iff, sub_sub_eq_add_sub, add_sub_right_comm,
        add_le_add_iff_right] using hS)
  refine ⟨y₀, r, hr, hY, f, g, hf, hg, hfpos, hgpos, hμ, hν, fun m hm T hopt ↦ hT T ?_⟩
  have hmm₀ : m ≤ m₀ := le_csInf ⟨_, hmem (x₀, ⟨y₀, mem_closedBall_self hr.le⟩)⟩
    (forall_mem_image.2 fun z hz ↦ hm z.1 hz.1 z.2 hz.2)
  refine (isKantorovichOptimalTransportMap_add_split_iff (f := fun _ ↦ ENNReal.ofReal (m₀ - m))
    (g := 0) aemeasurable_const aemeasurable_const (by simp) (by simp)).1 ?_
  convert hopt using 2 with z
  rw [Pi.zero_apply, add_zero, ← ENNReal.ofReal_add (sub_nonneg.2 (hm₀ z)) (sub_nonneg.2 hmm₀),
    sub_add_sub_cancel]

end TauCeti
