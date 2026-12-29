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
import TauCeti.MeasureTheory.OptimalTransport.Disconnected.CSuperdifferential.Smooth
import TauCeti.MeasureTheory.OptimalTransport.Twist.Loeper.Subdifferential

/-!
# Failure of A3w yields smooth densities admitting no continuous optimal map

Let `U` be an open set of source points and `V` a set of target points in finite-dimensional real
inner product spaces, and let `c` be a cost of class `C⁴` on `U × interior V`, twisted on `V`,
nondegenerate on `U × interior V`, and bounded on `U × K` for every compact `K ⊆ interior V`.
Loeper showed that the weak Ma–Trudinger–Wang condition (A3w) is necessary for
the regularity of optimal transport maps. In the form of the De Philippis–Figalli survey: if every
`c`-superdifferential is preconnected, then A3w holds (Theorem 4.6, (i) ⇒ (iv)), while a
disconnected one yields smooth positive densities whose optimal map is discontinuous (Theorem 4.5).
This file combines the two. If `c` fails A3w on `U × V`, there are a closed ball `Y ⊆ interior V`
and smooth positive probability densities on `U` and `Y` between which no Kantorovich-optimal
transport map is continuous. The survey obtains the optimal map from a separate existence theorem;
here its existence is neither assumed nor proved, so the conclusion is about every optimal map there
may be.

## Main statements

* `IsOpen.exists_contDiff_density_not_continuous_of_not_satisfiesWeakMTW` — failure of A3w yields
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

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {c : E × F → ℝ} {U : Set E}
  {V : Set F}

/-- **Failure of A3w yields smooth densities admitting no continuous Kantorovich-optimal map** (De
Philippis–Figalli survey, Theorems 4.5 and 4.6, p. 38). Let `U` be open and let `c` be a cost of
class `C⁴` on `U × interior V`, twisted on `V`, nondegenerate on `U × interior V`, and bounded on
`U × K` for every compact `K ⊆ interior V`. If `c` does not satisfy the weak Ma–Trudinger–Wang
condition on `U × V`, there are a closed ball `Y = closedBall y₀ r ⊆ interior V` of positive radius
and smooth positive functions `f` and `g` whose restrictions to `U` and `Y` are probability
densities, such that no Kantorovich-optimal transport map from `f dx` to `g dy` is continuous. The
cost is `c - m` on `U × Y`, for any constant `m` that makes it nonnegative; such constants exist.

Neither openness of `U` nor either bound on `c` can be dropped. The cost
`c (x, y) = -⟪x, y⟫ + x₁² y₂² / 2` on `ℝ² × ℝ²` is twisted, nondegenerate, and fails A3w at `x = 0`,
but `U = {0}` carries no probability density. On the unit disc `U`, the cost
`c (x, y) + 1 / (1 - ‖x‖²)` satisfies every other hypothesis; every transport map then has infinite
cost, hence is optimal, and some transport maps are continuous. For the cost
`c (x, y) - 1 / (1 - ‖x‖²)`, no constant `m` is admissible. -/
theorem _root_.IsOpen.exists_contDiff_density_not_continuous_of_not_satisfiesWeakMTW (hU : IsOpen U)
    (hc : ContDiffOn ℝ 4 c (U ×ˢ interior V))
    (hcb : ∀ K ⊆ interior V, IsCompact K → Bornology.IsBounded (c '' (U ×ˢ K)))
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
        (∃ m : ℝ, ∀ x ∈ U, ∀ y ∈ closedBall y₀ r, m ≤ c (x, y)) ∧
        ∀ m : ℝ, (∀ x ∈ U, ∀ y ∈ closedBall y₀ r, m ≤ c (x, y)) → ∀ T : U → closedBall y₀ r,
          IsKantorovichOptimalTransportMap
            (fun p : U × closedBall y₀ r ↦ ENNReal.ofReal (c (p.1, p.2) - m))
            ((volume.comap ((↑) : U → E)).withDensity fun x ↦ ENNReal.ofReal (f x))
            ((volume.comap ((↑) : closedBall y₀ r → F)).withDensity
              fun y ↦ ENNReal.ofReal (g y)) T →
          ¬Continuous T := by
  obtain ⟨y₀, r, hr, hY, φ, x₀, hS⟩ :=
    hU.exists_closedBall_not_isPreconnected_cSuperdifferential hc htw hnd h
  have hYK := isCompact_closedBall y₀ r
  have hYc : closedBall y₀ r ⊆ closure (interior (closedBall y₀ r)) :=
    (closure_ball y₀ hr.ne').ge.trans (closure_mono ball_subset_interior_closedBall)
  obtain ⟨hbdd, M, hM⟩ := isBounded_iff_bddBelow_bddAbove.1 (hcb _ hY hYK)
  -- Subtracting its infimum `m₀` makes the cost nonnegative and does not change the section.
  set m₀ := sInf (c '' (U ×ˢ closedBall y₀ r))
  have hmem (z : U × closedBall y₀ r) : c (z.1, z.2) ∈ c '' (U ×ˢ closedBall y₀ r) :=
    mem_image_of_mem c ⟨z.1.property, z.2.property⟩
  have hm₀ (z : U × closedBall y₀ r) : m₀ ≤ c (z.1, z.2) := csInf_le hbdd (hmem z)
  have hshift := cSuperdifferential_add_add (fun z : U × closedBall y₀ r ↦ c (z.1, z.2))
    (fun _ ↦ 0) (fun _ ↦ -m₀) fun x : U ↦ (φ x : EReal)
  simp only [add_zero, EReal.coe_zero, sub_zero, ← sub_eq_add_neg] at hshift
  obtain ⟨f, g, hf, hg, hfpos, hgpos, hμ, hν, hT⟩ :=
    exists_contDiff_density_not_continuous_of_not_isPreconnected hU hYK hYc
      (c := fun z : U × closedBall y₀ r ↦ c (z.1, z.2) - m₀) (φ := fun x : U ↦ (φ x : EReal))
      (x₀ := x₀) ((hc.continuousOn.comp_continuous
        (continuous_subtypeVal.prodMap continuous_subtypeVal)
          fun z ↦ ⟨z.1.property, hY z.2.property⟩).sub continuous_const)
      (fun z ↦ sub_nonneg.2 (hm₀ z))
      ⟨M - m₀, forall_mem_range.2 fun z ↦ sub_le_sub_right (hM (hmem z)) m₀⟩
      (by rwa [hshift])
  refine ⟨y₀, r, hr, hY, f, g, hf, hg, hfpos, hgpos, hμ, hν,
    ⟨m₀, fun x hx y hy ↦ hm₀ (⟨x, hx⟩, ⟨y, hy⟩)⟩, fun m hm T hopt ↦ hT T ?_⟩
  have hmm₀ : m ≤ m₀ := le_csInf ⟨_, hmem (x₀, ⟨y₀, mem_closedBall_self hr.le⟩)⟩
    (forall_mem_image.2 fun z hz ↦ hm z.1 hz.1 z.2 hz.2)
  refine (AEMeasurable.isKantorovichOptimalTransportMap_add_split_iff
    (f := fun _ ↦ ENNReal.ofReal (m₀ - m)) (g := 0) aemeasurable_const aemeasurable_const
    (by simp) (by simp)).1 ?_
  convert hopt using 2 with z
  rw [Pi.zero_apply, add_zero, ← ENNReal.ofReal_add (sub_nonneg.2 (hm₀ z)) (sub_nonneg.2 hmm₀),
    sub_add_sub_cancel]

end TauCeti
