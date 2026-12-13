/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.Direction
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.OrientingCoordinates
import TauCeti.Geometry.Manifold.Morse.Stable.Breaking

/-!
# The orientation of a family of pairs near its broken ends follows the crossing time

Let `X₀` and `X₁` be pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a compact
manifold, `Φ : ℝ → M → M` a Morse–Smale family of maps with `(λ, y) ↦ Φ λ y` of class `C¹`, and
`p`, `r` critical points of `f₀` and `f₁` with `ind p = ind r`. The parametrized intersection
`P` of pairs `(λ, y)` with `λ ∈ [0, 1]`, `y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(r)` is
one-dimensional and oriented at each of its points by
`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`. Its arcs end at the
edges `λ = 0` and `λ = 1` and at configurations broken at the source or at the target. The digon
identity `∂₁ ∘ K + K ∘ ∂₀ = G` for the transition maps of a family of continuations
(`IsParametrizedMorseSmalePair.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_iff`) needs to
know, at each broken configuration, whether the orientation of the arc points towards it or away
from it. This file reads that direction off the time at which the nearby points cross a fixed
level. The edges are treated by
`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.eventually_lt_iff_mul_fst_lt`.

A function `g` on `ℝ × M` increasing along the orientation at a point `w` of `P`, such as an
orienting coordinate (`IsParametrizedMorseSmalePair.exists_isOrientingCoordinates`), orders the
points of `P` near `w` along the orientation. The results below compare this order with the order of
the crossing times.

**At the source.** Near a configuration broken at the source, through a point `y₀` of a trajectory
of `X₀` from `p` to a critical point `a` and a point `z₀` of the rigid parametrized intersection
from `a` to `r`, let `τ` be the time at which the `X₀`-orbit of a point meets the level `f₀ y₀`
(`Flow.levelCrossingTime`). If the points `w` of `P` tend to `z₀` with `Ψ_{τ w.2} w.2 → y₀` for the
flow `Ψ` of `X₀`, then eventually, near `w`, a point `x` of `P` lies above `w` for `g` exactly when
`-ε(y₀) ε(z₀) (τ x.2 - τ w.2) > 0`, and below it exactly when `ε(y₀) ε(z₀) (τ x.2 - τ w.2) > 0`,
where `ε(y₀)` is the sign of the trajectory and `ε(z₀)` that of
the point (`eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_parametrizedSourceBroken`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`).
So the orientation points towards later crossing times when `ε(y₀) ε(z₀) = -1`, and towards earlier
ones when `ε(y₀) ε(z₀) = 1`. The crossing times tend to `-∞` at the configuration
(`TauCeti.IsAdaptedPseudoGradient.tendsto_atTop_of_tendsto_flow_of_mem_stableSet`), so later
crossing times lie away from it.

**At the target.** Near a configuration broken at the target, through a point `z₀` of the rigid
parametrized intersection from `p` to a critical point `b` and a point `x₀` of a trajectory of `X₁`
from `b` to `r`, let `σ` be the time at which the `X₁`-orbit of a point meets the level `f₁ x₀`. If
the points `w` of `P` tend to `z₀` with `Ψ_{σ (Φ w)} (Φ w) → x₀` for the flow `Ψ` of `X₁`, then
eventually, near `w`, a point `x` of `P` lies above `w` for `g` exactly when
`ε(z₀) ε(x₀) (σ (Φ x) - σ (Φ w)) > 0`, and below it exactly when the opposite product is positive,
where `ε(z₀)` is the sign of the point and `ε(x₀)` that of
the trajectory (`eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_parametrizedTargetBroken`, in
the same namespace).
Here the crossing times tend to `+∞` at the configuration, so later crossing times lie towards it.

From these orders `TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.SignedEnds` reads off
which ends of the compactified parametrized intersection are outgoing and which are incoming, for
the oriented count of the endpoints of a compact one-manifold
(`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`).

These come from the sign criteria of
`TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.Direction`, which say that near the
configuration the derivative of `f₀ ∘ Ψ_{-T}` (respectively `f₁ ∘ Ψ_T ∘ Φ`) along a positively
oriented tangent vector of `P` has the sign `-ε(y₀) ε(z₀)` (respectively `ε(z₀) ε(x₀)`). Vectors of
the tangent lines of `P` converging to a vector of the limiting kernel exist because the comparison
maps converge to a surjection
(`ContinuousLinearMap.exists_basis_tendsto_mem_ker_of_surjective`). Two functions with positive
derivatives along the same tangent vector order `P` alike near the point
(`IsParametrizedMorseSmalePair.eventually_lt_iff_lt_of_mvfderiv_pos`), on both sides of it since
`-g` and `-g'` increase along the opposite vector, which gives the order
statements for `f₀ ∘ Ψ_{-T}` and `f₁ ∘ Ψ_T ∘ Φ`
(`eventually_lt_iff_mul_sub_pos_of_parametrizedSourceBroken`,
`eventually_lt_iff_mul_sub_pos_of_parametrizedTargetBroken`). Since `f₀` decreases along the orbits
of `X₀`, a point lies above the level at a time exactly when that time is before its crossing time
(`Flow.pos_mul_apply_flow_levelCrossingTime_sub_iff`), which turns them into the crossing-time
statements.

This is the parametrized counterpart of
`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.CrossingOrder`, for the one-dimensional
intersections of a single pair.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `eventually_lt_iff_mul_sub_pos_of_parametrizedSourceBroken`,
  `eventually_lt_iff_mul_sub_pos_of_parametrizedTargetBroken`: near a broken configuration, the
  orientation orders the parametrized intersection like `-ε(y₀) ε(z₀)` times `f₀ ∘ Ψ_{-T}`,
  respectively `ε(z₀) ε(x₀)` times `f₁ ∘ Ψ_T ∘ Φ`.
* `eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_parametrizedSourceBroken`,
  `eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_parametrizedTargetBroken`: it orders it like
  the same signs times the crossing time of a level.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (the orientation of the ends of the moduli spaces) and
  §4.2 (homotopic continuations give chain homotopic continuation maps).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapters 4 and 6 (orientations, and invariance of Morse homology by continuation).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {Φ : ℝ → M → M}

namespace IsAdaptedPseudoGradient

/-! ### From the sign of a derivative to the order -/

section Order

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p r : M}
  {φp : MorseChart E f₀ p} {φr : MorseChart E f₁ r}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφr

/-- **Functions increasing along the same tangent vector order both sides alike.** Let `z` be a
point of a one-dimensional parametrized intersection and `g`, `g'` functions differentiable at `z`
whose derivatives, read through the unstable frame, are positive on the same vector `v` of the
kernel of the comparison map. Then near `z` the points above `z` for `g` are those above `z` for
`g'`, and likewise below: the second half is the first applied to `-g`, `-g'` and `-v`. -/
private theorem eventually_lt_iff_lt_and_lt_iff_lt_of_mvfderiv_pos
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    {z : ℝ × M} (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p r) {g g' : ℝ × M → ℝ}
    (hg : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) g z)
    (hg' : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) g' z)
    {v : ℝ × ({i // φp.weight i < 0} → ℝ)}
    (hv : v ∈ LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φr Φ z).toLinearMap)
    (hgv : 0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g z).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) v)
    (hg'v : 0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g' z).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) v) :
    ∀ᶠ x in 𝓝[univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r] z,
      (g z < g x ↔ g' z < g' x) ∧ (g x < g z ↔ g' x < g' z) := by
  -- The derivative of `-k` along `-v` is that of `k` along `v`.
  have hneg (k : ℝ × M → ℝ) :
      (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) ((-1 : ℝ) • k) z).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) (-v) =
        (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) k z).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) v := by
    have hk : (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) ((-1 : ℝ) • k) z).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) (-v) =
        (-1 : ℝ) * (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) k z).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) (-v) := by
      rw [mvfderiv_const_smul_field]
      -- `((c • D).comp F) w = c * D.comp F w` by `comp_apply` and `smul_apply`, which hold by
      -- `rfl`; they cannot be rewritten with, since `F` lands in `TangentSpace 𝓘(ℝ, E) z.2`, which
      -- is `E` only up to unfolding, so the composite is type-correct only up to that unfolding.
      rfl
    rw [hk, map_neg, neg_one_mul, neg_neg]
  filter_upwards [IsParametrizedMorseSmalePair.eventually_lt_iff_lt_of_mvfderiv_pos hφp hφr h hf₀
      hΦ hk hz hg hg' hv hgv hg'v,
    IsParametrizedMorseSmalePair.eventually_lt_iff_lt_of_mvfderiv_pos hφp hφr h hf₀ hΦ hk hz
      (hg.const_smul (-1 : ℝ)) (hg'.const_smul (-1 : ℝ)) (neg_mem hv) ((hneg g).symm ▸ hgv)
      ((hneg g').symm ▸ hg'v)] with x hx hx'
  simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, neg_lt_neg_iff] at hx'
  exact ⟨hx, hx'⟩

/-- **From the sign of a derivative along the orientation to the order.** Let `z` be a point of a
one-dimensional parametrized intersection `P` and `u` a nonzero vector of the kernel of the
comparison map at `z`. Suppose that, for each of the vectors `u` and `-u`, it spans a positively
oriented basis of the kernel exactly when `ε dh'` is positive on it, read through the unstable
frame. Then near `z`, a function `g` increasing along the orientation orders `P` like `ε h'`, on
both sides of `z`. -/
private theorem eventually_lt_iff_mul_sub_pos_of_parametrizedOrientation_iff
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    {z : ℝ × M} (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p r)
    {u : ℝ × ({i // φp.weight i < 0} → ℝ)} (hu : hX₀.parametrizedPairComparison hX₁ φp φr Φ z u = 0)
    (hu0 : u ≠ 0) {ε : ℝ} {g h' : ℝ × M → ℝ}
    (hg : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) g z)
    (hh : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) h' z)
    (hpos : ∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φr Φ z))
      (b : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φr Φ z).toLinearMap)),
      (∀ i, (b i : ℝ × ({i // φp.weight i < 0} → ℝ)) = u) →
      (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φr Φ op or hk z hC = b.orientation ↔
        0 < ε * (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) h' z).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) u))
    (hneg : ∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φr Φ z))
      (b : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φr Φ z).toLinearMap)),
      (∀ i, (b i : ℝ × ({i // φp.weight i < 0} → ℝ)) = -u) →
      (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φr Φ op or hk z hC = b.orientation ↔
        0 < ε * (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) h' z).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) (-u)))
    (hgpos : ∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φr Φ z))
      (b : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φr Φ z).toLinearMap)),
      b.orientation = hX₀.parametrizedPairIntersectionOrientation hX₁ φp φr Φ op or hk z hC →
      0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g z).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) (b 0)) :
    ∀ᶠ x in 𝓝[univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r] z,
      (g z < g x ↔ 0 < ε * (h' x - h' z)) ∧ (g x < g z ↔ 0 < -ε * (h' x - h' z)) := by
  have hC := surjective_parametrizedPairComparison hφp hφr h hf₀ hz
  have hk1 := finrank_ker_parametrizedPairComparison hC hk
  have hu0' : (⟨u, hu⟩ : LinearMap.ker
      (hX₀.parametrizedPairComparison hX₁ φp φr Φ z).toLinearMap) ≠ 0 :=
    fun h0 ↦ hu0 (congrArg Subtype.val h0)
  -- One of `u` and `-u` is a positive vector `v` of the kernel, on which both `dg` and `ε dh'` are
  -- positive.
  obtain ⟨v, hv, hgv, hhv⟩ : ∃ v ∈ LinearMap.ker
      (hX₀.parametrizedPairComparison hX₁ φp φr Φ z).toLinearMap,
      0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g z).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) v ∧
      0 < ε * (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) h' z).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) v := by
    rcases exists_basis_orientation_eq_or_neg hk1
      (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φr Φ op or hk z hC) hu0' with
      ⟨β, hβ, ho⟩ | ⟨β, hβ, ho⟩
    · have hβu (i : Fin 1) : (β i : ℝ × ({i // φp.weight i < 0} → ℝ)) = u := by
        rw [Subsingleton.elim i default, hβ]
      refine ⟨u, hu, ?_, (hpos hC β hβu).1 ho.symm⟩
      simpa [hβu] using hgpos hC β ho
    · have hβu (i : Fin 1) : (β i : ℝ × ({i // φp.weight i < 0} → ℝ)) = -u := by
        rw [Subsingleton.elim i default, hβ, Submodule.coe_neg]
      refine ⟨-u, by simp [hu], ?_, (hneg hC β hβu).1 ho.symm⟩
      simpa [hβu] using hgpos hC β ho
  have hεh : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) (ε • h') z := hh.const_smul ε
  have hεv : 0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (ε • h') z).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) v := by
    rw [mvfderiv_const_smul_field]
    exact hhv
  filter_upwards [eventually_lt_iff_lt_and_lt_iff_lt_of_mvfderiv_pos hφp hφr h hf₀ hΦ hk hz hg hεh
    hv hgv hεv] with x hx
  simp only [Pi.smul_apply, smul_eq_mul] at hx
  exact ⟨hx.1.trans (by rw [mul_sub, sub_pos]),
    hx.2.trans (by rw [mul_sub, sub_pos, neg_mul, neg_mul, neg_lt_neg_iff])⟩

end Order

/-! ### At a configuration broken at the source -/

section Source

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p a r : M}
  {φp : MorseChart E f₀ p} {φa : MorseChart E f₀ a} {φr : MorseChart E f₁ r}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφa : ∀ y ∈ φa.toChart.source,
    φa.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φa.toChart y (X₀ y)) =
      fun i ↦ -(φa.weight i * φa.coord (φa.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφa hφr

/-- **Near a configuration broken at the source, the orientation orders the parametrized
intersection like `f₀` read through the flow.** Let `X₀` be Morse–Smale, the family Morse–Smale,
and `p`, `a`, `r` critical points with `ind p = ind a + 1` and `ind r = ind a + 1`. Let `y₀` be a
point of a trajectory of `X₀` from `p` to `a`, `z₀` a point of the rigid parametrized intersection
from `a` to `r`, and `wₙ` points of the parametrized intersection from `p` to `r` tending to `z₀`,
with `Ψ_{-Tₙ} wₙ.2 → y₀` for times `Tₙ → ∞` and the flow `Ψ` of `X₀`. Then eventually, for every
function `g` on `ℝ × M` differentiable at `wₙ` and increasing along the orientation of the
parametrized intersection there, a point `x` of the set of pairs `(λ, y)` with `y ∈ W^u_{X₀}(p)`
and `Φ λ y ∈ W^s_{X₁}(r)` near `wₙ` lies above `wₙ` for `g` exactly when
`-ε(y₀) ε(z₀) (f₀ (Ψ_{-Tₙ} x.2) - f₀ (Ψ_{-Tₙ} wₙ.2)) > 0`, and below it exactly when the opposite
product is positive, where `ε(y₀)` is the sign of the trajectory and `ε(z₀)` that of the point. -/
theorem eventually_lt_iff_mul_sub_pos_of_parametrizedSourceBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    {y₀ : M} {z₀ : ℝ × M} (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ a r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.parametrizedPairSlice hX₁ Φ p r) (hT : Tendsto T l atTop)
    (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n).2) l (𝓝 y₀)) :
    ∀ᶠ n in l, ∀ g : ℝ × M → ℝ, MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) g (w n) →
      (∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)))
        (b : Basis (Fin 1) ℝ
          (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)).toLinearMap)),
        b.orientation =
          hX₀.parametrizedPairIntersectionOrientation hX₁ φp φr Φ op or (by omega) (w n) hC →
        0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g (w n)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (w n).2)) (b 0)) →
      ∀ᶠ x in 𝓝[univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r] w n,
        (g (w n) < g x ↔
          0 < -(hX₀.trajectorySign φp φa op oa hpa y₀ *
              hX₀.parametrizedPairSign hX₁ φa φr Φ oa or har z₀ : ℝ) *
            (f₀ (hX₀.flow (-T n) x.2) - f₀ (hX₀.flow (-T n) (w n).2))) ∧
        (g x < g (w n) ↔
          0 < (hX₀.trajectorySign φp φa op oa hpa y₀ *
              hX₀.parametrizedPairSign hX₁ φa φr Φ oa or har z₀ : ℝ) *
            (f₀ (hX₀.flow (-T n) x.2) - f₀ (hX₀.flow (-T n) (w n).2))) := by
  have hwl' : ∀ᶠ n in l,
      w n ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r :=
    hwl.mono fun _ hn ↦ parametrizedPairSlice_subset_prod_inter_preimage hn
  have hz₀' : z₀ ∈ univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r :=
    parametrizedPairSlice_subset_prod_inter_preimage hz₀
  -- A basis `b₀` of the kernel of the limit of the comparison maps, its negative `b₀'`, and
  -- vectors `vₙ` of the kernels of the comparison maps at `wₙ`, converging to `b₀ 0`.
  have hG := surjective_parametrizedPairComparison_comp_prodMap_snd_trajectoryComparison hφp hφa
    hφr h₀ h hf₀ hpa hy₀ hz₀
  obtain ⟨b₀, b₀', v, hv₁, hv₂, hv⟩ :=
    ContinuousLinearMap.exists_basis_tendsto_mem_ker_of_surjective
      (tendsto_parametrizedPairComparison_of_sourceBroken hφp hφa hφr hf₀ hΦ hy₀ hz₀' hw hwl' hT hy)
      hG (finrank_ker_prod_of_surjective hG (by omega))
  filter_upwards [
    eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_neg_of_sourceBroken
      hφp hφa hφr h₀ h hf₀ hΦ hpa har hy₀ hz₀ op oa or b₀ hw hwl' hT hy hv₁,
    eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_neg_of_sourceBroken
      hφp hφa hφr h₀ h hf₀ hΦ hpa har hy₀ hz₀ op oa or b₀' hw hwl' hT hy hv₂, hv, hwl]
    with n h₁ h₂ ⟨hker, hne⟩ hwn g hg hgpos
  -- The function `f₀ ∘ Ψ_{-Tₙ}` of the second coordinate, whose derivative on `(μ, F_p v)` is that
  -- of `f₀ ∘ Ψ_{-Tₙ}` on `F_p v`.
  have hh : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ)
      ((f₀ ∘ hX₀.flow (-T n)) ∘ Prod.snd) (w n) :=
    ((hf₀.contMDiff.comp (hX₀.contMDiff_flow_apply (-T n))).contMDiffAt.comp (w n)
      contMDiffAt_snd).mdifferentiableAt (by simp)
  have hd (u : ℝ × ({i // φp.weight i < 0} → ℝ)) :
      (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) ((f₀ ∘ hX₀.flow (-T n)) ∘ Prod.snd) (w n)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (w n).2)) u =
        mvfderiv 𝓘(ℝ, E) (f₀ ∘ hX₀.flow (-T n)) (w n).2 (hX₀.unstableFrame φp (w n).2 u.2) :=
    mvfderiv_comp_snd_apply _ _ _
  -- After `hd`, the two sides of each criterion agree up to unfolding of the derivatives.
  filter_upwards [eventually_lt_iff_mul_sub_pos_of_parametrizedOrientation_iff hφp hφr h hf₀ hΦ op
    or (by omega) hwn hker hne hg hh
    (fun hC b hb ↦ (h₁ hC b hb).trans (by rw [← hd]))
    (fun hC b hb ↦ (h₂ hC b hb).trans (by rw [← hd])) hgpos] with x hx
  exact ⟨hx.1, hx.2.trans (by rw [neg_neg]; exact Iff.rfl)⟩

/-- **Near a configuration broken at the source, the orientation orders the parametrized
intersection like the crossing time.** Let `X₀` be Morse–Smale, the family Morse–Smale, and `p`,
`a`, `r` critical points with `ind p = ind a + 1` and `ind r = ind a + 1`. Let `y₀` be a point of a
trajectory of `X₀` from `p` to `a`, `z₀` a point of the rigid parametrized intersection from `a` to
`r`, and `τ` the time at which the orbit of a point under the flow `Ψ` of `X₀` meets the level
`f₀ y₀` (`Flow.levelCrossingTime`). Let `wₙ` be points of the parametrized intersection from `p` to
`r` tending to `z₀` with `Ψ_{τ wₙ.2} wₙ.2 → y₀`. Then eventually, for every function `g` on `ℝ × M`
differentiable at `wₙ` and increasing along the orientation of the parametrized intersection there,
a point `x` of the set of pairs `(λ, y)` with `y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(r)` near `wₙ`
lies above `wₙ` for `g` exactly when `-ε(y₀) ε(z₀) (τ x.2 - τ wₙ.2) > 0`, and below it exactly
when `ε(y₀) ε(z₀) (τ x.2 - τ wₙ.2) > 0`, where `ε(y₀)` is the sign of the trajectory and `ε(z₀)`
that of the point. -/
theorem eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_parametrizedSourceBroken
    (h₀ : hX₀.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    {y₀ : M} {z₀ : ℝ × M} (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ a r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.parametrizedPairSlice hX₁ Φ p r)
    (hy : Tendsto (fun n ↦
      hX₀.flow (Flow.levelCrossingTime hX₀.flow f₀ (f₀ y₀) (w n).2) (w n).2) l (𝓝 y₀)) :
    ∀ᶠ n in l, ∀ g : ℝ × M → ℝ, MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) g (w n) →
      (∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)))
        (b : Basis (Fin 1) ℝ
          (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)).toLinearMap)),
        b.orientation =
          hX₀.parametrizedPairIntersectionOrientation hX₁ φp φr Φ op or (by omega) (w n) hC →
        0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g (w n)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (w n).2)) (b 0)) →
      ∀ᶠ x in 𝓝[univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r] w n,
        (g (w n) < g x ↔
          0 < -(hX₀.trajectorySign φp φa op oa hpa y₀ *
              hX₀.parametrizedPairSign hX₁ φa φr Φ oa or har z₀ : ℝ) *
            (Flow.levelCrossingTime hX₀.flow f₀ (f₀ y₀) x.2 -
              Flow.levelCrossingTime hX₀.flow f₀ (f₀ y₀) (w n).2)) ∧
        (g x < g (w n) ↔
          0 < (hX₀.trajectorySign φp φa op oa hpa y₀ *
              hX₀.parametrizedPairSign hX₁ φa φr Φ oa or har z₀ : ℝ) *
            (Flow.levelCrossingTime hX₀.flow f₀ (f₀ y₀) x.2 -
              Flow.levelCrossingTime hX₀.flow f₀ (f₀ y₀) (w n).2)) := by
  set τ := Flow.levelCrossingTime hX₀.flow f₀ (f₀ y₀)
  have hcont : Continuous f₀ := hf₀.contMDiff.continuous
  obtain ⟨-, hz₀u, -⟩ := mem_parametrizedPairSlice.1 hz₀
  -- The level `f₀ y₀` lies strictly between `f₀ z₀.2 ≤ f₀ a` and `f₀ p`.
  have hIoo := hX₀.mem_Ioo_of_mem_unstableSet_inter_stableSet
    (ne_of_manifoldMorseIndex_eq_add_one hpa) hy₀
  have hzc : f₀ z₀.2 < f₀ y₀ := (Flow.le_of_mem_unstableSet_of_antitone hz₀u
    hcont.continuousAt (hX₀.antitone_flow z₀.2)).trans_lt hIoo.1
  -- The crossing times tend to `-∞`.
  have hT : Tendsto (fun n ↦ -τ (w n).2) l atTop :=
    hX₀.tendsto_atTop_of_tendsto_flow_of_mem_stableSet hy₀.2 hz₀u hzc hy
      (by simpa only [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] using hw.snd_nhds)
  -- Orbits of points of `W^u_{X₀}(p)` below the level cross it, at a unique time.
  have hcross (x : M) (hxu : x ∈ hX₀.flow.unstableSet p) (hxc : f₀ x ≤ f₀ y₀) :
      ∃ t, f₀ (hX₀.flow t x) = f₀ y₀ :=
    Flow.exists_apply_flow_eq_of_mem_unstableSet
      (hcont.comp (hX₀.flow.continuous continuous_id continuous_const)) hcont.continuousAt hxu
      ⟨hxc, hIoo.2⟩
  have hanti (x : M) (hxu : x ∈ hX₀.flow.unstableSet p) (hxc : f₀ x < f₀ p) :
      StrictAnti fun t ↦ f₀ (hX₀.flow t x) :=
    hX₀.strictAnti_flow_of_mfderiv_ne_zero fun h0 ↦
      hxc.ne (by rw [hX₀.eq_of_mem_unstableSet_of_mfderiv_eq_zero h0 hxu])
  filter_upwards [eventually_lt_iff_mul_sub_pos_of_parametrizedSourceBroken hφp hφa hφr h₀ h hf₀ hΦ
      hpa har hy₀ hz₀ op oa or hw hwl hT (by simpa only [neg_neg] using hy),
    hw.snd_nhds.eventually ((hcont.tendsto z₀.2).eventually (gt_mem_nhds hzc)), hwl]
    with n hn hwc hwn g hg hgpos
  obtain ⟨-, hwu, -⟩ := mem_parametrizedPairSlice.1 hwn
  have hn' := hn g hg hgpos
  simp only [neg_neg] at hn'
  filter_upwards [hn', self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (((hcont.comp continuous_snd).tendsto (w n)).eventually (gt_mem_nhds hwc))]
    with x hx hxS hxc
  have hσ := Flow.pos_mul_apply_flow_levelCrossingTime_sub_iff (hcross _ hwu hwc.le)
    (hanti x.2 hxS.1.2 (hxc.trans hIoo.2)) (hcross x.2 hxS.1.2 hxc.le)
  exact ⟨hx.1.trans (hσ _), hx.2.trans (hσ _)⟩

end Source

/-! ### At a configuration broken at the target -/

section Target

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p b r : M}
  {φp : MorseChart E f₀ p} {φb : MorseChart E f₁ b} {φr : MorseChart E f₁ r}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφb : ∀ y ∈ φb.toChart.source,
    φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₁ y)) =
      fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφb hφr

/-- **Near a configuration broken at the target, the orientation orders the parametrized
intersection like `f₁` read through the flow.** Let `X₁` be Morse–Smale, the family Morse–Smale,
and `p`, `b`, `r` critical points with `ind b = ind p + 1` and `ind b = ind r + 1`. Let `z₀` be a
point of the rigid parametrized intersection from `p` to `b`, `x₀` a point of a trajectory of `X₁`
from `b` to `r`, and `wₙ` points of the parametrized intersection from `p` to `r` tending to `z₀`,
with `Ψ_{Tₙ} (Φ wₙ) → x₀` for times `Tₙ → ∞` and the flow `Ψ` of `X₁`. Then eventually, for every
function `g` on `ℝ × M` differentiable at `wₙ` and increasing along the orientation of the
parametrized intersection there, a point `x` of the set of pairs `(λ, y)` with `y ∈ W^u_{X₀}(p)`
and `Φ λ y ∈ W^s_{X₁}(r)` near `wₙ` lies above `wₙ` for `g` exactly when
`ε(z₀) ε(x₀) (f₁ (Ψ_{Tₙ} (Φ x)) - f₁ (Ψ_{Tₙ} (Φ wₙ))) > 0`, and below it exactly when the opposite
product is positive, where `ε(z₀)` is the sign of the point and `ε(x₀)` that of the trajectory. -/
theorem eventually_lt_iff_mul_sub_pos_of_parametrizedTargetBroken (h₁ : hX₁.IsMorseSmale)
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    {z₀ : ℝ × M} {x₀ : M} (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ p b)
    (hx₀ : x₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.parametrizedPairSlice hX₁ Φ p r) (hT : Tendsto T l atTop)
    (hx : Tendsto (fun n ↦ hX₁.flow (T n) (Φ (w n).1 (w n).2)) l (𝓝 x₀)) :
    ∀ᶠ n in l, ∀ g : ℝ × M → ℝ, MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) g (w n) →
      (∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)))
        (e : Basis (Fin 1) ℝ
          (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)).toLinearMap)),
        e.orientation =
          hX₀.parametrizedPairIntersectionOrientation hX₁ φp φr Φ op or (by omega) (w n) hC →
        0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g (w n)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (w n).2)) (e 0)) →
      ∀ᶠ x in 𝓝[univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r] w n,
        (g (w n) < g x ↔
          0 < (hX₀.parametrizedPairSign hX₁ φp φb Φ op ob hpb z₀ *
              hX₁.trajectorySign φb φr ob or hbr x₀ : ℝ) *
            (f₁ (hX₁.flow (T n) (Φ x.1 x.2)) - f₁ (hX₁.flow (T n) (Φ (w n).1 (w n).2)))) ∧
        (g x < g (w n) ↔
          0 < -(hX₀.parametrizedPairSign hX₁ φp φb Φ op ob hpb z₀ *
              hX₁.trajectorySign φb φr ob or hbr x₀ : ℝ) *
            (f₁ (hX₁.flow (T n) (Φ x.1 x.2)) - f₁ (hX₁.flow (T n) (Φ (w n).1 (w n).2)))) := by
  have hwl' : ∀ᶠ n in l,
      w n ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r :=
    hwl.mono fun _ hn ↦ parametrizedPairSlice_subset_prod_inter_preimage hn
  have hz₀' : z₀ ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b :=
    parametrizedPairSlice_subset_prod_inter_preimage hz₀
  -- A basis `e₀` of the kernel of the limit of the comparison maps, its negative `e₀'`, and
  -- vectors `vₙ` of the kernels of the comparison maps at `wₙ`, converging to `e₀ 0`.
  have hG := surjective_snd_comp_trajectoryComparison_comp_parametrizedPairComparison hφp hφb hφr
    h₁ h hf₀ hf₁ hbr hz₀ hx₀
  obtain ⟨e₀, e₀', v, hv₁, hv₂, hv⟩ :=
    ContinuousLinearMap.exists_basis_tendsto_mem_ker_of_surjective
      (tendsto_parametrizedPairComparison_of_targetBroken hφp hφb hφr hf₀ hf₁ hΦ hz₀' hx₀ hw hwl'
        hT hx)
      hG (finrank_ker_prod_of_surjective hG (by omega))
  filter_upwards [
    eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_of_targetBroken
      hφp hφb hφr h₁ h hf₀ hf₁ hΦ hpb hbr hz₀ hx₀ op ob or e₀ hw hwl' hT hx hv₁,
    eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_of_targetBroken
      hφp hφb hφr h₁ h hf₀ hf₁ hΦ hpb hbr hz₀ hx₀ op ob or e₀' hw hwl' hT hx hv₂, hv, hwl]
    with n h₁ h₂ ⟨hker, hne⟩ hwn g hg hgpos
  have hh : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ)
      (f₁ ∘ hX₁.flow (T n) ∘ uncurry Φ) (w n) :=
    (((hf₁.contMDiff.comp (hX₁.contMDiff_flow_apply (T n))).of_le (by simp)).comp
      hΦ).mdifferentiableAt one_ne_zero
  exact eventually_lt_iff_mul_sub_pos_of_parametrizedOrientation_iff hφp hφr h hf₀ hΦ op or
    (by omega) hwn hker hne hg hh h₁ h₂ hgpos

/-- **Near a configuration broken at the target, the orientation orders the parametrized
intersection like the crossing time.** Let `X₁` be Morse–Smale, the family Morse–Smale, and `p`,
`b`, `r` critical points with `ind b = ind p + 1` and `ind b = ind r + 1`. Let `z₀` be a point of
the rigid parametrized intersection from `p` to `b`, `x₀` a point of a trajectory of `X₁` from `b`
to `r`, and `σ` the time at which the orbit of a point under the flow `Ψ` of `X₁` meets the level
`f₁ x₀` (`Flow.levelCrossingTime`). Let `wₙ` be points of the parametrized intersection from `p` to
`r` tending to `z₀` with `Ψ_{σ (Φ wₙ)} (Φ wₙ) → x₀`. Then eventually, for every function `g` on
`ℝ × M` differentiable at `wₙ` and increasing along the orientation of the parametrized intersection
there, a point `x` of the set of pairs `(λ, y)` with `y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(r)`
near `wₙ` lies above `wₙ` for `g` exactly when `ε(z₀) ε(x₀) (σ (Φ x) - σ (Φ wₙ)) > 0`, and below
it exactly when `-ε(z₀) ε(x₀) (σ (Φ x) - σ (Φ wₙ)) > 0`, where `ε(z₀)` is the sign of the point and
`ε(x₀)` that of the trajectory. -/
theorem eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_parametrizedTargetBroken
    (h₁ : hX₁.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    {z₀ : ℝ × M} {x₀ : M} (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ p b)
    (hx₀ : x₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.parametrizedPairSlice hX₁ Φ p r)
    (hx : Tendsto (fun n ↦ hX₁.flow (Flow.levelCrossingTime hX₁.flow f₁ (f₁ x₀)
      (Φ (w n).1 (w n).2)) (Φ (w n).1 (w n).2)) l (𝓝 x₀)) :
    ∀ᶠ n in l, ∀ g : ℝ × M → ℝ, MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) g (w n) →
      (∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)))
        (e : Basis (Fin 1) ℝ
          (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)).toLinearMap)),
        e.orientation =
          hX₀.parametrizedPairIntersectionOrientation hX₁ φp φr Φ op or (by omega) (w n) hC →
        0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g (w n)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (w n).2)) (e 0)) →
      ∀ᶠ x in 𝓝[univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r] w n,
        (g (w n) < g x ↔
          0 < (hX₀.parametrizedPairSign hX₁ φp φb Φ op ob hpb z₀ *
              hX₁.trajectorySign φb φr ob or hbr x₀ : ℝ) *
            (Flow.levelCrossingTime hX₁.flow f₁ (f₁ x₀) (Φ x.1 x.2) -
              Flow.levelCrossingTime hX₁.flow f₁ (f₁ x₀) (Φ (w n).1 (w n).2))) ∧
        (g x < g (w n) ↔
          0 < -(hX₀.parametrizedPairSign hX₁ φp φb Φ op ob hpb z₀ *
              hX₁.trajectorySign φb φr ob or hbr x₀ : ℝ) *
            (Flow.levelCrossingTime hX₁.flow f₁ (f₁ x₀) (Φ x.1 x.2) -
              Flow.levelCrossingTime hX₁.flow f₁ (f₁ x₀) (Φ (w n).1 (w n).2))) := by
  set σ := Flow.levelCrossingTime hX₁.flow f₁ (f₁ x₀)
  have hcont : Continuous f₁ := hf₁.contMDiff.continuous
  obtain ⟨-, -, hz₀s⟩ := mem_parametrizedPairSlice.1 hz₀
  have hΦw : Tendsto (fun n ↦ Φ (w n).1 (w n).2) l (𝓝 (Φ z₀.1 z₀.2)) :=
    (hΦ.continuous.tendsto z₀).comp hw
  -- The level `f₁ x₀` lies strictly between `f₁ r` and `f₁ b ≤ f₁ (Φ z₀)`.
  have hIoo := hX₁.mem_Ioo_of_mem_unstableSet_inter_stableSet
    (ne_of_manifoldMorseIndex_eq_add_one hbr) hx₀
  have hzy : f₁ x₀ < f₁ (Φ z₀.1 z₀.2) := hIoo.2.trans_le (Flow.le_of_mem_stableSet_of_antitone
    hz₀s hcont.continuousAt (hX₁.antitone_flow _))
  -- The crossing times tend to `+∞`.
  have hT : Tendsto (fun n ↦ σ (Φ (w n).1 (w n).2)) l atTop :=
    hX₁.tendsto_atTop_of_tendsto_flow_of_mem_stableSet hz₀s hx₀.1 hzy hΦw hx
  -- Orbits of points of `W^s_{X₁}(r)` above the level cross it, at a unique time.
  have hcross (x : M) (hxs : x ∈ hX₁.flow.stableSet r) (hxc : f₁ x₀ ≤ f₁ x) :
      ∃ t, f₁ (hX₁.flow t x) = f₁ x₀ :=
    Flow.exists_apply_flow_eq_of_mem_stableSet
      (hcont.comp (hX₁.flow.continuous continuous_id continuous_const)) hcont.continuousAt hxs
      ⟨hIoo.1, hxc⟩
  have hanti (x : M) (hxs : x ∈ hX₁.flow.stableSet r) (hxc : f₁ r < f₁ x) :
      StrictAnti fun t ↦ f₁ (hX₁.flow t x) :=
    hX₁.strictAnti_flow_of_mfderiv_ne_zero fun h0 ↦
      hxc.ne' (by rw [hX₁.eq_of_mem_stableSet_of_mfderiv_eq_zero h0 hxs])
  filter_upwards [eventually_lt_iff_mul_sub_pos_of_parametrizedTargetBroken hφp hφb hφr h₁ h hf₀
      hf₁ hΦ hpb hbr hz₀ hx₀ op ob or hw hwl hT hx,
    hΦw.eventually ((hcont.tendsto _).eventually (lt_mem_nhds hzy)), hwl]
    with n hn hwc hwn g hg hgpos
  obtain ⟨-, -, hws⟩ := mem_parametrizedPairSlice.1 hwn
  filter_upwards [hn g hg hgpos, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (((hcont.comp hΦ.continuous).tendsto (w n)).eventually (lt_mem_nhds hwc))]
    with x hx hxS hxc
  have hσ := Flow.pos_mul_apply_flow_levelCrossingTime_sub_iff (hcross _ hws hwc.le)
    (hanti (Φ x.1 x.2) hxS.2 (hIoo.1.trans hxc)) (hcross (Φ x.1 x.2) hxS.2 hxc.le)
  exact ⟨hx.1.trans (hσ _), hx.2.trans (hσ _)⟩

end Target

end IsAdaptedPseudoGradient

end TauCeti
