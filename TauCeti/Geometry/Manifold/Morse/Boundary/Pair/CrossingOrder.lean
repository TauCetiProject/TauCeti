/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Direction
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.OrientingCoordinates
import TauCeti.Geometry.Manifold.Morse.Stable.Breaking

/-!
# The orientation of a Morse–Smale pair near its broken ends follows the crossing time

Let `X₀` and `X₁` be pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a compact
manifold, forming a Morse–Smale pair, and `p`, `r` critical points with `ind p = ind r + 1`. The
intersection `S = W^u_{X₀}(p) ∩ W^s_{X₁}(r)` is one-dimensional and oriented at each of its points
by `TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`. Its arcs end at configurations
broken at the source or at the target, and the integral continuation chain map identity
`∂₁ ∘ Φ = Φ ∘ ∂₀` (`IsMorseSmalePair.signedMorseBoundary_comp_signedPairMap_eq_iff`) needs to know,
at each such configuration, whether the orientation of the arc points towards it or away from it.
This file reads that direction off the time at which the nearby points cross a fixed level.

A function `g` increasing along the orientation at a point `w` of `S`, such as an orienting
coordinate (`IsMorseSmalePair.exists_isOrientingCoordinates`), orders the points of `S` near `w`
along the orientation. The results below compare this order with the order of the crossing times.

**At the source.** Near a configuration broken at the source, through a point `y₀` of a trajectory
of `X₀` from `p` to a critical point `a` and a point `z₀` of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`, let `τ` be
the time at which the `X₀`-orbit of a point meets the level `f₀ y₀`
(`Flow.levelCrossingTime`). If the points `w` of `S` tend to `z₀` with `Φ_{τ w} w → y₀`, then
eventually, near `w`, a point `x` of `S` lies above `w` for `g` exactly when
`ε(y₀) ε(z₀) (τ x - τ w) > 0`, where `ε(y₀)` is the sign of the trajectory and `ε(z₀)` that of the
point (`IsAdaptedPseudoGradient.eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_sourceBroken`).
So the orientation points towards later crossing times when `ε(y₀) ε(z₀) = 1`, and towards earlier
ones when `ε(y₀) ε(z₀) = -1`. The crossing times tend to `-∞` at the configuration
(`TauCeti.IsAdaptedPseudoGradient.tendsto_atTop_of_tendsto_flow_of_mem_stableSet`), so later
crossing times lie away from it.

**At the target.** Near a configuration broken at the target, through a point `y₀` of
`W^u_{X₀}(p) ∩ W^s_{X₁}(b)` and a point `z₀` of a trajectory of `X₁` from a critical point `b` to
`r`, let `σ` be the time at which the `X₁`-orbit of a point meets the level `f₁ z₀`. If the points
`w` of `S` tend to `y₀` with `Ψ_{σ w} w → z₀`, then eventually, near `w`, a point `x` of `S` lies
above `w` for `g` exactly when `ε(y₀) ε(z₀) (σ x - σ w) > 0`, where `ε(y₀)` is the sign of the point
and `ε(z₀)` that of the trajectory
(`IsAdaptedPseudoGradient.eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_targetBroken`). Here
the crossing times tend to `+∞` at the configuration, so later crossing times lie towards it.

Reading off, from these orders, which ends of the compactified intersection are outgoing and which
are incoming, as the oriented count of the endpoints of a compact one-manifold
(`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`)
requires, is not done here.

These come from the sign criteria of `TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Direction`,
which say that near the configuration the derivative of `f₀ ∘ Φ_{-T}` (respectively `f₁ ∘ Ψ_T`)
along a positively oriented tangent vector of `S` has the sign `ε(y₀) ε(z₀)`. Vectors of the
tangent lines of `S` converging to a vector of the limiting kernel exist because the comparison
maps converge to a surjection
(`ContinuousLinearMap.exists_tendsto_and_eventually_apply_eq_zero_of_surjective`).
Two functions with positive derivatives along the same tangent vector order `S` alike near the
point (`IsMorseSmalePair.eventually_lt_iff_lt_of_mvfderiv_pos`), which gives the order statements
for `f₀ ∘ Φ_{-T}` and `f₁ ∘ Ψ_T` (`eventually_lt_iff_mul_sub_pos_of_sourceBroken`,
`eventually_lt_iff_mul_sub_pos_of_targetBroken`). Since `f₀` decreases along the orbits of `X₀`, a
point lies above the level at a time exactly when that time is before its crossing time
(`Flow.sign_apply_flow_sub_eq_sign_levelCrossingTime_sub`), which turns them into the crossing-time
statements.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `eventually_lt_iff_mul_sub_pos_of_sourceBroken`,
  `eventually_lt_iff_mul_sub_pos_of_targetBroken`: near a broken configuration, the orientation
  orders the intersection like `ε(y₀) ε(z₀)` times the function read through the flow.
* `eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_sourceBroken`,
  `eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_targetBroken`: it orders it like
  `ε(y₀) ε(z₀)` times the crossing time of a level.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (the orientation of the ends of the moduli spaces) and
  §4.1 (continuation maps).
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
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- Near a surjection `L₀` with a one-dimensional kernel: a basis `b₀` of that kernel, the basis
`b₀'` made of the negative of its vector, and vectors `v n ≠ 0` of the kernels of maps `L n`
tending to `L₀`, converging to the vector of `b₀`, so that `-v n` converges to that of `b₀'`. -/
private theorem exists_basis_tendsto_mem_ker {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {ι : Type*} {l : Filter ι} {L : ι → F →L[ℝ] G} {L₀ : F →L[ℝ] G}
    (hL : Tendsto L l (𝓝 L₀)) (hL₀ : Surjective L₀)
    (hk : finrank ℝ (LinearMap.ker L₀.toLinearMap) = 1) :
    ∃ (b₀ b₀' : Basis (Fin 1) ℝ (LinearMap.ker L₀.toLinearMap)) (v : ι → F),
      Tendsto (fun n (_ : Fin 1) ↦ v n) l (𝓝 fun i ↦ (b₀ i : F)) ∧
      Tendsto (fun n (_ : Fin 1) ↦ -v n) l (𝓝 fun i ↦ (b₀' i : F)) ∧
      ∀ᶠ n in l, L n (v n) = 0 ∧ v n ≠ 0 := by
  set b₀ := finBasisOfFinrankEq ℝ _ hk
  obtain ⟨v, hv, hvker⟩ :=
    ContinuousLinearMap.exists_tendsto_and_eventually_apply_eq_zero_of_surjective hL hL₀
      (LinearMap.mem_ker.1 (b₀ 0).property)
  refine ⟨b₀, FiniteDimensional.basisSingleton (Fin 1) hk (-b₀ 0) (neg_ne_zero.2 (b₀.ne_zero 0)),
    v, tendsto_pi_nhds.2 fun i ↦ by rw [Subsingleton.elim i 0]; exact hv,
    tendsto_pi_nhds.2 fun i ↦ by
      simpa only [FiniteDimensional.basisSingleton_apply, Submodule.coe_neg] using hv.neg,
    hvker.and (hv.eventually_ne fun h0 ↦ b₀.ne_zero 0 (Subtype.ext h0))⟩

/-- **From the order of the levels to the order of the crossing times.** Near a point `w` whose
orbit meets the level `c`, if the nearby orbits are strictly decreasing for `f` and meet the level,
an order statement in `f (φ_{τ w} x) - f (φ_{τ w} w)`, for the crossing time `τ` of `c`, is one in
`τ x - τ w`: the orbit of `x` lies above the level at a time exactly when the time is before its
crossing (`Flow.sign_apply_flow_sub_eq_sign_levelCrossingTime_sub`). -/
private theorem eventually_iff_mul_levelCrossingTime_sub_pos {X : Type*} [TopologicalSpace X]
    {φ : Flow ℝ X} {f : X → ℝ} {c ε : ℝ} {s : Set X} {w : X} {P : X → Prop}
    (hw : ∃ t, f (φ t w) = c)
    (hx : ∀ᶠ x in 𝓝[s] w, StrictAnti (fun t ↦ f (φ t x)) ∧ ∃ t, f (φ t x) = c)
    (h : ∀ᶠ x in 𝓝[s] w, (P x ↔ 0 < ε * (f (φ (Flow.levelCrossingTime φ f c w) x) -
      f (φ (Flow.levelCrossingTime φ f c w) w)))) :
    ∀ᶠ x in 𝓝[s] w,
      (P x ↔ 0 < ε * (Flow.levelCrossingTime φ f c x - Flow.levelCrossingTime φ f c w)) := by
  filter_upwards [hx, h] with x ⟨hanti, hcross⟩ hx
  rw [hx, Flow.apply_flow_levelCrossingTime hw, ← sign_eq_one_iff, ← sign_eq_one_iff,
    sign_mul _ (_ - _), sign_mul _ (_ - _),
    Flow.sign_apply_flow_sub_eq_sign_levelCrossingTime_sub hanti hcross]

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

/-- **From the sign of a derivative along the orientation to the order.** Let `z` be a point of a
one-dimensional intersection `S = W^u_{X₀}(p) ∩ W^s_{X₁}(r)` and `u` a nonzero vector of the
kernel of the comparison map at `z`. Suppose that, for each of the vectors `u` and `-u`, it spans a
positively oriented basis of the kernel exactly when `ε dh(F_p ·)` is positive on it. Then near
`z`, a function `g` increasing along the orientation orders `S` like `ε h`. -/
private theorem eventually_lt_iff_mul_sub_pos_of_orientation_iff
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) {z : M}
    (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) {u : {i // φp.weight i < 0} → ℝ}
    (hu : hX₀.pairComparison hX₁ φp φr z u = 0) (hu0 : u ≠ 0) {ε : ℝ} {g h' : M → ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g z) (hh : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) h' z)
    (hpos : ∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr z))
      (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap)),
      (∀ i, (b i : {i // φp.weight i < 0} → ℝ) = u) →
      (hX₀.pairIntersectionOrientation hX₁ φp φr op or hk z hC = b.orientation ↔
        0 < ε * mvfderiv 𝓘(ℝ, E) h' z (hX₀.unstableFrame φp z u)))
    (hneg : ∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr z))
      (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap)),
      (∀ i, (b i : {i // φp.weight i < 0} → ℝ) = -u) →
      (hX₀.pairIntersectionOrientation hX₁ φp φr op or hk z hC = b.orientation ↔
        0 < ε * mvfderiv 𝓘(ℝ, E) h' z (hX₀.unstableFrame φp z (-u))))
    (hgpos : ∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr z))
      (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap)),
      b.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or hk z hC →
      0 < mvfderiv 𝓘(ℝ, E) g z (hX₀.unstableFrame φp z (b 0))) :
    ∀ᶠ x in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] z,
      (g z < g x ↔ 0 < ε * (h' x - h' z)) := by
  have hC := surjective_pairComparison hφp hφr h hf₀ hz
  -- The basis of the kernel made of `u`, and the one made of `-u`, of the opposite orientation.
  have hk1 := finrank_ker_pairComparison hC hk
  have hu0' : (⟨u, hu⟩ : LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap) ≠ 0 :=
    fun h0 ↦ hu0 (congrArg Subtype.val h0)
  set b := FiniteDimensional.basisSingleton (Fin 1) hk1 _ hu0'
  have hb (i : Fin 1) : (b i : {i // φp.weight i < 0} → ℝ) = u := by
    simp [b, FiniteDimensional.basisSingleton_apply]
  set b' := FiniteDimensional.basisSingleton (Fin 1) hk1 _ (neg_ne_zero.2 hu0')
  have hb' (i : Fin 1) : (b' i : {i // φp.weight i < 0} → ℝ) = -u := by
    simp [b', FiniteDimensional.basisSingleton_apply]
  have hob' : b'.orientation = -b.orientation := orientation_basisSingleton_neg hk1 _
  -- One of `u` and `-u` is a positive vector `v` of the kernel, on which both `dg` and `ε dh'` are
  -- positive.
  obtain ⟨v, hv, hgv, hhv⟩ : ∃ v ∈ LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap,
      0 < mvfderiv 𝓘(ℝ, E) g z (hX₀.unstableFrame φp z v) ∧
        0 < ε * mvfderiv 𝓘(ℝ, E) h' z (hX₀.unstableFrame φp z v) := by
    rcases b.orientation_eq_or_eq_neg (hX₀.pairIntersectionOrientation hX₁ φp φr op or hk z hC)
      with ho | ho
    · refine ⟨u, hu, ?_, (hpos hC b hb).1 ho⟩
      simpa [hb] using hgpos hC b ho.symm
    · rw [← hob'] at ho
      refine ⟨-u, by simp [hu], ?_, (hneg hC b' hb').1 ho⟩
      simpa [hb'] using hgpos hC b' ho.symm
  have hεh : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (ε • h') z := hh.const_smul ε
  have hεv : 0 < mvfderiv 𝓘(ℝ, E) (ε • h') z (hX₀.unstableFrame φp z v) := by
    rw [mvfderiv_const_smul_field, smul_apply]
    exact hhv
  filter_upwards [IsMorseSmalePair.eventually_lt_iff_lt_of_mvfderiv_pos hφp hφr h hf₀ hk hz hg hεh
    hv hgv hεv] with x hx
  rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_sub, sub_pos]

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

/-- **Near a configuration broken at the source, the orientation orders the intersection like `f₀`
read through the flow.** Let `X₀` be Morse–Smale, forming a Morse–Smale pair with `X₁`, and `p`,
`a`, `r` critical points with `ind p = ind a + 1` and `ind a = ind r`. Let `y₀` be a point of a
trajectory of `X₀` from `p` to `a`, `z₀` a point of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`, and
`wₙ ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(r)` points tending to `z₀` with `Φ_{-Tₙ} wₙ → y₀` for times `Tₙ → ∞`
and the flow `Φ` of `X₀`. Then eventually, for every function `g` differentiable at `wₙ` and
increasing along the orientation of the intersection there, a point `x` of the intersection near
`wₙ` lies above `wₙ` for `g` exactly when `ε(y₀) ε(z₀) (f₀ (Φ_{-Tₙ} x) - f₀ (Φ_{-Tₙ} wₙ)) > 0`,
where `ε(y₀)` is the sign of the trajectory and `ε(z₀)` that of the point. -/
theorem eventually_lt_iff_mul_sub_pos_of_sourceBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ r) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) (hT : Tendsto T l atTop)
    (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n)) l (𝓝 y₀)) :
    ∀ᶠ n in l, ∀ g : M → ℝ, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g (w n) →
      (∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr (w n)))
        (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr (w n)).toLinearMap)),
        b.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or (by omega) (w n) hC →
        0 < mvfderiv 𝓘(ℝ, E) g (w n) (hX₀.unstableFrame φp (w n) (b 0))) →
      ∀ᶠ x in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] w n,
        (g (w n) < g x ↔
          0 < (hX₀.trajectorySign φp φa op oa hpa y₀ * hX₀.pairSign hX₁ φa φr oa or har z₀ : ℝ) *
            (f₀ (hX₀.flow (-T n) x) - f₀ (hX₀.flow (-T n) (w n)))) := by
  -- A basis `b₀` of the kernel of the limit of the comparison maps, its negative `b₀'`, and
  -- vectors `vₙ` of the kernels of the comparison maps at `wₙ`, converging to `b₀ 0`.
  have hG := surjective_pairComparison_comp_snd_trajectoryComparison hφp hφa hφr h₀ h hf₀ hpa hy₀
    hz₀
  obtain ⟨b₀, b₀', v, hv₁, hv₂, hv⟩ := exists_basis_tendsto_mem_ker
    (tendsto_pairComparison_of_sourceBroken hφp hφa hφr hf₀ hy₀ hz₀ hw hwl hT hy) hG
    (finrank_ker_pairComparison_comp_snd_trajectoryComparison hG hpa har)
  filter_upwards [
    eventually_pairIntersectionOrientation_eq_iff_mvfderiv_comp_flow_neg_of_sourceBroken hφp hφa
      hφr h₀ h hf₀ hpa har hy₀ hz₀ op oa or b₀ hw hwl hT hy hv₁,
    eventually_pairIntersectionOrientation_eq_iff_mvfderiv_comp_flow_neg_of_sourceBroken hφp hφa
      hφr h₀ h hf₀ hpa har hy₀ hz₀ op oa or b₀' hw hwl hT hy hv₂, hv, hwl]
    with n h₁ h₂ ⟨hker, hne⟩ hwn g hg hgpos
  have hh : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (f₀ ∘ hX₀.flow (-T n)) (w n) :=
    (hf₀.contMDiff.contMDiffAt.comp (w n)
      (hX₀.contMDiff_flow_apply (-T n)).contMDiffAt).mdifferentiableAt
      (by simp)
  exact eventually_lt_iff_mul_sub_pos_of_orientation_iff hφp hφr h hf₀ op or (by omega) hwn hker
    hne hg hh h₁ h₂ hgpos

/-- **Near a configuration broken at the source, the orientation orders the intersection like the
crossing time.** Let `X₀` be Morse–Smale, forming a Morse–Smale pair with `X₁`, and `p`, `a`, `r`
critical points with `ind p = ind a + 1` and `ind a = ind r`. Let `y₀` be a point of a trajectory
of `X₀` from `p` to `a`, `z₀` a point of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`, and `τ` the time at which the
orbit of a point under the flow `Φ` of `X₀` meets the level `f₀ y₀` (`Flow.levelCrossingTime`).
Let `wₙ ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(r)` be points tending to `z₀` with `Φ_{τ wₙ} wₙ → y₀`. Then
eventually, for every function `g` differentiable at `wₙ` and increasing along the orientation of
the intersection there, a point `x` of the intersection near `wₙ` lies above `wₙ` for `g` exactly
when `ε(y₀) ε(z₀) (τ x - τ wₙ) > 0`, where `ε(y₀)` is the sign of the trajectory and `ε(z₀)` that of
the point. -/
theorem eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_sourceBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ r) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    {ι : Type*} {l : Filter ι} {w : ι → M} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)
    (hy : Tendsto (fun n ↦ hX₀.flow (Flow.levelCrossingTime hX₀.flow f₀ (f₀ y₀) (w n)) (w n)) l
      (𝓝 y₀)) :
    ∀ᶠ n in l, ∀ g : M → ℝ, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g (w n) →
      (∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr (w n)))
        (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr (w n)).toLinearMap)),
        b.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or (by omega) (w n) hC →
        0 < mvfderiv 𝓘(ℝ, E) g (w n) (hX₀.unstableFrame φp (w n) (b 0))) →
      ∀ᶠ x in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] w n,
        (g (w n) < g x ↔
          0 < (hX₀.trajectorySign φp φa op oa hpa y₀ * hX₀.pairSign hX₁ φa φr oa or har z₀ : ℝ) *
            (Flow.levelCrossingTime hX₀.flow f₀ (f₀ y₀) x -
              Flow.levelCrossingTime hX₀.flow f₀ (f₀ y₀) (w n))) := by
  set τ := Flow.levelCrossingTime hX₀.flow f₀ (f₀ y₀)
  have hcont : Continuous f₀ := hf₀.contMDiff.continuous
  -- The level `f₀ y₀` lies strictly between `f₀ z₀ ≤ f₀ a` and `f₀ p`.
  have hIoo := hX₀.mem_Ioo_of_mem_unstableSet_inter_stableSet
    (ne_of_manifoldMorseIndex_eq_add_one hpa) hy₀
  have hzc : f₀ z₀ < f₀ y₀ := (Flow.le_of_mem_unstableSet_of_antitone hz₀.1 hcont.continuousAt
    (hX₀.antitone_flow z₀)).trans_lt hIoo.1
  -- The crossing times tend to `-∞`.
  have hT : Tendsto (fun n ↦ -τ (w n)) l atTop :=
    hX₀.tendsto_atTop_of_tendsto_flow_of_mem_stableSet hy₀.2 hz₀.1 hzc hy
      (by simpa only [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] using hw)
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
  filter_upwards [eventually_lt_iff_mul_sub_pos_of_sourceBroken hφp hφa hφr h₀ h hf₀ hpa har hy₀
      hz₀ op oa or hw hwl hT (by simpa only [neg_neg] using hy),
    hw.eventually ((hcont.tendsto z₀).eventually (gt_mem_nhds hzc)), hwl]
    with n hn hwc hwn g hg hgpos
  refine eventually_iff_mul_levelCrossingTime_sub_pos (hcross _ hwn.1 hwc.le) ?_
    (by simpa only [neg_neg] using hn g hg hgpos)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    ((hcont.tendsto (w n)).eventually (gt_mem_nhds hwc))] with x hxS hxc
  exact ⟨hanti x hxS.1 (hxc.trans hIoo.2), hcross x hxS.1 hxc.le⟩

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

/-- **Near a configuration broken at the target, the orientation orders the intersection like `f₁`
read through the flow.** Let `X₁` be Morse–Smale, forming a Morse–Smale pair with `X₀`, and `p`,
`b`, `r` critical points with `ind p = ind b` and `ind b = ind r + 1`. Let `y₀` be a point of
`W^u_{X₀}(p) ∩ W^s_{X₁}(b)`, `z₀` a point of a trajectory of `X₁` from `b` to `r`, and
`wₙ ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(r)` points tending to `y₀` with `Ψ_{Tₙ} wₙ → z₀` for times `Tₙ → ∞`
and the flow `Ψ` of `X₁`. Then eventually, for every function `g` differentiable at `wₙ` and
increasing along the orientation of the intersection there, a point `x` of the intersection near
`wₙ` lies above `wₙ` for `g` exactly when `ε(y₀) ε(z₀) (f₁ (Ψ_{Tₙ} x) - f₁ (Ψ_{Tₙ} wₙ)) > 0`, where
`ε(y₀)` is the sign of the point and `ε(z₀)` that of the trajectory. -/
theorem eventually_lt_iff_mul_sub_pos_of_targetBroken (h₁ : hX₁.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (w n)) l (𝓝 z₀)) :
    ∀ᶠ n in l, ∀ g : M → ℝ, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g (w n) →
      (∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr (w n)))
        (e : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr (w n)).toLinearMap)),
        e.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or (by omega) (w n) hC →
        0 < mvfderiv 𝓘(ℝ, E) g (w n) (hX₀.unstableFrame φp (w n) (e 0))) →
      ∀ᶠ x in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] w n,
        (g (w n) < g x ↔
          0 < (hX₀.pairSign hX₁ φp φb op ob hpb y₀ * hX₁.trajectorySign φb φr ob or hbr z₀ : ℝ) *
            (f₁ (hX₁.flow (T n) x) - f₁ (hX₁.flow (T n) (w n)))) := by
  -- A basis `e₀` of the kernel of the limit of the comparison maps, its negative `e₀'`, and
  -- vectors `vₙ` of the kernels of the comparison maps at `wₙ`, converging to `e₀ 0`.
  have hG := surjective_snd_comp_trajectoryComparison_comp_pairComparison hφp hφb hφr h₁ h hf₀ hf₁
    hpb hbr hy₀ hz₀
  obtain ⟨e₀, e₀', v, hv₁, hv₂, hv⟩ := exists_basis_tendsto_mem_ker
    (tendsto_pairComparison_of_targetBroken hφp hφb hφr hf₀ hf₁ hy₀ hz₀ hw hwl hT hz) hG
    (finrank_ker_of_surjective (k := 1) hG (by omega))
  filter_upwards [
    eventually_pairIntersectionOrientation_eq_iff_mvfderiv_comp_flow_of_targetBroken hφp hφb hφr
      h₁ h hf₀ hf₁ hpb hbr hy₀ hz₀ op ob or e₀ hw hwl hT hz hv₁,
    eventually_pairIntersectionOrientation_eq_iff_mvfderiv_comp_flow_of_targetBroken hφp hφb hφr
      h₁ h hf₀ hf₁ hpb hbr hy₀ hz₀ op ob or e₀' hw hwl hT hz hv₂, hv, hwl]
    with n h₁ h₂ ⟨hker, hne⟩ hwn g hg hgpos
  have hh : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (f₁ ∘ hX₁.flow (T n)) (w n) :=
    (hf₁.contMDiff.contMDiffAt.comp (w n)
      (hX₁.contMDiff_flow_apply (T n)).contMDiffAt).mdifferentiableAt
      (by simp)
  exact eventually_lt_iff_mul_sub_pos_of_orientation_iff hφp hφr h hf₀ op or (by omega) hwn hker
    hne hg hh h₁ h₂ hgpos

/-- **Near a configuration broken at the target, the orientation orders the intersection like the
crossing time.** Let `X₁` be Morse–Smale, forming a Morse–Smale pair with `X₀`, and `p`, `b`, `r`
critical points with `ind p = ind b` and `ind b = ind r + 1`. Let `y₀` be a point of
`W^u_{X₀}(p) ∩ W^s_{X₁}(b)`, `z₀` a point of a trajectory of `X₁` from `b` to `r`, and `σ` the time
at which the orbit of a point under the flow `Ψ` of `X₁` meets the level `f₁ z₀`
(`Flow.levelCrossingTime`). Let `wₙ ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(r)` be points tending to `y₀` with
`Ψ_{σ wₙ} wₙ → z₀`. Then eventually, for every function `g` differentiable at `wₙ` and increasing
along the orientation of the intersection there, a point `x` of the intersection near `wₙ` lies
above `wₙ` for `g` exactly when `ε(y₀) ε(z₀) (σ x - σ wₙ) > 0`, where `ε(y₀)` is the sign of the
point and `ε(z₀)` that of the trajectory. -/
theorem eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_targetBroken (h₁ : hX₁.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    {ι : Type*} {l : Filter ι} {w : ι → M} (hw : Tendsto w l (𝓝 y₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)
    (hz : Tendsto (fun n ↦ hX₁.flow (Flow.levelCrossingTime hX₁.flow f₁ (f₁ z₀) (w n)) (w n)) l
      (𝓝 z₀)) :
    ∀ᶠ n in l, ∀ g : M → ℝ, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g (w n) →
      (∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr (w n)))
        (e : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr (w n)).toLinearMap)),
        e.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or (by omega) (w n) hC →
        0 < mvfderiv 𝓘(ℝ, E) g (w n) (hX₀.unstableFrame φp (w n) (e 0))) →
      ∀ᶠ x in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] w n,
        (g (w n) < g x ↔
          0 < (hX₀.pairSign hX₁ φp φb op ob hpb y₀ * hX₁.trajectorySign φb φr ob or hbr z₀ : ℝ) *
            (Flow.levelCrossingTime hX₁.flow f₁ (f₁ z₀) x -
              Flow.levelCrossingTime hX₁.flow f₁ (f₁ z₀) (w n))) := by
  set σ := Flow.levelCrossingTime hX₁.flow f₁ (f₁ z₀)
  have hcont : Continuous f₁ := hf₁.contMDiff.continuous
  -- The level `f₁ z₀` lies strictly between `f₁ r` and `f₁ b ≤ f₁ y₀`.
  have hIoo := hX₁.mem_Ioo_of_mem_unstableSet_inter_stableSet
    (ne_of_manifoldMorseIndex_eq_add_one hbr) hz₀
  have hzy : f₁ z₀ < f₁ y₀ := hIoo.2.trans_le (Flow.le_of_mem_stableSet_of_antitone hy₀.2
    hcont.continuousAt (hX₁.antitone_flow y₀))
  -- The crossing times tend to `+∞`.
  have hT : Tendsto (fun n ↦ σ (w n)) l atTop :=
    hX₁.tendsto_atTop_of_tendsto_flow_of_mem_stableSet hy₀.2 hz₀.1 hzy hw hz
  -- Orbits of points of `W^s_{X₁}(r)` above the level cross it, at a unique time.
  have hcross (x : M) (hxs : x ∈ hX₁.flow.stableSet r) (hxc : f₁ z₀ ≤ f₁ x) :
      ∃ t, f₁ (hX₁.flow t x) = f₁ z₀ :=
    Flow.exists_apply_flow_eq_of_mem_stableSet
      (hcont.comp (hX₁.flow.continuous continuous_id continuous_const)) hcont.continuousAt hxs
      ⟨hIoo.1, hxc⟩
  have hanti (x : M) (hxs : x ∈ hX₁.flow.stableSet r) (hxc : f₁ r < f₁ x) :
      StrictAnti fun t ↦ f₁ (hX₁.flow t x) :=
    hX₁.strictAnti_flow_of_mfderiv_ne_zero fun h0 ↦
      hxc.ne' (by rw [hX₁.eq_of_mem_stableSet_of_mfderiv_eq_zero h0 hxs])
  filter_upwards [eventually_lt_iff_mul_sub_pos_of_targetBroken hφp hφb hφr h₁ h hf₀ hf₁ hpb hbr
      hy₀ hz₀ op ob or hw hwl hT hz,
    hw.eventually ((hcont.tendsto y₀).eventually (lt_mem_nhds hzy)), hwl]
    with n hn hwc hwn g hg hgpos
  refine eventually_iff_mul_levelCrossingTime_sub_pos (hcross _ hwn.2 hwc.le) ?_ (hn g hg hgpos)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    ((hcont.tendsto (w n)).eventually (lt_mem_nhds hwc))] with x hxS hxc
  exact ⟨hanti x hxS.2 (hIoo.1.trans hxc), hcross x hxS.2 hxc.le⟩

end Target

end IsAdaptedPseudoGradient

end TauCeti
