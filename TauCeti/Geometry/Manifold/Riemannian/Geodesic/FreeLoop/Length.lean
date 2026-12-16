/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.EVariationComparison
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Topology.Circle.Loop
public import TauCeti.Topology.MappingSpace.FreeLoop.Length
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Length of a regular free loop

The variation of a loop parametrized on the unit interval is its Riemannian
length over a full turn in the angular parameter.

## Main results

* `TauCeti.Manifold.freeLoopLength_eq_pathELength_of_contMDiff`: for a smooth loop, the total
  variation of its unit-interval representative is the Riemannian path length of one period
  `[0, 2π]`.
* `TauCeti.Manifold.freeLoopLength_lt_top_of_contMDiff`: that total variation is finite.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.4.2.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Manifold Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M]

/-- The variation on the unit interval of a first-order smooth loop is its angular
Riemannian length over a full turn. -/
theorem eVariationOn_comp_unitToCircle_eq_pathELength {γ : Circle → M}
    (hγ : ContMDiff (𝓡 1) I 1 (γ : sphere (0 : ℂ) 1 → M)) :
    eVariationOn (γ ∘ unitToCircle) univ =
      pathELength I (fun t ↦ γ (Circle.exp t)) (-Real.pi) Real.pi := by
  let q : ℝ → M := fun t ↦ γ (Circle.exp t)
  let p : unitInterval → ℝ := (fun t : ℝ ↦ 2 * Real.pi * t) ∘ Subtype.val
  have hq : ContMDiff 𝓘(ℝ) I 1 q := hγ.comp (contMDiff_circleExp (m := 1))
  have hi : (γ ∘ unitToCircle : unitInterval → M) = q ∘ p := by
    funext t
    simp only [Function.comp_apply, unitToCircle_apply, q, p]
  have hn : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hm : Monotone p := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hn.le
  have hinterval : Set.range (Subtype.val : unitInterval → ℝ) = Icc 0 1 :=
    Subtype.range_coe_subtype
  have hp : p '' (univ : Set unitInterval) = Icc 0 (2 * Real.pi) := by
    unfold p
    rw [image_comp, image_univ, hinterval]
    simpa only [mul_zero, mul_one] using image_mul_left_Icc' hn (0 : ℝ) 1
  have hper : Function.Periodic q (2 * Real.pi) := by
    intro t
    exact congrArg γ (Circle.exp_add_two_pi t)
  have hturn : eVariationOn q (Icc (-Real.pi) Real.pi) =
      eVariationOn q (Icc 0 (2 * Real.pi)) := by
    have ht : -Real.pi + 2 * Real.pi = Real.pi := by ring
    simpa only [ht] using hper.eVariationOn_Icc_add (-Real.pi)
  rw [hi, eVariationOn.comp_eq_of_monotoneOn q p (hm.monotoneOn univ), hp, ← hturn]
  exact eVariationOn_eq_pathELength hq.contMDiffOn

/-- For a smooth loop, the total variation of its unit-interval representative is the Riemannian
path length of one period `[0, 2π]` of `γ ∘ Circle.exp`. -/
theorem freeLoopLength_eq_pathELength_of_contMDiff {γ : C(Circle, M)}
    (hγ : ContMDiff 𝓘(ℝ) I 1 (γ ∘ Circle.exp)) :
    freeLoopLength γ = Manifold.pathELength I (γ ∘ Circle.exp) 0 (2 * Real.pi) := by
  let G : ℝ → M := γ ∘ Circle.exp
  have hG : ContMDiff 𝓘(ℝ) I 1 G := hγ
  have hper : Function.Periodic G (2 * Real.pi) := by
    intro t
    exact congrArg γ (Circle.exp_add_two_pi t)
  have hlen : freeLoopLength γ = Manifold.pathELength I G 0 (2 * Real.pi) := by
    have h1 : freeLoopLength γ = Manifold.pathELength I G (-Real.pi) Real.pi := by
      have hγsmooth : ContMDiff (𝓡 1) I 1 (γ : Circle → M) :=
        (TauCeti.contMDiff_circle_iff_comp_circleExp (I := I) (n := 1)).mpr hγ
      simpa [freeLoopLength_def, G, Function.comp_def] using
        (eVariationOn_comp_unitToCircle_eq_pathELength (I := I) hγsmooth)
    have h2 := pathELength_eq_of_periodic (I := I) hG hper (-Real.pi)
    have h2' : Manifold.pathELength I G (-Real.pi) Real.pi =
        Manifold.pathELength I G 0 (2 * Real.pi) := by
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using h2
    exact h1.trans h2'
  exact hlen

/-- For a smooth loop, the total variation of its unit-interval representative is finite. -/
theorem freeLoopLength_lt_top_of_contMDiff {γ : C(Circle, M)}
    (hγ : ContMDiff 𝓘(ℝ) I 1 (γ ∘ Circle.exp)) : freeLoopLength γ < ⊤ := by
  let G : ℝ → M := γ ∘ Circle.exp
  have hG : ContMDiff 𝓘(ℝ) I 1 G := hγ
  rw [freeLoopLength_eq_pathELength_of_contMDiff (I := I) hγ]
  have hfin : Manifold.pathELength I G 0 (2 * Real.pi) =
      ENNReal.ofReal
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖TauCeti.Manifold.curveVelocityWithin I G (Icc 0 (2 * Real.pi)) t‖) :=
    ((hG.contMDiffOn).mono (subset_univ _)).pathELength_eq_ofReal_integral_norm_curveVelocityWithin
      subset_rfl
  rw [hfin]
  exact ENNReal.ofReal_lt_top

end TauCeti.Manifold
