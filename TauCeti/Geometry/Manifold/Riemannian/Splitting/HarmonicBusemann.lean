/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Splitting.Busemann
public import TauCeti.Geometry.Manifold.Riemannian.Splitting.ParallelGradient
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Vanishing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing

/-!
# Splitting by a smooth harmonic Busemann function

On a complete connected Riemannian manifold, a smooth harmonic Busemann function has a
parallel unit gradient if Ricci curvature is nonnegative in its gradient direction. Its zero
level has a complete induced metric, and the Busemann function is the real coordinate of a
Riemannian product isometry. Smoothness and harmonicity are assumed here.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 2.3 and Lemma 2.14.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] {γ : Ici (0 : ℝ) → M}

/-- A smooth Busemann function that is harmonic near a point has vanishing Hessian there
if Ricci curvature is nonnegative in its gradient direction. -/
theorem hessian_busemann_eq_zero_of_laplaceBeltrami_eq_zero [ProperSpace M]
    (hγ : Isometry γ) (hb : ContMDiff I 𝓘(ℝ) ∞ (busemann γ)) (x : M)
    (hh : laplaceBeltrami I (busemann γ) =ᶠ[nhds x] 0)
    (hr : 0 ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
      (mgradient I (busemann γ) x) (mgradient I (busemann γ) x))
    (v w : TangentSpace I x) : hessian I (busemann γ) x v w = 0 :=
  hessian_eq_zero_of_laplaceBeltrami_eq_zero_of_norm_mgradient_eq_const hb x hh (c := 1)
    (Eventually.of_forall fun y ↦ (norm_eq_sqrt_real_inner _).trans <|
      (congrArg Real.sqrt (inner_mgradient_busemann_self_eq_one hγ
        (hb.mdifferentiable (by simp) y))).trans Real.sqrt_one) hr v w

/-- A complete connected manifold splits as the real line times the actual zero level of a
smooth harmonic Busemann function when Ricci curvature is nonnegative in its gradient
direction. The product isometry identifies the Busemann function with the real coordinate. -/
theorem exists_riemannianIsometry_prod_zeroLevel_of_laplaceBeltrami_busemann_eq_zero
    [CompleteSpace M] [ConnectedSpace M]
    (hγ : Isometry γ) (hb : ContMDiff I 𝓘(ℝ) ∞ (busemann γ))
    (hh : laplaceBeltrami I (busemann γ) = 0)
    (hr : ∀ x, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
      (mgradient I (busemann γ) x) (mgradient I (busemann γ) x)) :
    let hunit : ∀ x, inner ℝ (mgradient I (busemann γ) x) (mgradient I (busemann γ) x) = 1 := by
      let : ProperSpace M := properSpace_of_completeSpace I
      exact fun x ↦ inner_mgradient_busemann_self_eq_one hγ (hb.mdifferentiable (by simp) x)
    let hreg := isRegularValue_of_unit_mgradient hunit 0
    let hn : Module.finrank ℝ E - Module.finrank ℝ ℝ = Module.finrank ℝ E - 1 := by simp
    letI := regularLevelChartedSpace
      (fun _ _ ↦ hb.contMDiffAt.of_le (by simp)) hreg hn
    letI := isManifold_regularLevel (by simp) (fun _ _ ↦ hb.contMDiffAt) hreg hn
    let L := {x : M // busemann γ x = 0}
    let J := 𝓘(ℝ, Fin (Module.finrank ℝ E - 1) → ℝ)
    ∃ gL : ContMDiffRiemannianMetric J ∞ (Fin (Module.finrank ℝ E - 1) → ℝ)
        (TangentSpace J : L → Type _),
      (∀ z (v w : TangentSpace J z), gL.inner z v w =
        inner ℝ (mfderiv J I (Subtype.val : L → M) z v)
          (mfderiv J I (Subtype.val : L → M) z w)) ∧
      ConnectedSpace L ∧
      (letI : RiemannianBundle (TangentSpace J : L → Type _) := ⟨gL.toRiemannianMetric⟩
       letI := Bundle.instIsContMDiffRiemannianBundle gL
       letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
         (IB := J) (n := ∞) (F := Fin (Module.finrank ℝ E - 1) → ℝ)
         (V := (TangentSpace J : L → Type _))
       let eL := EMetricSpace.ofRiemannianMetric J L
       @CompleteSpace L eL.toUniformSpace) ∧
      (let gR := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ) (V := (TangentSpace 𝓘(ℝ) : ℝ → Type _))
       let gP := gR.prodTangentSpace gL
       letI : RiemannianBundle (TangentSpace (𝓘(ℝ).prod J) : ℝ × L → Type _) :=
         ⟨gP.toRiemannianMetric⟩
       ∃ e : RiemannianIsometry (𝓘(ℝ).prod J) I (ℝ × L) M,
         (∀ z, busemann γ (e z) = z.1) ∧ (∀ z : L, e (0, z) = z) ∧
           ∀ x, (e.symm x).1 = busemann γ x) := by
  intro hunit
  let : ProperSpace M := properSpace_of_completeSpace I
  exact exists_riemannianIsometry_prod_zeroLevel hb hunit
    (fun x ↦ hessian_busemann_eq_zero_of_laplaceBeltrami_eq_zero hγ hb x
      (EventuallyEq.of_eq hh) (hr x))

end TauCeti.Manifold
