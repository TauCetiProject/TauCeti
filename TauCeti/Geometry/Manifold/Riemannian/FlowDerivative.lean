/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.IntegralCurve

/-!
# Derivative of squared length along a complete flow

The differential of a complete flow transports tangent vectors. The time derivative of the
squared length of a transported vector is twice the Levi-Civita pairing of the covariant
derivative of the generating field with that transported vector.
An upper bound on that pairing by `K` times squared length bounds the norm growth by
`exp (K * T)` at time `T`.

## References

* <https://github.com/frenzymath/lean-eval-submissions>
* <https://github.com/frenzymath/PoincareConjecture>
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable {X : (x : M) → TangentSpace I x}
  (hX : CMDiff 2 (T% X)) (hc : IsCompleteVectorField X)

local notation "φ" => globalFlow X (hX.of_le (by simp)) hc

/-- For a complete `C²` field, the derivative of the squared length of a tangent vector
transported by its flow is twice the Levi-Civita pairing on the transported vector. -/
theorem hasDerivAt_norm_sq_mfderiv_globalFlow (x : M) (v : TangentSpace I x) (t : ℝ) :
    let u := mfderiv I I (φ t) x v
    HasDerivAt (fun s ↦ ‖mfderiv I I (φ s) x v‖ ^ 2)
      (2 * ⟪leviCivitaConnection I M X (φ t x) u, u⟫_ℝ) t := by
  dsimp only
  have hint : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  obtain ⟨γ, rfl, hγ, hvel⟩ := exists_contMDiffAt_curveVelocity_eq (n := 2) x hint v (0 : ℝ)
  let F : ℝ → ℝ → M := fun q s ↦ φ s (γ q)
  have hφ := contMDiff_globalFlow_uncurry hc (n := 2) (by simp) hX
  have hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) :=
    hφ.contMDiffAt.comp (0, t)
      ((contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt.prodMk
        (hγ.comp (0, t) (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt))
  have hv (s : ℝ) : curveVelocity I (fun q ↦ F q s) 0 =
      mfderiv I I (φ s) (γ 0) v := by
    have hφs := (contMDiff_globalFlow_apply hc (n := 2) (by simp) hX s).mdifferentiable
      (by simp) (γ 0)
    simpa only [F, curveVelocityWithin_univ, Function.comp_def, hvel] using
      curveVelocityWithin_map (s := univ) hφs uniqueDiffWithinAt_univ
        (hγ.mdifferentiableAt (by simp)).mdifferentiableWithinAt
  have hcurve : ∀ᶠ q in 𝓝 0, curveVelocity I (F q) t = X (F q t) :=
    Filter.Eventually.of_forall fun q ↦ by
      simpa only [curveVelocityWithin_univ] using curveVelocityWithin_eq_of_hasMFDerivWithinAt
        ((isMIntegralCurve_globalFlow (hX.of_le (by simp)) hc (γ q) t).hasMFDerivWithinAt)
        uniqueDiffWithinAt_univ
  have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have htor : (leviCivitaConnection I M).IsTorsionFree :=
    (leviCivitaConnection I M).isTorsionFree_iff_torsion_eq_zero.mpr
      (torsion_leviCivitaConnection_eq_zero I)
  simpa only [hv, real_inner_self_eq_norm_sq] using
    hcov.hasDerivAt_inner_curveVelocity_self_of_integralCurve htor hF
      (hX.mdifferentiable (by simp) _) hcurve

/-- If the Levi-Civita pairing on the transported vector is at most `K` times its
squared norm on `[0, T)`, the norm of the image at time `T` grows by at most
`exp (K * T)`. -/
theorem norm_mfderiv_globalFlow_le_exp {x : M} {v : TangentSpace I x} {K T : ℝ}
    (hT : 0 ≤ T)
    (hbound : ∀ s ∈ Ico 0 T, let u := mfderiv I I (φ s) x v
      ⟪leviCivitaConnection I M X (φ s x) u, u⟫_ℝ ≤ K * ‖u‖ ^ 2) :
    ‖mfderiv I I (φ T) x v‖ ≤ Real.exp (K * T) * ‖v‖ := by
  let g : ℝ → ℝ := fun s ↦ ‖mfderiv I I (φ s) x v‖ ^ 2
  let g' : ℝ → ℝ := fun s ↦ 2 * ⟪leviCivitaConnection I M X (φ s x)
    (mfderiv I I (φ s) x v), mfderiv I I (φ s) x v⟫_ℝ
  have hd (s : ℝ) : HasDerivAt g (g' s) s := hasDerivAt_norm_sq_mfderiv_globalFlow hX hc x v s
  have h := le_gronwallBound_of_liminf_deriv_right_le (a := 0) (b := T) (δ := g 0) (K := 2 * K)
    (ε := 0) (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
    (fun s _ r hr ↦ (hd s).hasDerivWithinAt.liminf_right_slope_le hr) le_rfl
    (fun s hs ↦ by dsimp only [g, g']; linarith [hbound s hs]) T ⟨hT, le_rfl⟩
  simp only [gronwallBound_ε0, sub_zero, g] at h
  have hzero : φ 0 = id := Flow.map_zero φ
  rw [hzero, mfderiv_id, ContinuousLinearMap.id_apply] at h
  have hsq : ‖mfderiv I I (φ T) x v‖ ^ 2 ≤ (Real.exp (K * T) * ‖v‖) ^ 2 := calc
    _ ≤ ‖v‖ ^ 2 * Real.exp (2 * K * T) := h
    _ = _ := by
      have hexponent : 2 * K * T = K * T + K * T := by ring
      rw [hexponent, Real.exp_add, mul_pow, pow_two (Real.exp (K * T)), mul_comm]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

end TauCeti.Manifold
