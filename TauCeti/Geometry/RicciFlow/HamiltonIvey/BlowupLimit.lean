/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator.Rescale
public import TauCeti.Geometry.RicciFlow.HamiltonIvey
import Mathlib.Topology.Order.OrderClosed

/-!
# Nonnegative curvature operator in high-curvature limits

If half the scalar curvature is bounded above by a constant times the blowup scale,
the logarithmic Hamilton–Ivey inequality forces the normalized negative curvature
to tend to zero. The estimate is uniform on any sets on which the scalar and
logarithmic bounds hold uniformly. A limit of the rescaled curvature forms is
therefore nonnegative if the transported bivectors have bounded rescaled length.

## References

* J. W. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 4.26.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Filter Bundle
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- A high-curvature limit of logarithmically pinched metrics has nonnegative curvature
operator. The hypotheses concern the pointwise curvature pairings on bivectors of the
limit pulled to the rescaled metrics on the source manifolds. Bounded rescaled lengths
of these bivectors and a scalar curvature upper scale bound suffice. -/
theorem hasNonnegativeCurvatureOperatorAt_of_tendsto_rescale_of_log_pinching
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, T2Space (N i)] [∀ i, IsManifold I ∞ (N i)]
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (x : M)
    (G : ∀ i, ContMDiffRiemannianMetric I ∞ E (TangentSpace I : N i → Type _))
    (p : ∀ i, N i) {Q ν : ι → ℝ} {B c : ℝ}
    (hQ : Tendsto Q l atTop) (hQpos : ∀ i, 0 < Q i)
    (transfer : ∀ i, ⋀[ℝ]^2 (TangentSpace I x) → ⋀[ℝ]^2 (TangentSpace I (p i)))
    (hν : ∀ᶠ i in l, ∀ w, ν i * (G i).bivectorInner (p i) w w ≤
      (G i).curvatureOperatorForm (p i) w w)
    (hs : ∀ᶠ i in l, (G i).scalarCurvature (p i) / 2 ≤ B * Q i)
    (hpinch : ∀ᶠ i in l, ν i < 0 →
      -ν i * (Real.log (-ν i) + c - 3) ≤ (G i).scalarCurvature (p i) / 2)
    (hlength : ∀ z, ∃ C > 0, ∀ᶠ i in l,
      ((G i).rescale (fun _ ↦ Q i) contMDiff_const
        (fun _ ↦ hQpos i)).bivectorInner (p i) (transfer i z) (transfer i z) ≤ C)
    (hconverges : ∀ z, Tendsto (fun i ↦
      ((G i).rescale (fun _ ↦ Q i) contMDiff_const
        (fun _ ↦ hQpos i)).curvatureOperatorForm (p i) (transfer i z) (transfer i z))
      l (𝓝 (g.curvatureOperatorForm x z z))) :
    g.HasNonnegativeCurvatureOperatorAt x := by
  rw [hasNonnegativeCurvatureOperatorAt_iff_curvatureOperatorForm]
  intro z
  obtain ⟨C, hC, hlength⟩ := hlength z
  by_contra! hneg
  let ε := -(g.curvatureOperatorForm x z z) / (2 * C)
  have hε : 0 < ε := div_pos (neg_pos.mpr hneg) (by positivity)
  have hlarge := TauCeti.eventually_forall_neg_le_mul_of_log_pinching
    (X := fun _ ↦ Unit) (s := fun i _ ↦ (G i).scalarCurvature (p i) / 2)
    (ν := fun i _ ↦ ν i) hQ hε (hs.mono fun _ h _ ↦ h)
    (hpinch.mono fun _ h _ ↦ h)
  have hlower : ∀ᶠ i in l, -ε * C ≤
      ((G i).rescale (fun _ ↦ Q i) contMDiff_const
        (fun _ ↦ hQpos i)).curvatureOperatorForm (p i) (transfer i z) (transfer i z) := by
    filter_upwards [hν, hlength, hlarge] with i hi hlen hneg
    let G' := (G i).rescale (fun _ ↦ Q i) contMDiff_const (fun _ ↦ hQpos i)
    let w := transfer i z
    have hl : -ε ≤ ν i / Q i := (le_div_iff₀ (hQpos i)).mpr (by
      nlinarith only [hneg ()])
    calc
      -ε * C ≤ -ε * G'.bivectorInner (p i) w w :=
        mul_le_mul_of_nonpos_left hlen (neg_nonpos.mpr hε.le)
      _ ≤ ν i / Q i * G'.bivectorInner (p i) w w :=
        mul_le_mul_of_nonneg_right hl (G'.bivectorInner_self_nonneg (p i) w)
      _ ≤ G'.curvatureOperatorForm (p i) w w :=
        ((G i).curvatureOperatorForm_lowerBound_rescale_const_iff (hQpos i)
          (p i) (ν i)).mpr hi w
  have hlimit := le_of_tendsto_of_tendsto tendsto_const_nhds (hconverges z) hlower
  have heq : -ε * C = g.curvatureOperatorForm x z z / 2 := by
    dsimp [ε]
    field_simp
  rw [heq] at hlimit
  linarith

end Bundle.ContMDiffRiemannianMetric
