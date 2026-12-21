/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.HamiltonIvey.BlowupLimit
public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator.Jet
public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator.Pullback

/-!
# Nonnegative curvature operator in pinched blowup limits

For positive rescaling factors tending to infinity, second-order convergence of the rescaled
pullback metrics supplies the scalar curvature bound and the curvature and bivector pairing
estimates required by the Hamilton–Ivey blowup argument.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 4.26.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- For a logarithmically pinched family, suppose the positive rescaling factors `Q` tend to
infinity along `l` and the rescaled pullback metric jets converge through order two. Then the
limit has nonnegative curvature operator at the interior chart point `x`. The scalar
curvature upper bound at the blowup scale follows from convergence of the jets. -/
theorem _root_.Module.Basis.hasNonnegativeCurvatureOperatorAt_of_tendsto_rescale_pullbackChartMetric
    {A ι : Type*} {l : Filter A} [l.NeBot] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) {N : A → Type*} [∀ i, TopologicalSpace (N i)]
    [∀ i, ChartedSpace H (N i)] [∀ i, T2Space (N i)] [∀ i, IsManifold I ∞ (N i)]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (g : ∀ i, ContMDiffRiemannianMetric I ∞ E (TangentSpace I : N i → Type _))
    (f : ∀ i, M → N i) (hf : ∀ i, ContMDiff I I (∞ + 1) (f i))
    (hinv : ∀ i x, (mfderiv I I (f i) x).IsInvertible)
    {a x : M} (hx : x ∈ (extChartAt I a).source)
    (hint : extChartAt I a x ∈ interior (range I))
    {Q ν : A → ℝ} {c : ℝ} (hQ : Tendsto Q l atTop) (hQpos : ∀ i, 0 < Q i)
    (hν : ∀ᶠ i in l, ∀ w, ν i * (g i).bivectorInner (f i x) w w ≤
      (g i).curvatureOperatorForm (f i x) w w)
    (hpinch : ∀ᶠ i in l, ν i < 0 →
      -ν i * (Real.log (-ν i) + c - 3) ≤ (g i).scalarCurvature (f i x) / 2)
    (hjets :
      let r i := (g i).rescale (fun _ ↦ Q i) contMDiff_const (fun _ ↦ hQpos i)
      let m i := ((r i).pullback (f i) (hf i) fun z ↦ (hinv i z).injective).toNondegenerateMetric
      let G i := (m i).chartMetric a
      let G₀ := g₀.toNondegenerateMetric.chartMetric a
      let z := extChartAt I a x
      Tendsto (fun t ↦ LinearMap.toMatrix₂ b b (G t z).toBilinForm) l
          (𝓝 (LinearMap.toMatrix₂ b b (G₀ z).toBilinForm)) ∧
        Tendsto (fun t k i j ↦ fderiv ℝ (fun w ↦ G t w (b i) (b j)) z (b k)) l
          (𝓝 (fun k i j ↦ fderiv ℝ (fun w ↦ G₀ w (b i) (b j)) z (b k))) ∧
        Tendsto (fun t m k i j ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fun w' ↦
          G t w' (b i) (b j)) w (b k)) z (b m)) l
          (𝓝 (fun m k i j ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fun w' ↦
            G₀ w' (b i) (b j)) w (b k)) z (b m)))) :
    g₀.HasNonnegativeCurvatureOperatorAt x := by
  let r i := (g i).rescale (fun _ ↦ Q i) contMDiff_const (fun _ ↦ hQpos i)
  let G i := (r i).pullback (f i) (hf i) fun z ↦ (hinv i z).injective
  let D i := exteriorPower.map 2 (mfderiv I I (f i) x).toLinearMap
  have hscalar := b.tendsto_scalarCurvature_of_tendsto_chartMetric
    G g₀ (x := fun _ ↦ x) hx hint (Eventually.of_forall fun _ ↦ hx)
    (Eventually.of_forall fun _ ↦ hint) hjets.1 hjets.2.1 hjets.2.2
  have hs : ∀ᶠ i in l, (g i).scalarCurvature (f i x) / 2 ≤
      (g₀.scalarCurvature x / 2 + 1) * Q i := by
    have hhalf : Tendsto (fun i ↦ (G i).scalarCurvature x / 2) l
        (𝓝 (g₀.scalarCurvature x / 2)) := hscalar.div_const 2
    filter_upwards [hhalf.eventually_le_const (lt_add_one _)] with i hi
    dsimp only [G, r] at hi
    rw [scalarCurvature_pullback_of_isInvertible _ (hf i) (hinv i),
      scalarCurvature_rescale_const, inv_mul_eq_div, div_right_comm] at hi
    exact (div_le_iff₀ (hQpos i)).1 hi
  refine g₀.hasNonnegativeCurvatureOperatorAt_of_tendsto_rescale_of_log_pinching
    x g (fun i ↦ f i x) hQ hQpos (fun i z ↦ D i z) hν hs hpinch ?_ ?_
  · intro z
    have h := b.tendsto_bivectorInner_of_tendsto_chartMetric G g₀ hx hjets.1 z z
    let C := g₀.bivectorInner x z z + 1
    have hC₀ : 0 ≤ g₀.bivectorInner x z z := g₀.bivectorInner_self_nonneg x z
    refine ⟨C, by positivity, ?_⟩
    filter_upwards [h.eventually_le_const (lt_add_one _)] with i hi
    have htrans : (G i).bivectorInner x z z = (r i).bivectorInner (f i x) (D i z) (D i z) := by
      exact LinearMap.congr_fun₂
        ((r i).bivectorInner_pullback (hf i) x (fun y ↦ (hinv i y).injective)) z z
    rw [htrans] at hi
    simpa only [C, r] using hi
  · intro z
    refine (b.tendsto_curvatureOperatorForm_of_tendsto_chartMetric G g₀ hx hint
      hjets.1 hjets.2.1 hjets.2.2 z z).congr fun i ↦ ?_
    exact LinearMap.congr_fun₂
      ((r i).curvatureOperatorForm_pullback_of_isInvertible (hf i) x (hinv i)) z z

end Bundle.ContMDiffRiemannianMetric
