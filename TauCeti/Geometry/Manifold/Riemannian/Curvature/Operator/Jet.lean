/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator
public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Jet
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Square
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Instances.Matrix
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram.NondegenerateMetric

/-!
# Curvature operator convergence from second metric jets

At a fixed interior chart point, the second metric jets determine curvature operator
pairings. The metric value alone determines the induced inner product on bivectors.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorems 5.11 and 5.15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A ι : Type*} {l : Filter A} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ℝ E)
  (g : A → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (g₀ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  {a x : M}

omit [T2Space M] in
/-- Convergence of chart metric values gives convergence of the induced bivector inner
products at the chart point. -/
theorem _root_.Module.Basis.tendsto_bivectorInner_of_tendsto_chartMetric
    (hx : x ∈ (extChartAt I a).source)
    (h₀ : Tendsto (fun t ↦ LinearMap.toMatrix₂ b b
      ((g t).toNondegenerateMetric.chartMetric a (extChartAt I a x)).toBilinForm) l
      (𝓝 (LinearMap.toMatrix₂ b b
        (g₀.toNondegenerateMetric.chartMetric a (extChartAt I a x)).toBilinForm)))
    (u v : ⋀[ℝ]^2 (TangentSpace I x)) :
    Tendsto (fun t ↦ (g t).bivectorInner x u v) l (𝓝 (g₀.bivectorInner x u v)) := by
  let e := trivializationAt E (TangentSpace I) a
  have hx' : x ∈ e.baseSet := by simpa [e] using hx
  let B := e.basisAt b hx'
  have hpair (i j : ι) : Tendsto (fun t ↦ (g t).inner x (B i) (B j)) l
      (𝓝 (g₀.inner x (B i) (B j))) := by
    have hgram (r : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
        r.inner x (B i) (B j) = (LinearMap.toMatrix₂ b b
          (r.toNondegenerateMetric.chartMetric a (extChartAt I a x)).toBilinForm) i j := by
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨r.toRiemannianMetric⟩
      simpa only [Matrix.gram_apply, inner_riemannianBundle, LinearMap.toMatrix₂Aux_eq] using
        congrFun (congrFun (r.gram_basisAt_eq_chartMetric b hx) i) j
    simp_rw [hgram]
    exact Matrix.tendsto_iff_tendsto_apply.mp h₀ i j
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let W := B.exteriorPower 2
  have hW (i j : Set.powersetCard ι 2) :
      Tendsto (fun t ↦ (g t).bivectorInner x (W i) (W j))
        l (𝓝 (g₀.bivectorInner x (W i) (W j))) := by
    simp only [W, exteriorPower.basis_apply, exteriorPower.ιMulti_family, Function.comp_def,
      exteriorPower.ιMulti_two_comp (R := ℝ) B, bivectorInner_ιMulti_two]
    exact ((hpair _ _).mul (hpair _ _)).sub ((hpair _ _).mul (hpair _ _))
  exact W.tendsto_bilinForm_apply hW u v

/-- Second chart metric jets determine convergence of all curvature-operator pairings at a
fixed interior chart point. -/
theorem _root_.Module.Basis.tendsto_curvatureOperatorForm_of_tendsto_chartMetric
    (hx : x ∈ (extChartAt I a).source) (hint : extChartAt I a x ∈ interior (range I))
    (h₀ : Tendsto (fun t ↦ LinearMap.toMatrix₂ b b
      ((g t).toNondegenerateMetric.chartMetric a (extChartAt I a x)).toBilinForm) l
      (𝓝 (LinearMap.toMatrix₂ b b
        (g₀.toNondegenerateMetric.chartMetric a (extChartAt I a x)).toBilinForm)))
    (h₁ : Tendsto (fun t k i j ↦ fderiv ℝ (fun z ↦
      (g t).toNondegenerateMetric.chartMetric a z (b i) (b j)) (extChartAt I a x) (b k)) l
      (𝓝 (fun k i j ↦ fderiv ℝ (fun z ↦ g₀.toNondegenerateMetric.chartMetric a z (b i) (b j))
        (extChartAt I a x) (b k))))
    (h₂ : Tendsto (fun t m k i j ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦
      (g t).toNondegenerateMetric.chartMetric a z' (b i) (b j)) z (b k)) (extChartAt I a x) (b m)) l
      (𝓝 (fun m k i j ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦
        g₀.toNondegenerateMetric.chartMetric a z' (b i) (b j)) z (b k)) (extChartAt I a x) (b m))))
    (u v : ⋀[ℝ]^2 (TangentSpace I x)) :
    Tendsto (fun t ↦ (g t).curvatureOperatorForm x u v)
      l (𝓝 (g₀.curvatureOperatorForm x u v)) := by
  let e := trivializationAt E (TangentSpace I) a
  have hx' : x ∈ e.baseSet := by simpa [e] using hx
  let B := e.basisAt b hx'
  have hdet := g₀.toNondegenerateMetric.det_toMatrix₂_chartMetric_ne_zero b
    ((extChartAt I a).mapsTo hx)
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let W := B.exteriorPower 2
  have hW (i j : Set.powersetCard ι 2) :
      Tendsto (fun t ↦ (g t).curvatureOperatorForm x (W i) (W j))
        l (𝓝 (g₀.curvatureOperatorForm x (W i) (W j))) := by
    simp only [W, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      curvatureOperatorForm_ιMulti, Function.comp_apply, B, e]
    simp_rw [riemannCurvatureTensor_basisAt_eq_riemannLoweredOfJet _ b hx hint]
    exact (continuousAt_fst.riemannLoweredOfJet hdet
      (continuous_fst.comp continuous_snd).continuousAt
      (continuous_snd.comp continuous_snd).continuousAt _ _ _ _).tendsto.comp
        (h₀.prodMk_nhds (h₁.prodMk_nhds h₂))
  exact W.tendsto_bilinForm_apply hW u v

end Bundle.ContMDiffRiemannianMetric
