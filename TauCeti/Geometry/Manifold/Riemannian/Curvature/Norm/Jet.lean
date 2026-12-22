/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Topology.Instances.Matrix
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram.NondegenerateMetric

/-!
# Full curvature norms from metric jets

Lowering the last index of the curvature of a metric jet gives a four-tensor.
Contracting two copies against four inverse Gram matrices gives its squared full norm.
These expressions are continuous in the second-order jet wherever the Gram matrix is invertible.
Consequently the full curvature norm is jointly continuous in the metric and evaluation point
whenever the coordinate metric jets vary continuously.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorems 5.11 and 5.15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Kronecker Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The metric-lowered Riemann tensor of a second-order coordinate metric jet. -/
def riemannLoweredOfJet (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ)
    (ddg : ι → ι → ι → ι → ℝ) (i j k l : ι) : ℝ :=
  ∑ m, riemannOfJet g dg ddg i j k m * g m l

/-- Lowering contracts the final curvature index against the chart metric. -/
theorem riemannLoweredOfJet_def (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ)
    (ddg : ι → ι → ι → ι → ℝ) (i j k l : ι) :
    riemannLoweredOfJet g dg ddg i j k l = ∑ m, riemannOfJet g dg ddg i j k m * g m l :=
  (rfl)

/-- The contraction of the lowered curvature coefficients of a jet, using the inverse Gram
matrix on each of the four tensor indices. -/
def riemannCurvatureNormSqOfJet (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ)
    (ddg : ι → ι → ι → ι → ℝ) : ℝ :=
  let G := g⁻¹
  let G₄ := (G ⊗ₖ G) ⊗ₖ (G ⊗ₖ G)
  let R (p : (ι × ι) × (ι × ι)) := riemannLoweredOfJet g dg ddg p.1.1 p.1.2 p.2.1 p.2.2
  ∑ p, ∑ q, G₄ p q * (R p * R q)

/-- The squared curvature norm contracts two lowered tensors with four inverse Gram matrices. -/
theorem riemannCurvatureNormSqOfJet_def (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ)
    (ddg : ι → ι → ι → ι → ℝ) :
    let G := g⁻¹
    let G₄ := (G ⊗ₖ G) ⊗ₖ (G ⊗ₖ G)
    let R (p : (ι × ι) × (ι × ι)) := riemannLoweredOfJet g dg ddg p.1.1 p.1.2 p.2.1 p.2.2
    riemannCurvatureNormSqOfJet g dg ddg = ∑ p, ∑ q, G₄ p q * (R p * R q) :=
  (rfl)

end TauCeti.Manifold

open TauCeti.Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [TopologicalSpace X]
  {g : X → Matrix ι ι ℝ} {dg : X → ι → ι → ι → ℝ} {ddg : X → ι → ι → ι → ι → ℝ} {x : X}

/-- The lowered curvature coefficients vary continuously with the metric jet. -/
theorem ContinuousAt.riemannLoweredOfJet (hg : ContinuousAt g x) (hdet : (g x).det ≠ 0)
    (hdg : ContinuousAt dg x) (hddg : ContinuousAt ddg x) (i j k l : ι) :
    ContinuousAt (fun y ↦ riemannLoweredOfJet (g y) (dg y) (ddg y) i j k l) x := by
  simp only [riemannLoweredOfJet_def]
  refine tendsto_finsetSum _ fun m _ ↦ (hg.riemannOfJet hdet hdg hddg i j k m).mul ?_
  exact ((by fun_prop : Continuous fun G : Matrix ι ι ℝ ↦ G m l).continuousAt.comp hg)

/-- The squared full curvature norm expression is continuous at every jet with an invertible
Gram matrix. -/
theorem ContinuousAt.riemannCurvatureNormSqOfJet (hg : ContinuousAt g x) (hdet : (g x).det ≠ 0)
    (hdg : ContinuousAt dg x) (hddg : ContinuousAt ddg x) :
    ContinuousAt (fun y ↦ riemannCurvatureNormSqOfJet (g y) (dg y) (ddg y)) x := by
  have hi := hg.matrix_inv_apply hdet
  simp only [riemannCurvatureNormSqOfJet_def]
  refine tendsto_finsetSum _ fun p _ ↦ tendsto_finsetSum _ fun q _ ↦ ?_
  rcases p with ⟨⟨i, j⟩, ⟨k, l⟩⟩
  rcases q with ⟨⟨i', j'⟩, ⟨k', l'⟩⟩
  simp only [Matrix.kronecker_apply]
  exact (((hi i i').mul (hi j j')).mul ((hi k k').mul (hi l l'))).mul
    ((hg.riemannLoweredOfJet hdet hdg hddg i j k l).mul
      (hg.riemannLoweredOfJet hdet hdg hddg i' j' k' l'))

/-- Convergence of a metric jet to a nonsingular jet implies convergence of the squared
full curvature norm expression. -/
theorem Filter.Tendsto.riemannCurvatureNormSqOfJet {A : Type*} {l : Filter A}
    {G : A → Matrix ι ι ℝ} {D : A → ι → ι → ι → ℝ} {Q : A → ι → ι → ι → ι → ℝ}
    {g₀ : Matrix ι ι ℝ} {d₀ : ι → ι → ι → ℝ} {q₀ : ι → ι → ι → ι → ℝ}
    (hG : Tendsto G l (𝓝 g₀)) (hdet : g₀.det ≠ 0) (hD : Tendsto D l (𝓝 d₀))
    (hQ : Tendsto Q l (𝓝 q₀)) :
    Tendsto (fun a ↦ riemannCurvatureNormSqOfJet (G a) (D a) (Q a)) l
      (𝓝 (riemannCurvatureNormSqOfJet g₀ d₀ q₀)) := by
  let J := Matrix ι ι ℝ × (ι → ι → ι → ℝ) × (ι → ι → ι → ι → ℝ)
  let z₀ : J := (g₀, d₀, q₀)
  let e : J → ℝ := fun z ↦ TauCeti.Manifold.riemannCurvatureNormSqOfJet z.1 z.2.1 z.2.2
  let f : A → J := fun a ↦ (G a, D a, Q a)
  have hcG : ContinuousAt (fun z : J ↦ z.1) z₀ := continuousAt_fst
  have hcD : ContinuousAt (fun z : J ↦ z.2.1) z₀ :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hcQ : ContinuousAt (fun z : J ↦ z.2.2) z₀ :=
    (continuous_snd.comp continuous_snd).continuousAt
  have he : ContinuousAt e z₀ := hcG.riemannCurvatureNormSqOfJet hdet hcD hcQ
  have hf : Tendsto f l (𝓝 z₀) := hG.prodMk_nhds (hD.prodMk_nhds hQ)
  -- Group the three coordinate limits into the product jet before composing with its norm.
  change Tendsto (e ∘ f) l (𝓝 (e z₀))
  exact he.tendsto.comp hf

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (r : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (b : Module.Basis ι ℝ E) {a y : M}

/-- The metric-lowered Levi-Civita curvature coefficients in the tangent frame are the
lowered curvature of the chart metric jet. -/
theorem riemannCurvatureTensor_basisAt_eq_riemannLoweredOfJet
    (hy : y ∈ (extChartAt I a).source) (hint : extChartAt I a y ∈ interior (Set.range I))
    (i j k l : ι) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨r.toRiemannianMetric⟩
    let e := trivializationAt E (TangentSpace I) a
    let hbase : y ∈ e.baseSet := by simpa [e] using hy
    let B := e.basisAt b hbase
    let z := extChartAt I a y
    let m := r.toNondegenerateMetric.chartMetric a
    (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor y
        (B i) (B j) (B k) (B l) =
      riemannLoweredOfJet (LinearMap.toMatrix₂ b b (m z).toBilinForm)
        (fun k i j ↦ fderiv ℝ (fun p ↦ m p (b i) (b j)) z (b k))
        (fun l k i j ↦ fderiv ℝ (fun p ↦ fderiv ℝ (fun p' ↦ m p' (b i) (b j)) p (b k))
          z (b l)) i j k l := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨r.toRiemannianMetric⟩
  let e := trivializationAt E (TangentSpace I) a
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  let B := e.basisAt b hbase
  let cov := CovariantDerivative.leviCivitaConnection I M
  let z := extChartAt I a y
  let m := r.toNondegenerateMetric.chartMetric a
  let g₀ := LinearMap.toMatrix₂ b b (m z).toBilinForm
  let g₁ k i j := fderiv ℝ (fun p ↦ m p (b i) (b j)) z (b k)
  let g₂ l k i j := fderiv ℝ (fun p ↦ fderiv ℝ (fun p' ↦ m p' (b i) (b j)) p (b k))
    z (b l)
  have hgram : Matrix.gram ℝ B = g₀ := by
    simpa only [LinearMap.toMatrix₂Aux_eq] using r.gram_basisAt_eq_chartMetric b hy
  have hcoords (n : ι) : B.repr (cov.curvatureTensor y (B i) (B j) (B k)) n =
      riemannOfJet g₀ g₁ g₂ i j k n :=
    r.curvatureTensor_basisAt_repr_eq_riemannOfJet b hy hint i j k n
  -- Use the same local basis in the target and the coordinate and Gram rewrites.
  change cov.riemannCurvatureTensor y (B i) (B j) (B k) (B l) =
    riemannLoweredOfJet g₀ g₁ g₂ i j k l
  rw [CovariantDerivative.riemannCurvatureTensor_apply]
  rw [← B.sum_repr (cov.curvatureTensor y (B i) (B j) (B k)), sum_inner]
  simp only [real_inner_smul_left, hcoords, ← Matrix.gram_apply, hgram, riemannLoweredOfJet_def]

/-- In an interior chart, the squared full curvature norm is the inverse Gram contraction of
the second-order coordinate metric jet. -/
theorem riemannCurvatureNorm_sq_eq_riemannCurvatureNormSqOfJet
    (hy : y ∈ (extChartAt I a).source) (hint : extChartAt I a y ∈ interior (Set.range I)) :
    let z := extChartAt I a y
    let m := r.toNondegenerateMetric.chartMetric a
    r.riemannCurvatureNorm y ^ 2 = riemannCurvatureNormSqOfJet
      (LinearMap.toMatrix₂ b b (m z).toBilinForm)
      (fun k i j ↦ fderiv ℝ (fun p ↦ m p (b i) (b j)) z (b k))
      (fun l k i j ↦ fderiv ℝ (fun p ↦ fderiv ℝ (fun p' ↦ m p' (b i) (b j)) p (b k))
        z (b l)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨r.toRiemannianMetric⟩
  let cov := CovariantDerivative.leviCivitaConnection I M
  let e := trivializationAt E (TangentSpace I) a
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  let B := e.basisAt b hbase
  let z := extChartAt I a y
  let m := r.toNondegenerateMetric.chartMetric a
  let g₀ := LinearMap.toMatrix₂ b b (m z).toBilinForm
  let g₁ k i j := fderiv ℝ (fun p ↦ m p (b i) (b j)) z (b k)
  let g₂ l k i j := fderiv ℝ (fun p ↦ fderiv ℝ (fun p' ↦ m p' (b i) (b j)) p (b k))
    z (b l)
  have hgram : Matrix.gram ℝ B = g₀ := by
    simpa only [LinearMap.toMatrix₂Aux_eq] using r.gram_basisAt_eq_chartMetric b hy
  have hlowered (i j k l : ι) :
      cov.riemannCurvatureTensor y (B i) (B j) (B k) (B l) =
        riemannLoweredOfJet g₀ g₁ g₂ i j k l :=
    r.riemannCurvatureTensor_basisAt_eq_riemannLoweredOfJet b hy hint i j k l
  simp only [riemannCurvatureNorm_def]
  rw [cov.riemannCurvatureNorm_sq_eq_sum_inv_gram y B]
  simp only [hgram, hlowered, riemannCurvatureNormSqOfJet_def, z, m, g₀, g₁, g₂]

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (b : Module.Basis ι ℝ E)

/-- If the second coordinate jets of a family of metrics at moving interior chart points
converge to the jet of a smooth metric at an interior chart point, their full curvature norms
converge. Only the coordinate jets are required to converge. -/
theorem tendsto_riemannCurvatureNorm_of_tendsto_chartMetric {A : Type*} {l : Filter A}
    (g : A → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (g₀ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {x : A → M} {a y : M} (hy : y ∈ (extChartAt I a).source)
    (hint : extChartAt I a y ∈ interior (range I))
    (hx : ∀ᶠ k in l, x k ∈ (extChartAt I a).source)
    (hxi : ∀ᶠ k in l, extChartAt I a (x k) ∈ interior (range I))
    (h₀ : Tendsto (fun k ↦ LinearMap.toMatrix₂ b b
      ((g k).toNondegenerateMetric.chartMetric a (extChartAt I a (x k))).toBilinForm) l
      (𝓝 (LinearMap.toMatrix₂ b b
        (g₀.toNondegenerateMetric.chartMetric a (extChartAt I a y)).toBilinForm)))
    (h₁ : Tendsto (fun t k i j ↦ fderiv ℝ (fun z ↦
      (g t).toNondegenerateMetric.chartMetric a z (b i) (b j)) (extChartAt I a (x t)) (b k)) l
      (𝓝 (fun k i j ↦ fderiv ℝ (fun z ↦ g₀.toNondegenerateMetric.chartMetric a z (b i) (b j))
        (extChartAt I a y) (b k))))
    (h₂ : Tendsto (fun t m k i j ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦
      (g t).toNondegenerateMetric.chartMetric a z' (b i) (b j)) z (b k))
      (extChartAt I a (x t)) (b m)) l
      (𝓝 (fun m k i j ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦
        g₀.toNondegenerateMetric.chartMetric a z' (b i) (b j)) z (b k))
        (extChartAt I a y) (b m)))) :
    Tendsto (fun t ↦ (g t).riemannCurvatureNorm (x t)) l (𝓝 (g₀.riemannCurvatureNorm y)) := by
  have hdet := g₀.toNondegenerateMetric.det_toMatrix₂_chartMetric_ne_zero b
    ((extChartAt I a).mapsTo hy)
  have h := (h₀.riemannCurvatureNormSqOfJet hdet h₁ h₂).sqrt
  rw [← g₀.riemannCurvatureNorm_sq_eq_riemannCurvatureNormSqOfJet b hy hint,
    Real.sqrt_sq (g₀.riemannCurvatureNorm_nonneg y)] at h
  refine h.congr' ?_
  filter_upwards [hx, hxi] with t ht hti
  rw [← (g t).riemannCurvatureNorm_sq_eq_riemannCurvatureNormSqOfJet b ht hti,
    Real.sqrt_sq ((g t).riemannCurvatureNorm_nonneg (x t))]

/-- The full curvature norm is jointly continuous at an interior point and a parameter where
the Gram matrix and the first two coordinate derivatives of the metrics vary continuously. -/
theorem continuousAt_riemannCurvatureNorm_of_continuousAt_chartMetric
    {P : Type*} [TopologicalSpace P]
    (g : P → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {p₀ : P} {y₀ : M} (hint : extChartAt I y₀ y₀ ∈ interior (range I))
    (h₀ : ContinuousAt (fun q : P × E ↦ LinearMap.toMatrix₂ b b
      ((g q.1).toNondegenerateMetric.chartMetric y₀ q.2).toBilinForm) (p₀, extChartAt I y₀ y₀))
    (h₁ : ContinuousAt (fun q : P × E ↦ fun k i j ↦
      fderiv ℝ (fun z ↦ (g q.1).toNondegenerateMetric.chartMetric y₀ z (b i) (b j)) q.2 (b k))
      (p₀, extChartAt I y₀ y₀))
    (h₂ : ContinuousAt (fun q : P × E ↦ fun m k i j ↦
      fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ (g q.1).toNondegenerateMetric.chartMetric y₀ z'
        (b i) (b j)) z (b k)) q.2 (b m)) (p₀, extChartAt I y₀ y₀)) :
    ContinuousAt (fun q : P × M ↦ (g q.1).riemannCurvatureNorm q.2) (p₀, y₀) := by
  have hchart : ContinuousAt (fun q : P × M ↦ extChartAt I y₀ q.2) (p₀, y₀) :=
    ContinuousAt.comp (f := Prod.snd) (continuousAt_extChartAt y₀) continuousAt_snd
  let φ := fun q : P × M ↦ (q.1, extChartAt I y₀ q.2)
  have hφ : ContinuousAt φ (p₀, y₀) := continuousAt_fst.prodMk hchart
  have hJ₀ := h₀.comp (f := φ) hφ
  have hJ₁ := h₁.comp (f := φ) hφ
  have hJ₂ := h₂.comp (f := φ) hφ
  have hy := mem_extChartAt_source (I := I) y₀
  have hsnd : Tendsto (Prod.snd : P × M → M) (𝓝 (p₀, y₀)) (𝓝 y₀) := continuousAt_snd.tendsto
  have hx := hsnd.eventually ((isOpen_extChartAt_source (I := I) y₀).mem_nhds hy)
  have hxi := hchart.tendsto.eventually (isOpen_interior.mem_nhds hint)
  exact tendsto_riemannCurvatureNorm_of_tendsto_chartMetric b (g ∘ Prod.fst) (g p₀)
    hy hint hx hxi hJ₀.tendsto hJ₁.tendsto hJ₂.tendsto

end TauCeti.Manifold
