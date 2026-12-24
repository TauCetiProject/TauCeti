/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Instances.Matrix
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram.NondegenerateMetric
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Curvature as a function of the second-order jet of a metric

In coordinates, the curvature of a metric at a point is a universal expression in the value and
the first and second derivatives of its coefficients there: polynomial in the derivatives and in
the entries of the inverse Gram matrix. This file writes that expression down and identifies it
with the curvature of the Levi-Civita connection. For a basis `b` of the model space, the
*coordinate jet* of a metric at a point consists of its Gram matrix `g_ij = g(b i, b j)`, the first
derivatives `∂ₖ g_ij` and the second derivatives `∂ₘ ∂ₖ g_ij` of these coefficients in the
directions of `b`. From such a jet we define

* the Christoffel symbols `christoffelOfJet`,
  `Γᵏᵢⱼ = (1/2) Σ_l g^(kl) (∂ᵢ g_jl + ∂ⱼ g_il - ∂_l g_ij)`;
* their derivatives `christoffelDerivOfJet`, obtained by differentiating
  `g(Γ(∂ᵢ, ∂ⱼ), ∂_l) = (∂ᵢ g_jl + ∂ⱼ g_il - ∂_l g_ij) / 2`;
* the curvature coefficients `riemannOfJet`, the `l`-th coordinate of `R(∂ᵢ, ∂ⱼ)∂ₖ`;
* the scalar curvature `scalarCurvatureOfJet`, the contraction `Σⱼₖ g^(jk) Σᵢ Rⁱᵢⱼₖ`.

The trace and the lower-index forms of the Christoffel symbols are given by
`Matrix.sum_christoffelOfJet`, `Matrix.sum_mul_christoffelOfJet` and
`Matrix.sum_mul_sum_inv_mul_christoffelOfJet`.

These functions, and in particular the scalar curvature of a jet, depend continuously on the jet
wherever its Gram matrix is invertible (`ContinuousAt.scalarCurvatureOfJet`). For the Levi-Civita
connection of a `C¹` metric of any signature read in a chart, the Christoffel symbols are those of
the coordinate jet of the chart metric. The derivative comparison holds for `C²` metrics, as does
the curvature comparison when the connection is `C¹` on the chart. For a smooth Riemannian
metric the scalar curvature also agrees with the coordinate expression
(`Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvatureOfJet`). Thus scalar
curvature is a continuous second-order differential expression in the metric. In particular, for
a family of metrics whose chart coefficients and their first and second derivatives depend jointly
continuously on a parameter, the scalar curvature is jointly continuous in the parameter and the
point (`TauCeti.Manifold.continuousAt_scalarCurvature_of_continuousAt_chartMetric`).
This is the input for the openness of positive scalar curvature under `C²` perturbations and for
uniform scalar-curvature bounds over compact families of metrics.

Near the Euclidean jet `(1, 0, 0)` the scalar curvature is linear up to quadratic terms: along any
filter on which `g - 1 = O(a)`, `∂g = O(b)` and `∂²g = O(c)` with `g → 1` and the second
derivatives symmetric in the two differentiation indices, the scalar curvature differs from its
linearization `Σ_j Σ_i (∂_j ∂_i g_ij - ∂_j ∂_j g_ii)` by `O(|a| |c| + |b|²)`
(`TauCeti.Manifold.isBigO_scalarCurvatureOfJet_sub`). For asymptotically Euclidean metrics this
is the estimate by which integrability of the scalar curvature controls the ADM flux.

The coordinate identifications hold at points of a chart domain whose chart image is an interior
point of the model, hence everywhere on a manifold without boundary. Jets of fields of bilinear
forms are taken through their scalar coefficients `z ↦ G z (b i) (b j)`, so that no iterated
derivative valued in spaces of multilinear maps is needed.

The index and sign conventions are those of
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates`, following
J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 7:
`R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`.

## Main definitions and results

* `TauCeti.Manifold.christoffelOfJet`, `TauCeti.Manifold.christoffelDerivOfJet`,
  `TauCeti.Manifold.riemannOfJet` and `TauCeti.Manifold.scalarCurvatureOfJet`: the Christoffel
  symbols, their derivatives, the curvature coefficients and the scalar curvature of a coordinate
  jet.
* `ContinuousAt.christoffelOfJet`, `ContinuousAt.christoffelDerivOfJet`,
  `ContinuousAt.riemannOfJet` and `ContinuousAt.scalarCurvatureOfJet`: the Christoffel symbols,
  their derivatives, the curvature coefficients and the scalar curvature of a jet are continuous
  at jets with invertible Gram matrix.
* `TauCeti.Manifold.repr_fderiv_christoffelSecondKind_eq_christoffelDerivOfJet` and
  `TauCeti.Manifold.fderiv_repr_christoffelSecondKind_eq_christoffelDerivOfJet`: the derivatives
  of the Christoffel symbols of a field of symmetric nondegenerate bilinear forms on a vector space,
  and of their coordinates.
* `IsLeviCivitaConnection.christoffelSymbol_eq_christoffelOfJet`,
  `IsLeviCivitaConnection.mvfderiv_christoffelSymbol_eq_christoffelDerivOfJet` and
  `IsLeviCivitaConnection.localFrameCoeff_curvatureOperator_eq_riemannOfJet`, in the namespace
  `TauCeti.Manifold.ContMDiffNondegenerateMetric`: the Christoffel symbols, their derivatives and
  the curvature coefficients of a Levi-Civita connection in a chart.
* `Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvatureOfJet`: the scalar curvature
  of a smooth Riemannian metric in a chart.
* `Module.Basis.tendsto_scalarCurvature_of_tendsto_chartMetric`: scalar curvature
  convergence from jet convergence at moving interior chart points.
* `TauCeti.Manifold.continuousAt_scalarCurvature_of_continuousAt_chartMetric`: joint continuity
  of scalar curvature along a `C²`-continuous family of metrics.
* `TauCeti.Manifold.isBigO_scalarCurvatureOfJet_sub`: the scalar curvature of a jet near the
  Euclidean jet is its linearization up to quadratic terms.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapters 5 and 7: the Christoffel symbols and the curvature of a metric in coordinates.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser (1992), Chapter 4.
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §9 (the
  scalar curvature of an asymptotically flat metric as its linearization plus quadratic terms).
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped ContDiff Manifold Matrix Topology

namespace TauCeti.Manifold

/-! ### Curvature of a coordinate jet -/

section Jet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Christoffel symbols of a coordinate jet**. For a metric whose Gram matrix in a basis is
`g` and whose coefficients have first derivatives `dg k i j = ∂ₖ g_ij`, these are
`Γᵏᵢⱼ = (1/2) Σ_l g^(kl) (∂ᵢ g_jl + ∂ⱼ g_il - ∂_l g_ij)`, with `g^(kl)` the inverse of `g`. -/
def christoffelOfJet (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (i j k : ι) : ℝ :=
  2⁻¹ * ∑ l, g⁻¹ k l * (dg i j l + dg j i l - dg l i j)

/-- The defining formula of the Christoffel symbols of a coordinate jet. -/
theorem christoffelOfJet_def (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (i j k : ι) :
    christoffelOfJet g dg i j k = 2⁻¹ * ∑ l, g⁻¹ k l * (dg i j l + dg j i l - dg l i j) :=
  (rfl)

/-- Tracing the first lower index against the upper Christoffel index gives half the
inverse-metric trace of the metric derivative. -/
theorem _root_.Matrix.sum_christoffelOfJet (g : Matrix ι ι ℝ) (hg : g.IsSymm)
    (dg : ι → ι → ι → ℝ) (hdg : ∀ a i j, dg a i j = dg a j i) (j : ι) :
    (∑ k, christoffelOfJet g dg k j k) = 2⁻¹ * ∑ k, ∑ l, g⁻¹ k l * dg j k l := by
  have hsym (k l : ι) : dg k j l = dg k l j := hdg k j l
  calc
    _ = 2⁻¹ * ((∑ k, ∑ l, g⁻¹ k l * dg k l j) +
        (∑ k, ∑ l, g⁻¹ k l * dg j k l) - (∑ k, ∑ l, g⁻¹ k l * dg l k j)) := by
      simp only [christoffelOfJet_def, hsym, Finset.mul_sum, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by rw [hg.inv.sum_mul_swap Finset.univ (fun k l ↦ dg k l j)]; ring

/-- Lowering the upper Christoffel index by an invertible metric recovers the symbols of
the first kind. -/
theorem _root_.Matrix.sum_mul_christoffelOfJet (g : Matrix ι ι ℝ) (hdet : g.det ≠ 0)
    (dg : ι → ι → ι → ℝ) (i j r : ι) :
    (∑ k, g r k * christoffelOfJet g dg i j k) =
      2⁻¹ * (dg i j r + dg j i r - dg r i j) := by
  let v (l : ι) := dg i j l + dg j i l - dg l i j
  calc
    _ = 2⁻¹ * (g *ᵥ (g⁻¹ *ᵥ v)) r := by
      simp only [christoffelOfJet_def, Matrix.mulVec, dotProduct, Finset.mul_sum, v]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 2⁻¹ * v r := congrArg ((2 : ℝ)⁻¹ * ·)
      (congrFun (Matrix.mulVec_nonsing_inv_mulVec hdet.isUnit v) r)

/-- The lowered inverse-metric trace of the Christoffel symbols is the contraction of the
metric derivative minus half its trace derivative. -/
theorem _root_.Matrix.sum_mul_sum_inv_mul_christoffelOfJet (g : Matrix ι ι ℝ) (hg : g.IsSymm)
    (dg : ι → ι → ι → ℝ) (r : ι) :
    (∑ k, g r k * (∑ i, ∑ j, g⁻¹ i j * christoffelOfJet g dg i j k)) =
      ∑ i, ∑ j, g⁻¹ i j * (dg i j r - 2⁻¹ * dg r i j) := by
  by_cases hdet : g.det = 0
  · have hinv : g⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit g (by simp [hdet])
    simp [hinv]
  have hswap := hg.inv.sum_mul_swap Finset.univ (fun i j ↦ dg i j r)
  calc
    _ = ∑ i, ∑ j, g⁻¹ i j * (∑ k, g r k * christoffelOfJet g dg i j k) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 2⁻¹ * ((∑ i, ∑ j, g⁻¹ i j * dg i j r) + (∑ i, ∑ j, g⁻¹ i j * dg j i r) -
        (∑ i, ∑ j, g⁻¹ i j * dg r i j)) := by
      simp_rw [g.sum_mul_christoffelOfJet hdet dg]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [hswap]
      have hfactor : (∑ i, ∑ j, g⁻¹ i j * (2⁻¹ * dg r i j)) =
          2⁻¹ * ∑ i, ∑ j, g⁻¹ i j * dg r i j := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hfactor]
      ring

/-- The **derivatives of the Christoffel symbols of a coordinate jet**. For a metric whose Gram
matrix is `g`, with first derivatives `dg k i j = ∂ₖ g_ij` and second derivatives
`ddg m k i j = ∂ₘ ∂ₖ g_ij`, this is
`∂ₘ Γᵏᵢⱼ = Σ_l g^(kl) ((∂ₘ∂ᵢ g_jl + ∂ₘ∂ⱼ g_il - ∂ₘ∂_l g_ij) / 2 - Σ_q ∂ₘ g_ql Γ^qᵢⱼ)`,
obtained by differentiating `g(Γ(∂ᵢ, ∂ⱼ), ∂_l) = (∂ᵢ g_jl + ∂ⱼ g_il - ∂_l g_ij) / 2`. -/
def christoffelDerivOfJet (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (ddg : ι → ι → ι → ι → ℝ)
    (m i j k : ι) : ℝ :=
  ∑ l, g⁻¹ k l * (2⁻¹ * (ddg m i j l + ddg m j i l - ddg m l i j) -
    ∑ q, dg m q l * christoffelOfJet g dg i j q)

/-- The defining formula of the derivatives of the Christoffel symbols of a coordinate jet. -/
theorem christoffelDerivOfJet_def (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ)
    (ddg : ι → ι → ι → ι → ℝ) (m i j k : ι) :
    christoffelDerivOfJet g dg ddg m i j k =
      ∑ l, g⁻¹ k l * (2⁻¹ * (ddg m i j l + ddg m j i l - ddg m l i j) -
        ∑ q, dg m q l * christoffelOfJet g dg i j q) :=
  (rfl)

/-- The **curvature coefficients of a coordinate jet**: the `l`-th coordinate of `R(∂ᵢ, ∂ⱼ)∂ₖ`,
`∂ᵢ Γˡⱼₖ - ∂ⱼ Γˡᵢₖ + Σₘ (Γᵐⱼₖ Γˡᵢₘ - Γᵐᵢₖ Γˡⱼₘ)`, for the Christoffel symbols
`christoffelOfJet` and their derivatives `christoffelDerivOfJet`. -/
def riemannOfJet (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (ddg : ι → ι → ι → ι → ℝ)
    (i j k l : ι) : ℝ :=
  christoffelDerivOfJet g dg ddg i j k l - christoffelDerivOfJet g dg ddg j i k l +
    ∑ m, (christoffelOfJet g dg j k m * christoffelOfJet g dg i m l -
      christoffelOfJet g dg i k m * christoffelOfJet g dg j m l)

/-- The defining formula of the curvature coefficients of a coordinate jet. -/
theorem riemannOfJet_def (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (ddg : ι → ι → ι → ι → ℝ)
    (i j k l : ι) :
    riemannOfJet g dg ddg i j k l =
      christoffelDerivOfJet g dg ddg i j k l - christoffelDerivOfJet g dg ddg j i k l +
        ∑ m, (christoffelOfJet g dg j k m * christoffelOfJet g dg i m l -
          christoffelOfJet g dg i k m * christoffelOfJet g dg j m l) :=
  (rfl)

/-- The curvature coefficients of a coordinate jet vanish when the two differentiation indices
agree. -/
@[simp]
theorem riemannOfJet_self (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (ddg : ι → ι → ι → ι → ℝ)
    (i k l : ι) : riemannOfJet g dg ddg i i k l = 0 := by
  simp [riemannOfJet_def]

/-- The **scalar curvature of a coordinate jet** `(g, ∂g, ∂²g)`: the contraction
`Σⱼₖ g^(jk) Σᵢ Rⁱᵢⱼₖ` of the curvature coefficients `riemannOfJet` against the inverse of the
Gram matrix `g`. -/
def scalarCurvatureOfJet (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (ddg : ι → ι → ι → ι → ℝ) :
    ℝ :=
  ∑ j, ∑ k, g⁻¹ j k * ∑ i, riemannOfJet g dg ddg i j k i

/-- The defining formula of the scalar curvature of a coordinate jet. -/
theorem scalarCurvatureOfJet_def (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ)
    (ddg : ι → ι → ι → ι → ℝ) :
    scalarCurvatureOfJet g dg ddg = ∑ j, ∑ k, g⁻¹ j k * ∑ i, riemannOfJet g dg ddg i j k i :=
  (rfl)

end Jet

end TauCeti.Manifold

/-! ### Continuity in the jet -/

section Continuity

open TauCeti.Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [TopologicalSpace X]
  {g : X → Matrix ι ι ℝ} {dg : X → ι → ι → ι → ℝ} {ddg : X → ι → ι → ι → ι → ℝ} {x : X}

/-- The Christoffel symbols of a coordinate jet depend continuously on the jet at every jet whose
Gram matrix is invertible. -/
theorem ContinuousAt.christoffelOfJet (hg : ContinuousAt g x) (hdet : (g x).det ≠ 0)
    (hdg : ContinuousAt dg x) (i j k : ι) :
    ContinuousAt (fun y ↦ christoffelOfJet (g y) (dg y) i j k) x := by
  have h₁ (i j k : ι) : ContinuousAt (fun y ↦ dg y i j k) x :=
    (by fun_prop : Continuous fun f : ι → ι → ι → ℝ ↦ f i j k).continuousAt.comp hdg
  exact continuousAt_const.mul (tendsto_finsetSum _ fun l _ ↦
    (hg.matrix_inv_apply hdet k l).mul (((h₁ i j l).add (h₁ j i l)).sub (h₁ l i j)))

/-- The derivatives of the Christoffel symbols of a coordinate jet depend continuously on the jet
at every jet whose Gram matrix is invertible. -/
theorem ContinuousAt.christoffelDerivOfJet (hg : ContinuousAt g x) (hdet : (g x).det ≠ 0)
    (hdg : ContinuousAt dg x) (hddg : ContinuousAt ddg x) (m i j k : ι) :
    ContinuousAt (fun y ↦ christoffelDerivOfJet (g y) (dg y) (ddg y) m i j k) x := by
  have h₁ (i j k : ι) : ContinuousAt (fun y ↦ dg y i j k) x :=
    (by fun_prop : Continuous fun f : ι → ι → ι → ℝ ↦ f i j k).continuousAt.comp hdg
  have h₂ (m i j k : ι) : ContinuousAt (fun y ↦ ddg y m i j k) x :=
    (by fun_prop : Continuous fun f : ι → ι → ι → ι → ℝ ↦ f m i j k).continuousAt.comp hddg
  exact tendsto_finsetSum _ fun l _ ↦ (hg.matrix_inv_apply hdet k l).mul ((continuousAt_const.mul
    (((h₂ m i j l).add (h₂ m j i l)).sub (h₂ m l i j))).sub
      (tendsto_finsetSum _ fun q _ ↦ (h₁ m q l).mul (hg.christoffelOfJet hdet hdg i j q)))

/-- The curvature coefficients of a coordinate jet depend continuously on the jet at every jet
whose Gram matrix is invertible. -/
theorem ContinuousAt.riemannOfJet (hg : ContinuousAt g x) (hdet : (g x).det ≠ 0)
    (hdg : ContinuousAt dg x) (hddg : ContinuousAt ddg x) (i j k l : ι) :
    ContinuousAt (fun y ↦ riemannOfJet (g y) (dg y) (ddg y) i j k l) x := by
  have hΓ := hg.christoffelOfJet hdet hdg
  have hDΓ := hg.christoffelDerivOfJet hdet hdg hddg
  exact ((hDΓ i j k l).sub (hDΓ j i k l)).add (tendsto_finsetSum _ fun m _ ↦
    ((hΓ j k m).mul (hΓ i m l)).sub ((hΓ i k m).mul (hΓ j m l)))

/-- **Scalar curvature is continuous in the second-order jet of the metric.** The scalar curvature
of a coordinate jet depends continuously on the jet at every jet whose Gram matrix is invertible. -/
theorem ContinuousAt.scalarCurvatureOfJet (hg : ContinuousAt g x) (hdet : (g x).det ≠ 0)
    (hdg : ContinuousAt dg x) (hddg : ContinuousAt ddg x) :
    ContinuousAt (fun y ↦ scalarCurvatureOfJet (g y) (dg y) (ddg y)) x :=
  tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun k _ ↦
    (hg.matrix_inv_apply hdet j k).mul
      (tendsto_finsetSum _ fun i _ ↦ hg.riemannOfJet hdet hdg hddg i j k i)

end Continuity

/-! ### Linearization at the Euclidean jet -/

namespace TauCeti.Manifold

open Asymptotics

section Linearization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} {L : Filter α}
  {g : α → Matrix ι ι ℝ} {dg : α → ι → ι → ι → ℝ} {ddg : α → ι → ι → ι → ι → ℝ} {a b c : α → ℝ}
  {f h : α → ℝ}

/-- The linear part `(∂ₘ∂ᵢ g_jk + ∂ₘ∂ⱼ g_ik - ∂ₘ∂ₖ g_ij) / 2` of `christoffelDerivOfJet` at the
Euclidean jet. -/
private def christoffelDerivLin (ddg : ι → ι → ι → ι → ℝ) (m i j k : ι) : ℝ :=
  2⁻¹ * (ddg m i j k + ddg m j i k - ddg m k i j)

/-- A product of a bounded function with a `O(φ)` function is `O(φ)`. -/
private lemma isBigO_one_mul {φ : α → ℝ} (hf : f =O[L] fun _ ↦ (1 : ℝ)) (hh : h =O[L] φ) :
    (fun x ↦ f x * h x) =O[L] φ := by
  simpa using hf.mul hh

/-- A product of `O(a)` and `O(c)` terms is `O(|a| |c| + |b|²)`. -/
private lemma isBigO_mul_of_left (hf : f =O[L] a) (hh : h =O[L] c) :
    (fun x ↦ f x * h x) =O[L] fun x ↦ ‖a x‖ * ‖c x‖ + ‖b x‖ ^ 2 :=
  (hf.mul hh).trans <| isBigO_of_le L fun x ↦ by
    rw [norm_mul]
    exact (le_add_of_nonneg_right (by positivity)).trans (Real.le_norm_self _)

/-- A product of two `O(b)` terms is `O(|a| |c| + |b|²)`. -/
private lemma isBigO_mul_of_right (hf : f =O[L] b) (hh : h =O[L] b) :
    (fun x ↦ f x * h x) =O[L] fun x ↦ ‖a x‖ * ‖c x‖ + ‖b x‖ ^ 2 :=
  (hf.mul hh).trans <| isBigO_of_le L fun x ↦ by
    rw [norm_mul, ← sq]
    exact (le_add_of_nonneg_left (by positivity)).trans (Real.le_norm_self _)

/-- The Christoffel symbols of jets with `g → 1` and `dg = O(b)` are `O(b)`. -/
private lemma isBigO_christoffelOfJet (hg : Tendsto g L (𝓝 1))
    (hdg : ∀ k i j, (fun x ↦ dg x k i j) =O[L] b) (i j k : ι) :
    (fun x ↦ christoffelOfJet (g x) (dg x) i j k) =O[L] b := by
  simp only [christoffelOfJet_def]
  exact (IsBigO.fun_sum (s := .univ) fun l _ ↦
    isBigO_one_mul (Matrix.isBigO_inv_apply_of_tendsto_one hg k l)
      (((hdg i j l).add (hdg j i l)).sub (hdg l i j))).const_mul_left _

omit [Fintype ι] [DecidableEq ι] in
private lemma isBigO_christoffelDerivLin (hddg : ∀ m k i j, (fun x ↦ ddg x m k i j) =O[L] c)
    (m i j k : ι) : (fun x ↦ christoffelDerivLin (ddg x) m i j k) =O[L] c :=
  (((hddg m i j k).add (hddg m j i k)).sub (hddg m k i j)).const_mul_left _

/-- The derivatives of the Christoffel symbols differ from their linear part by
`O(|a| |c| + |b|²)`. -/
private lemma isBigO_christoffelDerivOfJet_sub (hg : Tendsto g L (𝓝 1))
    (hga : ∀ i j, (fun x ↦ (g x - 1) i j) =O[L] a) (hdg : ∀ k i j, (fun x ↦ dg x k i j) =O[L] b)
    (hddg : ∀ m k i j, (fun x ↦ ddg x m k i j) =O[L] c) (m i j k : ι) :
    (fun x ↦ christoffelDerivOfJet (g x) (dg x) (ddg x) m i j k -
        christoffelDerivLin (ddg x) m i j k) =O[L] fun x ↦ ‖a x‖ * ‖c x‖ + ‖b x‖ ^ 2 := by
  -- Split `g⁻¹ = 1 + (g⁻¹ - 1)` in the linear term; the other term is quadratic in `dg`.
  refine ((IsBigO.fun_sum (s := .univ) fun l _ ↦
    isBigO_mul_of_left (Matrix.isBigO_inv_sub_one_apply_of_tendsto_one hg hga k l)
    (isBigO_christoffelDerivLin hddg m i j l)).sub
      (IsBigO.fun_sum (s := .univ) fun l _ ↦
        isBigO_one_mul (Matrix.isBigO_inv_apply_of_tendsto_one hg k l)
          (IsBigO.fun_sum (s := .univ) fun q _ ↦ isBigO_mul_of_right (hdg m q l)
            (isBigO_christoffelOfJet hg hdg i j q)))).congr_left fun x ↦ ?_
  simp only [christoffelDerivOfJet_def, christoffelDerivLin, Matrix.sub_apply, Matrix.one_apply,
    sub_mul, mul_sub, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- The contracted curvature coefficients `Σᵢ Rⁱᵢⱼₖ` differ from their linear part by
`O(|a| |c| + |b|²)`. -/
private lemma isBigO_sum_riemannOfJet_sub (hg : Tendsto g L (𝓝 1))
    (hga : ∀ i j, (fun x ↦ (g x - 1) i j) =O[L] a) (hdg : ∀ k i j, (fun x ↦ dg x k i j) =O[L] b)
    (hddg : ∀ m k i j, (fun x ↦ ddg x m k i j) =O[L] c) (j k : ι) :
    (fun x ↦ ∑ i, riemannOfJet (g x) (dg x) (ddg x) i j k i -
        ∑ i, (christoffelDerivLin (ddg x) i j k i - christoffelDerivLin (ddg x) j i k i)) =O[L]
      fun x ↦ ‖a x‖ * ‖c x‖ + ‖b x‖ ^ 2 := by
  have hΓ := isBigO_christoffelOfJet hg hdg
  have hDΓ := isBigO_christoffelDerivOfJet_sub hg hga hdg hddg
  simp only [← Finset.sum_sub_distrib, riemannOfJet_def]
  exact IsBigO.fun_sum (s := .univ) fun i _ ↦ (((hDΓ i j k i).sub (hDΓ j i k i)).add
    (IsBigO.fun_sum (s := .univ) fun m _ ↦ (isBigO_mul_of_right (hΓ j k m) (hΓ i m i)).sub
      (isBigO_mul_of_right (hΓ i k m) (hΓ j m i)))).congr_left fun x ↦ by ring

omit [DecidableEq ι] in
/-- When the second derivatives are symmetric in the two differentiation indices, the trace of
the linear part of the contracted curvature coefficients is the linearized scalar curvature
`Σ_j Σ_i (∂_j ∂_i g_ij - ∂_j ∂_j g_ii)`. -/
private lemma sum_sum_christoffelDerivLin_sub (ddg : ι → ι → ι → ι → ℝ)
    (hsymm : ∀ m k i j, ddg m k i j = ddg k m i j) :
    ∑ j, ∑ i, (christoffelDerivLin ddg i j j i - christoffelDerivLin ddg j i j i) =
      ∑ j, ∑ i, (ddg j i i j - ddg j j i i) := by
  have h₁ : ∑ j, ∑ i, ddg i j j i = ∑ j, ∑ i, ddg j i i j := Finset.sum_comm
  have h₂ : ∑ j, ∑ i, ddg i i j j = ∑ j, ∑ i, ddg j j i i := Finset.sum_comm
  have h₃ : ∑ j, ∑ i, ddg j i j i = ∑ j, ∑ i, ddg i j j i :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hsymm j i j i
  simp only [christoffelDerivLin, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at h₁ h₂ h₃ ⊢
  linarith

/-- **The scalar curvature of a jet near the Euclidean jet is linear up to quadratic terms.**
Along a filter, let `g` be Gram matrices tending to the identity, with `g - 1 = O(a)`, and let the
first and second derivatives `dg` and `ddg` be `O(b)` and `O(c)`, the second derivatives symmetric
in the two differentiation indices. Then the scalar curvature of the jet differs from its
linearization `Σ_j Σ_i (∂_j ∂_i g_ij - ∂_j ∂_j g_ii)` at the Euclidean jet by
`O(|a| |c| + |b|²)`. -/
theorem isBigO_scalarCurvatureOfJet_sub (hg : Tendsto g L (𝓝 1))
    (hga : ∀ i j, (fun x ↦ (g x - 1) i j) =O[L] a) (hdg : ∀ k i j, (fun x ↦ dg x k i j) =O[L] b)
    (hddg : ∀ m k i j, (fun x ↦ ddg x m k i j) =O[L] c)
    (hsymm : ∀ᶠ x in L, ∀ m k i j, ddg x m k i j = ddg x k m i j) :
    (fun x ↦ scalarCurvatureOfJet (g x) (dg x) (ddg x) -
        ∑ j, ∑ i, (ddg x j i i j - ddg x j j i i)) =O[L]
      fun x ↦ ‖a x‖ * ‖c x‖ + ‖b x‖ ^ 2 := by
  -- Contract the curvature coefficients with `g⁻¹ = 1 + (g⁻¹ - 1)`: the identity picks out the
  -- trace of their linear part, and the other terms are quadratic.
  refine (IsBigO.fun_sum (s := .univ) fun j _ ↦ IsBigO.fun_sum (s := .univ) fun k _ ↦
    (isBigO_mul_of_left (Matrix.isBigO_inv_sub_one_apply_of_tendsto_one hg hga j k)
      (IsBigO.fun_sum (s := .univ) fun i _ ↦ (isBigO_christoffelDerivLin hddg i j k i).sub
        (isBigO_christoffelDerivLin hddg j i k i))).add
    (isBigO_one_mul (Matrix.isBigO_inv_apply_of_tendsto_one hg j k)
      (isBigO_sum_riemannOfJet_sub hg hga hdg hddg j k))).congr' ?_ .rfl
  filter_upwards [hsymm] with x hx
  rw [← sum_sum_christoffelDerivLin_sub (ddg x) hx]
  simp only [scalarCurvatureOfJet_def, Matrix.sub_apply, Matrix.one_apply, sub_mul, mul_sub,
    ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

end Linearization

end TauCeti.Manifold

namespace TauCeti.Manifold

/-! ### The jet of a field of bilinear forms on a vector space -/

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {G : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}

/-- In a basis, the Christoffel symbols of the second kind of a field `G` of symmetric
bilinear forms are the Christoffel symbols of its coordinate jet. If `G z` is degenerate, both
sides vanish. -/
theorem repr_christoffelSecondKind_eq_christoffelOfJet (b : Basis ι ℝ E)
    (hG : DifferentiableAt ℝ G z) (hsymm : LinearMap.IsSymm (G z).toBilinForm)
    (i j k : ι) :
    b.repr (christoffelSecondKind G z (b i) (b j)) k =
      christoffelOfJet (LinearMap.toMatrix₂ b b (G z).toBilinForm)
        (fun k i j ↦ fderiv ℝ (fun y ↦ G y (b i) (b j)) z (b k)) i j k := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  by_cases hnd : (G z).toBilinForm.Nondegenerate
  · rw [repr_christoffelSecondKind (LinearMap.BilinForm.isSymm_iff.mpr hsymm) hnd, christoffelOfJet]
    simp only [← fderiv_clm_apply_const_apply₂ hG]
  · have hinv : ¬ (G z).IsInvertible := by
      rwa [ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm]
    have hdet : ¬ IsUnit (LinearMap.toMatrix₂ b b (G z).toBilinForm).det := by
      rw [isUnit_iff_ne_zero, ← Matrix.nondegenerate_iff_det_ne_zero,
        LinearMap.nondegenerate_toMatrix₂_iff]
      exact hnd
    simp [christoffelSecondKind_def, christoffelOfJet,
      Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      ContinuousLinearMap.inverse_of_not_isInvertible hinv]

/-- **The derivatives of the Christoffel symbols in a basis.** For a field `G` of bilinear forms
that is `C²` at `z`, nondegenerate and symmetric at `z`, the `k`-th coordinate of
`∂ₘ Γ(b i, b j)` is the derivative `christoffelDerivOfJet` of the Christoffel symbols of the
coordinate jet `(g, ∂g, ∂²g)` of `G` at `z`. -/
theorem repr_fderiv_christoffelSecondKind_eq_christoffelDerivOfJet (b : Basis ι ℝ E)
    (hG : ContDiffAt ℝ 2 G z) (hsymm : LinearMap.IsSymm (G z).toBilinForm)
    (hnd : (G z).toBilinForm.Nondegenerate) (m i j k : ι) :
    b.repr (fderiv ℝ (christoffelSecondKind G) z (b m) (b i) (b j)) k =
      christoffelDerivOfJet (LinearMap.toMatrix₂ b b (G z).toBilinForm)
        (fun k i j ↦ fderiv ℝ (fun y ↦ G y (b i) (b j)) z (b k))
        (fun m k i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ G y' (b i) (b j)) y (b k)) z (b m))
        m i j k := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have hΓ : DifferentiableAt ℝ (christoffelSecondKind G) z :=
    (contDiffAt_christoffelSecondKind (n := 1) hG (by norm_num) hnd).differentiableAt one_ne_zero
  have hGd : DifferentiableAt ℝ G z := hG.differentiableAt (by norm_num)
  -- The coefficient derivatives `y ↦ ∂ₖ g_ij(y)` are differentiable at `z`.
  have hcoeff (u v w : E) : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun y' ↦ G y' v w) y u) z :=
    ((((hG.clm_apply contDiffAt_const).clm_apply contDiffAt_const).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply (differentiableAt_const u)
  -- Lowering the index of `Γ` gives the Christoffel symbols of the first kind near `z`.
  have hlow (l : ι) :=
    eventuallyEq_apply_christoffelSecondKind
      ((hG.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)) hnd
      (b i) (b j) (b l)
  -- Differentiating that identity in the direction `b m` gives the pairings of `∂ₘ Γ(b i, b j)`.
  have hpair (l : ι) : G z (fderiv ℝ (christoffelSecondKind G) z (b m) (b i) (b j)) (b l) =
      2⁻¹ * (fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ G y' (b j) (b l)) y (b i)) z (b m) +
        fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ G y' (b i) (b l)) y (b j)) z (b m) -
        fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ G y' (b i) (b j)) y (b l)) z (b m)) -
      fderiv ℝ G z (b m) (christoffelSecondKind G z (b i) (b j)) (b l) := by
    have hΓij : DifferentiableAt ℝ (fun y ↦ christoffelSecondKind G y (b i) (b j)) z :=
      (hΓ.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
    have h := congrArg (fun L : E →L[ℝ] ℝ ↦ L (b m)) (hlow l).fderiv_eq
    simp only [fderiv_bilin_apply hGd hΓij (differentiableAt_const _), fderiv_const_apply,
      _root_.zero_apply, map_zero, add_zero] at h
    rw [fderiv_clm_apply_const_apply (hΓ.clm_apply (differentiableAt_const _)),
      fderiv_clm_apply_const_apply hΓ] at h
    rw [fderiv_const_mul (((hcoeff _ _ _).fun_add (hcoeff _ _ _)).fun_sub (hcoeff _ _ _)),
      fderiv_fun_sub ((hcoeff _ _ _).fun_add (hcoeff _ _ _)) (hcoeff _ _ _),
      fderiv_fun_add (hcoeff _ _ _) (hcoeff _ _ _)] at h
    simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, smul_eq_mul] at h
    linear_combination h
  -- Solve for the coordinates of `∂ₘ Γ(b i, b j)` with the inverse Gram matrix.
  rw [LinearMap.BilinForm.Nondegenerate.repr_eq_sum_inv_toMatrix₂_mul_apply hnd,
    christoffelDerivOfJet]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.isSymm_toBilinForm_iff.1 (LinearMap.BilinForm.isSymm_iff.mpr hsymm), hpair]
  congr 2
  conv_lhs => rw [← b.sum_repr (christoffelSecondKind G z (b i) (b j))]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, repr_christoffelSecondKind_eq_christoffelOfJet b hGd hsymm,
    ← fderiv_clm_apply_const_apply₂ hGd]
  exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

/-- **The derivatives of the coordinates of the Christoffel symbols.** For a field `G` of
bilinear forms that is `C²` at `z`, nondegenerate and symmetric at `z`, the derivative
along `b m` of the `k`-th coordinate of `Γ(b i, b j)` is `christoffelDerivOfJet` of the coordinate
jet `(g, ∂g, ∂²g)` of `G` at `z`. -/
theorem fderiv_repr_christoffelSecondKind_eq_christoffelDerivOfJet (b : Basis ι ℝ E)
    (hG : ContDiffAt ℝ 2 G z) (hsymm : LinearMap.IsSymm (G z).toBilinForm)
    (hnd : (G z).toBilinForm.Nondegenerate) (m i j k : ι) :
    fderiv ℝ (fun y ↦ b.repr (christoffelSecondKind G y (b i) (b j)) k) z (b m) =
      christoffelDerivOfJet (LinearMap.toMatrix₂ b b (G z).toBilinForm)
        (fun k i j ↦ fderiv ℝ (fun y ↦ G y (b i) (b j)) z (b k))
        (fun m k i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ G y' (b i) (b j)) y (b k)) z (b m))
        m i j k := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have hΓ : DifferentiableAt ℝ (christoffelSecondKind G) z :=
    (contDiffAt_christoffelSecondKind (n := 1) hG (by norm_num) hnd).differentiableAt one_ne_zero
  rw [(hasFDerivAt_repr_christoffelSecondKind b hG hnd i j k).fderiv,
    ← repr_fderiv_christoffelSecondKind_eq_christoffelDerivOfJet b hG hsymm hnd,
    ← fderiv_clm_apply_const_apply₂ hΓ]
  simp [Basis.coord_apply]

end VectorSpace

/-! ### Christoffel symbols and curvature of a Levi-Civita connection in a chart -/

namespace ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := I) (M := M) n}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) {x₀ y : M}

/-- At a point `y` of the chart domain at `x₀` whose chart image `z` is interior, the Christoffel
symbol `Γᵏᵢⱼ` of a Levi-Civita connection of `g`, in the frame of `b`, is `christoffelOfJet` of the
coordinate jet `(g, ∂g)` of the chart metric at `z`. -/
theorem IsLeviCivitaConnection.christoffelSymbol_eq_christoffelOfJet
    (h : g.IsLeviCivitaConnection cov) (hn : 1 ≤ n) (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) (i j k : ι) :
    christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov i j k y =
      christoffelOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)
        (fun k i j ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b i) (b j)) (extChartAt I x₀ y) (b k))
        i j k := by
  rw [(h.christoffelSymbol_eventuallyEq b hn hy hint i j k).self_of_nhds]
  exact repr_christoffelSecondKind_eq_christoffelOfJet b
    ((g.contDiffAt_chartMetric_of_le hn hy hint).differentiableAt (by simp))
    (g.isSymm_chartMetric ((extChartAt I x₀).map_source hy)) i j k

/-- **The derivatives of the Christoffel symbols of a Levi-Civita connection in a chart.** At a
point `y` of the chart domain at `x₀` whose chart image `z` is interior, the derivative of the
Christoffel symbol `Γᵏᵢⱼ` of a Levi-Civita connection of `g` along the `m`-th frame vector is
`christoffelDerivOfJet` of the coordinate jet `(g, ∂g, ∂²g)` of the chart metric at `z`. -/
theorem IsLeviCivitaConnection.mvfderiv_christoffelSymbol_eq_christoffelDerivOfJet
    (h : g.IsLeviCivitaConnection cov) (hn : 2 ≤ n) (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) (m i j k : ι) :
    mvfderiv I (christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov i j k) y
        ((trivializationAt E (TangentSpace I) x₀).localFrame b m y) =
      christoffelDerivOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)
        (fun k i j ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b i) (b j)) (extChartAt I x₀ y) (b k))
        (fun m k i j ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ g.chartMetric x₀ z' (b i) (b j)) z
          (b k)) (extChartAt I x₀ y) (b m)) m i j k := by
  have htarget := TauCeti.extChartAt_target_mem_nhds_of_mem_interior
    ((extChartAt I x₀).map_source hy) hint
  have hG : ContDiffAt ℝ 2 (g.chartMetric x₀) (extChartAt I x₀ y) :=
    g.contDiffAt_chartMetric_of_le hn hy hint
  have hnd : (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm.Nondegenerate :=
    g.nondegenerate_chartMetric ((extChartAt I x₀).map_source hy)
  -- Near `y`, the Christoffel symbol is the coordinate function `F` of `Γ` composed with the chart.
  set F := fun z ↦ b.repr (christoffelSecondKind (g.chartMetric x₀) z (b i) (b j)) k
  have hfun : (fun y' ↦ b.repr
      (christoffelSecondKind (g.chartMetric x₀) (extChartAt I x₀ y') (b i) (b j)) k) =
      F ∘ extChartAt I x₀ := rfl
  have hloc : (F ∘ extChartAt I x₀) ∘ (extChartAt I x₀).symm =ᶠ[𝓝 (extChartAt I x₀ y)] F :=
    eventually_of_mem htarget fun z hz ↦ by
      simp only [Function.comp_apply, (extChartAt I x₀).right_inv hz]
  have hn₁ : 1 ≤ n := (by norm_num : (1 : ℕ∞ω) ≤ 2).trans hn
  rw [Filter.EventuallyEq.mvfderiv_eq (h.christoffelSymbol_eventuallyEq b hn₁ hy hint i j k),
    hfun, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy
      ((hasFDerivAt_repr_christoffelSecondKind b hG hnd i j k).differentiableAt
        |>.congr_of_eventuallyEq hloc)]
  -- The tangent space of the model is `E` itself, which the generic rewrites cannot see.
  refine ((ContinuousLinearMap.comp_apply _ _ _).trans
    (congrArg _ (mfderiv_extChartAt_localFrame_trivializationAt b x₀ hy m))).trans ?_
  rw [hloc.fderiv_eq]
  exact fderiv_repr_christoffelSecondKind_eq_christoffelDerivOfJet b hG
    (g.isSymm_chartMetric ((extChartAt I x₀).map_source hy)) hnd m i j k

/-- **The curvature of a Levi-Civita connection in a chart.** At a point `y` of the chart domain
at `x₀` whose chart image `z` is interior, the `l`-th coefficient of `R(∂ᵢ, ∂ⱼ)∂ₖ` in the frame of
`b`, for a Levi-Civita connection of `g`, is `riemannOfJet` of the coordinate jet `(g, ∂g, ∂²g)` of
the chart metric at `z`. -/
theorem IsLeviCivitaConnection.localFrameCoeff_curvatureOperator_eq_riemannOfJet
    (h : g.IsLeviCivitaConnection cov) (hn : 2 ≤ n)
    [ContMDiffCovariantDerivativeOn E 1 cov.toFun
      (trivializationAt E (TangentSpace I) x₀).baseSet]
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (range I))
    (i j k l : ι) :
    (trivializationAt E (TangentSpace I) x₀).localFrameCoeff I b l y
        (cov.curvatureOperator ((trivializationAt E (TangentSpace I) x₀).localFrame b i)
          ((trivializationAt E (TangentSpace I) x₀).localFrame b j)
          ((trivializationAt E (TangentSpace I) x₀).localFrame b k) y) =
      riemannOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)
        (fun k i j ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b i) (b j)) (extChartAt I x₀ y) (b k))
        (fun m k i j ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ g.chartMetric x₀ z' (b i) (b j)) z
          (b k)) (extChartAt I x₀ y) (b m)) i j k l := by
  have : IsManifold I (minSmoothness ℝ 3) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  rw [CovariantDerivative.localFrameCoeff_curvatureOperator cov b x₀ hy i j k l,
    h.mvfderiv_christoffelSymbol_eq_christoffelDerivOfJet b hn hy hint i j k l,
    h.mvfderiv_christoffelSymbol_eq_christoffelDerivOfJet b hn hy hint j i k l]
  have hn₁ : 1 ≤ n := (by norm_num : (1 : ℕ∞ω) ≤ 2).trans hn
  simp only [h.christoffelSymbol_eq_christoffelOfJet b hn₁ hy hint, riemannOfJet]

end ContMDiffNondegenerateMetric

end TauCeti.Manifold

/-! ### Scalar curvature of a Riemannian metric in a chart -/

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold Riemannian.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) {x₀ y : M}

/-- The Levi-Civita curvature coefficients in the tangent frame are the curvature of the
second-order chart metric jet. -/
theorem curvatureTensor_basisAt_repr_eq_riemannOfJet (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) (i j k l : ι) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let e := trivializationAt E (TangentSpace I) x₀
    let hbase : y ∈ e.baseSet := by simpa [e] using hy
    let B := e.basisAt b hbase
    let z := extChartAt I x₀ y
    let m := g.toNondegenerateMetric.chartMetric x₀
    B.repr ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor y
        (B i) (B j) (B k)) l =
      riemannOfJet (LinearMap.toMatrix₂ b b (m z).toBilinForm)
        (fun k i j ↦ fderiv ℝ (fun p ↦ m p (b i) (b j)) z (b k))
        (fun l k i j ↦ fderiv ℝ (fun p ↦ fderiv ℝ (fun p' ↦ m p' (b i) (b j)) p (b k))
          z (b l)) i j k l := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let e := trivializationAt E (TangentSpace I) x₀
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  let B := e.basisAt b hbase
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffCovariantDerivativeOn E 1 (CovariantDerivative.leviCivitaConnection I M).toFun
      e.baseSet :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
      e.open_baseSet (WithTop.coe_le_coe.2 le_top) (WithTop.coe_le_coe.2 le_top)
  have hlc : g.toNondegenerateMetric.IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection I M) :=
    g.isLeviCivitaConnection_toNondegenerateMetric (by simp)
  have hB (i : ι) : B i = e.localFrame b i y := (e.localFrame_apply_of_mem_baseSet b hbase).symm
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hframe (a : ι) : CMDiff[e.baseSet] ∞ (T% (e.localFrame b a)) :=
    e.contMDiffOn_localFrame_baseSet ∞ b a
  dsimp only
  rw [hB, hB, hB, CovariantDerivative.curvatureTensor_apply_of_contMDiffOn _ y e.open_baseSet
    hbase (hframe i) (hframe j) (hframe k),
    ← e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hbase]
  exact hlc.localFrameCoeff_curvatureOperator_eq_riemannOfJet b (by simp) hy hint i j k l

/-- **Scalar curvature as a second-order expression in the metric.** At a point `y` of the chart
domain at `x₀` whose chart image `z` is interior, the scalar curvature of a smooth Riemannian
metric `g` is `scalarCurvatureOfJet` of the coordinate jet of the chart metric `G` of `g` at `z`,
in any basis `b` of the model: the Gram matrix `G_ij(z)`, the first derivatives `∂ₖ G_ij(z)` and
the second derivatives `∂ₘ ∂ₖ G_ij(z)`. -/
theorem scalarCurvature_eq_scalarCurvatureOfJet (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) :
    g.scalarCurvature y = scalarCurvatureOfJet
      (LinearMap.toMatrix₂ b b
        (g.toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)
      (fun k i j ↦ fderiv ℝ (fun z ↦ g.toNondegenerateMetric.chartMetric x₀ z (b i) (b j))
        (extChartAt I x₀ y) (b k))
      (fun m k i j ↦ fderiv ℝ (fun z ↦ fderiv ℝ
        (fun z' ↦ g.toNondegenerateMetric.chartMetric x₀ z' (b i) (b j)) z (b k))
        (extChartAt I x₀ y) (b m)) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  set e := trivializationAt E (TangentSpace I) x₀
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  -- Compute the trace in the basis of `T_y M` given by the frame of `b`.
  set B := e.basisAt b hbase
  have hgram : Matrix.gram ℝ B = LinearMap.toMatrix₂ b b
      (g.toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm :=
    (g.gram_basisAt_eq_chartMetric b hy).trans (LinearMap.toMatrix₂Aux_eq ..)
  rw [scalarCurvature_def, CovariantDerivative.scalarCurvature_apply,
    LinearMap.BilinMap.metricTrace_eq_sum_inv_gram _ B, hgram, scalarCurvatureOfJet]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, CovariantDerivative.ricciTensor_eq_sum _ y B]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact g.curvatureTensor_basisAt_repr_eq_riemannOfJet b hy hint i j k i

end Bundle.ContMDiffRiemannianMetric

/-! ### Continuity of scalar curvature along families of metrics -/

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)

/-- If the second chart-metric jets at moving interior chart points converge to the jet
of a metric at an interior chart point, the scalar curvatures converge along the same filter. -/
theorem _root_.Module.Basis.tendsto_scalarCurvature_of_tendsto_chartMetric
    {A : Type*} {l : Filter A}
    (g : A → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (g₀ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {x : A → M} {a y : M} (hy : y ∈ (extChartAt I a).source)
    (hint : extChartAt I a y ∈ interior (range I))
    (hx : ∀ᶠ t in l, x t ∈ (extChartAt I a).source)
    (hxi : ∀ᶠ t in l, extChartAt I a (x t) ∈ interior (range I))
    (h₀ : Tendsto (fun t ↦ LinearMap.toMatrix₂ b b
      ((g t).toNondegenerateMetric.chartMetric a (extChartAt I a (x t))).toBilinForm) l
      (𝓝 (LinearMap.toMatrix₂ b b
        (g₀.toNondegenerateMetric.chartMetric a (extChartAt I a y)).toBilinForm)))
    (h₁ : Tendsto (fun t k i j ↦ fderiv ℝ (fun z ↦
      (g t).toNondegenerateMetric.chartMetric a z (b i) (b j)) (extChartAt I a (x t)) (b k)) l
      (𝓝 (fun k i j ↦ fderiv ℝ (fun z ↦ g₀.toNondegenerateMetric.chartMetric a z (b i) (b j))
        (extChartAt I a y) (b k))))
    (h₂ : Tendsto (fun t m k i j ↦ fderiv ℝ (fun z ↦ fderiv ℝ
      (fun z' ↦ (g t).toNondegenerateMetric.chartMetric a z' (b i) (b j)) z (b k))
      (extChartAt I a (x t)) (b m)) l
      (𝓝 (fun m k i j ↦ fderiv ℝ (fun z ↦ fderiv ℝ
        (fun z' ↦ g₀.toNondegenerateMetric.chartMetric a z' (b i) (b j)) z (b k))
        (extChartAt I a y) (b m)))) :
    Tendsto (fun t ↦ (g t).scalarCurvature (x t)) l (𝓝 (g₀.scalarCurvature y)) := by
  have hdet := g₀.toNondegenerateMetric.det_toMatrix₂_chartMetric_ne_zero b
    ((extChartAt I a).mapsTo hy)
  rw [g₀.scalarCurvature_eq_scalarCurvatureOfJet b hy hint]
  have h := (continuousAt_fst.scalarCurvatureOfJet hdet
    (continuous_fst.comp continuous_snd).continuousAt
    (continuous_snd.comp continuous_snd).continuousAt).tendsto.comp
      (h₀.prodMk_nhds (h₁.prodMk_nhds h₂))
  refine h.congr' ?_
  filter_upwards [hx, hxi] with t ht hti
  exact ((g t).scalarCurvature_eq_scalarCurvatureOfJet b ht hti).symm

/-- **Scalar curvature is continuous along `C²`-continuous families of metrics.** Let `g p` be a
family of smooth Riemannian metrics indexed by a topological space `P`, and `y₀` a point whose
image in its own chart is interior. If the Gram matrix, first and second derivatives of the chart
metrics of `g p` at `y₀`, in a basis `b`, depend continuously on `(p, z)` at `(p₀, z₀)`, where `z₀`
is the chart image of `y₀`, then `(p, y) ↦ Scal(g p)(y)` is continuous at `(p₀, y₀)`. -/
theorem continuousAt_scalarCurvature_of_continuousAt_chartMetric {P : Type*} [TopologicalSpace P]
    (g : P → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {p₀ : P} {y₀ : M}
    (hint : extChartAt I y₀ y₀ ∈ interior (range I))
    (h₀ : ContinuousAt (fun q : P × E ↦ LinearMap.toMatrix₂ b b
      ((g q.1).toNondegenerateMetric.chartMetric y₀ q.2).toBilinForm) (p₀, extChartAt I y₀ y₀))
    (h₁ : ContinuousAt (fun q : P × E ↦ fun k i j ↦
      fderiv ℝ (fun z ↦ (g q.1).toNondegenerateMetric.chartMetric y₀ z (b i) (b j)) q.2 (b k))
      (p₀, extChartAt I y₀ y₀))
    (h₂ : ContinuousAt (fun q : P × E ↦ fun m k i j ↦ fderiv ℝ (fun z ↦ fderiv ℝ
      (fun z' ↦ (g q.1).toNondegenerateMetric.chartMetric y₀ z' (b i) (b j)) z (b k)) q.2 (b m))
      (p₀, extChartAt I y₀ y₀)) :
    ContinuousAt (fun q : P × M ↦ (g q.1).scalarCurvature q.2) (p₀, y₀) := by
  have hchart : ContinuousAt (fun q : P × M ↦ extChartAt I y₀ q.2) (p₀, y₀) :=
    ContinuousAt.comp (f := Prod.snd) (continuousAt_extChartAt y₀) continuousAt_snd
  let φ : P × M → P × E := fun q ↦ (q.1, extChartAt I y₀ q.2)
  have hφ : ContinuousAt φ (p₀, y₀) := continuousAt_fst.prodMk hchart
  have hy := mem_extChartAt_source (I := I) y₀
  have hx : ∀ᶠ q : P × M in 𝓝 (p₀, y₀), q.2 ∈ (extChartAt I y₀).source :=
    continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_source (I := I) y₀).mem_nhds hy)
  have hxi : ∀ᶠ q : P × M in 𝓝 (p₀, y₀), extChartAt I y₀ q.2 ∈ interior (range I) :=
    hchart.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
  refine b.tendsto_scalarCurvature_of_tendsto_chartMetric (l := 𝓝 (p₀, y₀))
    (g ∘ Prod.fst) (g p₀) (x := Prod.snd) hy hint hx hxi
    ?_ ?_ ?_
  · simpa only [Function.comp_def, φ] using h₀.tendsto.comp hφ.tendsto
  · simpa only [Function.comp_def, φ] using h₁.tendsto.comp hφ.tendsto
  · simpa only [Function.comp_def, φ] using h₂.tendsto.comp hφ.tendsto

end TauCeti.Manifold
