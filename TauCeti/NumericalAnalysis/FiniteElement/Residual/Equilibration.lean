/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.VertexHat
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Space
public import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Lp
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Divergence.TraceLift
import TauCeti.NumericalAnalysis.FiniteElement.StarFlux

/-!
# Equilibration of a residual by Raviart–Thomas fields

Let `g` be a square integrable function on a simplicial mesh region and let `J` be a polynomial on
every interior facet. Suppose that they balance when tested with continuous piecewise affine
functions `v` with zero boundary values: `∑_K ∫_K g v = ∑_F ∫_F J v`. Then there is a cellwise
Raviart–Thomas field `s` whose normal component jumps by `J` across the interior facets and whose
divergence has the same polynomial moments as `g` on every cell. On shape-regular meshes with
connected stars it satisfies the local estimate

`‖s‖²_K ≤ C ∑_{K'} (h_{K'}² ‖g‖²_{K'} + h_{K'} ‖J‖²_{∂K'})`,

where `K'` runs over the cells touching `K`. In a finite element method `g` and `J` are the
residuals of the cells and of the facets, and subtracting the discrete flux from `s` gives a flux
in `H(div)`.

## Proof

A local field exists on every cell as soon as its normal components and its divergence are
compatible (`Affine.Simplex.exists_raviartThomas_normalComp_polyDivergence_eq`). Take one half of
`J` as the normal component on both sides of a facet. This leaves a load on every cell. The hat
functions of the vertices split the loads into parts, each of which lives on the star of a vertex
and has sum zero if the vertex is in the interior of the mesh region. On a connected star such
loads are balanced by constant fluxes through the facets
(`TauCeti.SimplicialMesh.HasConnectedStars.exists_facetFlux`). Their sum over the vertices corrects
the normal components. So only one-dimensional corrections on graphs are needed, and no mixed
problem on a star has to be solved.

## Main results

* `TauCeti.SimplicialMesh.exists_raviartThomas_normalComp_sub_eq`: the equilibration.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Texts in Applied Mathematics 73, Springer, 2021, Theorem 52.6 and Lemma 52.9,
  pp. 400–401 (local flux equilibration on the stars of the vertices).
* M. Ainsworth and J. T. Oden, *A Posteriori Error Estimation in Finite Element Analysis*, Wiley,
  2000, Chapter 6 (equilibrated residuals from fluxes on the stars of the vertices).
-/

public section

noncomputable section

open MeasureTheory MvPolynomial Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] {M : SimplicialMesh d}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ

/-! ### Scaling -/

/-- The volume of a cell is at most its diameter times the volume of a facet, divided by `d`. -/
private theorem mul_volume_le_cellDiam_mul (K : Affine.Simplex ℝ E d) (a : Fin (d + 1)) :
    d * K.volume ≤ K.cellDiam * (K.faceOpposite a).volume := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  rw [K.volume_eq a, mul_assoc, mul_inv_cancel_left₀ hd.ne']
  exact mul_le_mul_of_nonneg_right (K.height_le_cellDiam a) (K.faceOpposite a).volume_pos.le

/-- On a shape-regular cell the previous bound can be reversed. -/
private theorem cellDiam_mul_volume_le (K : Affine.Simplex ℝ E d) {σ : ℝ}
    (hσ : K.cellDiam ≤ σ * K.cellInball) (a : Fin (d + 1)) :
    K.cellDiam * (K.faceOpposite a).volume ≤ σ * d * K.volume := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  rw [K.volume_eq a, mul_assoc σ, mul_assoc (d : ℝ)⁻¹, mul_inv_cancel_left₀ hd.ne', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (K.cellDiam_le_mul_height hσ a)
    (K.faceOpposite a).volume_pos.le

omit [NeZero d] in
/-- The volume of a cell is at most a constant times the `d`th power of its diameter. -/
private theorem volume_le_mul_cellDiam_pow (K : Affine.Simplex ℝ E d) :
    K.volume ≤ volume.real (Metric.ball (0 : E) 1) * K.cellDiam ^ d := by
  rw [K.volume_eq_volume_real_closedInterior (by simp)]
  refine (measureReal_mono (s₂ := Metric.closedBall (K.points 0) K.cellDiam) (fun x hx ↦
    K.dist_le_cellDiam hx (K.point_mem_closedInterior 0)) measure_closedBall_lt_top.ne).trans_eq ?_
  rw [Measure.addHaar_real_closedBall _ _ K.cellDiam_nonneg, finrank_euclideanSpace_fin, mul_comm]

/-- **Comparison of touching cells.** The weights `h_i² / |K_i|` of a cell are controlled by those
of the cells and facets touching it. -/
private theorem exists_sq_cellDiam_mul_volume_le (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ i j : Fin M.numCells, i = j ∨ 2 ≤ d →
        ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        (M.cell i).cellDiam ^ 2 * (M.cell j).volume ≤
            C * (M.cell j).cellDiam ^ 2 * (M.cell i).volume ∧
          ∀ a, (M.cell i).cellDiam ^ 2 * ((M.cell j).faceOpposite a).volume ≤
            C * (M.cell j).cellDiam * (M.cell i).volume := by
  obtain ⟨κ, hκ, hcmp⟩ := exists_cellDiam_le_mul_cellDiam_of_inter_nonempty (d := d) σ
  obtain ⟨B, hB, hvol⟩ := exists_cellDiam_pow_le_mul_volume (d := d) σ
  let V := volume.real (Metric.ball (0 : E) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  let C := κ ^ 2 * (V * B)
  have _hC : 0 ≤ C := by positivity
  refine ⟨C + |σ| * d * C, by positivity, fun M hσ hM i j h hij ↦ ?_⟩
  have hi := (M.cell i).cellDiam_nonneg
  have hj := (M.cell j).cellDiam_pos
  have _hvi := (M.cell i).volume_pos
  have h₁ : (M.cell i).cellDiam ^ 2 * (M.cell j).volume ≤
      C * (M.cell j).cellDiam ^ 2 * (M.cell i).volume := by
    have h₂ := hvol M hσ hM (h.imp_left Eq.symm) (inter_comm _ _ ▸ hij)
    rw [← (M.cell i).volume_eq_volume_real_closedInterior (by simp)] at h₂
    calc _ ≤ (κ * (M.cell j).cellDiam) ^ 2 * (V * (B * (M.cell i).volume)) := by
          gcongr
          · exact hcmp M hσ hM h hij
          · exact (volume_le_mul_cellDiam_pow _).trans (mul_le_mul_of_nonneg_left h₂ hV)
      _ = _ := by ring
  refine ⟨h₁.trans ?_, fun a ↦ le_of_mul_le_mul_left ?_ hj⟩
  · gcongr
    exact le_add_of_nonneg_right (by positivity)
  · calc _ = (M.cell i).cellDiam ^ 2 *
          ((M.cell j).cellDiam * ((M.cell j).faceOpposite a).volume) := by ring
      _ ≤ (M.cell i).cellDiam ^ 2 * (|σ| * d * (M.cell j).volume) := by
          have := (M.cell j).volume_pos.le
          refine mul_le_mul_of_nonneg_left ((cellDiam_mul_volume_le _ (hσ j) a).trans ?_)
            (sq_nonneg _)
          gcongr
          exact le_abs_self σ
      _ = |σ| * d * ((M.cell i).cellDiam ^ 2 * (M.cell j).volume) := by ring
      _ ≤ |σ| * d * (C * (M.cell j).cellDiam ^ 2 * (M.cell i).volume) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ C * (M.cell j).cellDiam ^ 2 * (M.cell i).volume := by positivity
          linarith

/-! ### The load of a vertex -/

/-- Cauchy–Schwarz for a function localized by a partition of unity. -/
private theorem sq_sum_abs_integral_mul_le {X ι : Type*} [Fintype ι] {_ : MeasurableSpace X}
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : MemLp f 2 μ) {ψ : ι → X → ℝ}
    (hψ : ∀ z, AEStronglyMeasurable (ψ z) μ) (h0 : ∀ z x, 0 ≤ ψ z x) (h1 : ∀ z x, ψ z x ≤ 1)
    (hs : ∀ᵐ x ∂μ, ∑ z, ψ z x = 1) :
    (∑ z, |∫ x, f x * ψ z x ∂μ|) ^ 2 ≤ μ.real univ * ∫ x, f x ^ 2 ∂μ := by
  have hf₁ := (hf.integrable (by norm_num)).abs
  have hi (z : ι) : Integrable (fun x ↦ |f x| * ψ z x) μ :=
    hf₁.mul_bdd (c := 1) (hψ z) (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (h0 z x)]; exact h1 z x)
  have hle : ∑ z, |∫ x, f x * ψ z x ∂μ| ≤ ∫ x, |f x| ∂μ := by
    calc _ ≤ ∑ z, ∫ x, |f x| * ψ z x ∂μ := Finset.sum_le_sum fun z _ ↦ by
          refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
          simp only [abs_mul, abs_of_nonneg (h0 z x)]
      _ = _ := by
          rw [← integral_finsetSum _ fun z _ ↦ hi z]
          refine integral_congr_ae (hs.mono fun x hx ↦ ?_)
          simp only [← Finset.mul_sum, hx, mul_one]
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hle 2).trans ?_
  simpa only [Measure.restrict_univ, sq_abs] using sq_setIntegral_le_measureReal_mul_setIntegral_sq
    (fun x ↦ |f x|) univ (measure_ne_top μ _) (by simpa using hf.integrable_sq)

variable (M) in
/-- The residual of cell data `g` and facet data `J`, tested on the cell `i` with `v`. Every facet
is counted with weight `1 / 2`, since it is seen from two cells. -/
private def cellResidual (g : E → ℝ) (J : Fin M.numCells → Fin (d + 1) → P) (v : E → ℝ)
    (i : Fin M.numCells) : ℝ :=
  (∫ x in (M.cell i).closedInterior, g x * v x) -
    1 / 2 * ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      polynomialEvalₗ (Fin d) (J i a) x * v x ∂μHE[d - 1]

variable (M) in
/-- The squared data of a cell, weighted with the volumes of the cell and of its facets. -/
private def cellData (g : E → ℝ) (J : Fin M.numCells → Fin (d + 1) → P) (i : Fin M.numCells) : ℝ :=
  (M.cell i).volume * (∫ x in (M.cell i).closedInterior, g x ^ 2) +
    ∑ a, ((M.cell i).faceOpposite a).volume *
      ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) (J i a) x ^ 2 ∂μHE[d - 1]

omit [NeZero d] in
private theorem isFiniteMeasure_restrict_closedInterior {m : ℕ} (K : Affine.Simplex ℝ E m) :
    IsFiniteMeasure ((μHE[m] : Measure E).restrict K.closedInterior) :=
  isFiniteMeasure_restrict.2 fun h ↦ K.volume_pos.ne' (by
    rw [K.volume_eq_euclideanHausdorffMeasure_real_closedInterior, measureReal_def, h,
      ENNReal.toReal_top])

/-- The absolute residuals of the hat functions on one cell are controlled by the data of that
cell. -/
private theorem sq_sum_abs_cellResidual_vertexHat_le [Fintype (M.globalNodes 1)] {g : E → ℝ}
    (hg : ∀ i, MemLp g 2 (volume.restrict (M.cell i).closedInterior))
    (J : Fin M.numCells → Fin (d + 1) → P) (i : Fin M.numCells) :
    (∑ z, |M.cellResidual g J (M.vertexHat z) i|) ^ 2 ≤ (d + 2) * M.cellData g J i := by
  have hK : IsFiniteMeasure (volume.restrict (M.cell i).closedInterior) :=
    isFiniteMeasure_restrict.2 (M.cell i).isCompact_closedInterior.measure_ne_top
  have hF (a) := isFiniteMeasure_restrict_closedInterior ((M.cell i).faceOpposite a)
  have hsub (a) := ((M.cell i).closedInterior_faceOpposite_subset_closedInterior a).trans
    (M.closedInterior_subset_domain i)
  have hc (z) := M.continuousOn_of_mem_lagrangeSpace 1 (M.vertexHat z).property
  have h₁ := sq_sum_abs_integral_mul_le (hg i) (ψ := fun z ↦ (M.vertexHat z : E → ℝ))
    (fun z ↦ ((hc z).mono (M.closedInterior_subset_domain i)).aestronglyMeasurable
      (M.cell i).isClosed_closedInterior.measurableSet) vertexHat_nonneg vertexHat_le_one
    (ae_restrict_of_forall_mem (M.cell i).isClosed_closedInterior.measurableSet fun x hx ↦
      sum_vertexHat (M.closedInterior_subset_domain i hx))
  have h₂ (a) := sq_sum_abs_integral_mul_le
    (((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_polynomialEvalₗ (J i a) 2)
    (ψ := fun z ↦ (M.vertexHat z : E → ℝ))
    (fun z ↦ ((hc z).mono (hsub a)).aestronglyMeasurable
      ((M.cell i).faceOpposite a).isClosed_closedInterior.measurableSet)
    vertexHat_nonneg vertexHat_le_one
    (ae_restrict_of_forall_mem ((M.cell i).faceOpposite a).isClosed_closedInterior.measurableSet
      fun x hx ↦ sum_vertexHat (hsub a hx))
  simp only [measureReal_restrict_apply_univ,
    ← Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior] at h₂
  rw [measureReal_restrict_apply_univ,
    ← (M.cell i).volume_eq_volume_real_closedInterior (by simp)] at h₁
  set S := ∑ z, |∫ x in (M.cell i).closedInterior, g x * (M.vertexHat z : E → ℝ) x|
  set T := fun a ↦ ∑ z, |∫ x in ((M.cell i).faceOpposite a).closedInterior,
    polynomialEvalₗ (Fin d) (J i a) x * (M.vertexHat z : E → ℝ) x ∂μHE[d - 1]|
  have hT : (∑ a, T a) ^ 2 ≤ (d + 1) * ∑ a, T a ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := T)
  have hle : ∑ z, |M.cellResidual g J (M.vertexHat z) i| ≤ S + 1 / 2 * ∑ a, T a := by
    simp only [T, S]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ ↦ (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    gcongr
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum : ∑ a, T a ^ 2 ≤ _ := Finset.sum_le_sum fun a _ ↦ h₂ a
  have hS : 0 ≤ S ^ 2 := sq_nonneg _
  have hT₀ : 0 ≤ ∑ a, T a ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have _hd : (0 : ℝ) ≤ d := d.cast_nonneg
  calc _ ≤ (S + 1 / 2 * ∑ a, T a) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hle 2
    _ ≤ (d + 2) * (S ^ 2 + ∑ a, T a ^ 2) := by
        nlinarith [sq_nonneg (S - 1 / 2 * ∑ a, T a), mul_nonneg _hd hS, mul_nonneg _hd hT₀]
    _ ≤ _ := by
        rw [cellData]
        gcongr

/-- The residuals of the hat functions add up to the residual of the constant one. -/
private theorem sum_cellResidual_vertexHat [Fintype (M.globalNodes 1)] {g : E → ℝ}
    (hg : ∀ i, MemLp g 2 (volume.restrict (M.cell i).closedInterior))
    (J : Fin M.numCells → Fin (d + 1) → P) (i : Fin M.numCells) :
    ∑ z, M.cellResidual g J (M.vertexHat z) i = M.cellResidual g J 1 i := by
  have hK : IsFiniteMeasure (volume.restrict (M.cell i).closedInterior) :=
    isFiniteMeasure_restrict.2 (M.cell i).isCompact_closedInterior.measure_ne_top
  have hsub (a) := ((M.cell i).closedInterior_faceOpposite_subset_closedInterior a).trans
    (M.closedInterior_subset_domain i)
  have hc (z) := M.continuousOn_of_mem_lagrangeSpace 1 (M.vertexHat z).property
  simp only [cellResidual, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm, ← integral_finsetSum _ fun z _ ↦ ?_]
  · congr 1
    · refine setIntegral_congr_fun (M.cell i).isClosed_closedInterior.measurableSet fun x hx ↦ ?_
      simp only [← Finset.mul_sum, sum_vertexHat (M.closedInterior_subset_domain i hx),
        Pi.one_apply]
    · congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← integral_finsetSum _ fun z _ ↦ ?_]
      · refine setIntegral_congr_fun
          ((M.cell i).faceOpposite a).isClosed_closedInterior.measurableSet fun x hx ↦ ?_
        simp only [← Finset.mul_sum, sum_vertexHat (hsub a hx), Pi.one_apply]
      · exact Affine.Simplex.integrableOn_euclideanHausdorffMeasure_of_continuousOn_closedInterior _
          ((((J i a).contDiff_polynomialEvalₗ (n := 0)).continuous.continuousOn).mul
            ((hc z).mono (hsub a)))
  · exact ((hg i).integrable (by norm_num)).mul_bdd (c := 1)
      (((hc z).mono (M.closedInterior_subset_domain i)).aestronglyMeasurable
        (M.cell i).isClosed_closedInterior.measurableSet) (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (vertexHat_nonneg z x)]; exact vertexHat_le_one z x)

/-! ### The total normal flux through the facets -/

open scoped Classical in
/-- **Total fluxes through the facets.** If the residual vanishes on the piecewise affine functions
with zero boundary values, there are numbers `θ i a`, the corrections of the total outward flux
through the facets, which cancel on the two sides of every interior facet, balance the residual of
every cell and are controlled by the data on the cells touching the cell `i`. -/
private theorem HasConnectedStars.exists_facetTotals (hM : M.HasConnectedStars) {σ : ℝ}
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) {g : E → ℝ}
    (hg : ∀ i, MemLp g 2 (volume.restrict (M.cell i).closedInterior))
    {J : Fin M.numCells → Fin (d + 1) → P}
    (h0 : ∀ v ∈ M.lagrangeSpace 1, EqOn v 0 (frontier M.domain) → ∑ i, M.cellResidual g J v i = 0) :
    ∃ θ : Fin M.numCells → Fin (d + 1) → ℝ,
      (∀ i a j b, M.neighborFacet i a = some (j, b) → θ j b = -θ i a) ∧
      (∀ i, ∑ a, θ i a = M.cellResidual g J 1 i) ∧
      ∀ i a, θ i a ^ 2 ≤ ((d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ : ℕ) * (d + 2) * ∑ j with
        ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty ∧ (i = j ∨ 2 ≤ d),
          M.cellData g J j := by
  have := Fintype.ofFinite (M.globalNodes 1)
  let m (z : M.globalNodes 1) (i : Fin M.numCells) := M.cellResidual g J (M.vertexHat z) i
  have hm0 (z : M.globalNodes 1) (i) (hi : (z : E) ∉ (M.cell i).closedInterior) : m z i = 0 := by
    have h₁ : ∫ x in (M.cell i).closedInterior, g x * (M.vertexHat z : E → ℝ) x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [vertexHat_eq_zero_of_mem_cell hi hx, mul_zero]
    simp only [m, cellResidual, h₁, zero_sub, neg_eq_zero, mul_eq_zero]
    refine .inr (Finset.sum_eq_zero fun a _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_)
    rw [vertexHat_eq_zero_of_mem_cell hi
      ((M.cell i).closedInterior_faceOpposite_subset_closedInterior a hx), mul_zero]
  choose t hneg ht0 hsum hle using fun z : M.globalNodes 1 ↦ hM.exists_facetFlux z (m z) (hm0 z)
    fun hz ↦ h0 _ (M.vertexHat z).property (eqOn_vertexHat_frontier fun hf ↦ by
      obtain ⟨i, a, hb, hx⟩ := M.exists_isBoundaryFacet_of_mem_frontier hf
      exact hz i a hb hx)
  refine ⟨fun i a ↦ ∑ z, t z i a, fun i a j b h ↦ ?_, fun i ↦ ?_, fun i a ↦ ?_⟩
  · simp only [hneg _ i a j b h, Finset.sum_neg_distrib]
  · rw [Finset.sum_comm]
    simp only [hsum, m]
    exact sum_cellResidual_vertexHat hg J i
  · set s := Finset.univ.filter fun j ↦
      ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty ∧ (i = j ∨ 2 ≤ d)
    have hcard : (s.card : ℝ) ≤ ((d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ : ℕ) := by
      refine Nat.cast_le.2 ((ncard_coe_finset s).symm.trans_le
        ((ncard_le_ncard ?_).trans (M.ncard_cells_inter_nonempty_le hσ i)))
      intro j hj
      simpa [s] using (Finset.mem_filter.1 hj).2.1
    have habs : |∑ z, t z i a| ≤ ∑ j ∈ s, ∑ z, |m z j| := by
      rw [Finset.sum_comm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
      by_cases hz : (z : E) ∈ ((M.cell i).faceOpposite a).closedInterior
      · refine (hle z i a).trans (Finset.sum_subset (fun j hj ↦ Finset.mem_filter.2
          ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.2⟩) fun j hj hjs ↦ ?_).ge
        rw [hm0 z j fun hzj ↦ hjs (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ⟨z, (M.cell i).closedInterior_faceOpposite_subset_closedInterior a hz, hzj⟩,
          (Finset.mem_filter.1 hj).2⟩), abs_zero]
      · rw [ht0 z i a hz, abs_zero]
        exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc _ = |∑ z, t z i a| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j ∈ s, ∑ z, |m z j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ s.card * ∑ j ∈ s, (∑ z, |m z j|) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ ((d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ : ℕ) * ∑ j ∈ s, (d + 2) * M.cellData g J j := by
          gcongr with j _
          exact sq_sum_abs_cellResidual_vertexHat_le hg J j
      _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-! ### Gluing the local fields -/

/-- The cellwise L² projection onto the polynomials of degree at most `k`. -/
private theorem exists_moments_eq (k : ℕ) (g : Lp ℝ 2 (volume.restrict (M.domainOpens : Set E))) :
    ∃ p : Fin M.numCells → P, (∀ i, (p i).totalDegree ≤ k) ∧
      (∀ i (r : P), r.totalDegree ≤ k →
        ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin d) (p i) x *
            polynomialEvalₗ (Fin d) r x =
          ∫ x in (M.cell i).closedInterior, g x * polynomialEvalₗ (Fin d) r x) ∧
      ∀ i, ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin d) (p i) x ^ 2 ≤
        ∫ x in (M.cell i).closedInterior, g x ^ 2 := by
  let v := (M.brokenPolyLp 2 k).starProjection g
  have hv : v ∈ M.brokenPolyLp 2 k := Submodule.starProjection_apply_mem _ _
  rw [brokenPolyLp_def, Submodule.mem_map] at hv
  obtain ⟨p, hp, hp'⟩ := hv
  have hm := (M.sum_setIntegral_mul_brokenPoly_eq_iff
    (u := fun j ↦ polynomialEvalₗ (Fin d) (p j)) (v := fun _ ↦ ⇑g)).mp
      ((M.starProjection_brokenPolyLp_eq_iff (Lp.memLp g) hp).mp
        (by rw [Lp.toLp_coeFn]; exact hp'.symm))
  refine ⟨p, M.mem_brokenPoly.mp hp, hm, fun i ↦ ?_⟩
  have hg := (Lp.memLp g).mono_measure (M.restrict_closedInterior_le i)
  have hpi : MemLp (polynomialEvalₗ (Fin d) (p i)) 2
      (volume.restrict (M.cell i).closedInterior) := by
    simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
      (M.cell i).memLp_euclideanHausdorffMeasure_polynomialEvalₗ (p i) 2
  have h := hm i (p i) (M.mem_brokenPoly.mp hp i)
  simp only [← sq] at h
  -- Test with `p i` and use `2 g p ≤ g² + p²`.
  have h₂ : 2 * ∫ x in (M.cell i).closedInterior, g x * polynomialEvalₗ (Fin d) (p i) x ≤
      (∫ x in (M.cell i).closedInterior, g x ^ 2) +
        ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin d) (p i) x ^ 2 := by
    rw [← integral_add hg.integrable_sq hpi.integrable_sq, ← integral_const_mul]
    refine integral_mono ((hg.integrable_mul hpi).const_mul 2)
      (hg.integrable_sq.add hpi.integrable_sq) fun x ↦ ?_
    simpa only [mul_assoc] using two_mul_le_add_sq (g x) (polynomialEvalₗ (Fin d) (p i) x)
  linarith

omit [NeZero d] in
/-- The normal datum on a facet: half of the jump and a constant with prescribed integral. -/
private theorem setIntegral_facetDatum (K : Affine.Simplex ℝ E (d - 1)) (r : P) (t : ℝ) :
    (∫ x in K.closedInterior, polynomialEvalₗ (Fin d) (C (1 / 2) * r + C (t / K.volume)) x
        ∂μHE[d - 1] =
      1 / 2 * (∫ x in K.closedInterior, polynomialEvalₗ (Fin d) r x ∂μHE[d - 1]) + t) ∧
    ∫ x in K.closedInterior, polynomialEvalₗ (Fin d) (C (1 / 2) * r + C (t / K.volume)) x ^ 2
        ∂μHE[d - 1] ≤
      (∫ x in K.closedInterior, polynomialEvalₗ (Fin d) r x ^ 2 ∂μHE[d - 1]) +
        2 * (t ^ 2 / K.volume) := by
  have := isFiniteMeasure_restrict_closedInterior K
  have hK := K.volume_pos
  have hr := K.memLp_euclideanHausdorffMeasure_polynomialEvalₗ r 2
  have he (x) : polynomialEvalₗ (Fin d) (C (1 / 2) * r + C (t / K.volume)) x =
      1 / 2 * polynomialEvalₗ (Fin d) r x + t / K.volume := by
    simp [polynomialEvalₗ_apply]
  have hv : ((μHE[d - 1] : Measure E).restrict K.closedInterior).real univ = K.volume := by
    rw [measureReal_restrict_apply_univ,
      K.volume_eq_euclideanHausdorffMeasure_real_closedInterior]
  constructor
  · simp only [he]
    rw [integral_add ((hr.integrable (by norm_num)).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, hv, smul_eq_mul, mul_div_cancel₀ _ hK.ne']
  · calc _ ≤ ∫ x in K.closedInterior, (polynomialEvalₗ (Fin d) r x ^ 2 +
          2 * (t / K.volume) ^ 2) ∂μHE[d - 1] := by
          refine integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _)
            (hr.integrable_sq.add (integrable_const _)) (.of_forall fun x ↦ ?_)
          simp only [he]
          nlinarith [sq_nonneg (1 / 2 * polynomialEvalₗ (Fin d) r x - t / K.volume),
            sq_nonneg (polynomialEvalₗ (Fin d) r x)]
      _ = _ := by
          rw [integral_add hr.integrable_sq (integrable_const _), integral_const, hv, smul_eq_mul]
          field_simp

/-- The normal data of a cell are controlled by the jumps and the facet corrections `t`. -/
private theorem _root_.Affine.Simplex.cellDiam_mul_sum_facetDatum_le (K : Affine.Simplex ℝ E d)
    (r : Fin (d + 1) → P) {t : Fin (d + 1) → ℝ} {T : ℝ}
    (ht : ∀ a, K.cellDiam * (t a ^ 2 / (K.faceOpposite a).volume) ≤ T) :
    K.cellDiam * ∑ a, ∫ x in (K.faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) (C (1 / 2) * r a + C (t a / (K.faceOpposite a).volume)) x ^ 2
          ∂μHE[d - 1] ≤
      K.cellDiam * (∑ a, ∫ x in (K.faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) (r a) x ^ 2 ∂μHE[d - 1]) + 2 * (d + 1) * T := by
  have hh := K.cellDiam_nonneg
  calc _ ≤ K.cellDiam * ∑ a, ((∫ x in (K.faceOpposite a).closedInterior,
          polynomialEvalₗ (Fin d) (r a) x ^ 2 ∂μHE[d - 1]) +
            2 * (t a ^ 2 / (K.faceOpposite a).volume)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ ↦ (setIntegral_facetDatum _ _ _).2) hh
    _ = K.cellDiam * (∑ a, ∫ x in (K.faceOpposite a).closedInterior,
            polynomialEvalₗ (Fin d) (r a) x ^ 2 ∂μHE[d - 1]) +
          2 * ∑ a, K.cellDiam * (t a ^ 2 / (K.faceOpposite a).volume) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ _ := by
        have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ ht a
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one] at this
        linarith

variable (M) in
/-- The squared data of a cell in the scaling of the residual error estimator. -/
private def cellIndicator (g : E → ℝ) (J : Fin M.numCells → Fin (d + 1) → P)
    (i : Fin M.numCells) : ℝ :=
  (M.cell i).cellDiam ^ 2 * (∫ x in (M.cell i).closedInterior, g x ^ 2) +
    (M.cell i).cellDiam * ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      polynomialEvalₗ (Fin d) (J i a) x ^ 2 ∂μHE[d - 1]

private theorem cellIndicator_nonneg (g : E → ℝ) (J : Fin M.numCells → Fin (d + 1) → P)
    (i : Fin M.numCells) : 0 ≤ M.cellIndicator g J i := by
  have := (M.cell i).cellDiam_nonneg
  exact add_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg this (Finset.sum_nonneg fun a _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))

/-- The two scalings of the data of a cell `j` seen from a cell `i` touching it. -/
private theorem cellData_le_cellIndicator (g : E → ℝ) (J : Fin M.numCells → Fin (d + 1) → P)
    {i j : Fin M.numCells} {C : ℝ}
    (h : (M.cell i).cellDiam ^ 2 * (M.cell j).volume ≤
        C * (M.cell j).cellDiam ^ 2 * (M.cell i).volume ∧
      ∀ a, (M.cell i).cellDiam ^ 2 * ((M.cell j).faceOpposite a).volume ≤
        C * (M.cell j).cellDiam * (M.cell i).volume) :
    (M.cell i).cellDiam ^ 2 * M.cellData g J j ≤ C * M.cellIndicator g J j * (M.cell i).volume := by
  have hg₀ : 0 ≤ ∫ x in (M.cell j).closedInterior, g x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hJ₀ (b) : 0 ≤ ∫ x in ((M.cell j).faceOpposite b).closedInterior,
      polynomialEvalₗ (Fin d) (J j b) x ^ 2 ∂μHE[d - 1] := integral_nonneg fun _ ↦ sq_nonneg _
  rw [cellData, cellIndicator, mul_add, mul_add, add_mul]
  refine add_le_add ?_ ?_
  · linarith [mul_le_mul_of_nonneg_right h.1 hg₀]
  · simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ ↦ by linarith [mul_le_mul_of_nonneg_right (h.2 b) (hJ₀ b)]

open scoped Classical in
/-- The facet corrections, in the scaling of the residual error estimator. -/
private theorem exists_facetTotals_le (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ (g : E → ℝ), (∀ i, MemLp g 2 (volume.restrict (M.cell i).closedInterior)) →
      ∀ J : Fin M.numCells → Fin (d + 1) → P,
      (∀ v ∈ M.lagrangeSpace 1, EqOn v 0 (frontier M.domain) → ∑ i, M.cellResidual g J v i = 0) →
      ∃ θ : Fin M.numCells → Fin (d + 1) → ℝ,
        (∀ i a j b, M.neighborFacet i a = some (j, b) → θ j b = -θ i a) ∧
        (∀ i, ∑ a, θ i a = M.cellResidual g J 1 i) ∧
        ∀ i a, (M.cell i).cellDiam * (θ i a ^ 2 / ((M.cell i).faceOpposite a).volume) ≤
          C * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
            M.cellIndicator g J j := by
  obtain ⟨C, hC, hscale⟩ := exists_sq_cellDiam_mul_volume_le (d := d) σ
  let N : ℝ := ((d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ : ℕ) * (d + 2)
  have hN : 0 ≤ N := by positivity
  refine ⟨N * C, by positivity, fun M hσ hM g hg J h0 ↦ ?_⟩
  obtain ⟨θ, hneg, hsum, hle⟩ := hM.exists_facetTotals hσ hg h0
  refine ⟨θ, hneg, hsum, fun i a ↦ ?_⟩
  have hv := (M.cell i).volume_pos
  have hF := ((M.cell i).faceOpposite a).volume_pos
  have hh := (M.cell i).cellDiam_nonneg
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.pos d)
  have hdata : (M.cell i).cellDiam ^ 2 * ∑ j with
      ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty ∧ (i = j ∨ 2 ≤ d),
        M.cellData g J j ≤
      C * (∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
        M.cellIndicator g J j) * (M.cell i).volume := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.1⟩)
      fun j _ _ ↦ mul_nonneg (mul_nonneg hC (cellIndicator_nonneg g J j)) hv.le)
    exact cellData_le_cellIndicator g J (hscale M hσ hM i j (Finset.mem_filter.1 hj).2.2
      (Finset.mem_filter.1 hj).2.1)
  rw [← mul_div_assoc, div_le_iff₀ hF]
  refine le_of_mul_le_mul_right ?_ hv
  calc (M.cell i).cellDiam * θ i a ^ 2 * (M.cell i).volume
      ≤ (M.cell i).cellDiam * θ i a ^ 2 * (d * (M.cell i).volume) := by
        gcongr
        exact le_mul_of_one_le_left hv.le hd
    _ ≤ (M.cell i).cellDiam * θ i a ^ 2 *
        ((M.cell i).cellDiam * ((M.cell i).faceOpposite a).volume) := by
        exact mul_le_mul_of_nonneg_left (mul_volume_le_cellDiam_mul _ a)
          (mul_nonneg hh (sq_nonneg _))
    _ = (M.cell i).cellDiam ^ 2 * θ i a ^ 2 * ((M.cell i).faceOpposite a).volume := by ring
    _ ≤ (N * C * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
          M.cellIndicator g J j) * (M.cell i).volume * ((M.cell i).faceOpposite a).volume := by
        refine mul_le_mul_of_nonneg_right ?_ hF.le
        refine (mul_le_mul_of_nonneg_left (hle i a) (sq_nonneg _)).trans ?_
        calc _ = N * ((M.cell i).cellDiam ^ 2 * ∑ j with
              ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty ∧ (i = j ∨ 2 ≤ d),
                M.cellData g J j) := mul_left_comm _ _ _
          _ ≤ N * (C * (∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
              M.cellIndicator g J j) * (M.cell i).volume) := mul_le_mul_of_nonneg_left hdata hN
          _ = _ := by ring
    _ = _ := by ring

open scoped Classical in
/-- **Equilibration of a residual.** Let the cells of a mesh with connected stars satisfy
`h_K ≤ σ ρ_K`. Let `g` be square integrable on the mesh region, and let `J i a` be polynomials of
degree at most `k` on the facets that agree on the two sides of every interior facet. Suppose that
`∑_i ∫_{K_i} g v = ½ ∑_{i, a} ∫_{F_{i,a}} J v` for all continuous piecewise affine functions `v`
with zero boundary values. Then there are Raviart–Thomas fields `s i` of degree `k` on the cells
whose normal components jump by `J` across the interior facets, whose divergence has the same
moments of degree at most `k` as `g`, and with
`‖s i‖² ≤ C ∑_j (h_j² ‖g‖²_{K_j} + h_j ∑_a ‖J j a‖²_{F_{j,a}})`, where `j` runs over the cells
touching the cell `i`. The constant depends on `d`, `k` and `σ` only. -/
theorem exists_raviartThomas_normalComp_sub_eq (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ (g : Lp ℝ 2 (volume.restrict (M.domainOpens : Set E)))
        (J : Fin M.numCells → Fin (d + 1) → P),
      (∀ i a, (J i a).totalDegree ≤ k) →
      (∀ i a j b, M.neighborFacet i a = some (j, b) →
        ∀ x ∈ ((M.cell i).faceOpposite a).closedInterior,
          polynomialEvalₗ (Fin d) (J j b) x = polynomialEvalₗ (Fin d) (J i a) x) →
      (∀ v ∈ M.lagrangeSpace 1, EqOn v 0 (frontier M.domain) →
        ∑ i, ∫ x in (M.cell i).closedInterior, g x * v x =
          1 / 2 * ∑ i, ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
            polynomialEvalₗ (Fin d) (J i a) x * v x ∂μHE[d - 1]) →
      ∃ s : Fin M.numCells → Fin d → P,
        (∀ i, s i ∈ raviartThomas (Fin d) ℝ k) ∧
        (∀ i a j, M.neighbor i a = some j → ∀ x ∈ ((M.cell i).faceOpposite a).closedInterior,
          normalComp (s i) ((M.cell i).facetNormal a) x -
            normalComp (s j) ((M.cell i).facetNormal a) x = polynomialEvalₗ (Fin d) (J i a) x) ∧
        (∀ i (r : P), r.totalDegree ≤ k →
          ∫ x in (M.cell i).closedInterior,
              polynomialEvalₗ (Fin d) (polyDivergence (s i)) x * polynomialEvalₗ (Fin d) r x =
            ∫ x in (M.cell i).closedInterior, g x * polynomialEvalₗ (Fin d) r x) ∧
        ∀ i, ∫ x in (M.cell i).closedInterior, ∑ l, polynomialEvalₗ (Fin d) (s i l) x ^ 2 ≤
          C * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
            ((M.cell j).cellDiam ^ 2 * (∫ x in (M.cell j).closedInterior, g x ^ 2) +
              (M.cell j).cellDiam * ∑ a, ∫ x in ((M.cell j).faceOpposite a).closedInterior,
                polynomialEvalₗ (Fin d) (J j a) x ^ 2 ∂μHE[d - 1]) := by
  obtain ⟨A, hA, hlift⟩ :=
    Affine.Simplex.exists_raviartThomas_normalComp_polyDivergence_eq (d := d) k σ
  obtain ⟨B, hB, htot⟩ := exists_facetTotals_le (d := d) σ
  refine ⟨A * (1 + 2 * (d + 1) * B), by positivity, fun M hσ hM g J hJ hJs h0 ↦ ?_⟩
  obtain ⟨θ, hneg, hsum, hθ⟩ := htot M hσ hM g
    (fun i ↦ (Lp.memLp g).mono_measure (M.restrict_closedInterior_le i)) J fun v hv hv0 ↦ by
      simp only [cellResidual, Finset.sum_sub_distrib, ← Finset.mul_sum, h0 v hv hv0, sub_self]
  obtain ⟨p, hp, hpm, hple⟩ := M.exists_moments_eq k g
  let G i a := C (1 / 2) * J i a + C (θ i a / ((M.cell i).faceOpposite a).volume)
  have hG i a : (G i a).totalDegree ≤ k := by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · simpa using hJ i a
    · simp
  have hcompat i : ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin d) (p i) x =
      ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) (G i a) x ∂μHE[d - 1] := by
    have h₁ := hpm i 1 (by simp)
    simp only [polynomialEvalₗ_apply, map_one, mul_one] at h₁
    simp only [G, (setIntegral_facetDatum _ _ _).1, Finset.sum_add_distrib, hsum, cellResidual,
      ← Finset.mul_sum, Pi.one_apply, mul_one, add_sub_cancel]
    simpa only [polynomialEvalₗ_apply] using h₁
  choose s hs hsn hsd hsle using fun i ↦ hlift (M.cell i) (hσ i) (G i) (p i) (hG i) (hp i)
    (hcompat i)
  refine ⟨s, hs, fun i a j hj x hx ↦ ?_, fun i r hr ↦ by rw [hsd i, hpm i r hr], fun i ↦ ?_⟩
  · rw [M.neighbor_def, Option.map_eq_some_iff] at hj
    obtain ⟨⟨j, b⟩, hb, rfl⟩ := hj
    have h₂ := hsn j b x (M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hb ▸ hx)
    rw [M.facetNormal_eq_neg_of_neighborFacet_eq_some hb, normalComp_neg_dir] at h₂
    rw [hsn i a x hx, neg_eq_iff_eq_neg.1 h₂]
    have h₃ := hJs i a j b hb x hx
    simp only [polynomialEvalₗ_apply] at h₃
    simp only [G, h₃, hneg i a j b hb, M.volume_faceOpposite_eq_of_neighborFacet_eq_some hb,
      polynomialEvalₗ_apply, map_add, map_mul, eval_C]
    ring
  · set S := ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
      M.cellIndicator g J j
    have hi : M.cellIndicator g J i ≤ S := Finset.single_le_sum
      (fun j _ ↦ cellIndicator_nonneg g J j) (Finset.mem_filter.2
        ⟨Finset.mem_univ _, M.nonempty_closedInterior_inter_self i⟩)
    have hfac := (M.cell i).cellDiam_mul_sum_facetDatum_le (J i) (hθ i)
    calc _ ≤ A * ((M.cell i).cellDiam ^ 2 * (∫ x in (M.cell i).closedInterior, g x ^ 2) +
          ((M.cell i).cellDiam * (∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
            polynomialEvalₗ (Fin d) (J i a) x ^ 2 ∂μHE[d - 1]) + 2 * (d + 1) * (B * S))) :=
          (hsle i).trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (hple i) (sq_nonneg _)) hfac) hA)
      _ = A * (M.cellIndicator g J i + 2 * (d + 1) * B * S) := by
          rw [cellIndicator]
          ring
      _ ≤ A * (S + 2 * (d + 1) * B * S) := by gcongr
      _ = A * (1 + 2 * (d + 1) * B) * S := by ring

end TauCeti.SimplicialMesh
