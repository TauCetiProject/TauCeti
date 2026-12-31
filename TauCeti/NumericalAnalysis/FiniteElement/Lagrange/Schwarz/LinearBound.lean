/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Schwarz.TwoLevel
import TauCeti.Analysis.Sobolev.W1p.BoundaryLayer
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy

/-!
# The linear condition number bound for the overlapping two-level Schwarz method

Let the overlapping subdomains of the two-level additive Schwarz method for Lagrange elements be
built from the cells of the coarse mesh: the coarse cells are distributed among finitely many
subdomains, and the subdomain `j` consists of the fine cells that come closer than `δ` to a coarse
cell assigned to `j`. If every fine cell belongs to at most `N` subdomains and the coarse mesh has
size `H`, then the condition number of the preconditioned operator is at most `C(N) (1 + H/δ)`
(`TauCeti.SimplicialMesh.exists_conditionNumber_lagrangeTwoLevelSchwarz_le_one_add_div`). The bound
of `TauCeti.SimplicialMesh.exists_conditionNumber_lagrangeTwoLevelSchwarz_le_div`, which only uses
that the subdomains carry a partition of unity with gradients of size `1/δ`, is quadratic in `H/δ`.

The gain comes from the region where the partition of unity is not constant. For subdomains built
from coarse cells it lies in a layer along the boundaries of the coarse cells of width
proportional to `δ`. There the `L²` norm of a function in `H¹` is small: on a coarse cell `K` of
diameter `h_K`,

`‖w‖²_{L²(layer)} ≤ C δ h_K ((‖w‖_{L²(K)} / h_K)² + ‖∇w‖²_{L²(K)})`

by `TauCeti.W1p.setIntegral_value_sq_inter_thickening_compl_le`. Multiplied by the square `1/δ²` of
the gradients of the partition of unity, this contributes `h_K / δ` instead of `(h_K / δ)²`.

The estimate is applied to the difference `w` of a finite element function and its Scott–Zhang
approximation in the coarse space, whose norm on each coarse cell is bounded relative to the
diameter of that cell. So the overlap may vary: if it is `δ_m` at the coarse cell `m`, then
`H/δ` is replaced by the maximum of the quotients `h_m / δ_m`, and the sizes of the coarse cells
need not be comparable. This form is stated for any nodal partition of unity that is constant on
the fine cells outside the layers:

* `TauCeti.SimplicialMesh.exists_add_sum_eq_and_norm_gradient_sq_add_sum_le_of_subset_thickening`
  is the stable splitting `u = u₀ + ∑_j u_j` into coarse and local functions;
* `TauCeti.SimplicialMesh.exists_conditionNumber_lagrangeTwoLevelSchwarz_le_of_subset_thickening`
  is the resulting bound of the spectrum and the condition number;
* `TauCeti.SimplicialMesh.exists_isNodalPartitionOfUnity_of_thickening_subset` constructs such a
  partition of unity for subdomains built from coarse cells.

The bounds hold in every positive dimension.

## References

* A. Toselli and O. Widlund, *Domain Decomposition Methods – Algorithms and Theory*, Springer,
  2005, Lemma 3.10 and Theorem 3.13.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 7.4, Remark 7.4.29.
-/

public section

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Boundary layers of cells -/

/-- **Boundary layers of a shape-regular cell.** On a cell `K` with `h_K ≤ σ ρ_K`, the integral of
`u²` over the points at distance less than `t` from the complement of the open cell is at most
`C (t / h_K) h_K² ((‖u‖ / h_K)² + ‖∇u‖²)`. -/
private theorem exists_setIntegral_value_sq_inter_thickening_compl_le (d : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      affineSpan ℝ (range K.points) = ⊤ → K.cellDiam ≤ σ * K.cellInball →
      ∀ (u : W1p volume K.cellOpen 2) {t : ℝ}, 0 ≤ t →
        ∫ x in K.cellOpen ∩ thickening t (K.cellOpen : Set (EuclideanSpace ℝ (Fin d)))ᶜ,
            W1p.value u x ^ 2 ≤
          C * (t * K.cellDiam) * ((‖W1p.value u‖ / K.cellDiam) ^ 2 + ‖W1p.gradient u‖ ^ 2) := by
  refine ⟨2 ^ (d + 1) * (d + 2) * (2 * |σ|) * 2, by positivity, fun K hK hσ u t ht ↦ ?_⟩
  have hball := K.ball_subset_cellOpen hK
  have hH : (K.cellOpen : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedBall K.incenter K.cellDiam :=
    fun x hx ↦ K.dist_le_cellDiam (K.cellOpen_subset_closedInterior hx)
      (K.cellOpen_subset_closedInterior (hball (mem_ball_self K.inradius_pos)))
  have h := W1p.setIntegral_value_sq_inter_thickening_compl_le hH K.inradius_pos
    (fun y hy ↦ K.convex_cellOpen.starConvex (hball hy)) ht u
  rw [finrank_euclideanSpace_fin] at h
  refine h.trans ?_
  have hh := K.cellDiam_pos
  have hr := K.inradius_pos
  set v := ‖W1p.value u‖ / K.cellDiam with hv
  have hval : ‖W1p.value u‖ = K.cellDiam * v := by rw [hv, mul_div_cancel₀ _ hh.ne']
  -- The inradius is comparable with the diameter.
  have hdiv : t / K.inradius * K.cellDiam ≤ 2 * |σ| * t := by
    rw [K.cellInball_def] at hσ
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    nlinarith [le_abs_self σ, mul_le_mul_of_nonneg_left hσ ht,
      mul_nonneg (mul_nonneg ht hr.le) (sub_nonneg.2 (le_abs_self σ))]
  have hquad : v ^ 2 + v * ‖W1p.gradient u‖ ≤ 2 * (v ^ 2 + ‖W1p.gradient u‖ ^ 2) := by
    nlinarith [sq_nonneg (v - ‖W1p.gradient u‖), sq_nonneg ‖W1p.gradient u‖, sq_nonneg v]
  have _ : 0 ≤ v := by positivity
  rw [hval]
  calc _ = 2 ^ (d + 1) * (d + 2) * (t / K.inradius * K.cellDiam) * K.cellDiam *
        (v ^ 2 + v * ‖W1p.gradient u‖) := by ring
    _ ≤ 2 ^ (d + 1) * (d + 2) * (2 * |σ| * t) * K.cellDiam *
        (2 * (v ^ 2 + ‖W1p.gradient u‖ ^ 2)) := by gcongr
    _ = _ := by ring

namespace SimplicialMesh

variable {d k : ℕ}

/-- The squared `L²` norms of a function on finitely many cells inside a set `S` add up to at most
its square integral over `S`, which can be computed from the restriction of the function to an open
set `U` containing `S`. -/
private theorem sum_norm_value_sq_le {M : SimplicialMesh d} [NeZero d]
    (w : W1p volume M.domainOpens 2) (F : Finset (Fin M.numCells))
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (hU : U ≤ M.domainOpens)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSU : S ⊆ U)
    (hF : ∀ i ∈ F, ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))) ⊆ S) :
    ∑ i ∈ F, ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) w)‖ ^ 2 ≤
      ∫ x in S, W1p.value (W1p.restrictL hU w) x ^ 2 := by
  have hS : S ⊆ M.domainOpens := hSU.trans hU
  have hSeq : ∫ x in S, W1p.value (W1p.restrictL hU w) x ^ 2 = ∫ x in S, W1p.value w x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSU (W1p.value_restrictL_ae hU w)]
      with x hx
    rw [hx]
  have hint : IntegrableOn (fun x ↦ W1p.value w x ^ 2) M.domainOpens :=
    (Lp.memLp (W1p.value w)).integrable_sq
  have hcell (i : Fin M.numCells) :
      ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) w)‖ ^ 2 =
        ∫ x in (M.cell i).cellOpen, W1p.value w x ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) w] with x hx
    rw [hx]
  simp only [hSeq, hcell]
  rw [← integral_biUnion_finset F (fun i _ ↦ (M.cell i).cellOpen.isOpen.measurableSet)
    (fun i _ j _ hij ↦ ?_) fun i hi ↦ hint.mono_set ((hF i hi).trans hS)]
  · exact setIntegral_mono_set (hint.mono_set hS) (ae_of_all _ fun _ ↦ sq_nonneg _)
      (ae_of_all _ (iUnion₂_subset hF))
  · simp only [Affine.Simplex.coe_cellOpen, Function.onFun]
    exact (M.disjoint_interior_closedInterior hij)

/-- The squared norm of a weak gradient is the sum of those on the cells of any mesh of the
domain. -/
private theorem norm_gradient_sq_eq_sum_of_domainOpens_eq {M : SimplicialMesh d}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (hΩ : M.domainOpens = Ω)
    (v : W1p volume Ω 2) : ‖W1p.gradient v‖ ^ 2 =
      ∑ i, ‖W1p.gradient (W1p.restrictL ((M.cellOpen_le_domainOpens i).trans hΩ.le) v)‖ ^ 2 := by
  subst hΩ
  exact M.norm_gradient_sq_eq_sum v

/-- **Cutoffs that are steep only in boundary layers.** Let the weights `L i` on the fine cells be
at most `c / δ_m`, and zero except for cells in the boundary layer of width `δ_m` of the coarse cell
`K_m` around them. If `h_m ≤ r δ_m`, then
`∑_i L_i² ‖w‖²_{L²(K_i)} ≤ C c² r (∑_m (‖w‖_{L²(K_m)} / h_m)² + ‖∇w‖²)`. -/
private theorem exists_sum_sq_mul_norm_value_sq_le [NeZero d] (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M₀ M : SimplicialMesh d) (hdom : M₀.domainOpens = M.domainOpens),
      (∀ i, ∃ m, (M.cell i).closedInterior ⊆ (M₀.cell m).closedInterior) →
      (∀ m, (M₀.cell m).cellDiam ≤ σ * (M₀.cell m).cellInball) →
      ∀ (L : Fin M.numCells → ℝ≥0) (δ : Fin M₀.numCells → ℝ) (c r : ℝ),
        0 ≤ r → (∀ m, (M₀.cell m).cellDiam ≤ r * δ m) →
        (∀ i m, (M.cell i).closedInterior ⊆ (M₀.cell m).closedInterior → L i ≠ 0 →
          L i * δ m ≤ c ∧ ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))) ⊆
            thickening (δ m) ((M₀.cell m).cellOpen : Set (EuclideanSpace ℝ (Fin d)))ᶜ) →
      ∀ w : W1p volume M.domainOpens 2,
        ∑ i, L i ^ 2 * ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) w)‖ ^ 2 ≤
          C * c ^ 2 * r * (∑ m, (‖W1p.value (W1p.restrictL
              ((M₀.cellOpen_le_domainOpens m).trans hdom.le) w)‖ / (M₀.cell m).cellDiam) ^ 2 +
            ‖W1p.gradient w‖ ^ 2) := by
  classical
  obtain ⟨C, hC, hlayer⟩ := exists_setIntegral_value_sq_inter_thickening_compl_le d σ
  refine ⟨C, hC, fun M₀ M hdom href hσ₀ L δ c r hr₀ hr hL w ↦ ?_⟩
  choose m hm using href
  have hle (n : Fin M₀.numCells) := (M₀.cellOpen_le_domainOpens n).trans hdom.le
  -- Both sides are sums over the coarse cells.
  rw [norm_gradient_sq_eq_sum_of_domainOpens_eq hdom w, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_fiberwise (s := Finset.univ) (g := m)]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  set F := (Finset.univ.filter fun i ↦ m i = n).filter fun i ↦ L i ≠ 0
  set S := ((M₀.cell n).cellOpen : Set (EuclideanSpace ℝ (Fin d))) ∩
    thickening (δ n) ((M₀.cell n).cellOpen : Set (EuclideanSpace ℝ (Fin d)))ᶜ
  have hmem {i : Fin M.numCells} (hi : i ∈ F) : m i = n ∧ L i ≠ 0 := by simpa [F] using hi
  have hFS (i : Fin M.numCells) (hi : i ∈ F) :
      ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))) ⊆ S := by
    obtain ⟨rfl, hi'⟩ := hmem hi
    refine subset_inter ?_ (hL i _ (hm i) hi').2
    simpa only [Affine.Simplex.coe_cellOpen] using interior_mono (hm i)
  have hδn : 0 < δ n := pos_of_mul_pos_right ((M₀.cell n).cellDiam_pos.trans_le (hr n)) hr₀
  set X := (‖W1p.value (W1p.restrictL (hle n) w)‖ / (M₀.cell n).cellDiam) ^ 2 +
    ‖W1p.gradient (W1p.restrictL (hle n) w)‖ ^ 2
  have hX : 0 ≤ X := by positivity
  have hsum : ∑ i ∈ F, ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) w)‖ ^ 2 ≤
      C * (δ n * (M₀.cell n).cellDiam) * X :=
    (sum_norm_value_sq_le w F (hle n) inter_subset_left hFS).trans
      (hlayer (M₀.cell n) (M₀.affineSpan_cell_eq_top n) (hσ₀ n) _ hδn.le)
  calc ∑ i with m i = n, (L i : ℝ) ^ 2 *
        ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) w)‖ ^ 2
      = ∑ i ∈ F, (L i : ℝ) ^ 2 *
          ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) w)‖ ^ 2 :=
        (Finset.sum_filter_of_ne (p := fun i ↦ L i ≠ 0) fun i _ hi h ↦ hi (by simp [h])).symm
    _ ≤ ∑ i ∈ F, (c / δ n) ^ 2 *
          ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) w)‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨rfl, hi'⟩ := hmem hi
        gcongr
        exact (le_div_iff₀ hδn).2 (hL i _ (hm i) hi').1
    _ ≤ (c / δ n) ^ 2 * (C * (δ n * (M₀.cell n).cellDiam) * X) := by
        rw [← Finset.mul_sum]
        gcongr
    _ ≤ (c / δ n) ^ 2 * (C * (δ n * (r * δ n)) * X) := by
        gcongr
        exact hr n
    _ = C * c ^ 2 * r * X := by
        field_simp

/-! ### The linear bound -/

/-- **Stability of the two-level decomposition, linear in the inverse relative overlap.** For
positive degrees `l`, `k` and every real `σ` there is `C ≥ 0` with the following property. Let the
mesh `M` refine the mesh `M₀` of the same open domain, with `h ≤ σ ρ` for every cell of either and
with `M₀` having connected stars, and let every cell of `M` belong to at most `N` of the finitely
many sets `S j`, which carry a nodal partition of unity with Lipschitz constant `L i` on the cell
`i`. Let `δ m` be widths at the coarse cells `m` with `h_m ≤ r δ m`, where `r ≥ 0`. If `L i ≠ 0`
for a cell `i` in the coarse cell `m`, let `L i ≤ c / δ m`, and let the cell `i` lie in the layer of
the points at distance less than `δ m` from the complement of the coarse cell. Then every Lagrange
function `u` of degree `k` on `M` in `W^{1,2}_0` is the sum of a Lagrange function `u₀` of degree
`l` on `M₀` in `W^{1,2}_0` and functions `u_j` in the local spaces with
`‖∇u₀‖² + ∑_j ‖∇u_j‖² ≤ C (N + 1) (1 + c² r) ‖∇u‖²`. -/
theorem exists_add_sum_eq_and_norm_gradient_sq_add_sum_le_of_subset_thickening [NeZero d] {l : ℕ}
    (hl : 0 < l) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M₀ M : SimplicialMesh d), M₀.domainOpens = M.domainOpens →
      (∀ i, ∃ m, (M.cell i).closedInterior ⊆ (M₀.cell m).closedInterior) →
      (∀ m, (M₀.cell m).cellDiam ≤ σ * (M₀.cell m).cellInball) → M₀.HasConnectedStars →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin M.numCells → ℝ≥0),
        M.IsNodalPartitionOfUnity k S θ L →
      ∀ (δ : Fin M₀.numCells → ℝ) (c r : ℝ), 0 ≤ r →
        (∀ m, (M₀.cell m).cellDiam ≤ r * δ m) →
        (∀ i m, (M.cell i).closedInterior ⊆ (M₀.cell m).closedInterior → L i ≠ 0 →
          L i * δ m ≤ c ∧ ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))) ⊆
            thickening (δ m) ((M₀.cell m).cellOpen : Set (EuclideanSpace ℝ (Fin d)))ᶜ) →
      ∀ u ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2,
        ∃ u₀ ∈ M₀.lagrangeSubmoduleW1p0 l M.domainOpens 2,
        ∃ w : ι → W1p0 volume M.domainOpens 2,
          (∀ j, w j ∈ M.localLagrangeSubmoduleW1p0 k 2 (S j)) ∧ u₀ + ∑ j, w j = u ∧
          ‖W1p.gradient (u₀ : W1p volume M.domainOpens 2)‖ ^ 2 +
              ∑ j, ‖W1p.gradient (w j : W1p volume M.domainOpens 2)‖ ^ 2 ≤
            C * (N + 1) * (1 + c ^ 2 * r) *
              ‖W1p.gradient (u : W1p volume M.domainOpens 2)‖ ^ 2 := by
  obtain ⟨C, hC, hdec⟩ := exists_add_sum_eq_and_norm_gradient_sq_add_sum_le_add_sum (d := d) hl hk σ
  obtain ⟨D, hD, hlayer⟩ := exists_sum_sq_mul_norm_value_sq_le (d := d) σ
  refine ⟨C * (1 + D * (2 * C)), by positivity,
    fun M₀ M hdom href hσ₀ hM₀ hσ ι _ S N hN θ L hθ δ c r hr₀ hr hL u hu ↦ ?_⟩
  obtain ⟨u₀, hu₀, w, hw, hsum, hle, hval, hgrad⟩ :=
    hdec M₀ M hdom href hσ₀ hM₀ hσ S N hN θ L hθ u hu
  refine ⟨u₀, hu₀, w, hw, hsum, hle.trans ?_⟩
  set G := ‖W1p.gradient (u : W1p volume M.domainOpens 2)‖ ^ 2
  have _ : 0 ≤ G := by positivity
  have hcr : 0 ≤ c ^ 2 * r := by positivity
  calc _ ≤ C * (N + 1) * (G + D * c ^ 2 * r * (C * G + C * G)) := by
        gcongr
        exact (hlayer M₀ M hdom href hσ₀ L δ c r hr₀ hr hL _).trans
          (mul_le_mul_of_nonneg_left (add_le_add hval hgrad) (by positivity))
    _ = C * (N + 1) * (1 + D * (2 * C) * (c ^ 2 * r)) * G := by ring
    _ ≤ C * (N + 1) * ((1 + D * (2 * C)) * (1 + c ^ 2 * r)) * G := by
        gcongr
        nlinarith [mul_nonneg hD hC]
    _ = _ := by ring

/-- **The linear condition number bound** for a partition of unity that is constant on the fine
cells outside boundary layers of the coarse cells. For positive degrees `l`, `k` and every real `σ`
there is `C > 0` with the following property. Let the mesh `M` refine the mesh `M₀` of the same
open domain, with `h ≤ σ ρ` for every cell of either and with `M₀` having connected stars, and let
every cell of `M` belong to at most `N` of the finitely many sets `S j`, which carry a nodal
partition of unity with Lipschitz constant `L i` on the cell `i`. Let `δ m` be widths at the coarse
cells `m` with `h_m ≤ r δ m`, where `r ≥ 0`. If `L i ≠ 0` for a cell `i` in the coarse cell `m`, let
`L i ≤ c / δ m`, and let the cell `i` lie in the layer of the points at distance less than `δ m`
from the complement of the coarse cell. Then the two-level additive Schwarz operator is invertible,
its spectrum lies in `[(C (N + 1) (1 + c² r))⁻¹, N + 1]` and its condition number is at most
`C (N + 1)² (1 + c² r)`. The smallest admissible `r` is the maximum of the quotients `h_m / δ m`. -/
theorem exists_conditionNumber_lagrangeTwoLevelSchwarz_le_of_subset_thickening [NeZero d] {l : ℕ}
    (hl : 0 < l) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M₀ M : SimplicialMesh d), M₀.domainOpens = M.domainOpens →
      (∀ i, ∃ m, (M.cell i).closedInterior ⊆ (M₀.cell m).closedInterior) →
      (∀ m, (M₀.cell m).cellDiam ≤ σ * (M₀.cell m).cellInball) → M₀.HasConnectedStars →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin M.numCells → ℝ≥0),
        M.IsNodalPartitionOfUnity k S θ L →
      ∀ (δ : Fin M₀.numCells → ℝ) (c r : ℝ), 0 ≤ r →
        (∀ m, (M₀.cell m).cellDiam ≤ r * δ m) →
        (∀ i m, (M.cell i).closedInterior ⊆ (M₀.cell m).closedInterior → L i ≠ 0 →
          L i * δ m ≤ c ∧ ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))) ⊆
            thickening (δ m) ((M₀.cell m).cellOpen : Set (EuclideanSpace ℝ (Fin d)))ᶜ) →
        let P := M.lagrangeTwoLevelSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S
        IsUnit P ∧ spectrum ℝ P ⊆ Icc (C * (N + 1) * (1 + c ^ 2 * r))⁻¹ (N + 1) ∧
          conditionNumber P ≤ C * (N + 1) ^ 2 * (1 + c ^ 2 * r) := by
  obtain ⟨C, hC, hdec⟩ := exists_add_sum_eq_and_norm_gradient_sq_add_sum_le_of_subset_thickening
    (d := d) hl hk σ
  refine ⟨C + 1, by positivity,
    fun M₀ M hdom href hσ₀ hM₀ hσ ι _ S N hN θ L hθ δ c r hr₀ hr hL ↦ ?_⟩
  have h := conditionNumber_lagrangeTwoLevelSchwarz_le_of_forall_exists (M := M) (k := k)
    (M₀ := M₀) (l := l) hN (K := (C + 1) * (N + 1) * (1 + c ^ 2 * r)) (by positivity)
    fun u hu ↦ by
      obtain ⟨u₀, hu₀, w, hw, hsum, hle⟩ :=
        hdec M₀ M hdom href hσ₀ hM₀ hσ S N hN θ L hθ δ c r hr₀ hr hL u hu
      refine ⟨u₀, hu₀, w, hw, hsum, hle.trans ?_⟩
      gcongr
      linarith
  exact ⟨h.1, h.2.1, h.2.2.trans_eq (by ring)⟩

/-! ### Subdomains built from the coarse mesh -/

section CoarsePartition

variable {ι : Type*} [Fintype ι]

/-- Nonnegative functions with sum at least `1`, of which at most `N` are not zero, keep a Lipschitz
bound `K` up to the factor `N + 1` when they are divided by their sum. -/
private theorem abs_div_sum_sub_div_sum_le {a b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) (ha₁ : 1 ≤ ∑ j, a j)
    (hb₁ : 1 ≤ ∑ j, b j) {A : Finset ι} {N : ℕ} (hA : A.card ≤ N)
    (hA₀ : ∀ j ∉ A, a j = 0 ∧ b j = 0) {K : ℝ} (hK : ∀ j, |a j - b j| ≤ K) (j : ι) :
    |a j / ∑ i, a i - b j / ∑ i, b i| ≤ (N + 1) * K := by
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK j)
  have hsum : |∑ i, a i - ∑ i, b i| ≤ N * K := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ by
      simp [hA₀ i hi]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hK i).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
  have hq₀ : 0 ≤ b j / ∑ i, b i := div_nonneg (hb j) (by linarith)
  have hq₁ : b j / ∑ i, b i ≤ 1 :=
    div_le_one_of_le₀ (Finset.single_le_sum (fun i _ ↦ hb i) (Finset.mem_univ j)) (by linarith)
  have hb₀ : (∑ i, b i) ≠ 0 := by linarith
  have ha₀ : 0 < ∑ i, a i := by linarith
  have heq : a j / ∑ i, a i - b j / ∑ i, b i =
      (a j - b j - b j / (∑ i, b i) * (∑ i, a i - ∑ i, b i)) / ∑ i, a i := by
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos ha₀]
  refine (div_le_self (abs_nonneg _) ha₁).trans ((abs_sub _ _).trans ?_)
  rw [abs_mul, abs_of_nonneg hq₀]
  calc _ ≤ K + 1 * (N * K) := by gcongr; exact hK j
    _ = _ := by ring

/-- The cutoff function of width `δ` around the union of the coarse cells assigned to the
subdomain `j`. -/
private def coarseCutoff (M₀ : SimplicialMesh d) (J : Fin M₀.numCells → ι) {δ : ℝ} (hδ : 0 < δ)
    (j : ι) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  thickenedIndicator hδ (⋃ m ∈ J ⁻¹' {j}, (M₀.cell m).closedInterior) x

section Cutoff

variable {M₀ : SimplicialMesh d} {J : Fin M₀.numCells → ι} {δ : ℝ} (hδ : 0 < δ)

omit [Fintype ι] in
/-- The cutoff function of a subdomain is `1` on the coarse cells assigned to it. -/
private theorem coarseCutoff_eq_one {m : Fin M₀.numCells} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (M₀.cell m).closedInterior) : coarseCutoff M₀ J hδ (J m) x = 1 := by
  have hxD : x ∈ ⋃ m' ∈ J ⁻¹' {J m}, (M₀.cell m').closedInterior := mem_iUnion₂.2 ⟨m, rfl, hx⟩
  rw [coarseCutoff, thickenedIndicator_one hδ _ hxD, NNReal.coe_one]

omit [Fintype ι] in
/-- The cutoff functions of width `δ` are `δ⁻¹`-Lipschitz. -/
private theorem abs_coarseCutoff_sub_le (j : ι) (x y : EuclideanSpace ℝ (Fin d)) :
    |coarseCutoff M₀ J hδ j x - coarseCutoff M₀ J hδ j y| ≤ δ⁻¹ * dist x y := by
  have h := (lipschitzWith_thickenedIndicator hδ
    (⋃ m ∈ J ⁻¹' {j}, (M₀.cell m).closedInterior)).dist_le_mul x y
  rwa [NNReal.dist_eq, NNReal.coe_inv, Real.coe_toNNReal _ hδ.le] at h

omit [Fintype ι] in
/-- Where the cutoff function of a subdomain is not zero, some coarse cell assigned to the
subdomain is closer than `δ`. -/
private theorem exists_mem_thickening_of_coarseCutoff_ne_zero {j : ι}
    {x : EuclideanSpace ℝ (Fin d)} (hx : coarseCutoff M₀ J hδ j x ≠ 0) :
    ∃ m, J m = j ∧ x ∈ thickening δ (M₀.cell m).closedInterior := by
  have hxD : x ∈ thickening δ (⋃ m ∈ J ⁻¹' {j}, (M₀.cell m).closedInterior) := by
    by_contra h
    exact hx (by rw [coarseCutoff, thickenedIndicator_zero hδ _ h, NNReal.coe_zero])
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hxD
  obtain ⟨m, hm, hz⟩ := mem_iUnion₂.1 hz
  exact ⟨m, hm, mem_thickening_iff.2 ⟨z, hz, hxz⟩⟩

/-- The cutoff functions of the subdomains add up to at least `1` on the domain. -/
private theorem one_le_sum_coarseCutoff {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M₀.domainOpens) :
    1 ≤ ∑ j, coarseCutoff M₀ J hδ j x := by
  obtain ⟨m, hm⟩ := M₀.mem_domain.1 (M₀.domainOpens_subset_domain hx)
  exact (coarseCutoff_eq_one hδ hm).ge.trans (Finset.single_le_sum
    (f := fun j ↦ coarseCutoff M₀ J hδ j x) (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ _))

omit [Fintype ι] in
/-- The cutoff function of a subdomain is zero on the fine cells outside the subdomain. -/
private theorem coarseCutoff_eq_zero_of_notMem {M : SimplicialMesh d}
    {S : ι → Set (Fin M.numCells)}
    (hS : ∀ m i, ((M.cell i).closedInterior ∩
      thickening δ (M₀.cell m).closedInterior).Nonempty → i ∈ S (J m))
    {j : ι} {i : Fin M.numCells} (hi : i ∉ S j) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (M.cell i).closedInterior) : coarseCutoff M₀ J hδ j x = 0 := by
  by_contra h
  obtain ⟨m, rfl, hxm⟩ := exists_mem_thickening_of_coarseCutoff_ne_zero hδ h
  exact hi (hS m i ⟨x, hx, hxm⟩)

omit [Fintype ι] in
open scoped Classical in
/-- On a set of diameter at most `δ` in a coarse cell `K_m` with a subset that does not lie in the
boundary layer of width `2δ` of `K_m`, the cutoff function of the subdomain of `K_m` is `1` and
the others are zero. -/
private theorem coarseCutoff_eq_ite [NeZero d] {m : Fin M₀.numCells}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ δ)
    (hsm : s ⊆ (M₀.cell m).closedInterior) {t : Set (EuclideanSpace ℝ (Fin d))} (hts : t ⊆ s)
    (ht : ¬ t ⊆ thickening (2 * δ) ((M₀.cell m).cellOpen : Set (EuclideanSpace ℝ (Fin d)))ᶜ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ s) (j : ι) :
    coarseCutoff M₀ J hδ j x = if j = J m then 1 else 0 := by
  split_ifs with hj
  · rw [hj, coarseCutoff_eq_one hδ (hsm hx)]
  · by_contra h
    obtain ⟨y, hy, hy'⟩ := not_subset.1 ht
    obtain ⟨m', rfl, hxm⟩ := exists_mem_thickening_of_coarseCutoff_ne_zero hδ h
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hxm
    have hne : m ≠ m' := fun h ↦ hj (h ▸ rfl)
    refine hy' (mem_thickening_iff.2 ⟨z, fun hz' ↦ ?_, ?_⟩)
    · rw [(M₀.cell m).coe_cellOpen_eq_interior (M₀.affineSpan_cell_eq_top m)] at hz'
      exact hne (eq_of_mem_interior_of_mem_closedInterior hz' hz)
    · linarith [dist_triangle y x z, hs y (hts hy) x hx]

end Cutoff

/-- On a mesh without cells, every family of functions is a nodal partition of unity. -/
private theorem isNodalPartitionOfUnity_of_isEmpty {M : SimplicialMesh d}
    [hM : IsEmpty (Fin M.numCells)] (S : ι → Set (Fin M.numCells))
    (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin M.numCells → ℝ≥0) :
    M.IsNodalPartitionOfUnity k S θ L :=
  ⟨fun _ ha ↦ hM.elim (M.mem_domain.1 (M.domainOpens_subset_domain ha.2)).choose,
    fun _ i ↦ hM.elim i, fun _ i ↦ hM.elim i, fun _ i ↦ hM.elim i⟩

/-- **Partitions of unity for subdomains built from coarse cells.** Let `M₀` and `M` be meshes of
the same open domain, the cells of `M` with diameter at most `δ`. Assign every cell `m` of `M₀` to
a subdomain `J m`, and let the set `S j` contain every cell of `M` that comes closer than `δ` to a
cell of `M₀` assigned to `j`. If every cell of `M` belongs to at most `N` of the `S j`, then these
sets carry a nodal partition of unity of the following kind. Its Lipschitz constant `L i` on every
cell `i` is at most `(N + 1) / δ`, and if `L i` is not zero, then the cell `i` lies in the boundary
layer of width `2δ` of every cell of `M₀` that contains it. The functions are the cutoffs
of width `δ` around the unions of the cells of `M₀` assigned to the subdomains, divided by their
sum. -/
theorem exists_isNodalPartitionOfUnity_of_thickening_subset [NeZero d] {M₀ M : SimplicialMesh d}
    (hdom : M₀.domainOpens = M.domainOpens) (J : Fin M₀.numCells → ι)
    {S : ι → Set (Fin M.numCells)} {N : ℕ} (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N) {δ : ℝ}
    (hfine : ∀ i, (M.cell i).cellDiam ≤ δ)
    (hS : ∀ m i, ((M.cell i).closedInterior ∩
      thickening δ (M₀.cell m).closedInterior).Nonempty → i ∈ S (J m)) :
    ∃ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin M.numCells → ℝ≥0),
      M.IsNodalPartitionOfUnity k S θ L ∧ (∀ i, L i * δ ≤ N + 1) ∧
      ∀ i m, (M.cell i).closedInterior ⊆ (M₀.cell m).closedInterior → L i ≠ 0 →
        ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))) ⊆
          thickening (2 * δ) ((M₀.cell m).cellOpen : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by
  classical
  rcases isEmpty_or_nonempty (Fin M.numCells) with hM | ⟨⟨i₀⟩⟩
  · exact ⟨0, 0, isNodalPartitionOfUnity_of_isEmpty S 0 0, fun i ↦ hM.elim i,
      fun i ↦ hM.elim i⟩
  have hδ : 0 < δ := (M.cell i₀).cellDiam_pos.trans_le (hfine i₀)
  -- The cutoff functions of width `δ` around the unions of the coarse cells of the subdomains.
  set g := coarseCutoff M₀ J hδ
  have hg₀ (j x) : 0 ≤ g j x := NNReal.coe_nonneg _
  have hsum {x} (hx : x ∈ M.domainOpens) : 1 ≤ ∑ j, g j x :=
    one_le_sum_coarseCutoff hδ (hdom ▸ hx)
  -- A fine cell is steep if it lies in the boundary layer of every coarse cell containing it.
  set steep : Fin M.numCells → Prop := fun i ↦ ∀ m,
    (M.cell i).closedInterior ⊆ (M₀.cell m).closedInterior →
      ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))) ⊆
        thickening (2 * δ) ((M₀.cell m).cellOpen : Set (EuclideanSpace ℝ (Fin d)))ᶜ
  refine ⟨fun j x ↦ g j x / ∑ i, g i x, fun i ↦ if steep i then (N + 1) * δ.toNNReal⁻¹ else 0,
    M.isNodalPartitionOfUnity_of_nonneg
      (fun j x _ ↦ div_nonneg (hg₀ j x) (Finset.sum_nonneg fun i _ ↦ hg₀ i x))
      (fun x hx ↦ ?_) (fun j i hi x _ hxi ↦
        div_eq_zero_iff.2 (.inl (coarseCutoff_eq_zero_of_notMem hδ hS hi hxi))) fun j i _ ↦ ?_,
    fun i ↦ ?_, fun i m him hi ↦ ?_⟩
  · rw [← Finset.sum_div, div_self (by linarith [hsum hx])]
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    split_ifs with hi
    · have h := abs_div_sum_sub_div_sum_le (fun j ↦ hg₀ j y) (hsum hx.1) (hsum hy.1)
        (A := Finset.univ.filter fun j ↦ i ∈ S j) (N := N)
        ((ncard_coe_finset _).symm.trans_le (by simpa using hN i))
        (fun j hj ↦ ⟨coarseCutoff_eq_zero_of_notMem hδ hS (by simpa using hj) hx.2,
          coarseCutoff_eq_zero_of_notMem hδ hS (by simpa using hj) hy.2⟩)
        (fun j ↦ abs_coarseCutoff_sub_le hδ j x y) j
      rw [Real.dist_eq]
      refine h.trans_eq ?_
      push_cast [Real.coe_toNNReal _ hδ.le]
      ring
    · -- On the other cells only one cutoff function is not zero, and it is `1`.
      simp only [steep, not_forall] at hi
      obtain ⟨m, hm, hz⟩ := hi
      have hflat {x} (hx : x ∈ (M.cell i).closedInterior) := coarseCutoff_eq_ite (J := J) hδ
        (fun x hx y hy ↦ ((M.cell i).dist_le_cellDiam hx hy).trans (hfine i)) hm
        (M.cell i).cellOpen_subset_closedInterior hz hx
      simp only [g, hflat hx.2, hflat hy.2, dist_self]
      positivity
  · dsimp only
    split_ifs
    · push_cast [Real.coe_toNNReal _ hδ.le]
      rw [inv_mul_cancel_right₀ hδ.ne']
    · simpa using by positivity
  · exact (by_contra fun h ↦ hi (ite_eq_right h) : steep i) m him

/-- **The linear bound for the overlapping two-level Schwarz method** (Toselli–Widlund,
Theorem 3.13; Brenner–Scott, Remark 7.4.29). For positive degrees `l`, `k` and every real `σ` there
is `C > 0` with the following property. Let the mesh `M` refine the mesh `M₀` of the same open
domain, with `h ≤ σ ρ` for every cell of either and with `M₀` having connected stars and mesh size
`H`. Assign every coarse cell `m` to one of finitely many subdomains `J m`, and extend the
subdomains by an overlap `δ` at least as large as the fine cells: the set `S j` contains every fine
cell that comes closer than `δ` to a coarse cell assigned to `j`. If every fine cell belongs to at
most `N` of the `S j`, then the two-level additive Schwarz operator, with the coarse space of degree
`l` on `M₀` and the local spaces of degree `k` on `M`, is invertible with condition number at most
`C (N + 1)⁴ (1 + H/δ)`. The constant `C` depends only on the dimension, `l`, `k` and `σ`. -/
theorem exists_conditionNumber_lagrangeTwoLevelSchwarz_le_one_add_div [NeZero d] {l : ℕ}
    (hl : 0 < l) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M₀ M : SimplicialMesh d), M₀.domainOpens = M.domainOpens →
      (∀ i, ∃ m, (M.cell i).closedInterior ⊆ (M₀.cell m).closedInterior) →
      (∀ m, (M₀.cell m).cellDiam ≤ σ * (M₀.cell m).cellInball) → M₀.HasConnectedStars →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (J : Fin M₀.numCells → ι) (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ {δ : ℝ}, (∀ i, (M.cell i).cellDiam ≤ δ) →
        (∀ m i, ((M.cell i).closedInterior ∩
          thickening δ (M₀.cell m).closedInterior).Nonempty → i ∈ S (J m)) →
        let P := M.lagrangeTwoLevelSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S
        IsUnit P ∧ conditionNumber P ≤ C * (N + 1) ^ 4 * (1 + M₀.meshSize / δ) := by
  obtain ⟨C, hC, h⟩ := exists_conditionNumber_lagrangeTwoLevelSchwarz_le_of_subset_thickening
    (d := d) hl hk σ
  refine ⟨2 * C, by positivity, fun M₀ M hdom href hσ₀ hM₀ hσ ι _ J S N hN δ hfine hS ↦ ?_⟩
  obtain ⟨θ, L, hθ, hLδ, hL⟩ :=
    exists_isNodalPartitionOfUnity_of_thickening_subset (k := k) hdom J hN hfine hS
  have hH := M₀.meshSize_nonneg
  -- Without cells the overlap plays no role, and otherwise it is positive.
  have hr₀ : 0 ≤ M₀.meshSize / (2 * δ) ∧
      ∀ m, (M₀.cell m).cellDiam ≤ M₀.meshSize / (2 * δ) * (2 * δ) := by
    rcases isEmpty_or_nonempty (Fin M₀.numCells) with hM | ⟨⟨m⟩⟩
    · exact ⟨by simp, fun m ↦ hM.elim m⟩
    obtain ⟨x, hx⟩ := (M₀.cell m).cellOpen_nonempty (M₀.affineSpan_cell_eq_top m)
    obtain ⟨i, -⟩ := M.mem_domain.1 (M.domainOpens_subset_domain
      (hdom ▸ M₀.cellOpen_le_domainOpens m hx))
    have hδ : 0 < δ := (M.cell i).cellDiam_pos.trans_le (hfine i)
    refine ⟨by positivity, fun m ↦ ?_⟩
    rw [div_mul_cancel₀ _ (by positivity), Affine.Simplex.cellDiam_def]
    exact M₀.diam_le_meshSize m
  obtain ⟨hunit, -, hκ⟩ := h M₀ M hdom href hσ₀ hM₀ hσ S N hN θ L hθ (fun _ ↦ 2 * δ)
    (2 * (N + 1)) (M₀.meshSize / (2 * δ)) hr₀.1 hr₀.2
    fun i m him hi ↦ ⟨by linarith [hLδ i], hL i m him hi⟩
  refine ⟨hunit, hκ.trans ?_⟩
  have hone : (1 : ℝ) ≤ 2 * (N + 1) ^ 2 := by nlinarith [N.cast_nonneg (α := ℝ)]
  calc _ = C * (N + 1) ^ 2 * (1 + 2 * (N + 1) ^ 2 * (M₀.meshSize / δ)) := by
        rw [mul_comm 2 δ, ← div_div]
        ring
    _ ≤ C * (N + 1) ^ 2 * (2 * (N + 1) ^ 2 + 2 * (N + 1) ^ 2 * (M₀.meshSize / δ)) := by gcongr
    _ = _ := by ring

end CoarsePartition

end SimplicialMesh

end TauCeti
