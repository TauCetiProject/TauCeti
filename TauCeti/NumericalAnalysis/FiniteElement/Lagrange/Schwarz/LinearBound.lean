/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Schwarz.TwoLevel
import TauCeti.Analysis.Sobolev.W1p.BoundaryLayer
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy

/-!
# The linear condition number bound for the overlapping two-level Schwarz method

Let the overlapping subdomains of the two-level additive Schwarz method for Lagrange elements of
positive degree be built from the cells of the coarse mesh: the coarse cells are distributed among
finitely many subdomains, and the subdomain `j` contains every fine cell that comes closer than `δ`
to a coarse cell assigned to `j`. Let the fine mesh refine the coarse mesh, let both meshes satisfy
`h_K ≤ σ ρ_K`, and let the coarse mesh have connected stars. If `δ` is at least the diameter of
every fine cell, every fine cell belongs to at most `N` subdomains and the coarse mesh has size
`H`, then the condition number of the preconditioned operator is at most `C (N + 1)⁴ (1 + H/δ)`,
where `C` depends only on the dimension, the two degrees and `σ`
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
  is the resulting bound of the spectrum and the condition number.

For subdomains built from coarse cells, such a partition of unity is given by
`TauCeti.SimplicialMesh.exists_isNodalPartitionOfUnity_of_thickening_subset`.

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
  have hSeq := W1p.setIntegral_comp_value_restrictL hU hSU w (· ^ 2)
  have hint : IntegrableOn (fun x ↦ W1p.value w x ^ 2) M.domainOpens :=
    (Lp.memLp (W1p.value w)).integrable_sq
  have hcell (i : Fin M.numCells) :
      ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) w)‖ ^ 2 =
        ∫ x in (M.cell i).cellOpen, W1p.value w x ^ 2 :=
    (W1p.integral_value_sq_eq_norm_value_sq _).symm.trans
      (W1p.setIntegral_comp_value_restrictL (M.cellOpen_le_domainOpens i) Subset.rfl w (· ^ 2))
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

end SimplicialMesh

end TauCeti
