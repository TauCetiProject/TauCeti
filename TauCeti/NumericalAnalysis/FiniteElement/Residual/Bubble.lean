/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Space
public import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm
import TauCeti.Analysis.Calculus.IteratedFDeriv.InverseEstimate
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Bubble functions on simplicial meshes

On a simplex `K` the *bubble function* `b_K` is the product of the barycentric coordinates. It is
positive in the interior and vanishes on the boundary, and by equivalence of norms on polynomials of
bounded degree `∫_K b_K f²` controls `f`, with a constant independent of the shape of `K`. In a
posteriori error analysis one tests with `b_K f`, extended from a cell or a facet to the mesh, to
localize the residual.

The extension used here is the Lagrange function that has the nodal values of `b_F f` on the face
`F` and vanishes at all other nodes. It vanishes on every face not containing `F`, since `b_F`
vanishes on the relative boundary of `F`, and it applies to faces of any dimension.

## Main results

* `Affine.Simplex.setIntegral_euclideanHausdorffMeasure_closedInterior`: change of variables from
  the reference simplex for integrals over a simplex of any codimension;
* `Affine.Simplex.exists_sq_mul_measureReal_le_mul_setIntegral_bubble`: the bubble estimate
  `f(x)² Hⁿ(K) ≤ C ∫_K b_K f²`;
* `TauCeti.SimplicialMesh.exists_mem_lagrangeSpace_bubble`: the bubble functions of the faces of a
  mesh.

## References

* R. Verfürth, *A Posteriori Error Estimation Techniques for Finite Element Methods*, Oxford
  University Press, 2013, Chapter 1.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Chapter 34.
-/

public section

open Finset MeasureTheory TauCeti
open scoped ENNReal

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Normalized `n`-dimensional Hausdorff measure on a closed `n`-simplex is the image, under the
map from the reference simplex, of Lebesgue measure scaled by the Jacobian of that map. -/
theorem restrict_euclideanHausdorffMeasure_closedInterior_eq_map
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) :
    (μHE[n] : Measure (EuclideanSpace ℝ ι)).restrict K.closedInterior =
      (ENNReal.ofReal K.cellMap.linear.normDet •
        volume.restrict (fullSimplex n)).map K.cellMap := by
  have hcont := K.cellMap.continuous_of_finiteDimensional
  ext t ht
  have h := K.cellMap.euclideanHausdorffMeasure_image (K.cellMap ⁻¹' t ∩ fullSimplex n)
  rw [finrank_euclideanSpace_fin, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    Set.image_preimage_inter, K.cellMap_image_fullSimplex] at h
  rw [Measure.restrict_apply ht, h, Measure.map_apply hcont.measurable ht, smul_apply,
    Measure.restrict_apply (hcont.measurable ht), smul_eq_mul]

/-- **Change of variables from the reference simplex**, for surface integrals: the integral over a
closed `n`-simplex in a space of any dimension is the Jacobian of the map from the reference simplex
times the integral of the composition. -/
theorem setIntegral_euclideanHausdorffMeasure_closedInterior
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) (g : EuclideanSpace ℝ ι → ℝ) :
    ∫ x in K.closedInterior, g x ∂μHE[n] =
      K.cellMap.linear.normDet * ∫ x in fullSimplex n, g (K.cellMap x) := by
  have hemb : MeasurableEmbedding K.cellMap :=
    K.cellMap.continuous_of_finiteDimensional.measurableEmbedding K.cellMap_injective
  rw [K.restrict_euclideanHausdorffMeasure_closedInterior_eq_map, hemb.integral_map,
    integral_smul_measure, ENNReal.toReal_ofReal (LinearMap.normDet_nonneg _), smul_eq_mul]

/-- The product of all barycentric coordinates is positive at some interior point of the reference
simplex. -/
private theorem exists_mem_interior_fullSimplex_bubble_pos (n : ℕ) :
    ∃ z ∈ interior (fullSimplex n), 0 < (1 - ∑ i, z i) * ∏ i, z i := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0, by simp [fullSimplex_zero_eq_univ], by simp⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hR := (refSimplex n).affineSpan_eq_top finrank_euclideanSpace_fin
  obtain ⟨z, hz⟩ := nonempty_interior_fullSimplex n
  refine ⟨z, hz, ?_⟩
  have hz' : z ∈ (refSimplex n).interior := by
    rwa [← (refSimplex n).interior_closedInterior hR, closedInterior_refSimplex]
  have hzw : z = univ.affineCombination ℝ (refSimplex n).points
      (Fin.cons (1 - ∑ i, z i) fun i ↦ z i) := by
    rw [← cellMap_eq_affineCombination, cellMap_refSimplex, AffineMap.id_apply]
  rw [hzw, affineCombination_mem_interior_iff (by simp [Fin.sum_univ_succ])] at hz'
  exact mul_pos (by simpa using (hz' 0).1) (prod_pos fun i _ ↦ by simpa using (hz' i.succ).1)

/-- On the reference simplex, with `β` the product of all barycentric coordinates, the pointwise
values of a polynomial `f` of bounded degree are controlled by `∫ β f²`. -/
private theorem exists_sq_le_mul_setIntegral_fullSimplex (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ polynomialsDegLE (Fin n) k, ∀ x ∈ fullSimplex n,
      f x ^ 2 ≤ C * ∫ y in fullSimplex n, ((1 - ∑ i, y i) * ∏ i, y i) * f y ^ 2 := by
  set β : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 - ∑ i, y i) * ∏ i, y i
  have hβ : Continuous β := by fun_prop
  have hβ0 (y) (hy : y ∈ fullSimplex n) : 0 ≤ β y := by
    rw [mem_fullSimplex_iff] at hy
    exact mul_nonneg (sub_nonneg.2 hy.2) (prod_nonneg fun i _ ↦ hy.1 i)
  -- `β` is positive at an interior point, hence bounded below on an open subset of the simplex.
  obtain ⟨z, hz, hzpos⟩ : ∃ z ∈ interior (fullSimplex n), 0 < β z :=
    exists_mem_interior_fullSimplex_bubble_pos n
  set δ := β z / 2
  have hδ : 0 < δ := half_pos hzpos
  set S := {y | δ < β y} ∩ interior (fullSimplex n)
  have hSo : IsOpen S := (isOpen_lt continuous_const hβ).inter isOpen_interior
  have hSsub : S ⊆ fullSimplex n := fun y hy ↦ interior_subset hy.2
  obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv
    (V := polynomialsDegLE (Fin n) k) (fun _ hv ↦ analyticOnNhd_of_mem_polynomialsDegLE hv)
    (m := 0) (l := 0) le_rfl (p := 2) (q := ∞) (by norm_num) le_top (μ := volume) (S := S)
    ⟨z, by rw [hSo.interior_eq]; exact ⟨half_lt_self hzpos, hz⟩⟩
    (ν := volume) (isCompact_fullSimplex n).isBounded (isCompact_fullSimplex n).measure_lt_top.ne
  refine ⟨C ^ 2 * δ⁻¹, by positivity, fun f hf x hx ↦ ?_⟩
  have hfc : Continuous f := (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous
  have hf2 : MemLp f 2 (volume.restrict S) := by
    refine MemLp.mono_measure (Measure.restrict_mono hSsub le_rfl) ?_
    simpa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
      (refSimplex n).memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hf 2
  have hpoint : |f x| ≤ C * lpNorm f 2 (volume.restrict S) := by
    have h1 : ‖f x‖ₑ ≤ eLpNorm f ∞ (volume.restrict (fullSimplex n)) :=
      hfc.continuousWithinAt.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior
        (by rwa [closure_interior_fullSimplex])
    have h2 := hC f hf
    simp only [eLpNorm_iteratedFDeriv_zero] at h2
    simpa [toReal_eLpNorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hf2.eLpNorm_ne_top) (h1.trans h2)
  have hint : IntegrableOn (fun y ↦ β y * f y ^ 2) (fullSimplex n) :=
    (hβ.mul (hfc.pow 2)).continuousOn.integrableOn_compact (isCompact_fullSimplex n)
  have hS : lpNorm f 2 (volume.restrict S) ^ 2 ≤ δ⁻¹ * ∫ y in fullSimplex n, β y * f y ^ 2 := by
    rw [← toReal_eLpNorm, ← integral_norm_sq_eq_toReal_eLpNorm_sq hf2.aestronglyMeasurable,
      ← div_eq_inv_mul, le_div_iff₀' hδ, ← integral_const_mul]
    simp only [Real.norm_eq_abs, sq_abs]
    refine (setIntegral_mono_on ((hf2.integrable_sq).const_mul δ) (hint.mono_set hSsub)
      hSo.measurableSet fun y hy ↦ ?_).trans (setIntegral_mono_set hint ?_ (ae_of_all _ hSsub))
    · exact mul_le_mul_of_nonneg_right hy.1.le (sq_nonneg _)
    · exact (ae_restrict_iff' (isClosed_fullSimplex n).measurableSet).2 <| ae_of_all _ fun y hy ↦
        mul_nonneg (hβ0 y hy) (sq_nonneg _)
  calc f x ^ 2 = |f x| ^ 2 := (sq_abs _).symm
    _ ≤ (C * lpNorm f 2 (volume.restrict S)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpoint 2
    _ = C ^ 2 * lpNorm f 2 (volume.restrict S) ^ 2 := mul_pow _ _ _
    _ ≤ C ^ 2 * (δ⁻¹ * ∫ y in fullSimplex n, β y * f y ^ 2) := by gcongr
    _ = _ := by rw [mul_assoc]

/-- **The bubble estimate on a simplex.** Let `b` be the product of the barycentric coordinates
of an `n`-simplex `K`. For `f` of degree at most `k`, `f(x)² Hⁿ(K) ≤ C ∫_K b f²` at every point `x`
of `K`, with `C` depending only on `n` and `k` and not on the shape of `K`. -/
theorem exists_sq_mul_measureReal_le_mul_setIntegral_bubble (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ ι) n) (b : EuclideanSpace ℝ ι → ℝ),
      (∀ w : Fin (n + 1) → ℝ, ∑ i, w i = 1 →
        b (univ.affineCombination ℝ K.points w) = ∏ i, w i) →
      ∀ f ∈ polynomialsDegLE ι k, ∀ x ∈ K.closedInterior,
        f x ^ 2 * μHE[n].real K.closedInterior ≤
          C * ∫ y in K.closedInterior, b y * f y ^ 2 ∂μHE[n] := by
  obtain ⟨C, hC0, hC⟩ := exists_sq_le_mul_setIntegral_fullSimplex n k
  refine ⟨C * volume.real (fullSimplex n), by positivity, fun K b hb f hf x hx ↦ ?_⟩
  have hvol : μHE[n].real K.closedInterior =
      K.cellMap.linear.normDet * volume.real (fullSimplex n) := by
    simpa using K.setIntegral_euclideanHausdorffMeasure_closedInterior fun _ ↦ 1
  rw [← K.cellMap_image_fullSimplex] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [hvol, K.setIntegral_euclideanHausdorffMeasure_closedInterior]
  have hbub (z : EuclideanSpace ℝ (Fin n)) :
      b (K.cellMap z) = (1 - ∑ i, z i) * ∏ i, z i := by
    rw [K.cellMap_eq_affineCombination, hb _ (by simp [Fin.sum_univ_succ]), Fin.prod_univ_succ]
    simp
  simp only [hbub]
  have h := hC _ (comp_affineMap_mem_polynomialsDegLE hf K.cellMap) y hy
  have hJ := LinearMap.normDet_nonneg K.cellMap.linear
  calc _ = f (K.cellMap y) ^ 2 * (K.cellMap.linear.normDet * volume.real (fullSimplex n)) := rfl
    _ ≤ _ * (K.cellMap.linear.normDet * volume.real (fullSimplex n)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by simp only [Function.comp_apply]; ring

end Affine.Simplex

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

/-- By conformity, the product of the barycentric coordinates belonging to a face of the cell `i`
vanishes where this face meets a face `t` of the cell `j` not containing it. -/
private theorem prod_coord_eq_zero_of_mem_convexHull (i j : Fin M.numCells)
    {fs : Finset (Fin (d + 1))} {t : Set (EuclideanSpace ℝ (Fin d))}
    (ht : t ⊆ Set.range (M.cell j).points) (hfs : ¬(M.cell i).points '' fs ⊆ t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ convexHull ℝ ((M.cell i).points '' fs))
    (hxt : x ∈ convexHull ℝ t) :
    ∏ c ∈ fs, ((M.cell i).affineBasis (M.affineSpan_cell_eq_top i)).coord c x = 0 := by
  classical
  obtain ⟨_, ⟨c, hc, rfl⟩, hct⟩ := Set.not_subset.1 hfs
  set b := (M.cell i).affineBasis (M.affineSpan_cell_eq_top i)
  let s₁ := (M.cellVertices i).filter (· ∈ (M.cell i).points '' fs)
  let s₂ := (M.cellVertices j).filter (· ∈ t)
  have hs₁ : (s₁ : Set (EuclideanSpace ℝ (Fin d))) = (M.cell i).points '' fs := by
    ext y
    simpa [s₁] using fun a _ h ↦ ⟨a, h⟩
  have hs₂ : (s₂ : Set (EuclideanSpace ℝ (Fin d))) = t := by
    ext y
    simpa [s₂] using fun h ↦ ht h
  have hf₁ : s₁ ∈ M.toSimplicialComplex.faces := (M.mem_toSimplicialComplex_faces _).2
    ⟨by rw [← Finset.coe_nonempty, hs₁]; exact ⟨_, c, hc, rfl⟩, i, filter_subset _ _⟩
  have hf₂ : s₂ ∈ M.toSimplicialComplex.faces := (M.mem_toSimplicialComplex_faces _).2
    ⟨by rw [← Finset.coe_nonempty, hs₂]; exact convexHull_nonempty_iff.1 ⟨x, hxt⟩, j,
      filter_subset _ _⟩
  have hmem := M.toSimplicialComplex.inter_subset_convexHull hf₁ hf₂
    ⟨by rwa [hs₁], by rwa [hs₂]⟩
  rw [hs₁, hs₂] at hmem
  -- The coordinate of a vertex of the face outside `t` vanishes on the common vertices.
  have hsub : (M.cell i).points '' fs ∩ t ⊆ b.coord c ⁻¹' {0} := by
    rintro _ ⟨⟨m, -, rfl⟩, hm⟩
    have hcm : c ≠ m := fun h ↦ hct (h ▸ hm)
    have h := b.coord_apply_ne hcm
    rwa [(M.cell i).coe_affineBasis] at h
  exact prod_eq_zero hc
    (convexHull_min hsub ((convex_singleton (0 : ℝ)).affine_preimage (b.coord c)) hmem)

/-- For a face of the cell `i` with vertex set `fs` and a polynomial `f`, some Lagrange function
equals `f` times the product of the barycentric coordinates of the vertices of the face on that
face, vanishes on every face of the mesh not containing it, and is bounded by the maximum of `f` on
the face. It interpolates this product on the face and zero at all other nodes. -/
private theorem exists_mem_lagrangeSpace_eqOn_bubble {k m : ℕ} (i : Fin M.numCells)
    {fs : Finset (Fin (d + 1))} (hfs : fs.Nonempty) (hm : #fs + k ≤ m)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ polynomialsDegLE (Fin d) k) :
    ∃ v ∈ M.lagrangeSpace m,
      Set.EqOn v (fun x ↦ (∏ c ∈ fs,
          ((M.cell i).affineBasis (M.affineSpan_cell_eq_top i)).coord c x) * f x)
        (convexHull ℝ ((M.cell i).points '' fs)) ∧
      (∀ j, ∀ t ⊆ Set.range (M.cell j).points, ¬(M.cell i).points '' fs ⊆ t →
        Set.EqOn v 0 (convexHull ℝ t)) ∧
      ∀ B : ℝ, (∀ x ∈ convexHull ℝ ((M.cell i).points '' fs), |f x| ≤ B) →
        ∀ j, ∀ x ∈ (M.cell j).closedInterior,
          |v x| ≤ Fintype.card (LatticeIndex d m) * (m : ℝ) ^ m * B := by
  classical
  have hm0 : 0 < m := (card_pos.2 hfs).trans_le (Nat.le_add_right _ k |>.trans hm)
  set b := (M.cell i).affineBasis (M.affineSpan_cell_eq_top i)
  set F := convexHull ℝ ((M.cell i).points '' fs)
  have hFi : F ⊆ (M.cell i).closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convexHull_mono (Set.image_subset_range _ _)
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (∏ c ∈ fs, b.coord c x) * f x
  have hg : g ∈ polynomialsDegLE (Fin d) m := by
    have h := mul_mem_polynomialsDegLE (finset_prod_mem_polynomialsDegLE fs
      fun c _ ↦ (b.coord c).coe_mem_polynomialsDegLE) hf
    have hgeq : (∏ c ∈ fs, ⇑(b.coord c)) * f = g := by
      ext x
      simp [g, Finset.prod_apply]
    rw [hgeq] at h
    exact polynomialsDegLE_mono _ (by simpa using hm) h
  obtain ⟨v, hv, hvn⟩ := M.exists_mem_lagrangeSpace_eqOn_nodes hm0 (F.indicator g)
  have hnode (j) (α : LatticeIndex d m) :
      v ((M.cell j).node m α) = F.indicator g ((M.cell j).node m α) :=
    hvn ((M.mem_globalNodes m).2 ⟨j, α, rfl⟩)
  refine ⟨v, hv, ?_, fun j t ht hFt ↦ ?_, fun B hB j x hx ↦ ?_⟩
  · -- On the face the cell polynomial and the bubble agree at the nodes of the face.
    obtain ⟨q, hq, hvq⟩ := (M.mem_lagrangeSpace_iff.1 hv).2 i
    refine (hvq.mono hFi).trans ((M.cell i).eqOn_convexHull_of_eqOn_nodes
      (M.affineSpan_cell_eq_top i) hm0 hq hg (Set.image_subset_range _ _) ?_)
    rintro _ ⟨⟨α, rfl⟩, hα⟩
    rw [← hvq (hFi hα), hnode, Set.indicator_of_mem hα]
  · refine M.eqOn_convexHull_of_eqOn_globalNodes hm0 hv (zero_mem _) j ht ?_
    rintro y ⟨hy, hyt⟩
    rw [hvn hy, Pi.zero_apply]
    by_cases hyF : y ∈ F
    · rw [Set.indicator_of_mem hyF]
      exact mul_eq_zero_of_left (M.prod_coord_eq_zero_of_mem_convexHull i j ht hFt hyF hyt) _
    · exact Set.indicator_of_notMem hyF _
  · have hB0 : 0 ≤ B := hfs.elim fun c hc ↦
      (abs_nonneg _).trans (hB _ (subset_convexHull ℝ _ ⟨c, hc, rfl⟩))
    obtain ⟨q, hq, hvq⟩ := (M.mem_lagrangeSpace_iff.1 hv).2 j
    rw [hvq hx]
    refine (M.cell j).abs_le_of_forall_abs_node_le hq (fun α ↦ ?_) hx
    rw [← hvq ((M.cell j).node_mem_closedInterior hm0 α), hnode]
    by_cases hα : (M.cell j).node m α ∈ F
    · rw [Set.indicator_of_mem hα, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hB _ hα)
      rw [abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun c _ ↦ ?_
      have h0 := ((M.cell i).mem_closedInterior_iff_coord_nonneg
        (M.affineSpan_cell_eq_top i)).1 (hFi hα)
      rw [abs_of_nonneg (h0 c), ← b.sum_coord_apply_eq_one ((M.cell j).node m α)]
      exact single_le_sum (fun e _ ↦ h0 e) (mem_univ c)
    · rwa [Set.indicator_of_notMem hα, abs_zero]

/-- **Verfürth's bubble functions for the faces of a mesh.** For an `r`-dimensional face `F` of a
cell and a polynomial `f` of degree at most `k`, there is a Lagrange function `v` of degree
`r + 1 + k` such that
* `f(x)² Hʳ(F) ≤ C ∫_F v f` for every `x ∈ F`;
* `v` vanishes on every face of the mesh that does not contain `F`, in particular on every such
  cell;
* `|v| ≤ C B` on the mesh whenever `|f| ≤ B` on `F`.

The constant depends only on `d`, `k` and `r`, not on the mesh or its shape regularity. The faces
of the mesh are given by their vertex sets `t`, and `F` by the indices `fs` of its vertices. -/
theorem exists_mem_lagrangeSpace_bubble (d k r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d) (i : Fin M.numCells) (fs : Finset (Fin (d + 1)))
      (h : #fs = r + 1), ∀ f ∈ polynomialsDegLE (Fin d) k,
      ∃ v ∈ M.lagrangeSpace (r + 1 + k),
        (∀ x ∈ ((M.cell i).face h).closedInterior,
          f x ^ 2 * μHE[r].real ((M.cell i).face h).closedInterior ≤
            C * ∫ y in ((M.cell i).face h).closedInterior, v y * f y ∂μHE[r]) ∧
        (∀ j, ∀ t ⊆ Set.range (M.cell j).points, ¬(M.cell i).points '' fs ⊆ t →
          Set.EqOn v 0 (convexHull ℝ t)) ∧
        ∀ B : ℝ, (∀ x ∈ ((M.cell i).face h).closedInterior, |f x| ≤ B) →
          ∀ j, ∀ x ∈ (M.cell j).closedInterior, |v x| ≤ C * B := by
  obtain ⟨C, hC0, hC⟩ :=
    Affine.Simplex.exists_sq_mul_measureReal_le_mul_setIntegral_bubble (ι := Fin d) r k
  set D : ℝ := Fintype.card (LatticeIndex d (r + 1 + k)) * ((r + 1 + k : ℕ) : ℝ) ^ (r + 1 + k)
  refine ⟨max C D, le_max_of_le_left hC0, fun M i fs h f hf ↦ ?_⟩
  obtain ⟨v, hv, hvf, hv0, hvB⟩ := M.exists_mem_lagrangeSpace_eqOn_bubble (m := r + 1 + k) i
    (card_pos.1 (by rw [h]; exact r.succ_pos)) (by rw [h]) hf
  set K := M.cell i
  set b := K.affineBasis (M.affineSpan_cell_eq_top i)
  have hT : convexHull ℝ (K.points '' fs) = (K.face h).closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior, Affine.Simplex.range_face_points]
  rw [hT] at hvf hvB
  -- On the face, the product of the coordinates of its vertices is the product of the weights.
  have hb (w : Fin (r + 1) → ℝ) (hw : ∑ e, w e = 1) :
      ∏ c ∈ fs, b.coord c (univ.affineCombination ℝ (K.face h).points w) = ∏ e, w e := by
    have hcoord (e : Fin (r + 1)) : b.coord (fs.orderEmbOfFin h e)
        (univ.affineCombination ℝ (K.face h).points w) = w e := by
      rw [univ.map_affineCombination _ _ hw, univ.affineCombination_eq_linear_combination _ _ hw]
      have hδ (l : Fin (r + 1)) : b.coord (fs.orderEmbOfFin h e) ((K.face h).points l) =
          if e = l then 1 else 0 := by
        have := b.coord_apply (fs.orderEmbOfFin h e) (fs.orderEmbOfFin h l)
        rw [K.coe_affineBasis] at this
        rw [Affine.Simplex.face_points]
        simpa using this
      simp [hδ]
    calc _ = ∏ c ∈ univ.map (fs.orderEmbOfFin h).toEmbedding,
          b.coord c (univ.affineCombination ℝ (K.face h).points w) := by
          rw [Finset.map_orderEmbOfFin_univ]
      _ = _ := by rw [prod_map]; exact prod_congr rfl fun e _ ↦ hcoord e
  have hint : ∫ y in (K.face h).closedInterior, v y * f y ∂μHE[r] =
      ∫ y in (K.face h).closedInterior, (∏ c ∈ fs, b.coord c y) * f y ^ 2 ∂μHE[r] :=
    setIntegral_congr_fun (K.face h).isClosed_closedInterior.measurableSet fun y hy ↦ by
      simp only [hvf hy]
      ring
  refine ⟨v, hv, fun x hx ↦ ?_, hv0, fun B hB j x hx ↦ (hvB B hB j x hx).trans ?_⟩
  · rw [hint]
    refine (hC (K.face h) (fun y ↦ ∏ c ∈ fs, b.coord c y) hb f hf x hx).trans ?_
    refine mul_le_mul_of_nonneg_right (le_max_left _ _) (setIntegral_nonneg
      (K.face h).isClosed_closedInterior.measurableSet fun y hy ↦ ?_)
    exact mul_nonneg (prod_nonneg fun c _ ↦ (K.mem_closedInterior_iff_coord_nonneg _).1
      (K.closedInterior_face_subset_closedInterior h hy) c) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      ((abs_nonneg _).trans (hB _ ((K.face h).point_mem_closedInterior 0)))

end TauCeti.SimplicialMesh
