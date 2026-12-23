/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Element
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation

/-!
# The bubble function of a simplex

The bubble function `b_K = λ₀ λ₁ ⋯ λₙ` of an `n`-simplex `K` is the product of its barycentric
coordinates. It is a polynomial of degree `n + 1`, vanishes on the boundary of `K` and is positive
inside, and up to scalars it is the only polynomial of degree at most `n + 1` vanishing on every
facet. Extended by zero, multiples of `b_K` are therefore finite element functions supported in a
single cell, and they are used to enrich finite element spaces without changing them on the
skeleton of the mesh.

A multiple of `b_K` is determined by its integral over `K`. For a function `w` on `K` the multiple
with the integral of `w` is `c b_K` with `c = ∫_K w / ∫_K b_K`. The cell map turns this ratio into
the same ratio on the reference simplex, because the Jacobian determinant cancels, and Hölder's
inequality there gives `|c| ≤ C h_K ^ (-n/p) ‖w‖_{Lᵖ(K)}` on a cell with `h_K ≤ σ ρ_K`. Since
`0 ≤ b_K ≤ 1` on `K`, the nodal bound for polynomials on shape-regular cells then controls
`‖c b_K‖_{Lᵖ(K)} + h_K ‖∇(c b_K)‖_{Lᵖ(K)}` by `C ‖w‖_{Lᵖ(K)}`.

## Main declarations

* `Affine.Simplex.bubble`: the bubble function, with its values on the facets, on the closed simplex
  and on the open simplex (`Affine.Simplex.bubble_eq_zero_of_mem_closedInterior_faceOpposite`,
  `Affine.Simplex.bubble_mem_Icc`, `Affine.Simplex.bubble_pos`), and its pullback to the reference
  simplex (`Affine.Simplex.bubble_cellMap`).
* `Affine.Simplex.exists_eq_smul_bubble`: a polynomial of degree at most `n + 1` vanishing on every
  facet is a multiple of the bubble function.
* `Affine.Simplex.exists_abs_setIntegral_div_setIntegral_bubble_le`: the bound on the coefficient
  `∫_K w / ∫_K b_K`.
* `Affine.Simplex.exists_norm_value_add_mul_norm_gradient_le_of_ae_eq_smul_bubble`: the bound on the
  multiple of the bubble function with the integral of `w`, in the scaled `W^{1,p}` norm.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Lemma 54.5.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal

namespace Affine.Simplex

section Algebra

variable {k V P : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ}
  (K : Simplex k P n) (hK : affineSpan k (range K.points) = ⊤)

/-- The bubble function of a simplex spanning its affine space: the product of its barycentric
coordinates. -/
noncomputable def bubble (x : P) : k :=
  ∏ i, (K.affineBasis hK).coord i x

theorem bubble_apply (x : P) : K.bubble hK x = ∏ i, (K.affineBasis hK).coord i x :=
  (rfl)

/-- The bubble function of a simplex with a single vertex is one. -/
@[simp]
theorem bubble_eq_one (K : Simplex k P 0) (hK : affineSpan k (range K.points) = ⊤) (x : P) :
    K.bubble hK x = 1 := by
  rw [bubble_apply, Fin.prod_univ_one, ← (K.affineBasis hK).sum_coord_apply_eq_one x,
    Fin.sum_univ_one]

/-- The bubble function vanishes exactly on the hyperplanes spanned by the facets. -/
theorem bubble_eq_zero_iff [NoZeroDivisors k] [NeZero n] {x : P} :
    K.bubble hK x = 0 ↔ ∃ i, x ∈ affineSpan k (range (K.faceOpposite i).points) := by
  cases subsingleton_or_nontrivial k
  · -- Over the zero ring the space is a single point, which lies on every facet.
    have := Module.subsingleton k V
    have := (AddTorsor.subsingleton_iff V P).1 this
    refine iff_of_true (Subsingleton.elim _ _) ⟨0, ?_⟩
    rw [Subsingleton.elim x ((K.faceOpposite 0).points 0)]
    exact mem_affineSpan k (mem_range_self 0)
  simp only [bubble_apply, Finset.prod_eq_zero_iff, K.mem_affineSpan_faceOpposite_iff hK,
    Finset.mem_univ, true_and]

/-- The bubble function vanishes on every closed facet. -/
theorem bubble_eq_zero_of_mem_closedInterior_faceOpposite [PartialOrder k] [NeZero n]
    {i : Fin (n + 1)} {x : P} (hx : x ∈ (K.faceOpposite i).closedInterior) :
    K.bubble hK x = 0 := by
  cases subsingleton_or_nontrivial k
  · exact Subsingleton.elim _ _
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (K.coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite hK hx)

/-- The bubble function takes values in `[0, 1]` on the closed simplex. -/
theorem bubble_mem_Icc [PartialOrder k] [IsOrderedRing k] {x : P} (hx : x ∈ K.closedInterior) :
    K.bubble hK x ∈ Icc (0 : k) 1 := by
  have h0 := (K.mem_closedInterior_iff_coord_nonneg hK).1 hx
  refine ⟨Finset.prod_nonneg fun i _ ↦ h0 i, Finset.prod_le_one₀ (fun i _ ↦ h0 i) fun i _ ↦ ?_⟩
  rw [← (K.affineBasis hK).sum_coord_apply_eq_one x]
  exact Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)

/-- The bubble function is positive on the open simplex. -/
theorem bubble_pos [PartialOrder k] [IsStrictOrderedRing k] {x : P}
    (hx : x ∈ K.interior) : 0 < K.bubble hK x := by
  obtain rfl | hn := eq_or_ne n 0
  · exact zero_lt_one.trans_eq (K.bubble_eq_one hK x).symm
  have : NeZero n := ⟨hn⟩
  exact Finset.prod_pos fun i _ ↦ (K.mem_interior_iff_coord_pos hK).1 hx i

end Algebra

/-- The bubble function of a simplex is the bubble function of the reference simplex in the
reference coordinates. -/
@[simp]
theorem bubble_cellMap {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] {n : ℕ}
    (K : Simplex ℝ P n) (hK : affineSpan ℝ (range K.points) = ⊤) (x : EuclideanSpace ℝ (Fin n)) :
    K.bubble hK (K.cellMap x) =
      (refSimplex n).bubble ((refSimplex n).affineSpan_eq_top finrank_euclideanSpace_fin) x := by
  have hx : (refSimplex n).cellMap x = x := by simp
  conv_rhs => rw [← hx]
  simp only [bubble_apply, cellMap_eq_affineCombination]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [coord_affineBasis_affineCombination _ _ (by simp [Fin.sum_univ_succ]),
    coord_affineBasis_affineCombination _ _ (by simp [Fin.sum_univ_succ])]

section Polynomial

variable {ι : Type*} {n : ℕ} (K : Simplex ℝ (EuclideanSpace ℝ ι) n)
  (hK : affineSpan ℝ (range K.points) = ⊤)

include K hK in
/-- A Euclidean space spanned by a simplex has finitely many coordinates. -/
private theorem finite_of_affineSpan_eq_top : Finite ι := by
  classical
  have := (K.affineBasis hK).finiteDimensional
  exact (PiLp.linearIndependent_single_one (ι := ι) 2 ℝ).finite

/-- The bubble function of an `n`-simplex is a polynomial of degree at most `n + 1`. -/
theorem bubble_mem_polynomialsDegLE : K.bubble hK ∈ polynomialsDegLE ι (n + 1) := by
  have := K.finite_of_affineSpan_eq_top hK
  have h := finset_prod_mem_polynomialsDegLE (Finset.univ : Finset (Fin (n + 1)))
    (d := fun _ ↦ 1) (f := fun i ↦ ⇑((K.affineBasis hK).coord i))
    fun i _ ↦ ((K.affineBasis hK).coord i).coe_mem_polynomialsDegLE
  simpa [funext_iff, bubble_apply, show K.bubble hK = ∏ i, ⇑((K.affineBasis hK).coord i) from
    funext fun x ↦ by rw [bubble_apply, Finset.prod_apply]] using h

/-- The bubble function is continuous. -/
theorem continuous_bubble : Continuous (K.bubble hK) :=
  have := K.finite_of_affineSpan_eq_top hK
  let := Fintype.ofFinite ι
  (contDiff_of_mem_polynomialsDegLE (n := 0) (K.bubble_mem_polynomialsDegLE hK)).continuous

/-- **The bubble function spans the polynomials vanishing on the boundary.** A polynomial of degree
at most `n + 1` vanishing on every closed facet of an `n`-simplex is a multiple of its bubble
function: it vanishes at all Lagrange nodes of degree `n + 1` except the barycentre. -/
theorem exists_eq_smul_bubble [NeZero n] {q : EuclideanSpace ℝ ι → ℝ}
    (hq : q ∈ polynomialsDegLE ι (n + 1))
    (h0 : ∀ i, EqOn q 0 (K.faceOpposite i).closedInterior) : ∃ c : ℝ, q = c • K.bubble hK := by
  have := K.finite_of_affineSpan_eq_top hK
  let β : LatticeIndex n (n + 1) := ⟨fun _ ↦ 1, by simp [Finset.Nat.mem_antidiagonalTuple]⟩
  have hβ : K.bubble hK (K.node (n + 1) β) ≠ 0 := by
    rw [bubble_apply, Finset.prod_ne_zero_iff]
    intro i _
    rw [K.coord_affineBasis_node hK n.succ_pos]
    simp [β, Nat.cast_add_one_ne_zero]
  refine ⟨q (K.node (n + 1) β) / K.bubble hK (K.node (n + 1) β),
    K.eq_of_forall_node_eq hK hq (Submodule.smul_mem _ _ (K.bubble_mem_polynomialsDegLE hK))
      fun α ↦ ?_⟩
  by_cases hα : α = β
  · simp [hα, div_mul_cancel₀ _ hβ]
  -- A multi-index other than `(1, …, 1)` has a zero entry, so its node lies on a facet.
  obtain ⟨i, hi⟩ := LatticeIndex.exists_lt_of_ne hα
  have hmem := (K.node_mem_closedInterior_faceOpposite_iff n.succ_pos α i).2 (Nat.lt_one_iff.1 hi)
  rw [h0 i hmem, Pi.smul_apply, K.bubble_eq_zero_of_mem_closedInterior_faceOpposite hK hmem]
  simp

end Polynomial

section Integral

variable {n : ℕ} (K : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
  (hK : affineSpan ℝ (range K.points) = ⊤)

/-- The bubble function of a cell is integrable on the closed cell. -/
theorem integrableOn_bubble : IntegrableOn (K.bubble hK) K.closedInterior :=
  (K.continuous_bubble hK).continuousOn.integrableOn_compact K.isCompact_closedInterior

/-- The bubble function of a cell has positive integral over the cell. -/
theorem setIntegral_bubble_pos : 0 < ∫ x in K.closedInterior, K.bubble hK x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem K.isClosed_closedInterior.measurableSet).mono fun x hx ↦
      (K.bubble_mem_Icc hK hx).1) (K.integrableOn_bubble hK)]
  have hopen : IsOpen (K.cellOpen : Set (EuclideanSpace ℝ (Fin n))) := K.cellOpen.isOpen
  refine (hopen.measure_pos volume (K.cellOpen_nonempty hK)).trans_le (measure_mono fun x hx ↦ ?_)
  refine ⟨?_, K.cellOpen_subset_closedInterior hx⟩
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have : NeZero n := ⟨hn⟩
  rw [K.coe_cellOpen_eq_interior hK] at hx
  exact (K.bubble_pos hK hx).ne'

/-- The ratio of the integrals of `w` and of the bubble function over a cell does not change under
passage to the reference simplex. -/
private theorem setIntegral_div_setIntegral_bubble (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x in K.closedInterior, w x) / ∫ x in K.closedInterior, K.bubble hK x =
      (∫ x in fullSimplex n, w (K.cellMap x)) / ∫ x in fullSimplex n, (refSimplex n).bubble
        ((refSimplex n).affineSpan_eq_top finrank_euclideanSpace_fin) x := by
  rw [K.setIntegral_closedInterior_eq w, K.setIntegral_closedInterior_eq (K.bubble hK)]
  simp only [bubble_cellMap, smul_eq_mul]
  exact mul_div_mul_left _ _ K.abs_det_cellJacobian_pos.ne'

/-- Hölder's inequality on the reference simplex and the change of variables on a cell bound the
integral of `w ∘ F_K` over the reference simplex by the `Lᵖ` norm of `w` over the cell. -/
private theorem abs_setIntegral_comp_cellMap_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemLp w p (volume.restrict K.closedInterior)) :
    |∫ x in fullSimplex n, w (K.cellMap x)| ≤
      |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det|⁻¹ ^
          (1 / p.toReal) * lpNorm w p (volume.restrict K.closedInterior) *
        (volume (fullSimplex n) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal := by
  have hdiv : volume (fullSimplex n) ≠ ⊤ := (isCompact_fullSimplex n).measure_lt_top.ne
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rcases eq_or_ne p ⊤ with rfl | hp'
    · simp
    · have : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
      simpa using inv_le_one_of_one_le₀ this
  -- On the reference simplex the integral is bounded by the `L¹` norm, hence by the `Lᵖ` norm.
  have hcomp := K.eLpNorm_comp_cellMap w p
  have hcomp' : lpNorm (w ∘ K.cellMap) p (volume.restrict (fullSimplex n)) =
      |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det|⁻¹ ^
        (1 / p.toReal) * lpNorm w p (volume.restrict K.closedInterior) := by
    rw [← toReal_eLpNorm, hcomp, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, toReal_eLpNorm, ENNReal.toReal_div,
      ENNReal.toReal_one]
  have hmem : MemLp (w ∘ K.cellMap) p (volume.restrict (fullSimplex n)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne', hcomp]
    exact (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      ENNReal.ofReal_ne_top) hw.eLpNorm_ne_top).lt_top
  rw [← hcomp']
  refine (norm_integral_le_integral_norm (w ∘ K.cellMap)).trans ?_
  rw [← lpNorm_one_eq_integral_norm hmem.aestronglyMeasurable, ← toReal_eLpNorm,
    ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hmem.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hexp hdiv))
    (by simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hmem.aestronglyMeasurable)

/-- **Scaling of the bubble coefficient.** Let `1 ≤ p ≤ ∞`. For every real `σ` there is `C ≥ 0` such
that for every `n`-simplex `K` of `ℝⁿ` with `h_K ≤ σ ρ_K` and every `w ∈ Lᵖ(K)`, the multiple `c` of
the bubble function with the same integral over `K` as `w` satisfies
`|c| ≤ C h_K ^ (-n/p) ‖w‖_{Lᵖ(K)}`. -/
theorem exists_abs_setIntegral_div_setIntegral_bubble_le [NeZero n] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (σ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
      (hK : affineSpan ℝ (range K.points) = ⊤), K.cellDiam ≤ σ * K.cellInball →
      ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ}, MemLp w p (volume.restrict K.closedInterior) →
        |(∫ x in K.closedInterior, w x) / ∫ x in K.closedInterior, K.bubble hK x| ≤
          C * K.cellDiam ^ (-((n : ℝ) / p.toReal)) *
            lpNorm w p (volume.restrict K.closedInterior) := by
  set β := ∫ x in fullSimplex n, (refSimplex n).bubble
    ((refSimplex n).affineSpan_eq_top finrank_euclideanSpace_fin) x
  have hβ : 0 < β := by
    simpa [β] using (refSimplex n).setIntegral_bubble_pos
      ((refSimplex n).affineSpan_eq_top finrank_euclideanSpace_fin)
  set S := (4 * Metric.diam (fullSimplex n) * |σ|) ^ n
  have hS : 0 ≤ S := by positivity [Metric.diam_nonneg (s := fullSimplex n)]
  set V := (volume (fullSimplex n) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal
  refine ⟨S ^ (1 / p.toReal) * V / β, by positivity, fun K hK hσ w hw ↦ ?_⟩
  have hh := K.cellDiam_pos
  set D := |(K.cellJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det|
  have hD : 0 < D := K.abs_det_cellJacobian_pos
  have hdet : D⁻¹ ^ (1 / p.toReal) ≤
      S ^ (1 / p.toReal) * K.cellDiam ^ (-((n : ℝ) / p.toReal)) := by
    have hle : D⁻¹ ≤ S / K.cellDiam ^ n := by
      have h := K.inv_abs_det_cellJacobian_le hσ
      rwa [← abs_of_pos (K.pos_of_cellDiam_le_mul_cellInball hσ)] at h
    refine (Real.rpow_le_rpow (by positivity) hle (by positivity)).trans_eq ?_
    rw [Real.div_rpow hS (by positivity), Real.rpow_neg hh.le, div_eq_mul_inv,
      ← Real.rpow_natCast, ← Real.rpow_mul hh.le, mul_one_div]
  rw [setIntegral_div_setIntegral_bubble, abs_div, abs_of_pos hβ, div_le_iff₀ hβ]
  calc _ ≤ _ := K.abs_setIntegral_comp_cellMap_le hp hw
    _ ≤ S ^ (1 / p.toReal) * K.cellDiam ^ (-((n : ℝ) / p.toReal)) *
        lpNorm w p (volume.restrict K.closedInterior) * V := by gcongr; exact lpNorm_nonneg
    _ = _ := by field_simp

/-- **Local stability of the moment-matching bubble** on shape-regular cells. Let `1 ≤ p ≤ ∞`. For
every real `σ` there is `C ≥ 0` such that for every `n`-simplex `K` of `ℝⁿ` with `h_K ≤ σ ρ_K`,
every `w ∈ Lᵖ(K)` and the multiple `v` of the bubble function with the same integral over `K` as
`w`, `‖v‖_{Lᵖ(K)} + h_K ‖∇v‖_{Lᵖ(K)} ≤ C ‖w‖_{Lᵖ(K)}`. -/
theorem exists_norm_value_add_mul_norm_gradient_le_of_ae_eq_smul_bubble [NeZero n] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (σ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
      (hK : affineSpan ℝ (range K.points) = ⊤), K.cellDiam ≤ σ * K.cellInball →
      ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ}, MemLp w p (volume.restrict K.closedInterior) →
        ∀ v : W1p volume K.cellOpen p,
          W1p.value v =ᵐ[volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin n)))]
            ((∫ x in K.closedInterior, w x) / ∫ x in K.closedInterior, K.bubble hK x) •
              K.bubble hK →
          ‖W1p.value v‖ + K.cellDiam * ‖W1p.gradient v‖ ≤
            C * lpNorm w p (volume.restrict K.closedInterior) := by
  obtain ⟨C₁, hC₁, hcoeff⟩ :=
    exists_abs_setIntegral_div_setIntegral_bubble_le (n := n) (p := p) Fact.out σ
  obtain ⟨C₂, hC₂, hpoly⟩ :=
    exists_norm_value_add_mul_norm_gradient_le_of_forall_abs_node_le (d := n) (p := p) σ (n + 1)
  refine ⟨C₂ * C₁, by positivity, fun K hK hσ w hw v hv ↦ ?_⟩
  have hh := K.cellDiam_pos
  set c := (∫ x in K.closedInterior, w x) / ∫ x in K.closedInterior, K.bubble hK x
  -- The bubble function is at most `1` at the Lagrange nodes, so the multiple is at most `|c|`.
  have hnode (α) : |(c • K.bubble hK) (K.node (n + 1) α)| ≤ |c| := by
    have h := K.bubble_mem_Icc hK (K.node_mem_closedInterior n.succ_pos α)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h.1]
    exact mul_le_of_le_one_right (abs_nonneg c) h.2
  calc ‖W1p.value v‖ + K.cellDiam * ‖W1p.gradient v‖
      ≤ C₂ * K.cellDiam ^ ((n : ℝ) / p.toReal) * |c| :=
        hpoly K hσ v (Submodule.smul_mem _ c (K.bubble_mem_polynomialsDegLE hK)) hv hnode
    _ ≤ C₂ * K.cellDiam ^ ((n : ℝ) / p.toReal) * (C₁ * K.cellDiam ^ (-((n : ℝ) / p.toReal)) *
          lpNorm w p (volume.restrict K.closedInterior)) := by
        gcongr
        exact hcoeff K hK hσ hw
    _ = C₂ * C₁ * (K.cellDiam ^ ((n : ℝ) / p.toReal) * K.cellDiam ^ (-((n : ℝ) / p.toReal))) *
          lpNorm w p (volume.restrict K.closedInterior) := by ring
    _ = C₂ * C₁ * lpNorm w p (volume.restrict K.closedInterior) := by
        rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero, mul_one]

end Integral

end Affine.Simplex
