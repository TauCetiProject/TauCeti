/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.Morse.Cell.Attachment
public import TauCeti.Geometry.Manifold.Morse.Cell.Map
public import TauCeti.Geometry.Manifold.Morse.Projectivization
public import TauCeti.LinearAlgebra.Complex.Orientation
public import TauCeti.LinearAlgebra.Complex.Realification.Index
public import TauCeti.Topology.CWComplex.Classical.ComplexProjective
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Morse chart of the moment function at a coordinate point of `ℂℙⁿ`

Let `f [z] = (∑ j, j * ‖z j‖ ^ 2) / ∑ j, ‖z j‖ ^ 2` be the moment function with the standard
weights on `ℂℙⁿ = ℙ ℂ (Fin (n + 1) → ℂ)`, whose critical point `[eₘ]` has value `m` and Morse
index `2m`. This file writes down a normal-form Morse chart of `f` at `[eₘ]` explicitly and shows
that the cell it attaches when the critical value `m` is crossed is the standard `2m`-cell of
`ℂℙⁿ`, the image of the characteristic map `TauCeti.ComplexProjectiveSpace.cellMap m` of the CW
structure `TauCeti.ComplexProjectiveSpace.cwComplex`, restricted to a small ellipsoid.

**The chart.** In the affine coordinates `z ∈ ℂⁿ` at `[eₘ]`, write `νⱼ = m.succAbove j` for the
weight of the coordinate `zⱼ`. The radial map `u = z / √(1 + ‖z‖²)` sends `ℂⁿ` onto the open unit
ball, and there `f = m + ∑ j, (νⱼ - m) * ‖uⱼ‖ ^ 2`: multiplying out the denominator,
`(m + ∑ νⱼ ‖zⱼ‖²) / (1 + ‖z‖²) - m = ∑ (νⱼ - m) ‖zⱼ‖² / (1 + ‖z‖²)`. Scaling `uⱼ` by
`√|νⱼ - m|` and reading each coordinate as its real and imaginary parts, in the interleaved order
`(Re u₀, Im u₀, Re u₁, Im u₁, …)`, gives a chart `y ∈ ℝ²ⁿ` with
`f = m - ∑_{r < 2m} yᵣ² + ∑_{r ≥ 2m} yᵣ²`, since `νⱼ < m` exactly for `j < m`
(`TauCeti.projectiveMomentCellChart`,
`TauCeti.projectiveMomentFunction_eq_of_mem_projectiveMomentCellChart_source`). It is a smooth
partial diffeomorphism from the affine open at `m` onto an ellipsoid containing the open unit ball,
as the scalings are at least `1`. It has the form taken by the cell attachment theorems of
`TauCeti/Geometry/Manifold/Morse/Cell/`: values in `ℝ²ⁿ`, the negative coordinates first, and unit
coefficients. Over `ℝ`, `TauCeti.projectiveMomentMorseChart` is the analogous chart in the form of a
`TauCeti.MorseChart`, with the same radial map (`TauCeti.radialChart`, which is real); here the
radial map is Mathlib's `OpenPartialHomeomorph.univUnitBall` on the Euclidean space `ℂⁿ`.

**The cell.** The inverse chart sends `y` to `[u₀ : ⋯ : uₘ₋₁ : √(1 - ‖u‖²) : uₘ : ⋯]`. On the
negative disc, where `yᵣ = 0` for `r ≥ 2m`, the coordinates `uⱼ` with `j ≥ m` vanish and this is
the point `[u₀ : ⋯ : uₘ₋₁ : √(1 - ‖u‖²) : 0 : ⋯ : 0]` over `(u₀, …, uₘ₋₁)` in the closed unit
disc of `ℂᵐ`, exactly the formula of the characteristic map of the standard `2m`-cell
(`TauCeti.ComplexProjectiveSpace.hemispherePoint`). The standard characteristic map
`TauCeti.ComplexProjectiveSpace.cellMap m` is defined on the sup-norm ball of `ℝ²ᵐ`; read through
the radial homeomorphism `(TauCeti.complexEuclideanRealCoords _).unitBallHomeomorph` from the
Euclidean disc of `ℂᵐ` onto that ball, it is this formula. So the Morse characteristic map
`w ↦ ψ⁻¹(√ε • (w, 0))` of the chart, on the unit disc `D^{2m}`, is `cellMap m` composed with
`(TauCeti.complexEuclideanRealCoords _).unitBallHomeomorph`, precomposed with the real-linear map
`TauCeti.projectiveMomentCellScaling ε m`, which sends `w` to
`vⱼ = √(ε / (m - j)) * (w₂ⱼ + w₂ⱼ₊₁ i)` and for `0 ≤ ε` maps the disc onto the ellipsoid
`{v ∈ ℂᵐ | ∑ⱼ (m - j) ‖vⱼ‖² ≤ ε}` of the Euclidean disc
(`TauCeti.morseCellMap_projectiveMomentCellChart`).

Feeding the chart into Milnor's cell attachment theorem
(`TauCeti.exists_sublevel_union_cells_deformation`) shows that, for `0 < ε < 1/2`, the sublevel
`{f ≤ m + ε}` strong deformation retracts onto `{f ≤ m - ε}` together with this piece of the
standard `2m`-cell
(`TauCeti.exists_sublevel_union_projectiveMomentCell_deformation_projectiveMomentFunction`).
This refines the identification of the sublevels with the skeleta
(`TauCeti.exists_sublevel_deformation_projectiveMomentFunction_natCast_complex`): crossing the
critical value `m` attaches, through the Morse chart at `[eₘ]`, a piece of the standard `2m`-cell:
the piece over a small ellipsoid in the Euclidean coordinates of `ℂᵐ`
(`TauCeti.projectiveMomentCell`).

## Main results

* `TauCeti.projectiveMomentCellChart`: the normal-form Morse chart of the moment function at
  `[eₘ]`, with source the affine open at `m`
  (`TauCeti.projectiveMomentCellChart_source`), centre `[eₘ]`
  (`TauCeti.projectiveMomentCellChart_symm_zero`) and target an ellipsoid containing the open unit
  ball (`TauCeti.projectiveMomentCellChart_target`,
  `TauCeti.closedBall_subset_projectiveMomentCellChart_target`), with explicit formulas
  (`TauCeti.projectiveMomentCellChart_apply_two_mul`,
  `TauCeti.projectiveMomentCellChart_symm_apply`).
* `TauCeti.projectiveMomentFunction_eq_of_mem_projectiveMomentCellChart_source`: the normal form
  `f = m - ∑_{r < 2m} yᵣ² + ∑_{r ≥ 2m} yᵣ²` in the chart.
* `TauCeti.morseCellMap_projectiveMomentCellChart`: the Morse cell of the chart is the standard
  `2m`-cell, read through `(TauCeti.complexEuclideanRealCoords _).unitBallHomeomorph`, restricted
  to the ellipsoid `TauCeti.projectiveMomentCellScaling ε m '' D^{2m}` of the Euclidean disc
  (`TauCeti.projectiveMomentCellScaling_image_closedBall`); its image is
  `TauCeti.projectiveMomentCell ε m`.
* `TauCeti.exists_sublevel_union_projectiveMomentCell_deformation_projectiveMomentFunction`:
  Milnor's cell attachment at the level `m`, with the piece `TauCeti.projectiveMomentCell ε m` of
  the standard cell.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2 and the example of `ℂℙⁿ` in §4.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, Example 0.6 (the cell structure of `ℂℙⁿ`).
-/

public section

noncomputable section

open Set Metric Function Projectivization
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace TauCeti

variable {n : ℕ}

/-! ### The real coordinates of the chart -/

/-- The gap `|νⱼ - m|` between the weight `νⱼ = m.succAbove j` of the affine coordinate `j` at
`[eₘ]` and the weight `m` of `[eₘ]`. -/
private def gap (m : Fin (n + 1)) (j : Fin n) : ℝ := |((m.succAbove j : ℕ) : ℝ) - m|

private theorem one_le_gap (m : Fin (n + 1)) (j : Fin n) : 1 ≤ gap m j := by
  have h : (m.succAbove j : ℕ) ≠ m := Fin.val_ne_of_ne (Fin.succAbove_ne m j)
  unfold gap
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have h' : ((m.succAbove j : ℕ) : ℝ) + 1 ≤ (m : ℕ) := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]
    linarith
  · have h' : ((m : ℕ) : ℝ) + 1 ≤ (m.succAbove j : ℕ) := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]
    linarith

private theorem gap_pos (m : Fin (n + 1)) (j : Fin n) : 0 < gap m j :=
  zero_lt_one.trans_le (one_le_gap m j)

private theorem gap_nonneg (m : Fin (n + 1)) (j : Fin n) : 0 ≤ gap m j :=
  (gap_pos m j).le

/-- The weights below `m` are those of the coordinates `j < m`. -/
private theorem sub_eq_sign_mul_gap (m : Fin (n + 1)) (j : Fin n) :
    ((m.succAbove j : ℕ) : ℝ) - m = (if j.val < m.val then -1 else 1) * gap m j := by
  unfold gap
  split_ifs with h
  · have : (m.succAbove j : ℕ) < m := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 h)]
      exact h
    rw [abs_of_neg (sub_neg.2 (by exact_mod_cast this))]
    ring
  · have : (m : ℕ) < m.succAbove j := by
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (not_lt.1 h)), Fin.val_succ]
      omega
    rw [abs_of_pos (sub_pos.2 (by exact_mod_cast this))]
    ring

private theorem gap_of_lt (m : Fin (n + 1)) {j : Fin n} (hj : (j : ℕ) < m) :
    gap m j = (m : ℕ) - (j : ℕ) := by
  have h := sub_eq_sign_mul_gap m j
  rw [ite_eq_left hj, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 hj), Fin.val_castSucc] at h
  linarith

/-- The basis `{eⱼ, i eⱼ}` of `ℂⁿ` over `ℝ`, in the interleaved order, with the vectors of index
`j` divided by `√|νⱼ - m|`. -/
private def realBasis (m : Fin (n + 1)) :
    Module.Basis (Fin (2 * n)) ℝ (EuclideanSpace ℂ (Fin n)) :=
  ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.complexToReal.reindex
    (complexRealIndexEquiv n)).unitsSMul
      fun r ↦ (Units.mk0 √(gap m ((complexRealIndexEquiv n).symm r).1)
        (Real.sqrt_ne_zero'.2 (gap_pos _ _)))⁻¹

/-- The scaled real coordinates `u ↦ (√|νⱼ - m| Re uⱼ, √|νⱼ - m| Im uⱼ)ⱼ` of `ℂⁿ`. -/
private def realCoords (m : Fin (n + 1)) :
    EuclideanSpace ℂ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  ((realBasis m).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (2 * n) → ℝ)).symm).toContinuousLinearEquiv

private theorem realCoords_apply (m : Fin (n + 1)) (u : EuclideanSpace ℂ (Fin n)) (j : Fin n)
    (a : Fin 2) :
    realCoords m u (complexRealIndexEquiv n (j, a)) =
      √(gap m j) * Complex.basisOneI.repr (u j) a := by
  simp [realCoords, realBasis, Module.Basis.repr_unitsSMul]

/-- The two real coordinates of index `j` have squares summing to `|νⱼ - m| * ‖uⱼ‖ ^ 2`. -/
private theorem sum_realCoords_sq (m : Fin (n + 1)) (u : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    ∑ a : Fin 2, realCoords m u (complexRealIndexEquiv n (j, a)) ^ 2 = gap m j * ‖u j‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Fin.sum_univ_two, realCoords_apply, Complex.coe_basisOneI_repr, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_pow, Real.sq_sqrt (gap_nonneg m j)]
  ring

/-- The signed sum of squares of the real coordinates is the weighted sum
`∑ j, (νⱼ - m) * ‖uⱼ‖ ^ 2`. -/
private theorem sum_sign_mul_realCoords_sq (m : Fin (n + 1)) (u : EuclideanSpace ℂ (Fin n)) :
    ∑ r : Fin (2 * n), (if r.val < 2 * m then -1 else 1) * realCoords m u r ^ 2 =
      ∑ j, (((m.succAbove j : ℕ) : ℝ) - m) * ‖u j‖ ^ 2 := by
  rw [← (complexRealIndexEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff (a : Fin 2) : (complexRealIndexEquiv n (j, a) : ℕ) < 2 * m ↔ (j : ℕ) < m := by
    rw [complexRealIndexEquiv_apply_val]
    omega
  simp only [hiff]
  rw [← Finset.mul_sum, sum_realCoords_sq, sub_eq_sign_mul_gap, mul_assoc]

private theorem norm_sq_realCoords (m : Fin (n + 1)) (u : EuclideanSpace ℂ (Fin n)) :
    ‖realCoords m u‖ ^ 2 = ∑ j, gap m j * ‖u j‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← (complexRealIndexEquiv n).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ sum_realCoords_sq m u j

private theorem realCoords_symm_apply (m : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (2 * n))) :
    (realCoords m).symm y = WithLp.toLp 2 fun j ↦
      ((y (complexRealIndexEquiv n (j, 0)) + y (complexRealIndexEquiv n (j, 1)) * Complex.I) /
        √(gap m j) : ℂ) := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  ext r
  obtain ⟨⟨j, a⟩, rfl⟩ := (complexRealIndexEquiv n).surjective r
  have hg : √(gap m j) ≠ 0 := Real.sqrt_ne_zero'.2 (gap_pos _ _)
  rw [realCoords_apply]
  fin_cases a <;> simp [Complex.coe_basisOneI_repr, Complex.div_ofReal_re, Complex.div_ofReal_im,
    mul_div_cancel₀ _ hg]

private theorem norm_sq_realCoords_symm (m : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖(realCoords m).symm y‖ ^ 2 =
      ∑ j, (y (complexRealIndexEquiv n (j, 0)) ^ 2 + y (complexRealIndexEquiv n (j, 1)) ^ 2) /
        gap m j := by
  rw [realCoords_symm_apply, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.toLp_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt (gap_nonneg m j), Complex.sq_norm,
    Complex.normSq_add_mul_I]

/-- The scalings are at least `1`, so the real coordinates do not decrease norms. -/
private theorem norm_le_norm_realCoords (m : Fin (n + 1)) (u : EuclideanSpace ℂ (Fin n)) :
    ‖u‖ ≤ ‖realCoords m u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_realCoords, EuclideanSpace.norm_sq_eq]
  gcongr with j
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_gap m j)

/-! ### The chart -/

/-- The chart in the affine coordinates `z` at `[eₘ]`: the radial map
`z ↦ z / √(1 + ‖z‖²)` onto the unit ball of `ℂⁿ` (`OpenPartialHomeomorph.univUnitBall`),
followed by the scaled real coordinates. -/
private def coordChart (m : Fin (n + 1)) :
    OpenPartialHomeomorph (Fin n → ℂ) (EuclideanSpace ℝ (Fin (2 * n))) :=
  ((EuclideanSpace.equiv (Fin n) ℂ).symm.toHomeomorph.transOpenPartialHomeomorph
    OpenPartialHomeomorph.univUnitBall).transHomeomorph (realCoords m).toHomeomorph

private theorem coordChart_apply (m : Fin (n + 1)) (z : Fin n → ℂ) :
    coordChart m z = realCoords m ((√(1 + ‖WithLp.toLp 2 z‖ ^ 2))⁻¹ • WithLp.toLp 2 z) := by
  simp [coordChart, OpenPartialHomeomorph.univUnitBall_apply]

private theorem coordChart_symm_apply (m : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (2 * n))) :
    (coordChart m).symm y =
      WithLp.ofLp ((√(1 - ‖(realCoords m).symm y‖ ^ 2))⁻¹ • (realCoords m).symm y) := by
  simp [coordChart, OpenPartialHomeomorph.univUnitBall_symm_apply,
    PiLp.coe_continuousLinearEquiv]

private theorem coordChart_source (m : Fin (n + 1)) : (coordChart m).source = univ := by
  simp [coordChart, OpenPartialHomeomorph.univUnitBall_source]

private theorem coordChart_target (m : Fin (n + 1)) :
    (coordChart m).target = (realCoords m).symm ⁻¹' ball 0 1 := by
  simp [coordChart, OpenPartialHomeomorph.univUnitBall_target]

private theorem coe_coordChart (m : Fin (n + 1)) :
    ⇑(coordChart m) = realCoords m ∘ OpenPartialHomeomorph.univUnitBall ∘
      (EuclideanSpace.equiv (Fin n) ℂ).symm := by
  ext z : 1
  simp [coordChart]

private theorem coe_coordChart_symm (m : Fin (n + 1)) :
    ⇑(coordChart m).symm = EuclideanSpace.equiv (Fin n) ℂ ∘
      OpenPartialHomeomorph.univUnitBall.symm ∘ (realCoords m).symm := by
  ext y : 1
  simp [coordChart]

private theorem contDiff_coordChart (m : Fin (n + 1)) : ContDiff ℝ ∞ (coordChart m) := by
  rw [coe_coordChart]
  exact (realCoords m).contDiff.comp (OpenPartialHomeomorph.contDiff_univUnitBall.comp
    ((EuclideanSpace.equiv (Fin n) ℂ).symm.contDiff.restrict_scalars ℝ))

private theorem contDiffOn_coordChart_symm (m : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (coordChart m).symm (coordChart m).target := by
  rw [coe_coordChart_symm, coordChart_target]
  exact ((EuclideanSpace.equiv (Fin n) ℂ).contDiff.restrict_scalars ℝ).comp_contDiffOn
    (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp
      (realCoords m).symm.contDiff.contDiffOn fun _ h ↦ h)

/-- **The Morse chart of the moment function at `[eₘ]`.** On `ℂℙⁿ = ℙ ℂ (Fin (n + 1) → ℂ)`, the
smooth chart centred at the coordinate point `[eₘ]` in which the moment function with the standard
weights has the normal form `m - ∑_{r < 2m} yᵣ² + ∑_{r ≥ 2m} yᵣ²`
(`TauCeti.projectiveMomentFunction_eq_of_mem_projectiveMomentCellChart_source`). In the affine
coordinates `z` at `[eₘ]` it is `z ↦ u = z / √(1 + ‖z‖²)` followed by the real coordinates
`y₂ⱼ = √|νⱼ - m| Re uⱼ`, `y₂ⱼ₊₁ = √|νⱼ - m| Im uⱼ`, where `νⱼ = m.succAbove j` is the weight of
`zⱼ`. Its source is the affine open at `m` and its target an ellipsoid containing the open unit
ball. -/
def projectiveMomentCellChart (m : Fin (n + 1)) :
    PartialDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n)))
      (ℙ ℂ (Fin (n + 1) → ℂ)) (EuclideanSpace ℝ (Fin (2 * n))) ∞ :=
  ((affineOpenPartialHomeomorph m).trans (coordChart m)).toPartialDiffeomorphOfContMDiffOn
    ((contDiff_coordChart m).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas (affineOpenPartialHomeomorph_mem_maximalAtlas
        (I := 𝓘(ℝ, Fin n → ℂ)) m)).mono inter_subset_left))
    ((contMDiffOn_symm_of_mem_maximalAtlas (affineOpenPartialHomeomorph_mem_maximalAtlas
        (I := 𝓘(ℝ, Fin n → ℂ)) m)).comp
      ((contDiffOn_coordChart_symm m).contMDiffOn.mono inter_subset_left)
      fun _ _ ↦ by simp)

private theorem projectiveMomentCellChart_toPartialEquiv (m : Fin (n + 1)) :
    (projectiveMomentCellChart m).toPartialEquiv =
      ((affineOpenPartialHomeomorph m).trans (coordChart m)).toPartialEquiv :=
  OpenPartialHomeomorph.toPartialDiffeomorphOfContMDiffOn_toPartialEquiv _ _ _

private theorem projectiveMomentCellChart_apply_coordChart (m : Fin (n + 1))
    (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    projectiveMomentCellChart m x = coordChart m (affineChart m x) := by
  rw [projectiveMomentCellChart_toPartialEquiv]
  simp

private theorem projectiveMomentCellChart_symm_apply_coordChart (m : Fin (n + 1))
    (y : EuclideanSpace ℝ (Fin (2 * n))) :
    (projectiveMomentCellChart m).toOpenPartialHomeomorph.symm y =
      (affineChart m).symm ((coordChart m).symm y) := by
  rw [PartialDiffeomorph.coe_toOpenPartialHomeomorph_symm, PartialDiffeomorph.symm_toPartialEquiv,
    projectiveMomentCellChart_toPartialEquiv]
  simp

/-- The source of the Morse chart at `[eₘ]` is the affine open at `m`. -/
@[simp]
theorem projectiveMomentCellChart_source (m : Fin (n + 1)) :
    (projectiveMomentCellChart m).source = affineOpen m := by
  rw [projectiveMomentCellChart_toPartialEquiv]
  simp [coordChart_source]

/-- The Morse chart at `[eₘ]` is centred at `[eₘ]`. -/
theorem projectiveMomentCellChart_symm_zero (m : Fin (n + 1)) :
    (projectiveMomentCellChart m).symm 0 = mk ℂ (Pi.single m 1) (by simp) := by
  rw [← PartialDiffeomorph.coe_toOpenPartialHomeomorph_symm,
    projectiveMomentCellChart_symm_apply_coordChart, coordChart_symm_apply, map_zero, smul_zero,
    WithLp.ofLp_zero, affineChart_symm_zero]

/-- The real coordinates of the Morse chart at `[eₘ]`, in the affine coordinates `z` at `[eₘ]`:
the coordinate `(j, a)` is `√|νⱼ - m|` times the `a`-th real coordinate of `zⱼ`, divided by
`√(1 + ‖z‖²)`. -/
private theorem projectiveMomentCellChart_apply_complexRealIndexEquiv (m : Fin (n + 1))
    (x : ℙ ℂ (Fin (n + 1) → ℂ)) (j : Fin n) (a : Fin 2) :
    projectiveMomentCellChart m x (complexRealIndexEquiv n (j, a)) =
      √|((m.succAbove j : ℕ) : ℝ) - m| * Complex.basisOneI.repr (affineChart m x j) a /
        √(1 + ∑ k, ‖affineChart m x k‖ ^ 2) := by
  rw [projectiveMomentCellChart_apply_coordChart, coordChart_apply, realCoords_apply,
    PiLp.smul_apply, PiLp.toLp_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
    EuclideanSpace.norm_sq_eq]
  simp only [gap]
  ring

/-- The even real coordinates of the Morse chart at `[eₘ]`: in the affine coordinates `z` at `[eₘ]`,
`y₂ⱼ = √|νⱼ - m| Re zⱼ / √(1 + ‖z‖²)`. -/
theorem projectiveMomentCellChart_apply_two_mul (m : Fin (n + 1)) (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (j : Fin n) :
    projectiveMomentCellChart m x ⟨2 * j, by omega⟩ =
      √|((m.succAbove j : ℕ) : ℝ) - m| * (affineChart m x j).re /
        √(1 + ∑ k, ‖affineChart m x k‖ ^ 2) := by
  rw [← complexRealIndexEquiv_apply_zero, projectiveMomentCellChart_apply_complexRealIndexEquiv,
    Complex.coe_basisOneI_repr, Matrix.cons_val_zero]

/-- The odd real coordinates of the Morse chart at `[eₘ]`: in the affine coordinates `z` at `[eₘ]`,
`y₂ⱼ₊₁ = √|νⱼ - m| Im zⱼ / √(1 + ‖z‖²)`. -/
theorem projectiveMomentCellChart_apply_two_mul_add_one (m : Fin (n + 1))
    (x : ℙ ℂ (Fin (n + 1) → ℂ)) (j : Fin n) :
    projectiveMomentCellChart m x ⟨2 * j + 1, by omega⟩ =
      √|((m.succAbove j : ℕ) : ℝ) - m| * (affineChart m x j).im /
        √(1 + ∑ k, ‖affineChart m x k‖ ^ 2) := by
  rw [← complexRealIndexEquiv_apply_one, projectiveMomentCellChart_apply_complexRealIndexEquiv,
    Complex.coe_basisOneI_repr, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- The inverse of the Morse chart at `[eₘ]`: it sends `y` to the point with affine coordinates
`(√(1 - ‖u‖²))⁻¹ • u` at `[eₘ]`, where `uⱼ = (y₂ⱼ + y₂ⱼ₊₁ i) / √|νⱼ - m|`, so that
`‖u‖² = ∑ⱼ (y₂ⱼ² + y₂ⱼ₊₁²) / |νⱼ - m|`. -/
theorem projectiveMomentCellChart_symm_apply (m : Fin (n + 1))
    (y : EuclideanSpace ℝ (Fin (2 * n))) :
    (projectiveMomentCellChart m).symm y = (affineChart m).symm
      ((√(1 - ∑ j : Fin n, (y ⟨2 * j, by omega⟩ ^ 2 + y ⟨2 * j + 1, by omega⟩ ^ 2) /
          |((m.succAbove j : ℕ) : ℝ) - m|))⁻¹ •
        fun j : Fin n ↦ (y ⟨2 * j, by omega⟩ + y ⟨2 * j + 1, by omega⟩ * Complex.I) /
          √|((m.succAbove j : ℕ) : ℝ) - m|) := by
  rw [← PartialDiffeomorph.coe_toOpenPartialHomeomorph_symm,
    projectiveMomentCellChart_symm_apply_coordChart, coordChart_symm_apply,
    norm_sq_realCoords_symm, realCoords_symm_apply]
  simp only [complexRealIndexEquiv_apply_zero, complexRealIndexEquiv_apply_one, gap,
    WithLp.ofLp_smul]

/-- The target of the Morse chart at `[eₘ]` is the open ellipsoid
`{y | ∑ⱼ (y₂ⱼ² + y₂ⱼ₊₁²) / |νⱼ - m| < 1}`. -/
theorem projectiveMomentCellChart_target (m : Fin (n + 1)) :
    (projectiveMomentCellChart m).target = {y | ∑ j : Fin n,
      (y ⟨2 * j, by omega⟩ ^ 2 + y ⟨2 * j + 1, by omega⟩ ^ 2) /
        |((m.succAbove j : ℕ) : ℝ) - m| < 1} := by
  ext y
  rw [projectiveMomentCellChart_toPartialEquiv]
  simp only [OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.trans_target,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, mem_inter_iff, mem_preimage]
  rw [coordChart_target, mem_preimage, mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _),
    norm_sq_realCoords_symm]
  simp [complexRealIndexEquiv_apply_zero, complexRealIndexEquiv_apply_one, gap]

/-- The target of the Morse chart at `[eₘ]` contains every closed ball of radius less than `1`. -/
theorem closedBall_subset_projectiveMomentCellChart_target (m : Fin (n + 1)) {r : ℝ}
    (hr : r < 1) : closedBall 0 r ⊆ (projectiveMomentCellChart m).target := fun y hy ↦ by
  rw [projectiveMomentCellChart_toPartialEquiv]
  refine ⟨?_, by simp⟩
  rw [coordChart_target, mem_preimage, mem_ball_zero_iff]
  have h := norm_le_norm_realCoords m ((realCoords m).symm y)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.trans_lt ((mem_closedBall_zero_iff.1 hy).trans_lt hr)

/-- For `ε < 1`, the part of the closed ball of radius `√ε` cut out by any set lies in the target
of the Morse chart at `[eₘ]`: the containment that the Morse cell of this chart needs. -/
theorem closedBall_sqrt_inter_subset_projectiveMomentCellChart_target (m : Fin (n + 1)) {ε : ℝ}
    (hε₁ : ε < 1) {s : Set (EuclideanSpace ℝ (Fin (2 * n)))} :
    closedBall 0 √ε ∩ s ⊆ (projectiveMomentCellChart m).target :=
  inter_subset_left.trans (closedBall_subset_projectiveMomentCellChart_target m
    ((Real.sqrt_lt' one_pos).2 (by rwa [one_pow])))

/-- **The normal form at `[eₘ]`.** In the Morse chart at `[eₘ]`, the moment function with the
standard weights is `m - ∑_{r < 2m} yᵣ² + ∑_{r ≥ 2m} yᵣ²`, the normal form of index `2m` at the
value `m`. -/
theorem projectiveMomentFunction_eq_of_mem_projectiveMomentCellChart_source (m : Fin (n + 1))
    {x : ℙ ℂ (Fin (n + 1) → ℂ)} (hx : x ∈ (projectiveMomentCellChart m).source) :
    projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) x = (m : ℕ) + ∑ r : Fin (2 * n),
      (if r.val < 2 * m then -1 else 1) * projectiveMomentCellChart m x r ^ 2 := by
  rw [projectiveMomentCellChart_source] at hx
  obtain ⟨z, rfl⟩ : ∃ z, (affineChart m).symm z = x :=
    ⟨affineChart m x, (affineChart m).left_inv (by simpa using hx)⟩
  rw [projectiveMomentCellChart_apply_coordChart,
    (affineChart m).right_inv (by simp : z ∈ (affineChart m).target), coordChart_apply,
    sum_sign_mul_realCoords_sq, ← comp_apply (f := projectiveMomentFunction ℂ _),
    projectiveMomentFunction_comp_affineChart_symm, ProjectiveMomentChart.model_apply]
  have hS : ‖WithLp.toLp 2 z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  have hpos : 0 < 1 + ∑ j, ‖z j‖ ^ 2 := by positivity
  simp only [PiLp.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hS,
    Real.sq_sqrt hpos.le, comp_apply]
  simp_rw [mul_left_comm _ (1 + ∑ j, ‖z j‖ ^ 2)⁻¹, ← Finset.mul_sum, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp
  ring

/-! ### The cell of the chart -/

/-- The `ℝ`-linear map `ℝ²ᵐ → ℂᵐ`, `w ↦ (√(ε / (m - j)) (w₂ⱼ + w₂ⱼ₊₁ i))ⱼ`, which for `0 ≤ ε`
carries the unit disc `D^{2m}` onto the ellipsoid `{v | ∑ⱼ (m - j) ‖vⱼ‖² ≤ ε}`
(`TauCeti.projectiveMomentCellScaling_image_closedBall`). For `ε < 1`, on `D^{2m}`, the
characteristic map `TauCeti.ComplexProjectiveSpace.cellMap m` of the standard `2m`-cell of `ℂℙⁿ`,
read through `(TauCeti.complexEuclideanRealCoords _).unitBallHomeomorph` and
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`, precomposed with this map gives the
Morse characteristic map of `TauCeti.projectiveMomentCellChart m`
(`TauCeti.morseCellMap_projectiveMomentCellChart`). -/
def projectiveMomentCellScaling (ε : ℝ) (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 * m)) →L[ℝ] EuclideanSpace ℂ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun w := WithLp.toLp 2 fun j ↦ (√(ε / (m - j)) : ℂ) *
        (w ⟨2 * j, by omega⟩ + w ⟨2 * j + 1, by omega⟩ * Complex.I)
      map_add' v w := by
        ext j
        simp only [PiLp.add_apply, Complex.ofReal_add]
        ring
      map_smul' c w := by
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Complex.real_smul]
        ring }

@[simp]
theorem projectiveMomentCellScaling_apply (ε : ℝ) (m : ℕ) (w : EuclideanSpace ℝ (Fin (2 * m)))
    (j : Fin m) :
    projectiveMomentCellScaling ε m w j =
      (√(ε / (m - j)) : ℂ) * (w ⟨2 * j, by omega⟩ + w ⟨2 * j + 1, by omega⟩ * Complex.I) :=
  (rfl)

/-- The weights `m - j` of the ellipsoid, for `j < m`, are at least `1`. -/
private theorem one_le_natCast_sub_natCast {m j : ℕ} (hj : j < m) : (1 : ℝ) ≤ m - j :=
  le_sub_iff_add_le'.2 (by exact_mod_cast hj)

private theorem natCast_sub_natCast_pos {m j : ℕ} (hj : j < m) : (0 : ℝ) < m - j :=
  zero_lt_one.trans_le (one_le_natCast_sub_natCast hj)

/-- The weights `m - j ≥ 1` of the ellipsoid do not decrease square norms. -/
private theorem norm_sq_le_sum_mul_norm_sq {m : ℕ} (v : EuclideanSpace ℂ (Fin m)) :
    ‖v‖ ^ 2 ≤ ∑ j : Fin m, ((m : ℝ) - j) * ‖v j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun j _ ↦ le_mul_of_one_le_left (sq_nonneg _)
    (one_le_natCast_sub_natCast j.isLt)

/-- The scaling multiplies the weighted square norm `∑ⱼ (m - j) ‖vⱼ‖²` of its image by `ε`. -/
theorem sum_mul_norm_sq_projectiveMomentCellScaling {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ)
    (w : EuclideanSpace ℝ (Fin (2 * m))) :
    ∑ j : Fin m, ((m : ℝ) - j) * ‖projectiveMomentCellScaling ε m w j‖ ^ 2 = ε * ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← (complexRealIndexEquiv m).sum_comp, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpos : (0 : ℝ) < m - j := natCast_sub_natCast_pos j.isLt
  rw [projectiveMomentCellScaling_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (div_nonneg hε hpos.le),
    Complex.sq_norm, Complex.normSq_add_mul_I, Fin.sum_univ_two, complexRealIndexEquiv_apply_zero,
    complexRealIndexEquiv_apply_one]
  field_simp

/-- For `ε < 1`, the scaling carries the closed unit disc into the open unit disc of `ℂᵐ`. -/
theorem norm_projectiveMomentCellScaling_lt_one {ε : ℝ} (hε : ε < 1) (m : ℕ)
    {w : EuclideanSpace ℝ (Fin (2 * m))} (hw : ‖w‖ ≤ 1) :
    ‖projectiveMomentCellScaling ε m w‖ < 1 := by
  rcases lt_or_ge ε 0 with hε0 | hε0
  · have h : projectiveMomentCellScaling ε m w = 0 := by
      ext j
      have hpos : (0 : ℝ) < m - j := natCast_sub_natCast_pos j.isLt
      simp [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hε0.le hpos.le)]
    simp [h]
  refine (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_
  calc ‖projectiveMomentCellScaling ε m w‖ ^ 2
      ≤ ∑ j : Fin m, ((m : ℝ) - j) * ‖projectiveMomentCellScaling ε m w j‖ ^ 2 :=
      norm_sq_le_sum_mul_norm_sq _
    _ = ε * ‖w‖ ^ 2 := sum_mul_norm_sq_projectiveMomentCellScaling hε0 m w
    _ ≤ ε * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hw
    _ < 1 := by linarith

/-- For `0 ≤ ε`, the scaling carries the closed unit disc `D^{2m}` onto the ellipsoid
`{v | ∑ⱼ (m - j) ‖vⱼ‖² ≤ ε}` of `ℂᵐ`. -/
theorem projectiveMomentCellScaling_image_closedBall {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) :
    projectiveMomentCellScaling ε m '' closedBall 0 1 =
      {v | ∑ j : Fin m, ((m : ℝ) - j) * ‖v j‖ ^ 2 ≤ ε} := by
  ext v
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ofPred_eq, sum_mul_norm_sq_projectiveMomentCellScaling hε]
    exact mul_le_of_le_one_right hε (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hw))
  rw [mem_ofPred_eq] at hv
  rcases hε.eq_or_lt with rfl | hε0
  · -- For `ε = 0` the ellipsoid is the origin.
    refine ⟨0, by simp, ?_⟩
    rw [map_zero, eq_comm, ← norm_eq_zero]
    exact (pow_eq_zero_iff two_ne_zero).1
      (le_antisymm ((norm_sq_le_sum_mul_norm_sq v).trans hv) (sq_nonneg _))
  -- The preimage: undo the scalings coordinatewise, reading `vⱼ` as its real and imaginary parts.
  let w : EuclideanSpace ℝ (Fin (2 * m)) := WithLp.toLp 2 fun r ↦
    √((m - ((complexRealIndexEquiv m).symm r).1) / ε) *
      Complex.basisOneI.repr (v ((complexRealIndexEquiv m).symm r).1)
        ((complexRealIndexEquiv m).symm r).2
  have hw : projectiveMomentCellScaling ε m w = v := by
    ext j
    have hpos : (0 : ℝ) < m - j := natCast_sub_natCast_pos j.isLt
    have hsq : √(ε / (m - j)) * √((m - j) / ε) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hε hpos.le),
        show ε / ((m : ℝ) - j) * (((m : ℝ) - j) / ε) = 1 by field_simp, Real.sqrt_one]
    rw [projectiveMomentCellScaling_apply, ← complexRealIndexEquiv_apply_zero,
      ← complexRealIndexEquiv_apply_one]
    apply Complex.ext <;>
      simp [w, Complex.coe_basisOneI_repr, ← mul_assoc, hsq, -Real.sqrt_div, -Real.sqrt_div']
  refine ⟨w, ?_, hw⟩
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _)]
  have h := sum_mul_norm_sq_projectiveMomentCellScaling hε m w
  rw [hw] at h
  exact (mul_le_iff_le_one_right hε0).1 (h ▸ hv)

/-- On the negative disc, the real coordinates are those of the vector
`TauCeti.projectiveMomentCellScaling ε m w` of `ℂᵐ`, extended by zero. -/
private theorem realCoords_symm_smul_piLpExtendByZero (m : Fin (n + 1)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin (2 * m))) :
    (realCoords m).symm (√ε • LinearIsometry.piLpExtendByZero 2 ℝ ℝ
        (Fin.castLEEmb (Nat.mul_le_mul_left 2 m.is_le)) w) =
      LinearIsometry.piLpExtendByZero 2 ℝ ℂ (Fin.castLEEmb m.is_le)
        (projectiveMomentCellScaling ε m w) := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  ext r
  obtain ⟨⟨j, a⟩, rfl⟩ := (complexRealIndexEquiv n).surjective r
  rw [realCoords_apply, PiLp.smul_apply, LinearIsometry.piLpExtendByZero_castLEEmb_apply,
    LinearIsometry.piLpExtendByZero_castLEEmb_apply, complexRealIndexEquiv_apply_val]
  by_cases hj : (j : ℕ) < m
  · have hja : 2 * (j : ℕ) + a < 2 * m := by omega
    rw [dite_eq_left hj, dite_eq_left hja, gap_of_lt m hj]
    have hpos : (0 : ℝ) < (m : ℕ) - (j : ℕ) := natCast_sub_natCast_pos hj
    have hsq : √(((m : ℕ) : ℝ) - (j : ℕ)) * √(ε / (((m : ℕ) : ℝ) - (j : ℕ))) = √ε := by
      rw [← Real.sqrt_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
    simp only [projectiveMomentCellScaling_apply, Complex.coe_basisOneI_repr]
    fin_cases a <;> simp [← mul_assoc, hsq, add_comm, -Real.sqrt_div, -Real.sqrt_div']
  · have hja : ¬ 2 * (j : ℕ) + a < 2 * m := by omega
    rw [dite_eq_right hj, dite_eq_right hja]
    simp

/-- **The Morse cell at `[eₘ]` is the standard `2m`-cell restricted to an ellipsoid.** For
`ε < 1`, the Morse characteristic map `w ↦ ψ⁻¹(√ε • (w, 0))` of the chart
`ψ = TauCeti.projectiveMomentCellChart m`, on the unit disc `D^{2m}`, is the characteristic map
`TauCeti.ComplexProjectiveSpace.cellMap m` of the standard `2m`-cell of `ℂℙⁿ`, read in
`ℙ ℂ (Fin (n + 1) → ℂ)`, precomposed with the real-linear map
`TauCeti.projectiveMomentCellScaling ε m` onto an ellipsoid of the Euclidean disc of `ℂᵐ`. The
radial homeomorphism `(TauCeti.complexEuclideanRealCoords _).unitBallHomeomorph` carries this disc
onto the sup-norm ball on which `cellMap` is defined. -/
theorem morseCellMap_projectiveMomentCellChart (m : Fin (n + 1)) {ε : ℝ} (hε : ε < 1)
    {w : EuclideanSpace ℝ (Fin (2 * m))} (hw : ‖w‖ ≤ 1) :
    (projectiveMomentCellChart m).toOpenPartialHomeomorph.morseCellMap
        (Nat.mul_le_mul_left 2 m.is_le) ε w =
      ComplexProjectiveSpace.homeomorphProjectivization n (ComplexProjectiveSpace.cellMap m rfl
        ((complexEuclideanRealCoords rfl).unitBallHomeomorph
          (projectiveMomentCellScaling ε m w))) := by
  set v := projectiveMomentCellScaling ε m w
  set u := LinearIsometry.piLpExtendByZero 2 ℝ ℂ (Fin.castLEEmb m.is_le) v
  have hu : (realCoords m).symm (√ε • LinearIsometry.piLpExtendByZero 2 ℝ ℝ
      (Fin.castLEEmb (Nat.mul_le_mul_left 2 m.is_le)) w) = u :=
    realCoords_symm_smul_piLpExtendByZero m ε w
  have hnorm : ‖u‖ = ‖v‖ := LinearIsometry.norm_map _ _
  have hv : ‖v‖ < 1 := norm_projectiveMomentCellScaling_lt_one hε m hw
  have hs : 0 < √(1 - ‖v‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])
  have hx : (complexEuclideanRealCoords (rfl : 2 * (m : ℕ) = 2 * m)).unitBallHomeomorph v ∈
      closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, ContinuousLinearEquiv.norm_unitBallHomeomorph_le_one_iff]
    exact hv.le
  rw [OpenPartialHomeomorph.morseCellMap_def, ComplexProjectiveSpace.cellMap_apply _ _ hx,
    ComplexProjectiveSpace.homeomorphProjectivization_mk,
    projectiveMomentCellChart_symm_apply_coordChart, coordChart_symm_apply, hu,
    affineChart_symm_apply, mk_eq_mk_iff']
  -- Both sides are lines; the homogeneous coordinates differ by the factor `(√(1 - ‖u‖²))⁻¹`.
  refine ⟨((√(1 - ‖u‖ ^ 2))⁻¹ : ℝ), funext fun i ↦ ?_⟩
  simp only [Homeomorph.symm_apply_apply]
  rcases Fin.eq_self_or_eq_succAbove m i with rfl | ⟨j, rfl⟩
  · rw [Fin.insertNth_apply_same, Pi.smul_apply,
      ComplexProjectiveSpace.hemispherePoint_apply_of_eq _ rfl, hnorm, smul_eq_mul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one]
  · have key : ComplexProjectiveSpace.hemispherePoint n v (m.succAbove j) = u j := by
      rw [LinearIsometry.piLpExtendByZero_castLEEmb_apply]
      by_cases hj : (j : ℕ) < m
      · rw [dite_eq_left hj, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 hj),
          ComplexProjectiveSpace.hemispherePoint_apply_of_lt _ (by simpa using hj)]
        simp
      · rw [dite_eq_right hj, Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (not_lt.1 hj)),
          ComplexProjectiveSpace.hemispherePoint_apply_of_gt _ (by simp; omega)]
    rw [Fin.insertNth_apply_succAbove, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, key,
      Complex.coe_smul]

/-- The piece of the standard `2m`-cell of `ℂℙⁿ` attached by the Morse chart at `[eₘ]` when the
critical value `m` of the moment function is crossed: the image of the unit disc `D^{2m}` under
the characteristic map `TauCeti.ComplexProjectiveSpace.cellMap m`, read in
`ℙ ℂ (Fin (n + 1) → ℂ)`, precomposed with the radial homeomorphism
`(TauCeti.complexEuclideanRealCoords _).unitBallHomeomorph` from the Euclidean disc of `ℂᵐ` onto
the sup-norm ball and with `TauCeti.projectiveMomentCellScaling ε m`
(`TauCeti.projectiveMomentCell_eq_image`). So for `0 ≤ ε` it is the piece of the cell over the
ellipsoid `{v | ∑ⱼ (m - j) ‖vⱼ‖² ≤ ε}` in the Euclidean coordinates of `ℂᵐ`, that is, over the
radial image of that ellipsoid in the coordinates of `cellMap m`. For `ε < 0` the scaling is zero
and it is the single point `[eₘ]`. For `0 < ε < 1` it is the image of the Morse
characteristic map of `TauCeti.projectiveMomentCellChart m`
(`TauCeti.morseCellMap_projectiveMomentCellChart`). -/
def projectiveMomentCell (ε : ℝ) (m : Fin (n + 1)) : Set (ℙ ℂ (Fin (n + 1) → ℂ)) :=
  (fun w ↦ ComplexProjectiveSpace.homeomorphProjectivization n
    (ComplexProjectiveSpace.cellMap m rfl ((complexEuclideanRealCoords rfl).unitBallHomeomorph
      (projectiveMomentCellScaling ε m w)))) '' closedBall 0 1

/-- The piece `TauCeti.projectiveMomentCell ε m` of the standard `2m`-cell, unfolded. -/
theorem projectiveMomentCell_eq_image (ε : ℝ) (m : Fin (n + 1)) :
    projectiveMomentCell ε m =
      (fun w ↦ ComplexProjectiveSpace.homeomorphProjectivization n
        (ComplexProjectiveSpace.cellMap m rfl ((complexEuclideanRealCoords rfl).unitBallHomeomorph
          (projectiveMomentCellScaling ε m w)))) '' closedBall 0 1 :=
  (rfl)

/-! ### Milnor's cell attachment at the level `m` -/

/-- For `2ε < 1`, every critical point of the moment function in the band `f⁻¹[m - ε, m + ε]` lies
in the source of the Morse chart at `[eₘ]` (in fact it is `[eₘ]`). -/
theorem criticalPoints_inter_preimage_Icc_subset_projectiveMomentCellChart_source
    (m : Fin (n + 1)) {ε : ℝ} (hε : 2 * ε < 1) :
    criticalPoints 𝓘(ℝ, Fin n → ℂ) (projectiveMomentFunction ℂ fun i ↦ ((i : ℕ) : ℝ)) ∩
        projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) ⁻¹' Icc (m - ε) (m + ε) ⊆
      (projectiveMomentCellChart m).source := by
  rintro _ ⟨hx, hxε⟩
  have hw : Injective fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ) :=
    Nat.cast_injective.comp Fin.val_injective
  rw [criticalPoints_projectiveMomentFunction hw] at hx
  obtain ⟨k, rfl⟩ := hx
  rw [mem_preimage, projectiveMomentFunction_mk_single, mem_Icc] at hxε
  have hk : k = m := by
    have h1 : ((k : ℕ) : ℝ) < m + 1 := by linarith [hxε.2]
    have h2 : ((m : ℕ) : ℝ) < k + 1 := by linarith [hxε.1]
    have h1' : (k : ℕ) ≤ m := Nat.lt_succ_iff.1 (by exact_mod_cast h1)
    have h2' : (m : ℕ) ≤ k := Nat.lt_succ_iff.1 (by exact_mod_cast h2)
    exact Fin.ext (le_antisymm h1' h2')
  rw [hk, projectiveMomentCellChart_source, mk_single_mem_affineOpen_iff]

/-- **Crossing the critical value `m` attaches a piece of the standard `2m`-cell.** For the moment
function `f` with the standard weights on `ℂℙⁿ` and `2ε < 1`, the sublevel `{f ≤ m + ε}` strong
deformation retracts onto its intersection with the lower sublevel `{f ≤ m - ε}` together with
`TauCeti.projectiveMomentCell ε m`, the image of the unit disc under the characteristic map
`TauCeti.ComplexProjectiveSpace.cellMap m` of the standard `2m`-cell precomposed with the radial
homeomorphism `(TauCeti.complexEuclideanRealCoords _).unitBallHomeomorph` and with
`TauCeti.projectiveMomentCellScaling ε m`. For `0 ≤ ε` this is the piece of the cell over an
ellipsoid in the Euclidean coordinates of `ℂᵐ`, and for `ε < 0` it is the single point `[eₘ]`.
There is a retraction `r` onto it and a homotopy from the retraction to the identity which fixes it
pointwise. For `0 < ε` this image is the cell of the Morse chart
`TauCeti.projectiveMomentCellChart m`, and the retraction is Milnor's
(`TauCeti.exists_sublevel_union_cells_deformation`); for `ε ≤ 0` the sublevel `{f ≤ m + ε}` lies
in `{f ≤ m - ε}` and the retraction is the identity. -/
theorem exists_sublevel_union_projectiveMomentCell_deformation_projectiveMomentFunction
    (m : Fin (n + 1)) {ε : ℝ} (hε : 2 * ε < 1) :
    ∃ r : C({x | projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ m + ε},
      ↥({x | projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ m + ε} ∩
        ({x | projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ m - ε} ∪
          projectiveMomentCell ε m))),
      (∀ x, r (ContinuousMap.inclusion inter_subset_left x) = x) ∧
      Nonempty (((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel
        (ContinuousMap.id _) {x | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
          {x | projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ m - ε} ∪
            projectiveMomentCell ε m}) := by
  rcases le_or_gt ε 0 with hε0 | hε0
  · -- For `ε ≤ 0` the sublevel `{f ≤ m + ε}` lies in `{f ≤ m - ε}`: the retraction is trivial.
    refine ⟨⟨fun x ↦ ⟨x.val, x.property, Or.inl (le_trans (b := (m : ℕ) + ε) x.property
      (by linarith))⟩, continuous_subtypeVal.subtype_mk _⟩, fun x ↦ rfl,
      ⟨ContinuousMap.HomotopyRel.refl _ _⟩⟩
  have hball : closedBall 0 √(2 * ε) ⊆ (projectiveMomentCellChart m).target :=
    closedBall_subset_projectiveMomentCellChart_target m
      ((Real.sqrt_lt' one_pos).2 (by simpa using hε))
  have hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (2 * n), 2 * m ≤ j.val → y j = 0} ⊆
      (projectiveMomentCellChart m).toOpenPartialHomeomorph.target := fun y hy ↦ by
    rw [PartialDiffeomorph.toOpenPartialHomeomorph_target]
    exact closedBall_subset_projectiveMomentCellChart_target m
      ((Real.sqrt_lt' one_pos).2 (by linarith)) hy.1
  -- The cell of the chart is the image of the unit disc under its characteristic map, which is
  -- the standard cell map precomposed with the scaling.
  have hcell : ⋃ _ : Unit, (projectiveMomentCellChart m).source ∩
      projectiveMomentCellChart m ⁻¹'
        {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin (2 * n), 2 * m ≤ j.val → y j = 0} =
      projectiveMomentCell ε m := by
    rw [projectiveMomentCell_eq_image, iUnion_const,
      ← PartialDiffeomorph.toOpenPartialHomeomorph_source,
      ← PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
      ← OpenPartialHomeomorph.morseCellMap_image_closedBall hdisc
        (Nat.mul_le_mul_left 2 m.is_le) hε0]
    exact image_congr fun w hw ↦ morseCellMap_projectiveMomentCellChart m (by linarith)
      (mem_closedBall_zero_iff.1 hw)
  have h := exists_sublevel_union_cells_deformation (ι := Unit)
    (contMDiff_projectiveMomentFunction _) (fun _ ↦ projectiveMomentCellChart m)
    Subsingleton.pairwise (fun _ ↦ 2 * m) (fun _ ↦ hball)
    (fun _ _ hy ↦ projectiveMomentFunction_eq_of_mem_projectiveMomentCellChart_source m hy)
    (isClosed_Icc.preimage (continuous_projectiveMomentFunction _)).isCompact
    (fun x hx ↦ mem_iUnion.2
      ⟨(), criticalPoints_inter_preimage_Icc_subset_projectiveMomentCellChart_source m hε hx⟩)
  rwa [hcell] at h

end TauCeti
