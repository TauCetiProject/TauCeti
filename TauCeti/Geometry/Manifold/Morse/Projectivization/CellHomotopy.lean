/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Complex
public import TauCeti.Geometry.Manifold.Morse.Cell.Homology
public import TauCeti.Geometry.Manifold.Morse.Projectivization.CellChart

/-!
# The Morse cell at `[eₘ]` on `ℂℙⁿ` is homotopic to the standard `2m`-cell

Let `f [z] = (∑ j, j * ‖z j‖ ^ 2) / ∑ j, ‖z j‖ ^ 2` be the moment function with the standard
weights on `ℂℙⁿ = ℙ ℂ (Fin (n + 1) → ℂ)`. The Morse chart `TauCeti.projectiveMomentCellChart m` at
its critical point `[eₘ]`, of value `m` and index `2m`, attaches a cell when the level `m` is
crossed; on the unit disc `D^{2m}` its characteristic map is the characteristic map
`TauCeti.ComplexProjectiveSpace.cellMap m` of the standard `2m`-cell of `ℂℙⁿ`, restricted to a small
ellipsoid (`TauCeti.morseCellMap_projectiveMomentCellChart`). This file compares it with the whole
standard cell, as maps of pairs `(D^{2m}, S^{2m-1}) → ({f ≤ m + ε}, {f ≤ m - ε})`.

**The standard cell as a map of pairs.** On the standard cell, read through the Euclidean disc of
`ℂᵐ`, the moment function is `f = m - ∑ⱼ (m - j) ‖vⱼ‖²`
(`TauCeti.projectiveMomentFunction_homeomorphProjectivization_cellMap`): its point over `v` is
`[v₀ : ⋯ : vₘ₋₁ : √(1 - ‖v‖²) : 0 : ⋯ : 0]`. So the cell lies in `{f ≤ m}`, and its boundary
sphere `‖v‖ = 1`, where `∑ⱼ (m - j) ‖vⱼ‖² ≥ ‖v‖² = 1`, in `{f ≤ m - 1}`. Reading `D^{2m}` as the
Euclidean disc of `ℂᵐ` through the interleaved real coordinates `(Re v₀, Im v₀, Re v₁, …)`, the
standard characteristic map is therefore, for `0 ≤ ε ≤ 1`, a map of pairs into the sublevel pair
of `f` across the level `m` (`TauCeti.projectiveMomentCellPairMap`).

**The homotopy.** Both characteristic maps send `w ∈ D^{2m}` to the point of the standard cell
over a vector `vⱼ = cⱼ (w₂ⱼ + w₂ⱼ₊₁ i)` with real coefficients: `cⱼ = √(ε / (m - j))` for the Morse
cell and `cⱼ = 1` for the standard cell. Interpolating linearly, the coefficient
`cⱼ(t) = (1 - t) √(ε / (m - j)) + t` stays between `√(ε / (m - j))` and `1` for `ε ≤ 1`. So
`‖v‖ ≤ ‖w‖` throughout, and on the boundary sphere
`∑ⱼ (m - j) ‖vⱼ‖² ≥ ∑ⱼ ε (w₂ⱼ² + w₂ⱼ₊₁²) = ε`, that is, `f ≤ m - ε`. This is a homotopy of maps of
pairs from the Morse characteristic map `OpenPartialHomeomorph.morseCharacteristicPairMap` of the
chart to the standard one
(`TauCeti.projectiveMomentCellPairHomotopy`). On the boundary spheres it is a homotopy, in
`{f ≤ m - ε}`, from the Morse attaching map to the attaching map of the standard cell.

**Relative homology.** Homotopic maps of pairs induce the same map on relative singular homology,
and the Morse characteristic map carries the relative homology across the level
(`TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap`). So for `0 < ε < 1/2`
the standard `2m`-cell induces an isomorphism
`H_{2m}(D^{2m}, S^{2m-1}; R) ≅ H_{2m}({f ≤ m + ε}, {f ≤ m - ε}; R)`
(`TauCeti.isIso_singularHomologyMap_projectiveMomentCellPairMap`). So the characteristic map of
the standard `2m`-cell, which gives the cellular chains of `ℂℙⁿ` in degree `2m`, also gives the
relative homology across the critical level `m`.

## Main results

* `TauCeti.projectiveMomentFunction_homeomorphProjectivization_cellMap`: the moment function on the
  standard `2m`-cell.
* `TauCeti.projectiveMomentCellPairMap`: the characteristic map of the standard `2m`-cell as a map
  of pairs `(D^{2m}, S^{2m-1}) → ({f ≤ m + ε}, {f ≤ m - ε})`.
* `TauCeti.projectiveMomentCellPairHomotopy`: a homotopy of maps of pairs from the Morse
  characteristic map of `TauCeti.projectiveMomentCellChart m` to it.
* `TauCeti.singularHomologyMap_morseCharacteristicPairMap_projectiveMomentCellChart`: so both induce
  the same map on relative singular homology.
* `TauCeti.isIso_singularHomologyMap_projectiveMomentCellPairMap`: the standard `2m`-cell carries
  the relative homology of the sublevel pair across the level `m`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2, Remark 3.3 and the example of `ℂℙⁿ` in §4.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, Example 0.6 (the cell structure of `ℂℙⁿ`).
-/

public section

noncomputable section

open Set Metric Function Projectivization CategoryTheory Limits
open scoped Manifold ContDiff LinearAlgebra.Projectivization unitInterval

universe v w

namespace TauCeti

variable {n : ℕ}

/-! ### The moment function on the standard cell -/

/-- **The moment function on the standard `2m`-cell.** At the point over `v` in the closed unit
disc of `ℂᵐ` of the standard `2m`-cell of `ℂℙⁿ`, the image of
`TauCeti.ComplexProjectiveSpace.cellMap m` read in `ℙ ℂ (Fin (n + 1) → ℂ)` through the radial
homeomorphism `(TauCeti.complexEuclideanRealCoords _).unitBallHomeomorph`, the moment function
with the standard weights takes the value `m - ∑ⱼ (m - j) ‖vⱼ‖²`. -/
theorem projectiveMomentFunction_homeomorphProjectivization_cellMap (m : Fin (n + 1))
    {v : EuclideanSpace ℂ (Fin m)} (hv : ‖v‖ ≤ 1) :
    projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ))
        (ComplexProjectiveSpace.homeomorphProjectivization n (ComplexProjectiveSpace.cellMap m rfl
          ((complexEuclideanRealCoords rfl).unitBallHomeomorph v))) =
      (m : ℕ) - ∑ j : Fin m, (((m : ℕ) : ℝ) - (j : ℕ)) * ‖v j‖ ^ 2 := by
  have hx : (complexEuclideanRealCoords (rfl : 2 * (m : ℕ) = 2 * m)).unitBallHomeomorph v ∈
      closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, ContinuousLinearEquiv.norm_unitBallHomeomorph_le_one_iff]
    exact hv
  set u := ComplexProjectiveSpace.hemispherePoint n v
  have hu : ‖u‖ = 1 := ComplexProjectiveSpace.norm_hemispherePoint m.is_le hv
  have hsq : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  rw [ComplexProjectiveSpace.cellMap_apply _ _ hx,
    ComplexProjectiveSpace.homeomorphProjectivization_mk, projectiveMomentFunction_mk]
  simp only [Homeomorph.symm_apply_apply]
  -- The representative `u` is a unit vector, so the denominator is `1`.
  have hden : ∑ i, ‖u i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
  -- In the numerator, only the coordinates `j ≤ m` of `u` contribute.
  have hnum : ∑ i : Fin (n + 1), ((i : ℕ) : ℝ) * ‖u i‖ ^ 2 =
      ∑ j : Fin m, ((j : ℕ) : ℝ) * ‖v j‖ ^ 2 + (m : ℕ) * (1 - ‖v‖ ^ 2) := by
    rw [Fin.sum_univ_eq_sum_castLE_add m _ fun j hj ↦ by
      rw [ComplexProjectiveSpace.hemispherePoint_apply_of_gt v hj, norm_zero, sq, mul_zero,
        mul_zero]]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ComplexProjectiveSpace.hemispherePoint_apply_of_lt v (by simp)]
      rfl
    · rw [ComplexProjectiveSpace.hemispherePoint_apply_of_eq v rfl, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt hsq]
  rw [hden, div_one, hnum, EuclideanSpace.norm_sq_eq, mul_sub, Finset.mul_sum]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-! ### The interpolation between the Morse cell and the standard cell -/

/-- The interleaved real coordinates `ℝ²ᵐ → ℂᵐ`, `w ↦ (w₂ⱼ + w₂ⱼ₊₁ i)ⱼ`: the inverse of the
coordinates in the real orthonormal basis `(e₀, i e₀, e₁, i e₁, …)` of `ℂᵐ`. -/
private abbrev momentCellInterleave (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 * m)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) :=
  ((EuclideanSpace.basisFun (Fin m) ℂ).complexToReal.reindex (complexRealIndexEquiv m)).repr.symm

/-- The interpolating coefficient `(1 - t) √(ε / (m - j)) + t` of the coordinate `j`. -/
private def momentCellCoeff (ε : ℝ) (m : ℕ) (t : ℝ) (j : Fin m) : ℝ :=
  (1 - t) * √(ε / (m - j)) + t

/-- The vector `(cⱼ(t) vⱼ)ⱼ` of `ℂᵐ`, where `v` is `w` read in the interleaved real coordinates and
`cⱼ(t) = (1 - t) √(ε / (m - j)) + t`: the scaling `TauCeti.projectiveMomentCellScaling ε m` at
`t = 0` and the interleaved coordinates at `t = 1`. -/
private def momentCellPath (ε : ℝ) (m : ℕ) (t : ℝ) (w : EuclideanSpace ℝ (Fin (2 * m))) :
    EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun j ↦ (momentCellCoeff ε m t j : ℂ) * momentCellInterleave m w j

private theorem continuous_momentCellPath (ε : ℝ) (m : ℕ) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (2 * m)) ↦ momentCellPath ε m p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  refine (Complex.continuous_ofReal.comp ?_).mul
    ((PiLp.continuous_apply 2 _ j).comp ((momentCellInterleave m).continuous.comp continuous_snd))
  unfold momentCellCoeff
  fun_prop

private theorem momentCellPath_zero (ε : ℝ) (m : ℕ) (w : EuclideanSpace ℝ (Fin (2 * m))) :
    momentCellPath ε m 0 w = projectiveMomentCellScaling ε m w := by
  ext j
  -- The real and imaginary parts of the coordinate `j` of `momentCellInterleave m w` are the
  -- coordinates `(j, 0)` and `(j, 1)` of `w` in the interleaved basis.
  have h (a : Fin 2) : Complex.basisOneI.repr (momentCellInterleave m w j) a =
      w (complexRealIndexEquiv m (j, a)) := by
    have := OrthonormalBasis.repr_reindex
      (EuclideanSpace.basisFun (Fin m) ℂ).complexToReal (complexRealIndexEquiv m)
      (momentCellInterleave m w) (complexRealIndexEquiv m (j, a))
    rw [LinearIsometryEquiv.apply_symm_apply, Equiv.symm_apply_apply,
      OrthonormalBasis.complexToReal_repr_apply, EuclideanSpace.basisFun_repr] at this
    exact this.symm
  have h0 := h 0
  have h1 := h 1
  rw [Complex.coe_basisOneI_repr, complexRealIndexEquiv_apply_zero] at h0
  rw [Complex.coe_basisOneI_repr, complexRealIndexEquiv_apply_one] at h1
  simp only [momentCellPath, momentCellCoeff, PiLp.toLp_apply, projectiveMomentCellScaling_apply,
    sub_zero, one_mul, add_zero]
  congr 1
  apply Complex.ext <;> simp_all

private theorem momentCellPath_one (ε : ℝ) (m : ℕ) (w : EuclideanSpace ℝ (Fin (2 * m))) :
    momentCellPath ε m 1 w = momentCellInterleave m w := by
  ext j
  simp [momentCellPath, momentCellCoeff]

/-- For `0 ≤ ε ≤ 1` and `t ∈ [0, 1]`, the coefficient `cⱼ(t)` lies between `√(ε / (m - j))` and
`1`. -/
private theorem sqrt_le_momentCellCoeff_and_momentCellCoeff_le_one {ε : ℝ} (hε₁ : ε ≤ 1)
    {m : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin m) :
    √(ε / (m - j)) ≤ momentCellCoeff ε m t j ∧ momentCellCoeff ε m t j ≤ 1 := by
  have hj : (1 : ℝ) ≤ m - j := le_sub_iff_add_le'.2 (by exact_mod_cast j.isLt)
  have hs : √(ε / (m - j)) ≤ 1 :=
    Real.sqrt_le_one.2 ((div_le_one (by linarith)).2 (hε₁.trans hj))
  obtain ⟨ht₀, ht₁⟩ := ht
  unfold momentCellCoeff
  constructor <;> nlinarith

private theorem norm_momentCellPath_apply_sq (ε : ℝ) (m : ℕ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin (2 * m))) (j : Fin m) :
    ‖momentCellPath ε m t w j‖ ^ 2 =
      momentCellCoeff ε m t j ^ 2 * ‖momentCellInterleave m w j‖ ^ 2 := by
  rw [momentCellPath, PiLp.toLp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]

/-- Along the interpolation the vector stays in the disc of radius `‖w‖`. -/
private theorem norm_momentCellPath_le {ε : ℝ} (hε₁ : ε ≤ 1) {m : ℕ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin (2 * m))) :
    ‖momentCellPath ε m t w‖ ≤ ‖w‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, ← (momentCellInterleave m).norm_map w, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  obtain ⟨h₀, h₁⟩ := sqrt_le_momentCellCoeff_and_momentCellCoeff_le_one hε₁ ht j
  rw [norm_momentCellPath_apply_sq]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ ((Real.sqrt_nonneg _).trans h₀) h₁)

/-- Along the interpolation the weighted square norm `∑ⱼ (m - j) ‖vⱼ‖²` stays at least `ε ‖w‖²`. -/
private theorem mul_norm_sq_le_sum_mul_norm_momentCellPath_sq {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {m : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin (2 * m))) :
    ε * ‖w‖ ^ 2 ≤ ∑ j : Fin m, ((m : ℝ) - j) * ‖momentCellPath ε m t w j‖ ^ 2 := by
  rw [← (momentCellInterleave m).norm_map w, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj : (0 : ℝ) < m - j := sub_pos.2 (by exact_mod_cast j.isLt)
  obtain ⟨h₀, -⟩ := sqrt_le_momentCellCoeff_and_momentCellCoeff_le_one hε₁ ht j
  have hc : ε / (m - j) ≤ momentCellCoeff ε m t j ^ 2 := by
    rw [← Real.sq_sqrt (div_nonneg hε hj.le)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h₀ 2
  rw [norm_momentCellPath_apply_sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc ε = ((m : ℝ) - j) * (ε / (m - j)) := by field_simp
    _ ≤ ((m : ℝ) - j) * momentCellCoeff ε m t j ^ 2 := mul_le_mul_of_nonneg_left hc hj.le

/-- The point of the standard `2m`-cell over `v ∈ ℂᵐ`, read in `ℙ ℂ (Fin (n + 1) → ℂ)`. -/
private abbrev standardCellPoint (m : Fin (n + 1)) (v : EuclideanSpace ℂ (Fin m)) :
    ℙ ℂ (Fin (n + 1) → ℂ) :=
  ComplexProjectiveSpace.homeomorphProjectivization n (ComplexProjectiveSpace.cellMap m rfl
    ((complexEuclideanRealCoords rfl).unitBallHomeomorph v))

private theorem continuousOn_standardCellPoint (m : Fin (n + 1)) :
    ContinuousOn (standardCellPoint m) (closedBall 0 1) := by
  refine (ComplexProjectiveSpace.homeomorphProjectivization n).continuous.comp_continuousOn
    ((ComplexProjectiveSpace.continuousOn_cellMap m rfl).comp
      (complexEuclideanRealCoords rfl).unitBallHomeomorph.continuous.continuousOn fun v hv ↦ ?_)
  rw [mem_closedBall_zero_iff, ContinuousLinearEquiv.norm_unitBallHomeomorph_le_one_iff]
  exact mem_closedBall_zero_iff.1 hv

/-- The homotopy between the two characteristic maps, on `[0, 1] × ℝ²ᵐ`. -/
private abbrev cellHomotopyMap (ε : ℝ) (m : Fin (n + 1)) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin (2 * m))) : ℙ ℂ (Fin (n + 1) → ℂ) :=
  standardCellPoint m (momentCellPath ε m t w)

private theorem continuousOn_cellHomotopyMap {ε : ℝ} (hε₁ : ε ≤ 1)
    (m : Fin (n + 1)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * m)) ↦ cellHomotopyMap ε m p.1 p.2)
      (Icc 0 1 ×ˢ closedBall 0 1) :=
  (continuousOn_standardCellPoint m).comp (continuous_momentCellPath ε m).continuousOn
    fun p hp ↦ mem_closedBall_zero_iff.2 ((norm_momentCellPath_le hε₁ hp.1 p.2).trans
      (mem_closedBall_zero_iff.1 hp.2))

/-- Along the homotopy, the disc stays in the sublevel `{f ≤ m}`. -/
private theorem projectiveMomentFunction_cellHomotopyMap_le {ε : ℝ} (hε₁ : ε ≤ 1)
    (m : Fin (n + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {w : EuclideanSpace ℝ (Fin (2 * m))}
    (hw : ‖w‖ ≤ 1) :
    projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) (cellHomotopyMap ε m t w) ≤ (m : ℕ) := by
  rw [cellHomotopyMap, projectiveMomentFunction_homeomorphProjectivization_cellMap m
    ((norm_momentCellPath_le hε₁ ht w).trans hw)]
  refine sub_le_self _ (Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (sq_nonneg _))
  exact sub_nonneg.2 (by exact_mod_cast j.isLt.le)

/-- Along the homotopy, the boundary sphere stays in the sublevel `{f ≤ m - ε}`. -/
private theorem projectiveMomentFunction_cellHomotopyMap_le_sub {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (m : Fin (n + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin (2 * m))} (hw : ‖w‖ = 1) :
    projectiveMomentFunction ℂ (fun i ↦ ((i : ℕ) : ℝ)) (cellHomotopyMap ε m t w) ≤
      (m : ℕ) - ε := by
  rw [cellHomotopyMap, projectiveMomentFunction_homeomorphProjectivization_cellMap m
    ((norm_momentCellPath_le hε₁ ht w).trans hw.le)]
  have h := mul_norm_sq_le_sum_mul_norm_momentCellPath_sq hε hε₁ ht w
  rw [hw, one_pow, mul_one] at h
  push_cast
  linarith

/-! ### The standard cell as a map of pairs -/

/-- **The characteristic map of the standard `2m`-cell as a map of pairs.** For `0 ≤ ε ≤ 1`, the
characteristic map `TauCeti.ComplexProjectiveSpace.cellMap m` of the standard `2m`-cell of `ℂℙⁿ`,
read in `ℙ ℂ (Fin (n + 1) → ℂ)` and on the Euclidean disc `D^{2m}`, as a map of pairs
`(D^{2m}, S^{2m-1}) → ({f ≤ m + ε}, {f ≤ m - ε})` into the sublevel pair of the moment function `f`
with the standard weights. The disc `D^{2m}` is read as the Euclidean disc of `ℂᵐ` in the
interleaved real coordinates `w ↦ (w₂ⱼ + w₂ⱼ₊₁ i)ⱼ`, and then as the sup-norm ball on which
`cellMap m` is defined through the radial homeomorphism
`(TauCeti.complexEuclideanRealCoords _).unitBallHomeomorph`
(`TauCeti.coe_projectiveMomentCellPairMap_fst_apply`). The cell lies in `{f ≤ m}` and its boundary
sphere in `{f ≤ m - 1}`. -/
def projectiveMomentCellPairMap (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    diskBoundaryPair.{0} (2 * m) ⟶ sublevelPair (projectiveMomentFunction ℂ
      fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) (a := (m : ℕ) - ε) (b := (m : ℕ) + ε) (by linarith) :=
  TopPair.ofHom
    (TopCat.ofHom
      { toFun w := ⟨cellHomotopyMap ε m 1 w.down, (projectiveMomentFunction_cellHomotopyMap_le
          hε₁ m (right_mem_Icc.2 zero_le_one) (mem_closedBall_zero_iff.1 w.down.property)).trans
            (le_add_of_nonneg_right hε)⟩
        continuous_toFun := ((continuousOn_cellHomotopyMap hε₁ m).comp_continuous
          (continuous_const.prodMk (continuous_subtypeVal.comp continuous_uliftDown))
          fun w ↦ ⟨right_mem_Icc.2 zero_le_one, w.down.property⟩).subtype_mk _ })
    (TopCat.ofHom
      { toFun s := ⟨cellHomotopyMap ε m 1 s.down, projectiveMomentFunction_cellHomotopyMap_le_sub
          hε hε₁ m (right_mem_Icc.2 zero_le_one) (mem_sphere_zero_iff_norm.1 s.down.property)⟩
        continuous_toFun := ((continuousOn_cellHomotopyMap hε₁ m).comp_continuous
          (continuous_const.prodMk (continuous_subtypeVal.comp continuous_uliftDown))
          fun s ↦ ⟨right_mem_Icc.2 zero_le_one,
            sphere_subset_closedBall s.down.property⟩).subtype_mk _ })
    (by
      ext s
      exact Subtype.ext (congrArg (cellHomotopyMap ε m 1)
        (TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down _ s).symm))

/-- On the disc, `TauCeti.projectiveMomentCellPairMap` is the characteristic map
`TauCeti.ComplexProjectiveSpace.cellMap m` of the standard `2m`-cell, read in
`ℙ ℂ (Fin (n + 1) → ℂ)`, precomposed with the interleaved real coordinates
`w ↦ (w₂ⱼ + w₂ⱼ₊₁ i)ⱼ` of `ℂᵐ` and the radial homeomorphism
`(TauCeti.complexEuclideanRealCoords _).unitBallHomeomorph`. -/
theorem coe_projectiveMomentCellPairMap_fst_apply (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (w : TopCat.disk.{0} (2 * m)) :
    (TopPair.Hom.fst (projectiveMomentCellPairMap m hε hε₁) w).val =
      ComplexProjectiveSpace.homeomorphProjectivization n (ComplexProjectiveSpace.cellMap m rfl
        ((complexEuclideanRealCoords rfl).unitBallHomeomorph
          (((EuclideanSpace.basisFun (Fin m) ℂ).complexToReal.reindex
            (complexRealIndexEquiv m)).repr.symm w.down))) :=
  congrArg (standardCellPoint m) (momentCellPath_one ε m w.down)

/-- On the boundary sphere, `TauCeti.projectiveMomentCellPairMap` is the attaching map of the
standard `2m`-cell: the same formula as on the disc
(`TauCeti.coe_projectiveMomentCellPairMap_fst_apply`), with values in `{f ≤ m - ε}`. -/
theorem coe_projectiveMomentCellPairMap_snd_apply (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (s : TopCat.diskBoundary.{0} (2 * m)) :
    (TopPair.Hom.snd (projectiveMomentCellPairMap m hε hε₁) s).val =
      ComplexProjectiveSpace.homeomorphProjectivization n (ComplexProjectiveSpace.cellMap m rfl
        ((complexEuclideanRealCoords rfl).unitBallHomeomorph
          (((EuclideanSpace.basisFun (Fin m) ℂ).complexToReal.reindex
            (complexRealIndexEquiv m)).repr.symm s.down))) :=
  congrArg (standardCellPoint m) (momentCellPath_one ε m s.down)

/-! ### The homotopy and relative homology -/

/-- **The Morse cell at `[eₘ]` is homotopic to the standard `2m`-cell.** For `0 ≤ ε < 1`, the
characteristic map `(D^{2m}, S^{2m-1}) → ({f ≤ m + ε}, {f ≤ m - ε})` of the cell of the Morse
chart `TauCeti.projectiveMomentCellChart m` at `[eₘ]`
(`OpenPartialHomeomorph.morseCharacteristicPairMap`) is homotopic, as a map of pairs, to the
characteristic map `TauCeti.projectiveMomentCellPairMap` of the standard `2m`-cell. At time `t`
it sends `w` to the point of the standard cell over `(cⱼ(t) (w₂ⱼ + w₂ⱼ₊₁ i))ⱼ`, where
`cⱼ(t) = (1 - t) √(ε / (m - j)) + t`. In particular, its restriction to the boundary spheres is a
homotopy in `{f ≤ m - ε}` from the Morse attaching map to the attaching map of the standard
cell. -/
def projectiveMomentCellPairHomotopy (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (2 * n), 2 * (m : ℕ) ≤ j.val → y j = 0} ⊆
      (projectiveMomentCellChart m).toOpenPartialHomeomorph.target) :
    TopPair.Homotopy
      ((projectiveMomentCellChart m).toOpenPartialHomeomorph.morseCharacteristicPairMap hdisc
        (fun _ hy ↦ projectiveMomentFunction_eq_of_mem_projectiveMomentCellChart_source m hy)
        (Nat.mul_le_mul_left 2 m.is_le) hε)
      (projectiveMomentCellPairMap m hε hε₁.le) where
  fst :=
    { toFun p := ⟨cellHomotopyMap ε m p.1 p.2.down, (projectiveMomentFunction_cellHomotopyMap_le
        hε₁.le m p.1.property (mem_closedBall_zero_iff.1 p.2.down.property)).trans
          (le_add_of_nonneg_right hε)⟩
      continuous_toFun := ((continuousOn_cellHomotopyMap hε₁.le m).comp_continuous
        ((continuous_subtypeVal.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp (continuous_uliftDown.comp continuous_snd)))
        fun p ↦ ⟨p.1.property, p.2.down.property⟩).subtype_mk _
      map_zero_left w := Subtype.ext <|
        (congrArg (standardCellPoint m) (momentCellPath_zero ε m w.down)).trans <|
          (morseCellMap_projectiveMomentCellChart m hε₁
            (mem_closedBall_zero_iff.1 w.down.property)).symm.trans <|
          ((congrArg Subtype.val (ConcreteCategory.congr_hom
            (OpenPartialHomeomorph.morseCharacteristicPairMap_fst hdisc _ _ hε) w)).trans
            (OpenPartialHomeomorph.coe_morseCharacteristicMap_apply hdisc _ _ hε w)).symm
      map_one_left w := rfl }
  snd :=
    { toFun p := ⟨cellHomotopyMap ε m p.1 p.2.down, projectiveMomentFunction_cellHomotopyMap_le_sub
        hε hε₁.le m p.1.property (mem_sphere_zero_iff_norm.1 p.2.down.property)⟩
      continuous_toFun := ((continuousOn_cellHomotopyMap hε₁.le m).comp_continuous
        ((continuous_subtypeVal.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp (continuous_uliftDown.comp continuous_snd)))
        fun p ↦ ⟨p.1.property, sphere_subset_closedBall p.2.down.property⟩).subtype_mk _
      map_zero_left s := Subtype.ext <|
        (congrArg (standardCellPoint m) (momentCellPath_zero ε m s.down)).trans <|
          (morseCellMap_projectiveMomentCellChart m hε₁
            (mem_sphere_zero_iff_norm.1 s.down.property).le).symm.trans <|
          ((congrArg Subtype.val (ConcreteCategory.congr_hom
            (OpenPartialHomeomorph.morseCharacteristicPairMap_snd hdisc _ _ hε) s)).trans
            (OpenPartialHomeomorph.coe_morseAttachingMap_apply hdisc _ _ hε s)).symm
      map_one_left s := rfl }
  w := by
    ext x
    exact Subtype.ext (congrArg (cellHomotopyMap ε m _)
      (TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down _ x.1))

/-- At time `t`, the homotopy `TauCeti.projectiveMomentCellPairHomotopy` sends `w ∈ D^{2m}` to the
point of the standard `2m`-cell over `(cⱼ(t) vⱼ)ⱼ`, where `v` is `w` in the interleaved real
coordinates of `ℂᵐ` and `cⱼ(t) = (1 - t) √(ε / (m - j)) + t`. -/
theorem coe_projectiveMomentCellPairHomotopy_fst_apply (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε < 1)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (2 * n), 2 * (m : ℕ) ≤ j.val → y j = 0} ⊆
      (projectiveMomentCellChart m).toOpenPartialHomeomorph.target)
    (t : I) (w : TopCat.disk.{0} (2 * m)) :
    ((projectiveMomentCellPairHomotopy m hε hε₁ hdisc).fst (t, w)).val =
      ComplexProjectiveSpace.homeomorphProjectivization n (ComplexProjectiveSpace.cellMap m rfl
        ((complexEuclideanRealCoords rfl).unitBallHomeomorph (WithLp.toLp 2 fun j : Fin m ↦
          (((1 - t) * √(ε / (m - j)) + t : ℝ) : ℂ) *
            ((EuclideanSpace.basisFun (Fin m) ℂ).complexToReal.reindex
              (complexRealIndexEquiv m)).repr.symm w.down j))) :=
  (rfl)

/-- On the boundary sphere, the homotopy `TauCeti.projectiveMomentCellPairHomotopy` is given by the
same formula as on the disc (`TauCeti.coe_projectiveMomentCellPairHomotopy_fst_apply`), with
values in `{f ≤ m - ε}`. -/
theorem coe_projectiveMomentCellPairHomotopy_snd_apply (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε < 1)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (2 * n), 2 * (m : ℕ) ≤ j.val → y j = 0} ⊆
      (projectiveMomentCellChart m).toOpenPartialHomeomorph.target)
    (t : I) (s : TopCat.diskBoundary.{0} (2 * m)) :
    ((projectiveMomentCellPairHomotopy m hε hε₁ hdisc).snd (t, s)).val =
      ComplexProjectiveSpace.homeomorphProjectivization n (ComplexProjectiveSpace.cellMap m rfl
        ((complexEuclideanRealCoords rfl).unitBallHomeomorph (WithLp.toLp 2 fun j : Fin m ↦
          (((1 - t) * √(ε / (m - j)) + t : ℝ) : ℂ) *
            ((EuclideanSpace.basisFun (Fin m) ℂ).complexToReal.reindex
              (complexRealIndexEquiv m)).repr.symm s.down j))) :=
  (rfl)

/-- The Morse characteristic map of `TauCeti.projectiveMomentCellChart m` and the characteristic
map `TauCeti.projectiveMomentCellPairMap` of the standard `2m`-cell induce the same map on relative
singular homology, as they are homotopic maps of pairs
(`TauCeti.projectiveMomentCellPairHomotopy`). -/
theorem singularHomologyMap_morseCharacteristicPairMap_projectiveMomentCellChart
    (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (2 * n), 2 * (m : ℕ) ≤ j.val → y j = 0} ⊆
      (projectiveMomentCellChart m).toOpenPartialHomeomorph.target)
    {A : Type v} [Category.{w} A] [Preadditive A] [HasCoproducts.{0} A] [CategoryWithHomology A]
    (R : A) (d : ℕ) :
    (diskBoundaryPair.{0} (2 * m)).singularHomologyMap
        ((projectiveMomentCellChart m).toOpenPartialHomeomorph.morseCharacteristicPairMap hdisc
          (fun _ hy ↦ projectiveMomentFunction_eq_of_mem_projectiveMomentCellChart_source m hy)
          (Nat.mul_le_mul_left 2 m.is_le) hε) R d =
      (diskBoundaryPair.{0} (2 * m)).singularHomologyMap
        (projectiveMomentCellPairMap m hε hε₁.le) R d :=
  (projectiveMomentCellPairHomotopy m hε hε₁ hdisc).congr_singularHomologyMap R d

/-- **The standard `2m`-cell carries the relative homology across the level `m`.** For the moment
function `f` with the standard weights on `ℂℙⁿ` and `0 < ε < 1/2`, the characteristic map
`(D^{2m}, S^{2m-1}) → ({f ≤ m + ε}, {f ≤ m - ε})` of the standard `2m`-cell
(`TauCeti.projectiveMomentCellPairMap`) induces an isomorphism
`H_{2m}(D^{2m}, S^{2m-1}; R) ≅ H_{2m}({f ≤ m + ε}, {f ≤ m - ε}; R)`, with coefficients in any
abelian category with coproducts. It induces the same map as the Morse characteristic map of the
chart at `[eₘ]`, the only critical point in the band, which gives the relative homology
(`TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap`). -/
theorem isIso_singularHomologyMap_projectiveMomentCellPairMap (m : Fin (n + 1)) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : 2 * ε < 1) {A : Type v} [Category.{w} A] [Abelian A]
    [HasCoproducts.{0} A] (R : A) :
    IsIso ((diskBoundaryPair.{0} (2 * m)).singularHomologyMap
      (projectiveMomentCellPairMap m hε.le (by linarith)) R (2 * m)) := by
  have hball : closedBall 0 √(2 * ε) ⊆ (projectiveMomentCellChart m).target :=
    closedBall_subset_projectiveMomentCellChart_target m
      ((Real.sqrt_lt' one_pos).2 (by simpa using hε₁))
  have h := isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap (ι := Unit)
    (contMDiff_projectiveMomentFunction _) (fun _ ↦ projectiveMomentCellChart m)
    Subsingleton.pairwise (k := fun _ ↦ 2 * m) (fun _ ↦ Nat.mul_le_mul_left 2 m.is_le) hε
    (fun _ ↦ hball)
    (fun _ _ hy ↦ projectiveMomentFunction_eq_of_mem_projectiveMomentCellChart_source m hy)
    (isClosed_Icc.preimage (continuous_projectiveMomentFunction _)).isCompact
    (fun x hx ↦ mem_iUnion.2
      ⟨(), criticalPoints_inter_preimage_Icc_subset_projectiveMomentCellChart_source m hε₁ hx⟩)
    R (2 * m)
  -- The coproduct is over the single chart, so its inclusion is an isomorphism.
  let : Unique {_i : Unit // 2 * (m : ℕ) = 2 * m} := ⟨⟨⟨(), rfl⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
  have hι := Sigma.ι_comp_desc (fun _ : {_i : Unit // 2 * (m : ℕ) = 2 * m} ↦
    (diskBoundaryPair.{0} (2 * m)).singularHomologyMap
      ((projectiveMomentCellChart m).toOpenPartialHomeomorph.morseCharacteristicPairMap (k := 2 * m)
        (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul hball)
        (fun _ hy ↦ projectiveMomentFunction_eq_of_mem_projectiveMomentCellChart_source m hy)
        (Nat.mul_le_mul_left 2 m.is_le) hε.le) R (2 * m)) default
  have : IsIso (Sigma.ι (fun _ : {_i : Unit // 2 * (m : ℕ) = 2 * m} ↦
      ((diskBoundaryPair.{0} (2 * m)).singularHomology R (2 * m))) default) := by
    rw [← coproductUniqueIso_inv]
    infer_instance
  rw [← singularHomologyMap_morseCharacteristicPairMap_projectiveMomentCellChart m hε.le
    (by linarith) (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul hball), ← hι]
  exact IsIso.comp_isIso' this h

end TauCeti
