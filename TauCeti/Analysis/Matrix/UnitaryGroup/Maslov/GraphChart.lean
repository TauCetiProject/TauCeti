/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Crossing
public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Loop
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# The graph chart of the Lagrangian Grassmannian

A unitary frame `U` of the Lagrangian `Λ = U ℝⁿ ⊆ ℂⁿ` has Souriau map `W = U Uᵀ`
(`Matrix.UnitaryGroup.souriau`), which only depends on `Λ`. The Lagrangian `Λ` is the graph
`{x + i A x | x ∈ ℝⁿ}` of a real symmetric matrix `A` exactly when `W` does not have the eigenvalue
`-1`, that is, when `1 + W` is invertible
(`Matrix.UnitaryGroup.isUnit_det_one_add_souriau_iff`), and this happens exactly when `Λ` is
transverse to `iℝⁿ`: its only vector with purely imaginary coordinates is `0`
(`Matrix.UnitaryGroup.isUnit_det_one_add_souriau_iff_forall_re_eq_zero`). The matrix `A` is
then unique: `Λ` is the graph of `A` exactly when `W` is the Cayley transform
`(1 + i A) (1 - i A)⁻¹` of `A` (`Matrix.UnitaryGroup.realImage_eq_realImage_iff_souriau_eq_cayley`),
and the Cayley transform is inverted by the inverse Cayley transform `i (1 - W) (1 + W)⁻¹`
(`Matrix.inverseCayley`).

The **graph chart** of `U` (`Matrix.UnitaryGroup.graphChart`) is the real symmetric matrix
`i (1 - W) (1 + W)⁻¹`. It is continuous on the open set of frames with `1 + W` invertible
(`Matrix.UnitaryGroup.continuousOn_graphChart`), and on this set `U ℝⁿ` is the graph of
`graphChart U` (`Matrix.UnitaryGroup.realImage_eq_realImage_graphChart`). This is the chart of the
Lagrangian Grassmannian by symmetric matrices around `ℝⁿ` in which Robbin and Salamon compute
crossing forms: the graph of `A` meets `ℝⁿ` in the kernel of `A`.

In the chart, the localization axiom and the crossing form formula, stated in
`TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Localization` and
`TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Crossing` for paths of frames given together with
the symmetric matrices of their graphs, hold for every path of frames along which `1 + W` stays
invertible, with the graph charts as the symmetric matrices
(`Matrix.UnitaryGroup.maslovIndex_eq_signature_sub_of_isUnit_det_one_add_souriau` and
`Matrix.UnitaryGroup.maslovIndex_eq_crossingForm_add_finsum_of_isUnit_det_one_add_souriau`).

## Main definitions

* `Matrix.UnitaryGroup.graphChart`: the symmetric matrix whose graph is the Lagrangian framed by
  `U`, when `1 + U Uᵀ` is invertible.

## Main results

* `Matrix.UnitaryGroup.realImage_eq_realImage_iff_souriau_eq_cayley`: a unitary frame frames the
  graph of a real symmetric matrix `A` exactly when its Souriau map is the Cayley transform of `A`.
* `Matrix.UnitaryGroup.isUnit_det_one_add_souriau_iff`: the Lagrangian framed by `U` is the graph
  of a real symmetric matrix exactly when `1 + U Uᵀ` is invertible.
* `Matrix.UnitaryGroup.isUnit_det_one_add_souriau_iff_forall_re_eq_zero`: this happens exactly
  when the Lagrangian is transverse to `iℝⁿ`.
* `Matrix.UnitaryGroup.realImage_eq_realImage_graphChart`,
  `Matrix.UnitaryGroup.graphChart_eq_of_realImage_eq`: it is then the graph of the graph chart,
  and of no other symmetric matrix.
* `Matrix.UnitaryGroup.continuousOn_graphChart`: the graph chart is continuous on the open set
  `Matrix.UnitaryGroup.isOpen_setOf_isUnit_det_one_add_souriau` of frames where it is a chart.
* `Matrix.UnitaryGroup.maslovIndex_eq_signature_sub_of_isUnit_det_one_add_souriau`: the
  localization axiom for paths of frames in the chart.
* `Matrix.UnitaryGroup.maslovIndex_eq_crossingForm_add_finsum_of_isUnit_det_one_add_souriau`:
  the crossing form formula for paths of frames in the chart with regular crossings.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Section 2 (Lagrangians transverse to a fixed Lagrangian as graphs of symmetric maps, and the
  crossing form computed in such a chart).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Section 2.3 (the charts of the Lagrangian Grassmannian by symmetric matrices).
* J.-M. Souriau, *Construction explicite de l'indice de Maslov. Applications*, Group theoretical
  methods in physics, Lecture Notes in Physics **50** (1976), 117--148.
-/

public section

open Set
open scoped unitInterval

namespace Matrix.UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Frames of graphs -/

/-- **Frames of graphs are the frames with a Cayley Souriau map.** For a real symmetric matrix `A`,
a unitary frame `U` frames the graph `{x + i A x}` of `A` exactly when its Souriau map `U Uᵀ` is
the Cayley transform `(1 + i A) (1 - i A)⁻¹` of `A`. -/
theorem realImage_eq_realImage_iff_souriau_eq_cayley {U : unitaryGroup n ℂ} {A : Matrix n n ℝ}
    (hA : A.IsHermitian) :
    (U : Matrix n n ℂ).realImage = (1 + Complex.I • A.map ((↑) : ℝ → ℂ)).realImage ↔
      (souriau U : Matrix n n ℂ) = cayley (A.map (↑)) := by
  -- The graph of `A` has a unitary frame `V` with Souriau map `cayley A`.
  obtain ⟨_, _, δ, hδ⟩ := exists_path_realImage_eq_and_souriau_eq_cayley (A := fun _ ↦ A)
    continuous_const fun _ ↦ hA
  obtain ⟨hV, hVs⟩ := hδ 0
  rw [← hV, realImage_eq_realImage_iff_souriau_eq, ← hVs, Subtype.ext_iff]

/-! ### The graph chart -/

/-- The **graph chart** of a unitary frame `U`: the real part of the inverse Cayley transform
`i (1 - W) (1 + W)⁻¹` of its Souriau map `W = U Uᵀ`, which is a real symmetric matrix
(`Matrix.UnitaryGroup.map_ofReal_graphChart`). When `1 + W` is invertible, the Lagrangian `U ℝⁿ`
is the graph `{x + i A x}` of `A = graphChart U`
(`Matrix.UnitaryGroup.realImage_eq_realImage_graphChart`), and of no other symmetric matrix
(`Matrix.UnitaryGroup.graphChart_eq_of_realImage_eq`). Otherwise it is `0`. -/
noncomputable def graphChart (U : unitaryGroup n ℂ) : Matrix n n ℝ :=
  (inverseCayley (souriau U : Matrix n n ℂ)).map Complex.re

theorem graphChart_def (U : unitaryGroup n ℂ) :
    graphChart U = (inverseCayley (souriau U : Matrix n n ℂ)).map Complex.re :=
  (rfl)

/-- The inverse Cayley transform of a Souriau map has real entries: read as a complex matrix, the
graph chart is the inverse Cayley transform of the Souriau map. -/
theorem map_ofReal_graphChart (U : unitaryGroup n ℂ) :
    (graphChart U).map ((↑) : ℝ → ℂ) = inverseCayley (souriau U : Matrix n n ℂ) :=
  (isHermitian_inverseCayley (souriau U).property).map_re_map_ofReal
    (transpose_inverseCayley (transpose_coe_souriau U))

/-- The graph chart is a real symmetric matrix. -/
theorem isHermitian_graphChart (U : unitaryGroup n ℂ) : (graphChart U).IsHermitian :=
  isHermitian_iff_isSymm.2 <|
    IsSymm.map (transpose_inverseCayley (transpose_coe_souriau U)) Complex.re

/-- **The Souriau map is the Cayley transform of the graph chart** when `1 + U Uᵀ` is
invertible. -/
theorem cayley_graphChart {U : unitaryGroup n ℂ}
    (hU : IsUnit (1 + (souriau U : Matrix n n ℂ)).det) :
    cayley ((graphChart U).map ((↑) : ℝ → ℂ)) = souriau U := by
  rw [map_ofReal_graphChart, cayley_inverseCayley hU]

/-- **Uniqueness of the graph chart.** If the Souriau map of `U` is the Cayley transform of a real
symmetric matrix `A`, then `A` is the graph chart of `U`. -/
theorem graphChart_eq_of_souriau_eq_cayley {U : unitaryGroup n ℂ} {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (h : (souriau U : Matrix n n ℂ) = cayley (A.map ((↑) : ℝ → ℂ))) :
    graphChart U = A := by
  rw [graphChart_def, h, hA.map_ofReal.inverseCayley_cayley]
  ext i j
  simp

/-- **The Lagrangian of a frame in the chart is the graph of its graph chart.** When `1 + U Uᵀ` is
invertible, `U ℝⁿ = {x + i A x}` for `A = graphChart U`. -/
theorem realImage_eq_realImage_graphChart {U : unitaryGroup n ℂ}
    (hU : IsUnit (1 + (souriau U : Matrix n n ℂ)).det) :
    (U : Matrix n n ℂ).realImage =
      (1 + Complex.I • (graphChart U).map ((↑) : ℝ → ℂ)).realImage :=
  (realImage_eq_realImage_iff_souriau_eq_cayley (isHermitian_graphChart U)).2
    (cayley_graphChart hU).symm

/-- **The graph chart is the only symmetric matrix of the graph.** If `U ℝⁿ` is the graph
`{x + i A x}` of a real symmetric matrix `A`, then `A` is the graph chart of `U`. -/
theorem graphChart_eq_of_realImage_eq {U : unitaryGroup n ℂ} {A : Matrix n n ℝ}
    (hA : A.IsHermitian)
    (h : (U : Matrix n n ℂ).realImage = (1 + Complex.I • A.map ((↑) : ℝ → ℂ)).realImage) :
    graphChart U = A :=
  graphChart_eq_of_souriau_eq_cayley hA ((realImage_eq_realImage_iff_souriau_eq_cayley hA).1 h)

/-- **The domain of the graph chart.** The Lagrangian `U ℝⁿ` framed by a unitary matrix `U` is the
graph `{x + i A x}` of a real symmetric matrix `A` exactly when `1 + U Uᵀ` is invertible, that is,
when `-1` is not an eigenvalue of the Souriau map. -/
theorem isUnit_det_one_add_souriau_iff {U : unitaryGroup n ℂ} :
    IsUnit (1 + (souriau U : Matrix n n ℂ)).det ↔
      ∃ A : Matrix n n ℝ, A.IsHermitian ∧
        (U : Matrix n n ℂ).realImage = (1 + Complex.I • A.map ((↑) : ℝ → ℂ)).realImage := by
  refine ⟨fun hU ↦ ⟨_, isHermitian_graphChart U, realImage_eq_realImage_graphChart hU⟩, ?_⟩
  rintro ⟨A, hA, h⟩
  rw [(realImage_eq_realImage_iff_souriau_eq_cayley hA).1 h]
  exact isUnit_det_one_add_cayley _

/-- A vector `z` with `U Uᵀ z = -z` satisfies `Uᵀ z = -Uᴴ z`, and so does its conjugate. -/
private theorem transpose_mulVec_eq_neg_of_souriau_mulVec_eq_neg {U : unitaryGroup n ℂ}
    {z : n → ℂ} (hz : (souriau U : Matrix n n ℂ) *ᵥ z = -z) :
    (U : Matrix n n ℂ)ᵀ *ᵥ z = -((U : Matrix n n ℂ)ᴴ *ᵥ z) ∧
      (U : Matrix n n ℂ)ᵀ *ᵥ star z = -((U : Matrix n n ℂ)ᴴ *ᵥ star z) := by
  have hUU : (U : Matrix n n ℂ)ᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem U.property
  have h : (U : Matrix n n ℂ)ᵀ *ᵥ z = -((U : Matrix n n ℂ)ᴴ *ᵥ z) := by
    have := congrArg ((U : Matrix n n ℂ)ᴴ *ᵥ ·) hz
    simpa [coe_souriau, mulVec_mulVec, ← Matrix.mul_assoc, hUU, mulVec_neg] using this
  refine ⟨h, ?_⟩
  have := congrArg star h
  rw [star_neg, star_mulVec, star_mulVec, ← mulVec_transpose, ← mulVec_transpose,
    conjTranspose_conjTranspose, conjTranspose_transpose_eq_transpose_conjTranspose,
    transpose_transpose] at this
  rw [this, neg_neg]

/-- If `-1` is an eigenvalue of the Souriau map `U Uᵀ`, there is a nonzero real vector `x` with
`Uᵀ x = -Uᴴ x`: one of the real vectors `w + conj w` and `i (w - conj w)` built from an
eigenvector `w`. -/
private theorem exists_star_eq_ne_zero_transpose_mulVec_eq_neg {U : unitaryGroup n ℂ}
    {w : n → ℂ} (hw0 : w ≠ 0) (hW : (souriau U : Matrix n n ℂ) *ᵥ w = -w) :
    ∃ x : n → ℂ, star x = x ∧ x ≠ 0 ∧
      (U : Matrix n n ℂ)ᵀ *ᵥ x = -((U : Matrix n n ℂ)ᴴ *ᵥ x) := by
  obtain ⟨h₁, h₂⟩ := transpose_mulVec_eq_neg_of_souriau_mulVec_eq_neg hW
  by_cases hp : w + star w = 0
  · refine ⟨Complex.I • (w - star w), by rw [star_smul, star_sub, star_star, Complex.star_def,
      Complex.conj_I, neg_smul, ← smul_neg, neg_sub], fun h0 ↦ ?_, ?_⟩
    · -- If `w + conj w` and `w - conj w` both vanish, so does `w`.
      have hm : w - star w = 0 := (smul_eq_zero.1 h0).resolve_left Complex.I_ne_zero
      refine hw0 ((smul_eq_zero.1 (?_ : (2 : ℂ) • w = 0)).resolve_left two_ne_zero)
      rw [two_smul, show w + w = (w + star w) + (w - star w) by abel, hp, hm, add_zero]
    · rw [mulVec_smul, mulVec_smul, mulVec_sub, mulVec_sub, h₁, h₂, ← smul_neg]
      congr 1
      abel
  · exact ⟨w + star w, by simp [add_comm], hp, by rw [mulVec_add, mulVec_add, h₁, h₂, neg_add]⟩

/-- A real vector `x` with `Uᵀ x = -Uᴴ x` gives the vector `i x = U (i Uᴴ x)` of `U ℝⁿ`: the
vector `i Uᴴ x` is real. -/
private theorem toLp_I_smul_mem_realImage {U : unitaryGroup n ℂ} {x : n → ℂ} (hx : star x = x)
    (hxU : (U : Matrix n n ℂ)ᵀ *ᵥ x = -((U : Matrix n n ℂ)ᴴ *ᵥ x)) :
    WithLp.toLp 2 (Complex.I • x) ∈ (U : Matrix n n ℂ).realImage := by
  have hUU : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem U.property
  set y : n → ℂ := Complex.I • ((U : Matrix n n ℂ)ᴴ *ᵥ x) with hy
  have hys : star y = y := by
    rw [hy, star_smul, star_mulVec, conjTranspose_conjTranspose, ← mulVec_transpose, hx, hxU,
      Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  have hyre : (fun k ↦ ((y k).re : ℂ)) = y :=
    funext fun k ↦ Complex.conj_eq_iff_re.1 (congrFun hys k)
  refine mem_realImage_iff_exists_mulVec.2 ⟨fun k ↦ (y k).re, ?_⟩
  rw [hyre, hy, mulVec_smul, mulVec_mulVec, hUU, one_mulVec]

/-- **The domain of the graph chart is the set of Lagrangians transverse to `iℝⁿ`.** For a unitary
frame `U`, the matrix `1 + U Uᵀ` is invertible exactly when the only vector of `U ℝⁿ` with purely
imaginary coordinates is `0`. -/
theorem isUnit_det_one_add_souriau_iff_forall_re_eq_zero {U : unitaryGroup n ℂ} :
    IsUnit (1 + (souriau U : Matrix n n ℂ)).det ↔
      ∀ v ∈ (U : Matrix n n ℂ).realImage, (∀ i, (v i).re = 0) → v = 0 := by
  constructor
  · -- A vector `x + i A x` of the graph of a real matrix `A` has real part `x`.
    intro hU v hv hre
    rw [realImage_eq_realImage_graphChart hU, mem_realImage_iff_exists_mulVec] at hv
    obtain ⟨x, rfl⟩ := hv
    generalize graphChart U = A at hre
    have hx : x = 0 := funext fun k ↦ by
      simpa [add_mulVec, smul_mulVec, map_ofReal_mulVec] using hre k
    subst hx
    ext k
    simp [mulVec, dotProduct]
  · -- An eigenvector of `U Uᵀ` at `-1` gives a nonzero vector `i x` of `U ℝⁿ` with `x` real.
    intro h
    by_contra hU
    obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.2 (by simpa [isUnit_iff_ne_zero] using hU)
    rw [add_mulVec, one_mulVec] at hw
    obtain ⟨x, hx, hx0, hxU⟩ := exists_star_eq_ne_zero_transpose_mulVec_eq_neg hw0
      (eq_neg_of_add_eq_zero_right (by rwa [coe_souriau]))
    have h0 := congrArg WithLp.ofLp (h _ (toLp_I_smul_mem_realImage hx hxU) fun k ↦ by
      simp [Complex.conj_eq_iff_im.1 (congrFun hx k)])
    exact hx0 ((smul_eq_zero.1 h0).resolve_left Complex.I_ne_zero)

/-- The frames on which the graph chart is a chart, those `U` with `1 + U Uᵀ` invertible, form an
open set. -/
theorem isOpen_setOf_isUnit_det_one_add_souriau :
    IsOpen {U : unitaryGroup n ℂ | IsUnit (1 + (souriau U : Matrix n n ℂ)).det} := by
  simp_rw [isUnit_iff_ne_zero]
  exact isOpen_ne_fun
    (continuous_const.add (continuous_subtypeVal.comp continuous_souriau)).matrix_det
    continuous_const

/-- **The graph chart is continuous** on the frames `U` with `1 + U Uᵀ` invertible. -/
theorem continuousOn_graphChart :
    ContinuousOn (graphChart (n := n))
      {U : unitaryGroup n ℂ | IsUnit (1 + (souriau U : Matrix n n ℂ)).det} :=
  (continuous_id.matrix_map Complex.continuous_re).comp_continuousOn
    (continuousOn_inverseCayley.comp (continuous_subtypeVal.comp continuous_souriau).continuousOn
      fun _ hU ↦ hU)

/-! ### The Maslov index in the graph chart -/

/-- **The localization axiom in the graph chart.** Let `γ` be a path of unitary frames along which
`1 + γ t γ tᵀ` stays invertible, so that the Lagrangians `γ t ℝⁿ` are the graphs of the symmetric
matrices `graphChart (γ t)`. Then the Maslov index of `γ` relative to `ℝⁿ` is half the change of
the signature of the graph chart. -/
theorem maslovIndex_eq_signature_sub_of_isUnit_det_one_add_souriau {U V : unitaryGroup n ℂ}
    (γ : Path U V) (hγ : ∀ t, IsUnit (1 + (souriau (γ t) : Matrix n n ℂ)).det) :
    maslovIndex γ = (signature (graphChart V) - signature (graphChart U) : ℝ) / 2 := by
  simpa using maslovIndex_eq_signature_sub_of_souriau_eq_cayley γ
    (continuousOn_graphChart.comp_continuous γ.continuous hγ) (fun t ↦ isHermitian_graphChart _)
    fun t ↦ (cayley_graphChart (hγ t)).symm

/-- **The crossing form formula in the graph chart.** Let `γ` be a path of unitary frames along
which `1 + γ t γ tᵀ` stays invertible, and write `A t = graphChart (γ t)` for `t ∈ [0, 1]`, so
that `γ t ℝⁿ` is the graph of `A t` and meets `ℝⁿ` in the kernel of `A t`. Suppose that at every
crossing `t ∈ [0, 1]`, where `A t` is singular, `A` has entrywise derivative `A' t` within
`[0, 1]` and the crossing form `Matrix.crossingForm (A t) (A' t)` is nondegenerate. Then the Maslov
index of `γ` relative to `ℝⁿ` is the sum of the signatures of the crossing forms, the crossings at
the endpoints counting one half. -/
theorem maslovIndex_eq_crossingForm_add_finsum_of_isUnit_det_one_add_souriau
    {U V : unitaryGroup n ℂ} (γ : Path U V)
    (hγ : ∀ t, IsUnit (1 + (souriau (γ t) : Matrix n n ℂ)).det) {A' : ℝ → Matrix n n ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, (graphChart (γ.extend t)).det = 0 →
      ∀ i j, HasDerivWithinAt (fun r ↦ graphChart (γ.extend r) i j) (A' t i j) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, (graphChart (γ.extend t)).det = 0 →
      (crossingForm (graphChart (γ.extend t)) (A' t)).Nondegenerate) :
    maslovIndex γ =
      (((sigPos (crossingForm (graphChart U) (A' 0)) : ℤ) -
            sigNeg (crossingForm (graphChart U) (A' 0)) +
          ((sigPos (crossingForm (graphChart V) (A' 1)) : ℤ) -
            sigNeg (crossingForm (graphChart V) (A' 1))) : ℤ) : ℝ) / 2 +
      ((∑ᶠ t ∈ Ioo (0 : ℝ) 1,
        ((sigPos (crossingForm (graphChart (γ.extend t)) (A' t)) : ℤ) -
          sigNeg (crossingForm (graphChart (γ.extend t)) (A' t))) : ℤ) : ℝ) := by
  have h := maslovIndex_eq_crossingForm_add_finsum_of_souriau_eq_cayley γ
    (A := fun t ↦ graphChart (γ.extend t))
    (continuousOn_graphChart.comp_continuous γ.continuous_extend fun t ↦ by
      simpa [Path.extend, IccExtend] using hγ (projIcc 0 1 zero_le_one t)).continuousOn
    (fun t _ ↦ isHermitian_graphChart _)
    (fun t ↦ by rw [Path.extend_extends', cayley_graphChart (hγ t)]) hd hreg
  rwa [γ.extend_zero, γ.extend_one] at h

end Matrix.UnitaryGroup
