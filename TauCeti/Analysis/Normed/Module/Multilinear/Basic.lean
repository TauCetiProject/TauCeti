/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Operator-norm bounds for continuous multilinear maps

A continuous multilinear map `D` on `E × F` in `j + l` variables, evaluated on `j` directions
`(u i, 0)` in `E` followed by `l` directions `(0, w i)` in `F`, is bounded by
`‖D‖ * ((∏ i, ‖u i‖) * ∏ i, ‖w i‖)`. This is the form in which mixed derivatives in two groups
of variables are estimated by a full Fréchet derivative.

Evaluation at a fixed `m`, as a continuous linear map on continuous multilinear maps, has
operator norm at most `∏ i, ‖m i‖`. The operator-norm bound `‖f m‖ ≤ ‖f‖ * ∏ i, ‖m i‖` also holds
for extended norms.

A continuous multilinear map of operator norm at most one has norm at most one on vectors of norm
at most one, and if the value has norm one, every vector is a unit vector. These are the
equality-case inputs for calibrations.

Postcomposition with a continuous linear map `g` is Lipschitz on continuous multilinear maps,
with constant `‖g‖`, and as a continuous linear map it has operator norm at most `‖g‖`.

Flipping the arguments of a continuous linear map `f` with values in continuous multilinear maps,
to a continuous multilinear map with values in continuous linear maps, preserves the operator norm.

## Main declarations

* `ContinuousMultilinearMap.norm_apply_append_prod_le`: the operator-norm bound on
  `Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, w i))`.
* `ContinuousMultilinearMap.norm_apply_le_prod`: evaluation at `m`, as a continuous linear map on
  continuous multilinear maps, has operator norm at most `∏ i, ‖m i‖`.
* `ContinuousMultilinearMap.norm_apply_le_one_of_norm_le_one`: an operator norm at most one
  bounds the values on vectors of norm at most one by one.
* `ContinuousMultilinearMap.norm_eq_one_of_norm_apply_eq_one`: a value of norm one forces every
  vector to be a unit vector.
* `ContinuousMultilinearMap.le_opENorm`: `‖f m‖ₑ ≤ ‖f‖ₑ * ∏ i, ‖m i‖ₑ`.
* `ContinuousLinearMap.norm_compContinuousMultilinearMap_sub_le`: the Lipschitz bound for
  postcomposition with a continuous linear map.
* `ContinuousLinearMap.norm_compContinuousMultilinearMapL_le`: the operator-norm bound for
  postcomposition with a continuous linear map.
* `ContinuousLinearMap.norm_flipMultilinear`: `‖f.flipMultilinear‖ = ‖f‖`.
-/

public section

namespace ContinuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F G : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G]

/-- The operator-norm bound for a multilinear map on `E × F` evaluated on `j` directions in `E`
followed by `l` directions in `F`. -/
theorem norm_apply_append_prod_le {j l : ℕ} (D : (E × F) [×(j + l)]→L[𝕜] G) (u : Fin j → E)
    (w : Fin l → F) :
    ‖D (Fin.append (fun i => (u i, 0)) (fun i => (0, w i)))‖ ≤
      ‖D‖ * ((∏ i, ‖u i‖) * ∏ i, ‖w i‖) := by
  refine (D.le_opNorm _).trans_eq ?_
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Prod.norm_mk, norm_zero,
    norm_nonneg, max_eq_left, max_eq_right]

section Apply

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
  [∀ i, NormedSpace 𝕜 (E i)] {G' : Type*} [SeminormedAddCommGroup G'] [NormedSpace 𝕜 G']

/-- Evaluation of continuous multilinear maps at `m`, as a continuous linear map, has operator norm
at most `∏ i, ‖m i‖`. -/
theorem norm_apply_le_prod (m : ∀ i, E i) : ‖apply 𝕜 E G' m‖ ≤ ∏ i, ‖m i‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (Finset.prod_nonneg fun i _ ↦ norm_nonneg (m i))
    fun f ↦ (f.le_opNorm m).trans_eq (mul_comm _ _)

/-- A continuous multilinear map of operator norm at most one has norm at most one on vectors of
norm at most one. -/
theorem norm_apply_le_one_of_norm_le_one {f : ContinuousMultilinearMap 𝕜 E G'} (hf : ‖f‖ ≤ 1)
    {v : ∀ i, E i} (hv : ∀ i, ‖v i‖ ≤ 1) : ‖f v‖ ≤ 1 :=
  (f.le_of_opNorm_le hf v).trans <| by
    simpa using Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg (v i)) fun i _ ↦ hv i

/-- If a continuous multilinear map of operator norm at most one takes a value of norm one on
vectors of norm at most one, they are all unit vectors. -/
theorem norm_eq_one_of_norm_apply_eq_one {f : ContinuousMultilinearMap 𝕜 E G'} (hf : ‖f‖ ≤ 1)
    {v : ∀ i, E i} (hv : ∀ i, ‖v i‖ ≤ 1) (h : ‖f v‖ = 1) (i : ι) : ‖v i‖ = 1 := by
  refine le_antisymm (hv i) ?_
  calc 1 = ‖f v‖ := h.symm
    _ ≤ ∏ i, ‖v i‖ := by simpa using f.le_of_opNorm_le hf v
    _ ≤ ‖v i‖ := by
      simpa using Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ {i})
        (fun i' _ ↦ norm_nonneg (v i')) fun i' _ _ ↦ hv i'

/-- The operator-norm bound `‖f m‖ₑ ≤ ‖f‖ₑ * ∏ i, ‖m i‖ₑ`, in extended nonnegative reals. -/
theorem le_opENorm (f : ContinuousMultilinearMap 𝕜 E G') (m : ∀ i, E i) :
    ‖f m‖ₑ ≤ ‖f‖ₑ * ∏ i, ‖m i‖ₑ := by
  simp only [eNorm_eq_nnNorm]
  exact mod_cast f.le_opNNNorm m

end Apply

end ContinuousMultilinearMap

namespace ContinuousLinearMap

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] {E : ι → Type*} {G G' : Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G] [SeminormedAddCommGroup G'] [NormedSpace 𝕜 G']

/-- Postcomposition with a fixed continuous linear map is Lipschitz on continuous multilinear
maps, with constant its operator norm. -/
theorem norm_compContinuousMultilinearMap_sub_le (g : G →L[𝕜] G')
    (f f' : ContinuousMultilinearMap 𝕜 E G) :
    ‖g.compContinuousMultilinearMap f - g.compContinuousMultilinearMap f'‖ ≤ ‖g‖ * ‖f - f'‖ := by
  have : g.compContinuousMultilinearMap f - g.compContinuousMultilinearMap f' =
      g.compContinuousMultilinearMap (f - f') := by
    ext
    simp
  rw [this]
  exact g.norm_compContinuousMultilinearMap_le _

/-- Postcomposition with `g` on continuous multilinear maps, as a continuous linear map, has
operator norm at most `‖g‖`. -/
theorem norm_compContinuousMultilinearMapL_le (g : G →L[𝕜] G') :
    ‖compContinuousMultilinearMapL 𝕜 E G G' g‖ ≤ ‖g‖ :=
  opNorm_le_bound _ (norm_nonneg g) g.norm_compContinuousMultilinearMap_le

/-- Flipping the arguments of `f : G →L[𝕜] ContinuousMultilinearMap 𝕜 E G'` preserves the operator
norm. -/
@[simp]
theorem norm_flipMultilinear (f : G →L[𝕜] ContinuousMultilinearMap 𝕜 E G') :
    ‖f.flipMultilinear‖ = ‖f‖ := by
  refine le_antisymm (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦
    opNorm_le_bound _ (by positivity) fun x ↦ ?_) (opNorm_le_bound _ (by positivity) fun x ↦
    ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_)
  · rw [flipMultilinear_apply_apply, mul_right_comm]
    exact (f x).le_of_opNorm_le (f.le_opNorm x) m
  · rw [← flipMultilinear_apply_apply, mul_right_comm]
    exact (f.flipMultilinear m).le_of_opNorm_le (f.flipMultilinear.le_opNorm m) x

end ContinuousLinearMap
