/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Analysis.InnerProductSpace.Cube
public import TauCeti.Probability.Distributions.Uniform.Sphere.AbsInner
import TauCeti.Analysis.Convex.IsotropicMeanWidth

/-!
# The hypotheses of the cube bound

Let unit vectors `v i` and nonnegative weights `c i` decompose the identity of a `d`-dimensional
real inner product space, `∑ i, c i ⟪v i, x⟫ v i = x`, and let `S` satisfy the constraints
`|⟪v i, x⟫| ≤ 1`. The cube bound `Set.meanWidth_le_of_isotropic` says that the mean width of `S` is
at most `2 d m_d`, and by `Set.meanWidth_eq_iff_of_isotropic` equality holds, for nonempty closed
convex `S`, only for the cubes `{x | ∀ j, |⟪b j, x⟫| ≤ 1}` of orthonormal bases `b`. The examples
below show that hypotheses of these theorems cannot be dropped, and that contact vectors may be
repeated.

* *Unit vectors.* The vectors `b j / 2` with weights `4` decompose the identity
  (`TauCeti.Examples.CubeBound.sum_smul_inner_half_smul`), but their constraints cut out a cube
  with twice the mean width
  (`TauCeti.Examples.CubeBound.meanWidth_setOf_abs_inner_half_smul_le_one`).
* *Closedness in the equality case.* The open cube has the mean width of the closed cube
  (`TauCeti.Examples.CubeBound.meanWidth_cube`).
* *Convexity in the equality case.* So has the set of the `2^d` vertices of the cube
  (`TauCeti.Examples.CubeBound.meanWidth_vertices`).
* *Nonemptiness in the equality case.* In dimension zero the empty set attains the bound, which is
  zero, but the cube is a point.
* *Repeated contact vectors.* In the plane, the vectors `1, 1, i` with weights `1/2, 1/2, 1`
  decompose the identity (`TauCeti.Examples.CubeBound.sum_smul_inner_smul_repeated`), and a closed
  convex set satisfying their constraints attains the bound `8 / π` only if it is the square
  `[-1, 1]²` (`TauCeti.Examples.CubeBound.meanWidth_eq_iff_of_subset_square`).

That the weights must be nonnegative is shown in
`TauCeti.Examples.Analysis.Convex.IsotropicMeanWidth.Hexagon`.
-/

public section

open Bornology Metric Module TauCeti.Probability
open scoped Pointwise RealInnerProductSpace

namespace TauCeti.Examples.CubeBound

section InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

-- In dimension three the cube bound is `3`.
example [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hE : finrank ℝ E = 3)
    {v : ι → E} {c : ι → ℝ} {S : Set E} (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 ≤ c i)
    (hdec : ∀ x, ∑ i, c i • ⟪v i, x⟫ • v i = x) (hS : ∀ i, ∀ x ∈ S, |⟪v i, x⟫| ≤ 1) :
    S.meanWidth ≤ 3 := by
  have h := Set.meanWidth_le_of_isotropic hv hc hdec hS
  norm_num [hE] at h
  exact h

/-! ### Vectors that are not unit vectors -/

/-- For an orthonormal basis `b`, the vectors `b j / 2`, which are not unit vectors, decompose the
identity with weights `4`. -/
theorem sum_smul_inner_half_smul (b : OrthonormalBasis ι ℝ E) (x : E) :
    ∑ j, (4 : ℝ) • ⟪(2⁻¹ : ℝ) • b j, x⟫ • (2⁻¹ : ℝ) • b j = x := by
  conv_rhs => rw [← b.sum_repr' x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left]
  module

/-- The constraints `|⟪b j / 2, x⟫| ≤ 1` cut out a set whose mean width is twice the cube bound. -/
theorem meanWidth_setOf_abs_inner_half_smul_le_one [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (b : OrthonormalBasis ι ℝ E) :
    Set.meanWidth {x | ∀ j, |⟪(2⁻¹ : ℝ) • b j, x⟫| ≤ 1} =
      2 * (2 * finrank ℝ E * sphereAbsMean (finrank ℝ E)) := by
  have h : {x | ∀ j, |⟪(2⁻¹ : ℝ) • b j, x⟫| ≤ 1} =
      (2 : ℝ) • {x | ∀ j, |⟪b j, x⟫| ≤ 1} := by
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem₀, real_inner_smul_left, real_inner_smul_right]
  rw [h, Set.meanWidth_smul _ zero_le_two, Set.meanWidth_setOf_abs_inner_le_one]

/-! ### Sets that attain the bound and are not closed cubes -/

/-- The open cube of an orthonormal basis attains the cube bound. -/
theorem meanWidth_cube [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E) :
    Set.meanWidth (b.cube 0 1) = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) := by
  have h : closure (b.cube 0 1) = {x | ∀ j, |⟪b j, x⟫| ≤ 1} := by
    rw [b.cube_eq_preimage_ball, ← ContinuousLinearEquiv.coe_toHomeomorph,
      ← Homeomorph.preimage_closure, closure_ball _ one_ne_zero]
    ext x
    simp [pi_norm_le_iff_of_nonneg, OrthonormalBasis.repr_apply_apply]
  rw [← Set.meanWidth_closure, h, Set.meanWidth_setOf_abs_inner_le_one]

/-- The open cube is not the closed cube of an orthonormal basis, except in dimension zero. -/
theorem cube_ne_setOf_abs_inner_le_one {κ : Type*} [Nontrivial E] (b : OrthonormalBasis ι ℝ E)
    (b' : κ → E) : b.cube 0 1 ≠ {x | ∀ j, |⟪b' j, x⟫| ≤ 1} := by
  intro h
  have hclosed : IsClosed (b.cube 0 1) := by
    rw [h, Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le (by fun_prop) continuous_const
  have huniv := (IsClopen.eq_univ ⟨hclosed, b.isOpen_cube 0 1⟩ (b.nonempty_cube.2 one_pos))
  exact NormedSpace.unbounded_univ ℝ E (huniv ▸ b.isBounded_cube 0 1)

/-- The convex hull of the vertices of a cube is the cube. -/
private theorem convexHull_vertices (b : OrthonormalBasis ι ℝ E) :
    convexHull ℝ {x | ∀ j, |⟪b j, x⟫| = 1} = {x | ∀ j, |⟪b j, x⟫| ≤ 1} := by
  have himage (A : Set ℝ) : {x | ∀ j, ⟪b j, x⟫ ∈ A} =
      b.toBasis.equivFun.symm.toLinearMap '' Set.univ.pi fun _ ↦ A := by
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.image_symm_eq_preimage]
    ext x
    simp [OrthonormalBasis.repr_apply_apply]
  have hvert : {x | ∀ j, |⟪b j, x⟫| = 1} = {x | ∀ j, ⟪b j, x⟫ ∈ ({-1, 1} : Set ℝ)} := by
    ext x
    simp [abs_eq, or_comm]
  have hcube : {x | ∀ j, |⟪b j, x⟫| ≤ 1} = {x | ∀ j, ⟪b j, x⟫ ∈ Set.Icc (-1 : ℝ) 1} := by
    ext x
    simp [abs_le]
  rw [hvert, hcube, himage, himage, ← LinearMap.image_convexHull, convexHull_pi, convexHull_pair,
    segment_eq_Icc (by norm_num)]

/-- The set of the vertices of a cube attains the cube bound. -/
theorem meanWidth_vertices [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E) :
    Set.meanWidth {x | ∀ j, |⟪b j, x⟫| = 1} =
      2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) := by
  rw [← Set.meanWidth_convexHull, convexHull_vertices, Set.meanWidth_setOf_abs_inner_le_one]

/-- The set of the vertices of a cube is not the closed cube of an orthonormal basis, except in
dimension zero: it does not contain the origin. -/
theorem vertices_ne_setOf_abs_inner_le_one {κ : Type*} [Nontrivial E] (b : OrthonormalBasis ι ℝ E)
    (b' : κ → E) : {x | ∀ j, |⟪b j, x⟫| = 1} ≠ {x | ∀ j, |⟪b' j, x⟫| ≤ 1} := by
  intro h
  obtain ⟨j⟩ := b.toBasis.index_nonempty
  have h0 : (0 : E) ∈ {x | ∀ j, |⟪b j, x⟫| = 1} := h ▸ fun j ↦ by simp
  simpa using h0 j

-- In dimension zero the empty set attains the cube bound and is not the closed cube.
example [Subsingleton E] [MeasurableSpace E] [BorelSpace E] (b : OrthonormalBasis ι ℝ E) :
    Set.meanWidth (∅ : Set E) = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) ∧
      (∅ : Set E) ≠ {x | ∀ j, |⟪b j, x⟫| ≤ 1} :=
  ⟨by simp [finrank_zero_of_subsingleton],
    (Set.nonempty_of_mem (x := 0) fun j ↦ by simp).ne_empty.symm⟩

end InnerProductSpace

/-! ### Repeated contact vectors -/

/-- In the plane the cube bound `2 d m_d` is `8 / π`. -/
theorem two_mul_finrank_mul_sphereAbsMean_complex :
    2 * (finrank ℝ ℂ : ℝ) * sphereAbsMean (finrank ℝ ℂ) = 8 / Real.pi := by
  rw [Complex.finrank_real_complex, sphereAbsMean_two]
  push_cast
  ring

/-- The unit vectors `1, 1, i` of the plane decompose the identity with weights `1/2, 1/2, 1`. -/
theorem sum_smul_inner_smul_repeated (z : ℂ) :
    ∑ j, (![1 / 2, 1 / 2, 1] : Fin 3 → ℝ) j •
      ⟪(![1, 1, Complex.I] : Fin 3 → ℂ) j, z⟫ • (![1, 1, Complex.I] : Fin 3 → ℂ) j = z := by
  apply Complex.ext <;> simp [Fin.sum_univ_three, Complex.inner]
  ring

/-- **Equality with repeated contact vectors.** A closed convex subset of the square `[-1, 1]²` has
mean width `8 / π` only if it is the whole square. -/
theorem meanWidth_eq_iff_of_subset_square {S : Set ℂ} (hSc : IsClosed S) (hconv : Convex ℝ S)
    (hS : ∀ z ∈ S, |z.re| ≤ 1 ∧ |z.im| ≤ 1) :
    S.meanWidth = 8 / Real.pi ↔ S = {z | |z.re| ≤ 1 ∧ |z.im| ≤ 1} := by
  rw [← two_mul_finrank_mul_sphereAbsMean_complex]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hne : S.Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      rintro rfl
      rw [two_mul_finrank_mul_sphereAbsMean_complex, Set.meanWidth_empty] at h
      exact (by positivity : 8 / Real.pi ≠ 0) h.symm
    rw [Set.eq_setOf_abs_inner_le_one_of_meanWidth_eq hSc hconv hne (v := ![1, 1, Complex.I])
      (c := ![1 / 2, 1 / 2, 1]) ?_ ?_ sum_smul_inner_smul_repeated ?_ h]
    · ext z
      simp [Fin.forall_fin_succ, Complex.inner]
    · simp [Fin.forall_fin_succ]
    · simp [Fin.forall_fin_succ]
    · simpa [Fin.forall_fin_succ, Complex.inner, forall_and] using hS
  · rintro rfl
    rw [← Set.meanWidth_setOf_abs_inner_le_one Complex.orthonormalBasisOneI]
    simp [Fin.forall_fin_succ, Complex.inner]

end TauCeti.Examples.CubeBound
