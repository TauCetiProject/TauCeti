/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Data.Fin.PartialProd
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.PosDef

/-!
# Fibrewise sums of Euclidean coordinates

A map `f : ι → κ` of finite index types coarsens a Euclidean coordinate system: the coordinates
of a vector indexed by `ι` are merged into the groups cut out by the fibres of `f`, one group
summed into each coordinate of a vector indexed by `κ`.  This is Mathlib's `FunOnFinite.map`,
here read through `EuclideanSpace.equiv` so that it acts on Euclidean space, where it is again
continuous and measurable. The coordinates may be real or complex; measurability uses the
Borel measurable structure on the scalar field.

## Main definitions

* `TauCeti.euclideanFiberSum` sums the coordinates of a Euclidean vector over each fibre of a map
  of index types.

## Additional results

* `TauCeti.hasCompactSupport_of_eq_zero_of_notMem_coordinate_Icc`: a function on real Euclidean
  space vanishing wherever some coordinate leaves its interval, so outside a coordinate box, has
  compact support.
* `HasCompactSupport.exists_pos_eq_zero_of_lt_abs_apply`: a compactly supported function on
  real Euclidean space vanishes outside some coordinate cube.
* `EuclideanSpace.equiv_apply`: `EuclideanSpace.equiv` reads a vector as its coordinates.
* `EuclideanSpace.dotProduct_ofLp_self`: the coordinate dot product of a real Euclidean vector
  with itself is its squared norm.
* `EuclideanSpace.ofLp_dotProduct_ofLp`: the coordinate dot product of two real Euclidean vectors
  is their inner product.
* `EuclideanSpace.orthonormal_toLp_iff_star_dotProduct`: a family of coordinate vectors is
  orthonormal in Euclidean space exactly when `star (u a) ⬝ᵥ u b = δₐ_b`.
* `EuclideanSpace.measurableSet_setOf_forall_pos`: the real positive orthant is measurable.
* `EuclideanSpace.measurableSet_setOf_neg_and_pos`: the set where one real coordinate is negative
  and another is positive is measurable.
* `EuclideanSpace.ext_continuousLinearMap_single`: continuous linear maps on Euclidean space are
  determined by their values on the standard basis vectors.
* `EuclideanSpace.add_sub_smul_single_apply`: the point `x + (t - xᵢ) eᵢ` is `x` with its `i`-th
  coordinate replaced by `t`; the map `t ↦ x + (t - xᵢ) eᵢ` is `1`-Lipschitz
  (`EuclideanSpace.lipschitzWith_add_sub_smul_single`).
* `EuclideanSpace.toLp_insertNth_eq_add_sub_smul_single`: inserting `t` as the `i`-th coordinate
  is moving the point with `i`-th coordinate `s` along the `i`-th axis.
* `EuclideanSpace.posDef_iff_of_forall_eq_sum_mul_sq`: a quadratic form that is diagonal in the
  real Euclidean coordinates is positive definite exactly when all of its weights are positive.
* `EuclideanSpace.sqrt_card_pos`: the square root of the dimension is positive.
* `EuclideanSpace.isBigO_apply_div_norm`: a real Euclidean coordinate divided by the norm,
  `x j / ‖x‖`, is `O(1)` along any filter.
* `EuclideanSpace.abs_apply_le_norm`: a real Euclidean coordinate is bounded in absolute value by
  the norm.
* `EuclideanSpace.surjective_proj`: every coordinate projection is surjective.
* `EuclideanSpace.toDual_symm_proj`: the Riesz representative of the coordinate projection
  `x ↦ xᵢ` is the basis vector `eᵢ`.
* `EuclideanSpace.toDual_symm_apply`: the coordinates of the Riesz representative of a real linear
  functional `φ` are its values `φ(eᵢ)` on the standard basis, so that `‖φ‖² = ∑ᵢ φ(eᵢ)²`
  (`EuclideanSpace.norm_sq_eq_sum_apply_single_sq`) and the quadratic form of a matrix `A` at the
  Riesz representative is `∑ᵢⱼ Aᵢⱼ φ(eᵢ) φ(eⱼ)` (`Matrix.toQuadraticForm'_toDual_symm`).
* `EuclideanSpace.toLp_mem_sphere_zero_one_iff`: a real vector lies on the unit sphere exactly
  when its dot product with itself is `1`.
* `EuclideanSpace.dotProduct_ofLp_self_eq_one_of_mem_sphere`: the coordinates of a point of the
  unit sphere have dot product `1` with themselves.
* `EuclideanSpace.norm_fin_one`: the norm on `ℝ¹` is the absolute value of the coordinate.
* `EuclideanSpace.dist_fin_one`: the distance on `ℝ¹` is the distance of the coordinates.
* `EuclideanSpace.mem_sphere_fin_one`, `EuclideanSpace.mem_ball_fin_one`: spheres and open balls
  of `ℝ¹` in terms of the coordinate.
* `EuclideanSpace.norm_sq_fin_two`: the squared norm on `ℝ²` is `x₀² + x₁²`.
* `EuclideanSpace.sq_add_sq_add_sq_of_mem_sphere`: the coordinates of a point of the unit sphere
  of `ℝ³` satisfy `x₀² + x₁² + x₂² = 1`.
* `EuclideanSpace.apply_one_eq_zero_and_apply_two_eq_zero_iff_of_mem_sphere`: a point of the unit
  sphere of `ℝ³` lies on the first coordinate axis exactly when its first coordinate is `±1`.
* `EuclideanSpace.sum_mul_dist_basisFun_le_sqrt`: a point of the standard simplex is, on average
  over the vertices weighted by its coordinates, at distance at most `√(1 - ‖x‖ ^ 2)` from them.
* `EuclideanSpace.abs_sub_sum_mul_basisFun_le_sqrt`: consequently a `K`-Lipschitz function at a
  point of the standard simplex is within `K * √(1 - ‖x‖ ^ 2)` of the coordinate-weighted average
  of its values at the vertices.
* `EuclideanSpace.abs_sub_le_sqrt_two_mul_norm`: a difference `v i - v j` of two coordinates of a
  real Euclidean vector is at most `√2 * ‖v‖` in absolute value, with equality at `v = eᵢ - eⱼ`
  for `i ≠ j` (`EuclideanSpace.abs_sub_eq_sqrt_two_mul_norm_single_sub_single`).
* `EuclideanSpace.norm_single_one_sub_single_one`: the difference `e_j - e_i` of two distinct
  standard basis vectors has norm `√2`.
* `EuclideanSpace.mem_orthogonal_singleton_toLp_one_iff`: a vector is orthogonal to the constant
  vector `1` exactly when its coordinates sum to zero.
* `EuclideanSpace.vanishingOn`: the subspace of the vectors whose coordinates in a given set
  vanish; for a finset `s` it has dimension `card ι - #s` (`EuclideanSpace.finrank_vanishingOn`).
* `EuclideanSpace.consEquivL`: splitting off the first coordinate identifies `𝕜ⁿ⁺¹` with
  `𝕜 × 𝕜ⁿ`.
* `EuclideanSpace.inner_consEquivL_zero`: the inner product with a vector `(0, ν)` of
  `𝕜 × 𝕜ⁿ` only sees the last `n` coordinates.
* `EuclideanSpace.matrix_ext_consEquivL`: two matrices with `n + 1` columns agree when they agree
  on the coordinates of all vectors `(t, x)` of `𝕜 × 𝕜ⁿ`.
* `EuclideanSpace.consPiEquivL`: the same splitting onto `𝕜 × (Fin n → 𝕜)`, linear over any ring of
  scalars acting on `𝕜`.
* `TauCeti.euclideanPlaneEquivProdL`: the coordinates of the real Euclidean plane as a
  continuous linear equivalence onto `ℝ × ℝ`.
* `EuclideanSpace.finTwoEquivProd`: the two coordinates identify `𝕜²` isometrically with the `L²`
  product `WithLp 2 (𝕜 × 𝕜)`.
* `EuclideanSpace.nonempty_linearIsometry_iff_finrank_le`: a finite-dimensional inner product
  space embeds isometrically into `EuclideanSpace 𝕜 ι` exactly when its dimension is at most the
  cardinality of `ι`.
* `EuclideanSpace.exists_norm_eq_and_inner_eq`: consequently a finite family `ι → E` of vectors has
  a copy in `EuclideanSpace 𝕜 ι` with the same norms and mutual inner products.
* `EuclideanSpace.sumEquivProd_apply_fst` and `EuclideanSpace.sumEquivProd_apply_snd`: the
  coordinates of the two blocks of `EuclideanSpace.sumEquivProd`.
* `EuclideanSpace.inner_finAddEquivProd_symm_mk_zero` and
  `EuclideanSpace.inner_finAddEquivProd_symm_zero_mk`: pairing `ζ ∈ 𝕜ⁿ⁺ᵐ` with a vector supported
  in one block of `EuclideanSpace.finAddEquivProd` only sees the corresponding block of `ζ`.
* `EuclideanSpace.sumComplEquivProd`: splitting the coordinates along a predicate `p` identifies
  `EuclideanSpace 𝕜 ι` with `EuclideanSpace 𝕜 {i // p i} × EuclideanSpace 𝕜 {i // ¬p i}`.
* `EuclideanSpace.finsetComplEquivProd`: splitting the coordinates of `𝕜ⁿ` into those outside a
  set `Z` of `k` coordinates and those in `Z`, each enumerated in increasing order, identifies
  `𝕜ⁿ` with `𝕜ⁿ⁻ᵏ × 𝕜ᵏ`.
* `EuclideanSpace.take`: the first `m` coordinates of a point of `𝕜ⁿ`, a left inverse of the
  zero extension `LinearIsometry.piLpExtendByZero` along `Fin.castLEEmb`, and its adjoint
  (`EuclideanSpace.adjoint_piLpExtendByZero_castLEEmb_apply`). When the coordinates of `y ∈ 𝕜ⁿ⁺¹`
  beyond `i` vanish, `‖y‖²` is the squared norm of its first `i` coordinates plus `‖yᵢ‖²`
  (`EuclideanSpace.norm_take_sq_add_sq`).
* `EuclideanSpace.finCastLEEquiv`: the first `m` coordinates of `𝕜ⁿ`, indexed by `Fin m`, as the
  first factor of the splitting along `j < m`.
* `OrthonormalBasis.singleton_repr_symm`: the inverse coordinate equivalence of
  `OrthonormalBasis.singleton` evaluates at `default`.
* `EuclideanSpace.finrank_subtype_val_lt` and `EuclideanSpace.finrank_subtype_not_val_lt`: the two
  factors of the splitting of `𝕜ⁿ` along `j < m` have dimensions `m` and `n - m`.
* `TauCeti.euclideanLinearEquivHom 𝕜 ι`: a unitary transformation of `EuclideanSpace 𝕜 ι` as a
  linear automorphism of `ι → 𝕜`.
* `LinearEquiv.toEuclideanIsometry`: a linear automorphism of `ι → 𝕜` preserving the Euclidean
  norm, as a linear isometric automorphism of `EuclideanSpace 𝕜 ι`.
* `PiLp.inner_single_left`, `PiLp.inner_single_right`: the inner product against `PiLp.single 2 i v`
  extracts the `i`-th coordinate inner product.
* `PiLp.norm_sq_eq_sum_inner`: the squared norm of an element of a finite Hilbert sum is the sum
  of the inner products of its components with themselves.
* `PiLp.adjoint_singleCLM`, `PiLp.adjoint_proj`: the coordinate inclusion into a Hilbert sum and
  the coordinate projection are adjoint to each other.
* `LinearIsometry.adjoint_piLpExtendByZero_apply`: the adjoint of the zero extension along an
  embedding `f : ι ↪ κ` reads off the coordinates in the range of `f`.
* `EuclideanSpace.basisFun_toBasis_constrL_apply`:
  `(EuclideanSpace.basisFun ι 𝕜).toBasis.constrL y g` expands as `∑ i, g i • y i`.
* `EuclideanSpace.truncVec` and `EuclideanSpace.tailVec`: coordinatewise truncation to `[-t, t]`
  and its complementary tail on `EuclideanSpace ℝ ι`.
* `LinearIsometryEquiv.submodulePiLp_orthogonalProjectionOnto`,
  `LinearIsometryEquiv.map_starProjection_apply`, and
  `LinearIsometryEquiv.mem_orthogonal_iff_forall_mem_orthogonal`: coordinatewise orthogonal
  projections and orthogonal complements under a linear isometry equivalence into `PiLp 2 F`.
* `LinearIsometry.cons`: a linear isometry `ψ : 𝕜ⁿ → W` with a unit vector `t` orthogonal to its
  range put first, the linear isometry `𝕜ⁿ⁺¹ → W`, `v ↦ v₀ t + ψ (v₁, …, vₙ)`.
* `EuclideanSpace.sum_sq_norm_apply_le_one` and `EuclideanSpace.sum_sq_norm_sum_conj_mul_mul_le`:
  coordinate estimates for a family satisfying Bessel's inequality.
-/

public section

noncomputable section

open scoped BigOperators

/-- The inverse coordinate equivalence of `OrthonormalBasis.singleton` reads the unique coordinate
of `EuclideanSpace 𝕜 ι`. -/
@[simp]
theorem OrthonormalBasis.singleton_repr_symm {ι 𝕜 : Type*} [Unique ι] [RCLike 𝕜]
    (v : EuclideanSpace 𝕜 ι) :
    (OrthonormalBasis.singleton ι 𝕜).repr.symm v = v default := by
  have h := OrthonormalBasis.singleton_repr (ι := ι) (𝕜 := 𝕜)
    ((OrthonormalBasis.singleton ι 𝕜).repr.symm v) default
  rwa [(OrthonormalBasis.singleton ι 𝕜).repr.apply_symm_apply, eq_comm] at h

namespace EuclideanSpace

/-- `EuclideanSpace.equiv` reads a Euclidean vector as its vector of coordinates. It is a rewrite
rule, not a simp lemma, so that the proofs which unfold the abbreviation with
`PiLp.coe_continuousLinearEquiv` keep their simp normal form. -/
theorem equiv_apply {𝕜 ι : Type*} [RCLike 𝕜] (x : EuclideanSpace 𝕜 ι) :
    EuclideanSpace.equiv ι 𝕜 x = WithLp.ofLp x :=
  rfl

/-- The dot product of the coordinates of a real Euclidean vector with themselves is its squared
norm. -/
theorem dotProduct_ofLp_self {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

open scoped InnerProductSpace in
/-- The dot product of the coordinates of two real Euclidean vectors is their inner product. -/
theorem ofLp_dotProduct_ofLp {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    WithLp.ofLp x ⬝ᵥ WithLp.ofLp y = ⟪x, y⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- A family of coordinate vectors is orthonormal in Euclidean space exactly when its
coordinate Gram matrix is the identity, `star (u a) ⬝ᵥ u b = δₐ_b`. -/
theorem orthonormal_toLp_iff_star_dotProduct {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq κ] {u : κ → ι → 𝕜} :
    Orthonormal 𝕜 (fun a ↦ WithLp.toLp 2 (u a)) ↔
      ∀ a b, star (u a) ⬝ᵥ u b = if a = b then 1 else 0 := by
  simp_rw [orthonormal_iff_ite, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

open scoped ComplexConjugate in
/-- The sum of `conj xⱼ * xⱼ` over the coordinates of a Euclidean vector `x` is `‖x‖²`. -/
theorem sum_conj_mul_self {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (x : EuclideanSpace 𝕜 ι) : ∑ j, conj (x j) * x j = (‖x‖ : 𝕜) ^ 2 := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply'] using inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) x

/-- The positive orthant in finite real Euclidean space is measurable. -/
theorem measurableSet_setOf_forall_pos {ι : Type*} [Finite ι] :
    MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, 0 < x i} := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_lt (measurable_const (a := (0 : ℝ))) (by fun_prop)

/-- The set of real Euclidean vectors whose `i`-th coordinate is negative and whose `j`-th
coordinate is positive is measurable. -/
theorem measurableSet_setOf_neg_and_pos {ι : Type*} (i j : ι) :
    MeasurableSet {x : EuclideanSpace ℝ ι | x i < 0 ∧ 0 < x j} :=
  (measurableSet_lt (by fun_prop : Measurable fun x : EuclideanSpace ℝ ι ↦ x i)
    measurable_const).inter
    (measurableSet_lt measurable_const (by fun_prop : Measurable fun x : EuclideanSpace ℝ ι ↦ x j))

/-- A quadratic form `∑ i, w i * x i ^ 2` that is diagonal in the coordinates of real Euclidean
space is positive definite exactly when all of its weights are positive. This is
`QuadraticMap.posDef_weightedSumSquares_iff` read in Euclidean coordinates. -/
theorem posDef_iff_of_forall_eq_sum_mul_sq {ι : Type*} [Fintype ι]
    {Q : QuadraticForm ℝ (EuclideanSpace ℝ ι)} {w : ι → ℝ} (hQ : ∀ x, Q x = ∑ i, w i * x i ^ 2) :
    Q.PosDef ↔ ∀ i, 0 < w i := by
  have hQ' : Q = (QuadraticMap.weightedSumSquares ℝ w).comp
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap :=
    QuadraticMap.ext fun x ↦ by simp [hQ, QuadraticMap.weightedSumSquares_apply, sq]
  rw [← QuadraticMap.posDef_weightedSumSquares_iff, hQ']
  refine ⟨fun h x hx ↦ ?_, fun h ↦ h.comp _ (WithLp.linearEquiv 2 ℝ (ι → ℝ)).injective⟩
  simpa using h (WithLp.toLp 2 x) (by simpa using hx)

/-- Two continuous linear maps on `EuclideanSpace 𝕜 ι` agreeing on the standard basis vectors
`EuclideanSpace.single i 1` are equal. -/
theorem ext_continuousLinearMap_single {𝕜 ι E : Type*} [RCLike 𝕜] [Finite ι] [DecidableEq ι]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] {L L' : EuclideanSpace 𝕜 ι →L[𝕜] E}
    (h : ∀ i, L (EuclideanSpace.single i 1) = L' (EuclideanSpace.single i 1)) : L = L' := by
  have := Fintype.ofFinite ι
  exact ContinuousLinearMap.coe_injective <| (EuclideanSpace.basisFun ι 𝕜).toBasis.ext fun i ↦ by
    simpa using h i

/-- The coordinates of the point `x + (t - xᵢ) eᵢ`: the `i`-th one is `t`, the others are
those of `x`. -/
theorem add_sub_smul_single_apply {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    (x : EuclideanSpace 𝕜 ι) (i j : ι) (t : 𝕜) :
    (x + (t - x i) • EuclideanSpace.single i (1 : 𝕜)) j = if j = i then t else x j := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The map `t ↦ x + (t - xᵢ) eᵢ`, replacing the `i`-th coordinate of `x` with `t`, is an
isometry, so `1`-Lipschitz. -/
theorem lipschitzWith_add_sub_smul_single {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace 𝕜 ι) (i : ι) :
    LipschitzWith 1 fun t : 𝕜 ↦ x + (t - x i) • EuclideanSpace.single i (1 : 𝕜) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    simp [dist_eq_norm, ← sub_smul, norm_smul]

/-- The point with `i`-th coordinate `t` and other coordinates `y` is obtained from the point with
`i`-th coordinate `s` and the same other coordinates by moving along the `i`-th axis. -/
theorem toLp_insertNth_eq_add_sub_smul_single {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (i : Fin (n + 1))
    (s t : 𝕜) (y : Fin n → 𝕜) :
    (WithLp.toLp 2 (i.insertNth t y) : EuclideanSpace 𝕜 (Fin (n + 1))) =
      WithLp.toLp 2 (i.insertNth s y) +
        (t - (WithLp.toLp 2 (i.insertNth s y) : EuclideanSpace 𝕜 (Fin (n + 1))) i) •
          EuclideanSpace.single i 1 := by
  ext j
  rw [add_sub_smul_single_apply]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    simp

variable {𝕜 : Type*} {ι : Type*} [Fintype ι]

/-- The square root of the dimension of a nonzero Euclidean space is positive. -/
theorem sqrt_card_pos [Nonempty ι] : 0 < Real.sqrt (Fintype.card ι) :=
  Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

/-- **A Euclidean coordinate divided by the norm is bounded:** `x j / ‖x‖ = O(1)` on
`EuclideanSpace ℝ ι`, along any filter. -/
theorem isBigO_apply_div_norm (l : Filter (EuclideanSpace ℝ ι)) (j : ι) :
    (fun x : EuclideanSpace ℝ ι ↦ x j / ‖x‖) =O[l] fun _ ↦ (1 : ℝ) :=
  ((Asymptotics.isBigO_inv_norm_smul_apply _ (fun _ ↦ EuclideanSpace.proj j) id).trans
    (Asymptotics.isBigO_const_const _ one_ne_zero _)).congr_left fun x ↦ by
      simp [div_eq_inv_mul]

/-- A coordinate of a real Euclidean vector is bounded in absolute value by its norm. -/
theorem abs_apply_le_norm (x : EuclideanSpace ℝ ι) (i : ι) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

/-- A real vector lies on the unit sphere of Euclidean space exactly when the dot product of its
coordinates with themselves is `1`. -/
theorem toLp_mem_sphere_zero_one_iff {v : ι → ℝ} :
    WithLp.toLp 2 v ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↔ v ⬝ᵥ v = 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    ← real_inner_self_eq_norm_sq, inner_toLp_toLp, star_trivial]

/-- The dot product of the coordinates of a point of the unit sphere of real Euclidean space with
themselves is `1`. -/
theorem dotProduct_ofLp_self_eq_one_of_mem_sphere {x : EuclideanSpace ℝ ι}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1) : WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = 1 := by
  rw [dotProduct_ofLp_self, mem_sphere_zero_iff_norm.1 hx, one_pow]

/-- The Euclidean norm on `ℝ¹` is the absolute value of the coordinate. -/
theorem norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

/-- The Euclidean distance on `ℝ¹` is the distance of the coordinates. -/
theorem dist_fin_one (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = dist (x 0) (y 0) := by
  rw [dist_eq_norm, norm_fin_one, PiLp.sub_apply, Real.dist_eq]

/-- A point of `ℝ¹` lies on the sphere of radius `r ≥ 0` about `y` exactly when its coordinate is
one of the two endpoints `y 0 - r` and `y 0 + r`. -/
theorem mem_sphere_fin_one {x y : EuclideanSpace ℝ (Fin 1)} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.sphere y r ↔ x 0 = y 0 - r ∨ x 0 = y 0 + r := by
  rw [Metric.mem_sphere, dist_eq_norm, norm_fin_one, PiLp.sub_apply, abs_eq hr, or_comm,
    sub_eq_iff_eq_add', sub_eq_iff_eq_add', ← sub_eq_add_neg]

/-- A point of `ℝ¹` lies in the open ball of radius `r` about `y` exactly when its coordinate lies
in the open interval `(y 0 - r, y 0 + r)`. -/
theorem mem_ball_fin_one {x y : EuclideanSpace ℝ (Fin 1)} {r : ℝ} :
    x ∈ Metric.ball y r ↔ y 0 - r < x 0 ∧ x 0 < y 0 + r := by
  rw [Metric.mem_ball, dist_eq_norm, norm_fin_one, PiLp.sub_apply, abs_sub_lt_iff,
    sub_lt_iff_lt_add', sub_lt_comm, and_comm]

/-- The squared Euclidean norm on `ℝ²` is the sum of the squared coordinates. -/
theorem norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The vector `(c, 0)` of `ℝ²` has norm `|c|`. -/
theorem norm_toLp_vec2_zero (c : ℝ) : ‖(!₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ = |c| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- The coordinates of a point of the unit sphere of `ℝ³` satisfy `x₀² + x₁² + x₂² = 1`. -/
theorem sq_add_sq_add_sq_of_mem_sphere {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  have h : ‖x‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 hx, one_pow]
  rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h

/-- A point of the unit sphere of `ℝ³` lies on the first coordinate axis, `x₁ = x₂ = 0`, exactly
when its first coordinate is `±1`. -/
theorem apply_one_eq_zero_and_apply_two_eq_zero_iff_of_mem_sphere
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    x 1 = 0 ∧ x 2 = 0 ↔ |x 0| = 1 := by
  have h := sq_add_sq_add_sq_of_mem_sphere hx
  rw [← pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero, sq_abs]
  constructor
  · rintro ⟨h₁, h₂⟩
    simpa [h₁, h₂] using h
  · intro h₀
    exact ⟨by nlinarith, by nlinarith⟩

/-- For a vector `x` whose coordinates sum to one, the `x`-weighted mean squared distance from
`x` to the standard basis vectors is `1 - ‖x‖ ^ 2`. -/
theorem sum_mul_dist_basisFun_sq {x : EuclideanSpace ℝ ι} (hx1 : ∑ i, x i = 1) :
    ∑ i, x i * dist x (EuclideanSpace.basisFun ι ℝ i) ^ 2 = 1 - ‖x‖ ^ 2 := by
  classical
  have hdist (i : ι) :
      dist x (EuclideanSpace.basisFun ι ℝ i) ^ 2 = ‖x‖ ^ 2 - 2 * x i + 1 := by
    rw [EuclideanSpace.basisFun_apply, dist_eq_norm, norm_sub_sq_real,
      EuclideanSpace.inner_single_right]
    simp
  calc
    ∑ i, x i * dist x (EuclideanSpace.basisFun ι ℝ i) ^ 2 =
        ∑ i, (‖x‖ ^ 2 * x i - 2 * x i ^ 2 + x i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hdist]; ring
    _ = ‖x‖ ^ 2 * ∑ i, x i - 2 * ∑ i, x i ^ 2 + ∑ i, x i := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = 1 - ‖x‖ ^ 2 := by
      rw [hx1, ← EuclideanSpace.real_norm_sq_eq]
      ring

/-- A point `x` of the standard simplex is, on average over the vertices weighted by its own
coordinates, at distance at most `√(1 - ‖x‖ ^ 2)` from them. -/
theorem sum_mul_dist_basisFun_le_sqrt {x : EuclideanSpace ℝ ι} (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i, x i = 1) :
    ∑ i, x i * dist x (EuclideanSpace.basisFun ι ℝ i) ≤ √(1 - ‖x‖ ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  calc
    (∑ i, x i * dist x (EuclideanSpace.basisFun ι ℝ i)) ^ 2 ≤
        (∑ i, x i) * ∑ i, x i * dist x (EuclideanSpace.basisFun ι ℝ i) ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      · exact fun i _ ↦ hx0 i
      · exact fun i _ ↦ mul_nonneg (hx0 i) (sq_nonneg _)
      · exact fun i _ ↦ le_of_eq (by ring)
    _ = 1 - ‖x‖ ^ 2 := by rw [hx1, one_mul, sum_mul_dist_basisFun_sq hx1]

/-- A `K`-Lipschitz function on the standard simplex differs at `x` from the `x`-weighted average
of its values at the vertices by at most `K * √(1 - ‖x‖ ^ 2)`. -/
theorem abs_sub_sum_mul_basisFun_le_sqrt {x : EuclideanSpace ℝ ι} (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i, x i = 1) {f : EuclideanSpace ℝ ι → ℝ} {K : NNReal} (hK : LipschitzWith K f) :
    |f x - ∑ i, x i * f (EuclideanSpace.basisFun ι ℝ i)| ≤ K * √(1 - ‖x‖ ^ 2) :=
  calc
    |f x - ∑ i, x i * f (EuclideanSpace.basisFun ι ℝ i)| =
        |∑ i, x i * (f x - f (EuclideanSpace.basisFun ι ℝ i))| := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hx1, one_mul]
    _ ≤ ∑ i, x i * |f x - f (EuclideanSpace.basisFun ι ℝ i)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hx0 i)]
    _ ≤ ∑ i, x i * (K * dist x (EuclideanSpace.basisFun ι ℝ i)) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hx0 i)
      simpa [Real.dist_eq] using hK.dist_le_mul x (EuclideanSpace.basisFun ι ℝ i)
    _ = K * ∑ i, x i * dist x (EuclideanSpace.basisFun ι ℝ i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ K * √(1 - ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_mul_dist_basisFun_le_sqrt hx0 hx1) K.coe_nonneg

/-- A difference of two coordinates of a real Euclidean vector is at most `√2` times its norm. -/
theorem abs_sub_le_sqrt_two_mul_norm (v : EuclideanSpace ℝ ι) (i j : ι) :
    |v i - v j| ≤ √2 * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_sub_le_sqrt_two_mul_norm v i j

/-- The vector `eᵢ - eⱼ` attains the bound `abs_sub_le_sqrt_two_mul_norm`. -/
theorem abs_sub_eq_sqrt_two_mul_norm_single_sub_single [DecidableEq ι] (i j : ι) :
    |(single i 1 - single j 1 : EuclideanSpace ℝ ι) i -
        (single i 1 - single j 1 : EuclideanSpace ℝ ι) j| =
      √2 * ‖(single i 1 - single j 1 : EuclideanSpace ℝ ι)‖ := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  rw [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := ι)).norm_sub_eq_sqrt_two hij,
    Real.mul_self_sqrt zero_le_two]
  norm_num [hij, hij.symm]

/-- The difference of two distinct standard basis vectors has norm `√2`. -/
@[simp]
theorem norm_single_one_sub_single_one [RCLike 𝕜] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    ‖single j (1 : 𝕜) - single i 1‖ = √2 :=
  orthonormal_single.norm_sub_eq_sqrt_two hij.symm

/-- A Euclidean vector is orthogonal to the constant vector `1` exactly when its coordinates sum
to zero. -/
theorem mem_orthogonal_singleton_toLp_one_iff [RCLike 𝕜] {x : EuclideanSpace 𝕜 ι} :
    x ∈ (𝕜 ∙ WithLp.toLp 2 (1 : ι → 𝕜))ᗮ ↔ ∑ i, x i = 0 := by
  simp [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eq_star_dotProduct, dotProduct]

omit [Fintype ι] in
variable (𝕜) in
/-- The subspace of the vectors of `EuclideanSpace 𝕜 ι` whose coordinates in `s` vanish:
Mathlib's `Submodule.pi s ⊥`, read in Euclidean space. -/
def vanishingOn [RCLike 𝕜] (s : Set ι) : Submodule 𝕜 (EuclideanSpace 𝕜 ι) :=
  (Submodule.pi s fun _ ↦ ⊥).comap (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).toLinearMap

omit [Fintype ι] in
@[simp]
theorem mem_vanishingOn [RCLike 𝕜] {s : Set ι} {x : EuclideanSpace 𝕜 ι} :
    x ∈ vanishingOn 𝕜 s ↔ ∀ i ∈ s, x i = 0 := by simp [vanishingOn, Submodule.mem_pi]

omit [Fintype ι] in
/-- Vectors vanishing on a set of coordinates vanish on its subsets. -/
theorem vanishingOn_anti [RCLike 𝕜] : Antitone (vanishingOn 𝕜 : Set ι → Submodule 𝕜 _) :=
  fun _ _ hst _ hx ↦ mem_vanishingOn.2 fun i hi ↦ mem_vanishingOn.1 hx i (hst hi)

omit [Fintype ι] in
/-- Every vector vanishes on the empty set of coordinates. -/
@[simp] theorem vanishingOn_empty [RCLike 𝕜] : vanishingOn 𝕜 (∅ : Set ι) = ⊤ := by ext; simp

omit [Fintype ι] in
/-- A vector vanishes on `s ∪ t` exactly when it vanishes on `s` and on `t`. -/
theorem vanishingOn_union [RCLike 𝕜] (s t : Set ι) :
    vanishingOn 𝕜 (s ∪ t) = vanishingOn 𝕜 s ⊓ vanishingOn 𝕜 t := by ext; simp [or_imp, forall_and]

/-- The orthogonal complement of the vectors vanishing on `s` is `vanishingOn 𝕜 sᶜ`. -/
theorem orthogonal_vanishingOn [RCLike 𝕜] (s : Set ι) : (vanishingOn 𝕜 s)ᗮ = vanishingOn 𝕜 sᶜ := by
  classical
  ext x
  simp only [Submodule.mem_orthogonal, mem_vanishingOn, Set.mem_compl_iff]
  refine ⟨fun h i hi ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa [inner_single_left] using h (single i 1) fun j hj ↦ by simp [ne_of_mem_of_not_mem hj hi]
  · rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i ∈ s <;> simp [*]

/-- The vectors of `EuclideanSpace 𝕜 ι` vanishing on a finset `s` of coordinates form a subspace
of dimension `card ι - #s`. -/
theorem finrank_vanishingOn [RCLike 𝕜] (s : Finset ι) :
    Module.finrank 𝕜 (vanishingOn 𝕜 (s : Set ι)) = Fintype.card ι - s.card := by
  classical
  -- The vectors vanishing on `s` are the kernel of the surjective restriction to `s`.
  let f : EuclideanSpace 𝕜 ι →ₗ[𝕜] (s → 𝕜) :=
    LinearMap.pi fun i ↦ (proj (i : ι) : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).toLinearMap
  have hker : LinearMap.ker f = vanishingOn 𝕜 (s : Set ι) := by ext x; simp [f, funext_iff]
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun a ↦
    ⟨WithLp.toLp 2 fun j ↦ if h : j ∈ s then a ⟨j, h⟩ else 0, by ext i; simp [f]⟩
  have := LinearMap.finrank_range_add_finrank_ker f
  rw [hker, hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    finrank_euclideanSpace] at this
  omega

section take

variable {m n : ℕ}

/-- The first `m` coordinates of a point of `𝕜ⁿ`, for `m ≤ n`: `Fin.take` on Euclidean space. -/
def take (hm : m ≤ n) (x : EuclideanSpace 𝕜 (Fin n)) : EuclideanSpace 𝕜 (Fin m) :=
  WithLp.toLp 2 (Fin.take m hm x.ofLp)

@[simp]
theorem take_apply (hm : m ≤ n) (x : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) :
    take hm x i = x (Fin.castLE hm i) :=
  (rfl)

theorem continuous_take [TopologicalSpace 𝕜] (hm : m ≤ n) : Continuous (take (𝕜 := 𝕜) hm) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  simp only [Fin.take_apply]
  fun_prop

/-- For a vector whose coordinates beyond `i` vanish, the squared norm splits into that of its
first `i` coordinates and the squared norm of coordinate `i`. -/
theorem norm_take_sq_add_sq [SeminormedAddCommGroup 𝕜] {i : Fin (n + 1)}
    {y : EuclideanSpace 𝕜 (Fin (n + 1))} (hy : ∀ j : Fin (n + 1), i < j → y j = 0) :
    ‖take i.is_lt.le y‖ ^ 2 + ‖y i‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_eq_sum_castLE_add i _ fun j hj => by simp [hy j hj]]
  simp

variable [RCLike 𝕜]

/-- The zero extension of `w : 𝕜ᵐ` to `𝕜ⁿ` along `Fin.castLE` keeps the first `m` coordinates. -/
theorem piLpExtendByZero_castLEEmb_apply_castLE (hm : m ≤ n) (w : EuclideanSpace 𝕜 (Fin m))
    (i : Fin m) :
    LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hm) w (Fin.castLE hm i) = w i :=
  (Fin.castLE_injective hm).extend_apply w.ofLp 0 i

/-- The zero extension of `w : 𝕜ᵐ` to `𝕜ⁿ` along `Fin.castLE` vanishes beyond the first `m`
coordinates. -/
theorem piLpExtendByZero_castLEEmb_apply_of_le (hm : m ≤ n) (w : EuclideanSpace 𝕜 (Fin m))
    {j : Fin n} (hj : m ≤ j.val) :
    LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hm) w j = 0 :=
  LinearIsometry.piLpExtendByZero_apply_eq_zero (by rintro ⟨i, rfl⟩; simp at hj; omega) w

/-- Taking the first `m` coordinates undoes the zero extension along `Fin.castLE`. -/
@[simp]
theorem take_piLpExtendByZero_castLEEmb (hm : m ≤ n) (w : EuclideanSpace 𝕜 (Fin m)) :
    take hm (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hm) w) = w := by
  ext i
  exact piLpExtendByZero_castLEEmb_apply_castLE hm w i

/-- A point of `𝕜ⁿ` whose coordinates vanish beyond the first `m` is the zero extension of its
first `m` coordinates. -/
theorem piLpExtendByZero_castLEEmb_take (hm : m ≤ n) {x : EuclideanSpace 𝕜 (Fin n)}
    (hx : ∀ j : Fin n, m ≤ j.val → x j = 0) :
    LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hm) (take hm x) = x := by
  ext j
  by_cases hj : j.val < m
  · simpa using piLpExtendByZero_castLEEmb_apply_castLE hm (take hm x) ⟨j, hj⟩
  · rw [piLpExtendByZero_castLEEmb_apply_of_le hm _ (not_lt.1 hj), hx j (not_lt.1 hj)]

end take

variable [RCLike 𝕜]

omit [Fintype ι] in
/-- Every coordinate projection of Euclidean space is surjective. -/
theorem surjective_proj (i : ι) : Function.Surjective (EuclideanSpace.proj (𝕜 := 𝕜) i) := by
  classical
  exact fun r ↦ ⟨EuclideanSpace.single i r, by simp⟩

/-- The coordinates of the standard basis of Euclidean space are the identity: the inverse of its
coordinate map fixes every vector. -/
@[simp]
theorem basisFun_repr_symm_apply (x : EuclideanSpace 𝕜 ι) : (basisFun ι 𝕜).repr.symm x = x := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  exact (basisFun_repr ι 𝕜 x i).symm

/-- The Riesz representative of the coordinate projection `x ↦ xᵢ` is the basis vector `eᵢ`. -/
@[simp]
theorem toDual_symm_proj [DecidableEq ι] (i : ι) :
    (InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 ι)).symm (EuclideanSpace.proj i) =
      EuclideanSpace.single i 1 := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext y
  simp [EuclideanSpace.inner_single_left]

/-- The coordinates of the Riesz representative of a linear functional `φ` on `ℝⁿ` are its values
`φ(eᵢ)` on the standard basis. -/
@[simp]
theorem toDual_symm_apply [DecidableEq ι] (φ : StrongDual ℝ (EuclideanSpace ℝ ι)) (i : ι) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm φ i = φ (EuclideanSpace.single i 1) := by
  rw [← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right]
  simp

/-- The squared norm of a linear functional on `ℝⁿ` is the sum of the squares of its values on the
standard basis: `‖φ‖² = ∑ᵢ φ(eᵢ)²`. -/
theorem norm_sq_eq_sum_apply_single_sq [DecidableEq ι] (φ : StrongDual ℝ (EuclideanSpace ℝ ι)) :
    ‖φ‖ ^ 2 = ∑ i, φ (EuclideanSpace.single i 1) ^ 2 := by
  rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.norm_map,
    EuclideanSpace.real_norm_sq_eq]
  simp only [toDual_symm_apply]

/-- The quadratic form of a real matrix `A` at the Riesz representative of a linear functional `φ`
on `ℝⁿ` is `∑ᵢⱼ Aᵢⱼ φ(eᵢ) φ(eⱼ)`. -/
theorem _root_.Matrix.toQuadraticForm'_toDual_symm [DecidableEq ι] (A : Matrix ι ι ℝ)
    (φ : StrongDual ℝ (EuclideanSpace ℝ ι)) :
    A.toQuadraticForm' ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm φ) =
      ∑ i, ∑ j, A i j * (φ (EuclideanSpace.single i 1) * φ (EuclideanSpace.single j 1)) := by
  simp only [Matrix.toQuadraticForm'_apply_eq_sum_sum, toDual_symm_apply]

variable (𝕜) in
/-- Splitting off the first coordinate identifies `𝕜ⁿ⁺¹` with `𝕜 × 𝕜ⁿ`: the continuous linear
equivalence `(t, x) ↦ (t, x₀, …, xₙ₋₁)`. This is `Fin.consEquivL` read in Euclidean
coordinates. -/
def consEquivL (n : ℕ) : (𝕜 × EuclideanSpace 𝕜 (Fin n)) ≃L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1)) :=
  ((ContinuousLinearEquiv.refl 𝕜 𝕜).prodCongr (EuclideanSpace.equiv (Fin n) 𝕜)).trans
    ((Fin.consEquivL 𝕜 fun _ => 𝕜).trans (EuclideanSpace.equiv (Fin (n + 1)) 𝕜).symm)

theorem consEquivL_apply {n : ℕ} (z : 𝕜 × EuclideanSpace 𝕜 (Fin n)) :
    consEquivL 𝕜 n z = WithLp.toLp 2 (Fin.cons z.1 (WithLp.ofLp z.2)) := by
  ext i
  simp [consEquivL, Fin.consEquivL_apply, PiLp.coe_continuousLinearEquiv]

@[simp]
theorem consEquivL_apply_zero {n : ℕ} (z : 𝕜 × EuclideanSpace 𝕜 (Fin n)) :
    consEquivL 𝕜 n z 0 = z.1 := by
  simp [consEquivL_apply]

@[simp]
theorem consEquivL_apply_succ {n : ℕ} (z : 𝕜 × EuclideanSpace 𝕜 (Fin n)) (i : Fin n) :
    consEquivL 𝕜 n z i.succ = z.2 i := by
  simp [consEquivL_apply]

theorem consEquivL_symm_apply {n : ℕ} (x : EuclideanSpace 𝕜 (Fin (n + 1))) :
    (consEquivL 𝕜 n).symm x = (x 0, WithLp.toLp 2 (Fin.tail (WithLp.ofLp x))) := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]

@[simp]
theorem consEquivL_symm_apply_fst {n : ℕ} (x : EuclideanSpace 𝕜 (Fin (n + 1))) :
    ((consEquivL 𝕜 n).symm x).1 = x 0 := by
  simp [consEquivL_symm_apply]

@[simp]
theorem consEquivL_symm_apply_snd {n : ℕ} (x : EuclideanSpace 𝕜 (Fin (n + 1))) (i : Fin n) :
    ((consEquivL 𝕜 n).symm x).2 i = x i.succ := by
  simp [consEquivL_symm_apply, Fin.tail]

@[simp]
theorem consEquivL_symm_single_zero {n : ℕ} (a : 𝕜) :
    (consEquivL 𝕜 n).symm (EuclideanSpace.single 0 a) = (a, 0) := by
  ext i
  · simp
  · simp

@[simp]
theorem consEquivL_symm_single_succ {n : ℕ} (j : Fin n) (a : 𝕜) :
    (consEquivL 𝕜 n).symm (EuclideanSpace.single j.succ a) = (0, EuclideanSpace.single j a) := by
  ext i
  · simp
  · simp [Fin.succ_inj]

/-- The inner product of `𝕜ⁿ⁺¹ = 𝕜 × 𝕜ⁿ` is the sum of the inner products of the factors. -/
theorem inner_consEquivL {n : ℕ} (z w : 𝕜 × EuclideanSpace 𝕜 (Fin n)) :
    inner 𝕜 (consEquivL 𝕜 n z) (consEquivL 𝕜 n w) = inner 𝕜 z.1 w.1 + inner 𝕜 z.2 w.2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]

/-- The dot product of the coordinates of two vectors of `𝕜ⁿ⁺¹ = 𝕜 × 𝕜ⁿ` is the sum of the
product of the first coordinates and the dot product of the others. -/
theorem consEquivL_dotProduct {n : ℕ} (z w : 𝕜 × EuclideanSpace 𝕜 (Fin n)) :
    WithLp.ofLp (consEquivL 𝕜 n z) ⬝ᵥ WithLp.ofLp (consEquivL 𝕜 n w) =
      z.1 * w.1 + WithLp.ofLp z.2 ⬝ᵥ WithLp.ofLp w.2 := by
  simp [dotProduct, Fin.sum_univ_succ]

/-- Two matrices with `n + 1` columns agree when they agree on the coordinates of all vectors
`(t, x)` of `𝕜 × 𝕜ⁿ`. -/
theorem matrix_ext_consEquivL {m : Type*} {n : ℕ} {A B : Matrix m (Fin (n + 1)) 𝕜}
    (h : ∀ z, A.mulVec (WithLp.ofLp (consEquivL 𝕜 n z)) =
      B.mulVec (WithLp.ofLp (consEquivL 𝕜 n z))) : A = B := by
  refine Matrix.mulVec_injective (funext fun x ↦ ?_)
  simpa using h ((consEquivL 𝕜 n).symm (WithLp.toLp 2 x))

/-- The inner product of `y ∈ 𝕜ⁿ⁺¹ = 𝕜 × 𝕜ⁿ` with a vector `(0, ν)` only sees the last `n`
coordinates of `y`. -/
theorem inner_consEquivL_zero {n : ℕ} (y : EuclideanSpace 𝕜 (Fin (n + 1)))
    (ν : EuclideanSpace 𝕜 (Fin n)) :
    inner 𝕜 y (consEquivL 𝕜 n (0, ν)) = inner 𝕜 ((consEquivL 𝕜 n).symm y).2 ν := by
  obtain ⟨z, rfl⟩ := (consEquivL 𝕜 n).surjective y
  simp [inner_consEquivL]

/-- The squared norm of `𝕜ⁿ⁺¹ = 𝕜 × 𝕜ⁿ` is the sum of the squared norms of the factors. -/
theorem norm_consEquivL_sq {n : ℕ} (z : 𝕜 × EuclideanSpace 𝕜 (Fin n)) :
    ‖consEquivL 𝕜 n z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]

/-- The distance of `𝕜ⁿ⁺¹ = 𝕜 × 𝕜ⁿ` is the `ℓ²` combination of the distances of the factors. -/
theorem dist_consEquivL_sq {n : ℕ} (z w : 𝕜 × EuclideanSpace 𝕜 (Fin n)) :
    dist (consEquivL 𝕜 n z) (consEquivL 𝕜 n w) ^ 2 = dist z.1 w.1 ^ 2 + dist z.2 w.2 ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← map_sub, norm_consEquivL_sq, Prod.fst_sub,
    Prod.snd_sub]

/-- A ball of `𝕜ⁿ⁺¹ = 𝕜 × 𝕜ⁿ` lies in the product of the balls of the same radius. -/
theorem preimage_consEquivL_ball_subset {n : ℕ} (w : 𝕜 × EuclideanSpace 𝕜 (Fin n)) (s : ℝ) :
    consEquivL 𝕜 n ⁻¹' Metric.ball (consEquivL 𝕜 n w) s ⊆
      Metric.ball w.1 s ×ˢ Metric.ball w.2 s := by
  intro z hz
  rw [Set.mem_preimage, Metric.mem_ball] at hz
  have h := dist_consEquivL_sq z w
  have hs : 0 ≤ s := dist_nonneg.trans hz.le
  have hs2 : dist (consEquivL 𝕜 n z) (consEquivL 𝕜 n w) ^ 2 < s ^ 2 :=
    pow_lt_pow_left₀ hz dist_nonneg two_ne_zero
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hs (by nlinarith [sq_nonneg (dist z.2 w.2)]),
    lt_of_pow_lt_pow_left₀ 2 hs (by nlinarith [sq_nonneg (dist z.1 w.1)])⟩

/-- The product of the balls of half the radius lies in a ball of `𝕜ⁿ⁺¹ = 𝕜 × 𝕜ⁿ`. -/
theorem ball_prod_ball_subset_preimage_consEquivL_ball {n : ℕ}
    (w : 𝕜 × EuclideanSpace 𝕜 (Fin n)) {s : ℝ} (hs : 0 < s) :
    Metric.ball w.1 (s / 2) ×ˢ Metric.ball w.2 (s / 2) ⊆
      consEquivL 𝕜 n ⁻¹' Metric.ball (consEquivL 𝕜 n w) s := by
  rintro z ⟨h1, h2⟩
  rw [Metric.mem_ball] at h1 h2
  rw [Set.mem_preimage, Metric.mem_ball]
  have h := dist_consEquivL_sq z w
  have h3 := pow_lt_pow_left₀ h1 dist_nonneg two_ne_zero
  have h4 := pow_lt_pow_left₀ h2 dist_nonneg two_ne_zero
  exact lt_of_pow_lt_pow_left₀ 2 hs.le (by nlinarith)

variable (𝕜) in
/-- Splitting off the first coordinate identifies `𝕜ⁿ⁺¹` with `𝕜 × (Fin n → 𝕜)`: the continuous
`R`-linear equivalence `(t, x) ↦ (t, x₀, …, xₙ₋₁)`, for any ring `R` of scalars acting on `𝕜`.
Unlike `EuclideanSpace.consEquivL`, the tail is the plain function space `Fin n → 𝕜` and the
scalars need not be `𝕜`; for instance `ℂᵐ⁺¹` splits as a real vector space into `ℂ × (Fin m → ℂ)`.
-/
def consPiEquivL (R : Type*) [Semiring R] [Module R 𝕜] (n : ℕ) :
    (𝕜 × (Fin n → 𝕜)) ≃L[R] EuclideanSpace 𝕜 (Fin (n + 1)) :=
  (Fin.consEquivL R fun _ => 𝕜).trans (PiLp.continuousLinearEquiv 2 R fun _ => 𝕜).symm

/-- `EuclideanSpace.consPiEquivL` prepends the first coordinate to the tail. -/
theorem consPiEquivL_apply {R : Type*} [Semiring R] [Module R 𝕜] {n : ℕ} (z : 𝕜 × (Fin n → 𝕜)) :
    consPiEquivL 𝕜 R n z = WithLp.toLp 2 (Fin.cons z.1 z.2) := by
  ext i
  simp [consPiEquivL, Fin.consEquivL_apply]

/-- The first coordinate of `EuclideanSpace.consPiEquivL 𝕜 R n z` is `z.1`. -/
@[simp]
theorem consPiEquivL_apply_zero {R : Type*} [Semiring R] [Module R 𝕜] {n : ℕ}
    (z : 𝕜 × (Fin n → 𝕜)) : consPiEquivL 𝕜 R n z 0 = z.1 := by
  simp [consPiEquivL_apply]

/-- The coordinate `i + 1` of `EuclideanSpace.consPiEquivL 𝕜 R n z` is `z.2 i`. -/
@[simp]
theorem consPiEquivL_apply_succ {R : Type*} [Semiring R] [Module R 𝕜] {n : ℕ}
    (z : 𝕜 × (Fin n → 𝕜)) (i : Fin n) : consPiEquivL 𝕜 R n z i.succ = z.2 i := by
  simp [consPiEquivL_apply]

/-- The inverse of `EuclideanSpace.consPiEquivL` splits off the first coordinate,
`x ↦ (x 0, (x (i + 1))ᵢ)`. -/
@[simp]
theorem consPiEquivL_symm_apply {R : Type*} [Semiring R] [Module R 𝕜] {n : ℕ}
    (x : EuclideanSpace 𝕜 (Fin (n + 1))) :
    (consPiEquivL 𝕜 R n).symm x = (x 0, fun i => x i.succ) := by
  ext <;> simp [consPiEquivL, Fin.tail]

variable (𝕜) in
/-- The two coordinates identify `𝕜²` with the `L²` product `WithLp 2 (𝕜 × 𝕜)`, as a linear
isometry equivalence `x ↦ (x 0, x 1)`. -/
def finTwoEquivProd : EuclideanSpace 𝕜 (Fin 2) ≃ₗᵢ[𝕜] WithLp 2 (𝕜 × 𝕜) where
  toFun x := WithLp.toLp 2 (x 0, x 1)
  invFun p := WithLp.toLp 2 ![p.fst, p.snd]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext k
    fin_cases k <;> rfl
  right_inv _ := rfl
  norm_map' x := by
    -- `simp` does not unfold the coercion of the linear equivalence under construction, so state
    -- its value `WithLp.toLp 2 (x 0, x 1)` first.
    change ‖WithLp.toLp 2 (x 0, x 1)‖ = ‖x‖
    simp [WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_eq, Fin.sum_univ_two]

@[simp]
theorem finTwoEquivProd_apply_fst (x : EuclideanSpace 𝕜 (Fin 2)) :
    (finTwoEquivProd 𝕜 x).fst = x 0 :=
  (rfl)

@[simp]
theorem finTwoEquivProd_apply_snd (x : EuclideanSpace 𝕜 (Fin 2)) :
    (finTwoEquivProd 𝕜 x).snd = x 1 :=
  (rfl)

@[simp]
theorem finTwoEquivProd_symm_apply (p : WithLp 2 (𝕜 × 𝕜)) :
    (finTwoEquivProd 𝕜).symm p = WithLp.toLp 2 ![p.fst, p.snd] :=
  (rfl)

/-- A finite-dimensional inner product space admits a linear isometry into `EuclideanSpace 𝕜 ι`
if and only if its dimension is at most the cardinality of `ι`. -/
theorem nonempty_linearIsometry_iff_finrank_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    Nonempty (E →ₗᵢ[𝕜] EuclideanSpace 𝕜 ι) ↔ Module.finrank 𝕜 E ≤ Fintype.card ι := by
  refine ⟨fun ⟨L⟩ ↦ finrank_euclideanSpace (𝕜 := 𝕜) (ι := ι) ▸
    LinearMap.finrank_le_finrank_of_injective L.injective, fun h ↦ ?_⟩
  obtain ⟨f⟩ : Nonempty (Fin (Module.finrank 𝕜 E) ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  exact ⟨(LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f).comp
    (stdOrthonormalBasis 𝕜 E).repr.toLinearIsometry⟩

open scoped InnerProductSpace in
/-- A finite family of vectors of an inner product space has a copy in `EuclideanSpace 𝕜 ι` with
the same norms and mutual inner products: its span has dimension at most `card ι`. -/
theorem exists_norm_eq_and_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (w : ι → E) :
    ∃ w' : ι → EuclideanSpace 𝕜 ι,
      (∀ i, ‖w' i‖ = ‖w i‖) ∧ ∀ i j, ⟪w' i, w' j⟫_𝕜 = ⟪w i, w j⟫_𝕜 := by
  let W := Submodule.span 𝕜 (Set.range w)
  have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  obtain ⟨L⟩ : Nonempty (W →ₗᵢ[𝕜] EuclideanSpace 𝕜 ι) :=
    nonempty_linearIsometry_iff_finrank_le.2 (finrank_range_le_card (R := 𝕜) w)
  have hw (i : ι) : w i ∈ W := Submodule.subset_span ⟨i, rfl⟩
  refine ⟨fun i ↦ L ⟨w i, hw i⟩, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [L.norm_map, ← Submodule.norm_coe]
  · rw [L.inner_map_map, Submodule.coe_inner]

section sumEquivProd

/-! `EuclideanSpace.sumEquivProd` is a reducible composite, so `simp` unfolds it through
`ContinuousLinearEquiv.trans_apply` before these lemmas could fire; they are not `@[simp]` and
are meant for `rw` and `simp only`. -/

variable {κ : Type*} [Fintype κ]

/-- The first block of `EuclideanSpace.sumEquivProd x` reads the `Sum.inl` coordinates of `x`. -/
theorem sumEquivProd_apply_fst (x : EuclideanSpace 𝕜 (ι ⊕ κ)) (i : ι) :
    (sumEquivProd x).1 i = x (Sum.inl i) :=
  rfl

/-- The second block of `EuclideanSpace.sumEquivProd x` reads the `Sum.inr` coordinates of `x`. -/
theorem sumEquivProd_apply_snd (x : EuclideanSpace 𝕜 (ι ⊕ κ)) (k : κ) :
    (sumEquivProd x).2 k = x (Sum.inr k) :=
  rfl

end sumEquivProd

section finAddEquivProd

/-- Pairing `ζ ∈ 𝕜ⁿ⁺ᵐ` with a vector of the first block `𝕜ⁿ` only sees the first block of `ζ`. -/
theorem inner_finAddEquivProd_symm_mk_zero (ζ : EuclideanSpace 𝕜 (Fin (n + m)))
    (w : EuclideanSpace 𝕜 (Fin n)) :
    inner 𝕜 ζ ((finAddEquivProd (𝕜 := 𝕜) (n := n) (m := m)).symm (w, 0)) =
      inner 𝕜 (finAddEquivProd ζ).1 w := by
  simp [inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_add]

/-- Pairing `ζ ∈ 𝕜ⁿ⁺ᵐ` with a vector of the second block `𝕜ᵐ` only sees the second block of
`ζ`. -/
theorem inner_finAddEquivProd_symm_zero_mk (ζ : EuclideanSpace 𝕜 (Fin (n + m)))
    (w : EuclideanSpace 𝕜 (Fin m)) :
    inner 𝕜 ζ ((finAddEquivProd (𝕜 := 𝕜) (n := n) (m := m)).symm (0, w)) =
      inner 𝕜 (finAddEquivProd ζ).2 w := by
  simp [inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_add]

end finAddEquivProd

section sumCompl

variable (𝕜) (p : ι → Prop) [DecidablePred p]

/-- Splitting the coordinates along a predicate `p` identifies `EuclideanSpace 𝕜 ι` with the
product of the Euclidean spaces on the coordinates satisfying `p` and on the others. This is
`EuclideanSpace.sumEquivProd` for the decomposition `ι ≃ {i // p i} ⊕ {i // ¬p i}`. -/
def sumComplEquivProd :
    EuclideanSpace 𝕜 ι ≃L[𝕜] EuclideanSpace 𝕜 {i // p i} × EuclideanSpace 𝕜 {i // ¬p i} :=
  (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (Equiv.sumCompl p).symm).toContinuousLinearEquiv.trans
    sumEquivProd

variable {𝕜 p}

@[simp]
theorem sumComplEquivProd_apply_fst (x : EuclideanSpace 𝕜 ι) (i : {i // p i}) :
    (sumComplEquivProd 𝕜 p x).1 i = x i := by
  simp [sumComplEquivProd, Equiv.piCongrLeft']

@[simp]
theorem sumComplEquivProd_apply_snd (x : EuclideanSpace 𝕜 ι) (i : {i // ¬p i}) :
    (sumComplEquivProd 𝕜 p x).2 i = x i := by
  simp [sumComplEquivProd, Equiv.piCongrLeft']

theorem sumComplEquivProd_symm_apply
    (z : EuclideanSpace 𝕜 {i // p i} × EuclideanSpace 𝕜 {i // ¬p i}) (i : ι) :
    (sumComplEquivProd 𝕜 p).symm z i = if h : p i then z.1 ⟨i, h⟩ else z.2 ⟨i, h⟩ := by
  obtain ⟨x, rfl⟩ := (sumComplEquivProd 𝕜 p).surjective z
  split_ifs <;> simp

theorem norm_fst_sumComplEquivProd_sq (x : EuclideanSpace 𝕜 ι) :
    ‖(sumComplEquivProd 𝕜 p x).1‖ ^ 2 = ∑ i with p i, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,
    Finset.sum_subtype (F := inferInstance) _ fun _ ↦ Finset.mem_filter_univ _]
  simp

theorem norm_snd_sumComplEquivProd_sq (x : EuclideanSpace 𝕜 ι) :
    ‖(sumComplEquivProd 𝕜 p x).2‖ ^ 2 = ∑ i with ¬p i, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,
    Finset.sum_subtype (F := inferInstance) _ fun _ ↦ Finset.mem_filter_univ _]
  simp

/-- The two components of the splitting are orthogonal: their squared norms add up to the squared
norm of the vector. -/
theorem norm_fst_sumComplEquivProd_sq_add_norm_snd_sq (x : EuclideanSpace 𝕜 ι) :
    ‖(sumComplEquivProd 𝕜 p x).1‖ ^ 2 + ‖(sumComplEquivProd 𝕜 p x).2‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_fst_sumComplEquivProd_sq, norm_snd_sumComplEquivProd_sq,
    Finset.sum_filter_add_sum_filter_not, EuclideanSpace.norm_sq_eq]

/-- Scaling the second component of the splitting along `p` by `s` scales the coordinates not
satisfying `p` by `s`. -/
theorem sumComplEquivProd_symm_smul_snd (x : EuclideanSpace 𝕜 ι) (s : 𝕜) :
    (sumComplEquivProd 𝕜 p).symm ((sumComplEquivProd 𝕜 p x).1, s • (sumComplEquivProd 𝕜 p x).2) =
      WithLp.toLp 2 fun i ↦ if p i then x i else s * x i := by
  ext i
  by_cases h : p i <;> simp [sumComplEquivProd_symm_apply, h]

/-- Scaling the second component of the splitting by a factor of norm at most `1` does not
increase the norm. -/
theorem norm_sumComplEquivProd_symm_smul_snd_le (x : EuclideanSpace 𝕜 ι) {s : 𝕜}
    (hs : ‖s‖ ≤ 1) :
    ‖(sumComplEquivProd 𝕜 p).symm
        ((sumComplEquivProd 𝕜 p x).1, s • (sumComplEquivProd 𝕜 p x).2)‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← norm_fst_sumComplEquivProd_sq_add_norm_snd_sq (p := p),
    ← norm_fst_sumComplEquivProd_sq_add_norm_snd_sq (p := p) x,
    ContinuousLinearEquiv.apply_symm_apply, norm_smul, mul_pow]
  have : ‖s‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hs
  nlinarith [sq_nonneg ‖(sumComplEquivProd 𝕜 p x).2‖]

/-- The second component of the splitting along `p` vanishes exactly when the coordinates not
satisfying `p` do. -/
theorem snd_sumComplEquivProd_eq_zero_iff {x : EuclideanSpace 𝕜 ι} :
    (sumComplEquivProd 𝕜 p x).2 = 0 ↔ ∀ i, ¬p i → x i = 0 := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · simpa using congr($h ⟨i, hi⟩)
  · ext i
    simpa using h i i.property

/-- The cell condition `‖u‖² ≤ ε`, `v = 0` on the components `(u, v)` of the splitting along `p`
says that `‖x‖² ≤ ε` and that the coordinates not satisfying `p` vanish. -/
theorem norm_fst_sumComplEquivProd_sq_le_and_snd_eq_zero_iff {x : EuclideanSpace 𝕜 ι} {ε : ℝ} :
    (‖(sumComplEquivProd 𝕜 p x).1‖ ^ 2 ≤ ε ∧ (sumComplEquivProd 𝕜 p x).2 = 0) ↔
      ‖x‖ ^ 2 ≤ ε ∧ ∀ i, ¬p i → x i = 0 := by
  rw [← snd_sumComplEquivProd_eq_zero_iff, ← norm_fst_sumComplEquivProd_sq_add_norm_snd_sq (p := p)]
  refine and_congr_left fun h ↦ ?_
  rw [h, norm_zero]
  simp

/-- The diagonal quadratic form with coefficient `-1` on the coordinates satisfying `p` and `1` on
the others is `-‖u‖² + ‖v‖²` in the components `(u, v)` of the splitting along `p`. -/
theorem sum_ite_neg_one_mul_sq_eq (x : EuclideanSpace ℝ ι) :
    ∑ i, (if p i then -1 else 1) * x i ^ 2 =
      -‖(sumComplEquivProd ℝ p x).1‖ ^ 2 + ‖(sumComplEquivProd ℝ p x).2‖ ^ 2 := by
  simp only [norm_fst_sumComplEquivProd_sq, norm_snd_sumComplEquivProd_sq, Real.norm_eq_abs,
    sq_abs, ite_mul, neg_one_mul, one_mul, Finset.sum_ite, Finset.sum_neg_distrib]

/-- Taking the first component of the splitting along `p` is adjoint to inserting a first
component with zero second component. -/
theorem inner_fst_sumComplEquivProd (x : EuclideanSpace 𝕜 ι) (u : EuclideanSpace 𝕜 {i // p i}) :
    inner 𝕜 (sumComplEquivProd 𝕜 p x).1 u = inner 𝕜 x ((sumComplEquivProd 𝕜 p).symm (u, 0)) := by
  simp only [PiLp.inner_apply, sumComplEquivProd_apply_fst, sumComplEquivProd_symm_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have hpos (i : {i // p i}) : p i := i.property
  have hneg (i : {i // ¬p i}) : ¬p i := i.property
  simp [hpos, hneg]

end sumCompl

section finCastLE

variable {m n : ℕ}

variable (𝕜) in
/-- The first `m` coordinates of `𝕜ⁿ`, for `m ≤ n`, indexed by `Fin m` or by the subtype
`{j : Fin n // j < m}`: the reindexing of `𝕜ᵐ` along `Fin.castLEOrderIso`. This identifies `𝕜ᵐ`
with the first factor of the splitting `EuclideanSpace.sumComplEquivProd` along `j < m`. -/
def finCastLEEquiv (hm : m ≤ n) :
    EuclideanSpace 𝕜 (Fin m) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 {j : Fin n // j.val < m} :=
  LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (Fin.castLEOrderIso hm).toEquiv

@[simp]
theorem finCastLEEquiv_apply (hm : m ≤ n) (w : EuclideanSpace 𝕜 (Fin m))
    (j : {j : Fin n // j.val < m}) : finCastLEEquiv 𝕜 hm w j = w ⟨j.val, j.property⟩ := by
  simp only [finCastLEEquiv, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    OrderIso.coe_symm_toEquiv]
  -- `Fin.castLEOrderIso_symm_apply` is stated with `RelIso.symm`, so `simp` cannot rewrite with it.
  exact congrArg w (Fin.castLEOrderIso_symm_apply hm j)

@[simp]
theorem finCastLEEquiv_symm_apply (hm : m ≤ n) (v : EuclideanSpace 𝕜 {j : Fin n // j.val < m})
    (i : Fin m) : (finCastLEEquiv 𝕜 hm).symm v i = v ⟨Fin.castLE hm i, i.isLt⟩ := by
  simp [finCastLEEquiv, Equiv.piCongrLeft'_apply]

/-- Inserting `w : 𝕜ᵐ` as the first factor of the splitting along `j < m`, with zero second
factor, is the zero extension of `w` along `Fin.castLE`. -/
@[simp]
theorem sumComplEquivProd_symm_finCastLEEquiv (hm : m ≤ n) (w : EuclideanSpace 𝕜 (Fin m)) :
    (sumComplEquivProd 𝕜 (fun j : Fin n ↦ j.val < m)).symm (finCastLEEquiv 𝕜 hm w, 0) =
      LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hm) w := by
  ext j
  rw [sumComplEquivProd_symm_apply]
  split_ifs with hj
  · simpa using (piLpExtendByZero_castLEEmb_apply_castLE hm w ⟨j, hj⟩).symm
  · rw [piLpExtendByZero_castLEEmb_apply_of_le hm w (not_lt.1 hj)]
    rfl

/-- Read through `Fin.castLEOrderIso`, the first factor of the splitting along `j < m` is the
first `m` coordinates. -/
theorem finCastLEEquiv_symm_fst_sumComplEquivProd (hm : m ≤ n) (x : EuclideanSpace 𝕜 (Fin n)) :
    (finCastLEEquiv 𝕜 hm).symm (sumComplEquivProd 𝕜 (fun j : Fin n ↦ j.val < m) x).1 =
      take hm x := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext j
  simp

variable (𝕜) in
/-- The first factor of the splitting of `𝕜ⁿ` along `j < m`, for `m ≤ n`, has dimension `m`. -/
theorem finrank_subtype_val_lt (hm : m ≤ n) :
    Module.finrank 𝕜 (EuclideanSpace 𝕜 {j : Fin n // j.val < m}) = m :=
  (finCastLEEquiv 𝕜 hm).toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace_fin

variable (𝕜) in
/-- The second factor of the splitting of `𝕜ⁿ` along `j < m`, for `m ≤ n`, has dimension
`n - m`. -/
theorem finrank_subtype_not_val_lt (hm : m ≤ n) :
    Module.finrank 𝕜 (EuclideanSpace 𝕜 {j : Fin n // ¬ j.val < m}) = n - m := by
  rw [finrank_euclideanSpace, Fintype.card_subtype_compl, Fintype.card_fin,
    ← finrank_euclideanSpace (𝕜 := 𝕜), finrank_subtype_val_lt 𝕜 hm]

end finCastLE

section finsetCompl

open scoped Finset

variable {n k : ℕ}

variable (𝕜) in
/-- Splitting the coordinates of `𝕜ⁿ` into those outside a set `Z` of `k` coordinates and those
in `Z`, each enumerated in increasing order (`Finset.orderEmbOfFin`), identifies `𝕜ⁿ` with
`𝕜ⁿ⁻ᵏ × 𝕜ᵏ`. This is `EuclideanSpace.sumEquivProd` read through Mathlib's index splitting
`finSumEquivOfFinset`, with the two factors swapped. -/
def finsetComplEquivProd (Z : Finset (Fin n)) (hZ : #Z = k) :
    EuclideanSpace 𝕜 (Fin n) ≃L[𝕜] EuclideanSpace 𝕜 (Fin (n - k)) × EuclideanSpace 𝕜 (Fin k) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (finSumEquivOfFinset hZ (by
      rw [Finset.card_compl, Fintype.card_fin, hZ])).symm).toContinuousLinearEquiv.trans
    sumEquivProd).trans (ContinuousLinearEquiv.prodComm 𝕜 _ _)

/-- The splitting `EuclideanSpace.finsetComplEquivProd` depends only on the set of coordinates, not
on the proof of its cardinality nor on its presentation. -/
theorem finsetComplEquivProd_congr {Z Z' : Finset (Fin n)} (h : Z = Z') (hZ : #Z = k)
    (hZ' : #Z' = k) : finsetComplEquivProd 𝕜 Z hZ = finsetComplEquivProd 𝕜 Z' hZ' := by
  subst h
  rfl

variable {Z : Finset (Fin n)} {hZ : #Z = k}

@[simp]
theorem finsetComplEquivProd_apply_fst (x : EuclideanSpace 𝕜 (Fin n)) (j : Fin (n - k)) :
    (finsetComplEquivProd 𝕜 Z hZ x).1 j =
      x (Zᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hZ]) j) := by
  simp [finsetComplEquivProd, Equiv.piCongrLeft'_apply]

@[simp]
theorem finsetComplEquivProd_apply_snd (x : EuclideanSpace 𝕜 (Fin n)) (j : Fin k) :
    (finsetComplEquivProd 𝕜 Z hZ x).2 j = x (Z.orderEmbOfFin hZ j) := by
  simp [finsetComplEquivProd, Equiv.piCongrLeft'_apply]

theorem finsetComplEquivProd_symm_apply
    (z : EuclideanSpace 𝕜 (Fin (n - k)) × EuclideanSpace 𝕜 (Fin k)) (i : Fin n) :
    (finsetComplEquivProd 𝕜 Z hZ).symm z i =
      if h : i ∈ Z then z.2 ((Z.orderIsoOfFin hZ).symm ⟨i, h⟩)
      else z.1 ((Zᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hZ])).symm
        ⟨i, Finset.mem_compl.2 h⟩) := by
  obtain ⟨x, rfl⟩ := (finsetComplEquivProd 𝕜 Z hZ).surjective z
  split_ifs with h <;> simp [← Finset.coe_orderIsoOfFin_apply]

/-- A property holds at every coordinate of the first factor exactly when it holds at every
coordinate outside `Z`. -/
theorem forall_fst_finsetComplEquivProd_iff (P : 𝕜 → Prop) (x : EuclideanSpace 𝕜 (Fin n)) :
    (∀ j, P ((finsetComplEquivProd 𝕜 Z hZ x).1 j)) ↔ ∀ i ∉ Z, P (x i) := by
  simp only [finsetComplEquivProd_apply_fst]
  rw [← Set.forall_mem_range (p := fun i ↦ P (x i)), Finset.range_orderEmbOfFin]
  simp

/-- A property holds at every coordinate of the second factor exactly when it holds at every
coordinate in `Z`. -/
theorem forall_snd_finsetComplEquivProd_iff (P : 𝕜 → Prop) (x : EuclideanSpace 𝕜 (Fin n)) :
    (∀ j, P ((finsetComplEquivProd 𝕜 Z hZ x).2 j)) ↔ ∀ i ∈ Z, P (x i) := by
  simp only [finsetComplEquivProd_apply_snd]
  rw [← Set.forall_mem_range (p := fun i ↦ P (x i)), Finset.range_orderEmbOfFin]
  simp

/-- A vector vanishing on `Z` is recovered from its coordinates outside `Z`. -/
theorem finsetComplEquivProd_symm_mk_fst_zero {x : EuclideanSpace 𝕜 (Fin n)}
    (hx : ∀ i ∈ Z, x i = 0) :
    (finsetComplEquivProd 𝕜 Z hZ).symm ((finsetComplEquivProd 𝕜 Z hZ x).1, 0) = x := by
  have h2 : (finsetComplEquivProd 𝕜 Z hZ x).2 = 0 := by
    ext j
    exact (forall_snd_finsetComplEquivProd_iff (· = 0) x).2 hx j
  rw [← h2, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]

/-- Inserting a vector `w` of `𝕜ⁿ⁻ᵏ` outside `Z` gives a vector vanishing on `Z`. -/
theorem finsetComplEquivProd_symm_mk_zero_apply_of_mem (w : EuclideanSpace 𝕜 (Fin (n - k)))
    {i : Fin n} (hi : i ∈ Z) : (finsetComplEquivProd 𝕜 Z hZ).symm (w, 0) i = 0 := by
  simp [finsetComplEquivProd_symm_apply, hi]

/-- A property holds for every coordinate of `w` exactly when it holds for every coordinate
outside `Z` of its insertion. -/
theorem forall_finsetComplEquivProd_symm_mk_zero_iff (P : 𝕜 → Prop)
    (w : EuclideanSpace 𝕜 (Fin (n - k))) :
    (∀ i ∉ Z, P ((finsetComplEquivProd 𝕜 Z hZ).symm (w, 0) i)) ↔ ∀ j, P (w j) := by
  rw [← forall_fst_finsetComplEquivProd_iff (hZ := hZ), ContinuousLinearEquiv.apply_symm_apply]

end finsetCompl

/-- Expanding `(EuclideanSpace.basisFun ι 𝕜).toBasis.constrL y g` as a coordinate linear
combination. -/
theorem basisFun_toBasis_constrL_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (y : ι → Y) (g : EuclideanSpace 𝕜 ι) :
    (EuclideanSpace.basisFun ι 𝕜).toBasis.constrL y g = ∑ i, g i • y i := by
  simp [Module.Basis.constrL_apply, EuclideanSpace.basisFun_toBasis]

end EuclideanSpace

namespace TauCeti

/-- The coordinates `(y₀, y₁)` of a point of the Euclidean plane, as a continuous linear equivalence
onto `ℝ × ℝ`. -/
noncomputable def euclideanPlaneEquivProdL : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

@[simp]
theorem euclideanPlaneEquivProdL_apply (y : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlaneEquivProdL y = (y 0, y 1) :=
  (rfl)

@[simp]
theorem euclideanPlaneEquivProdL_symm_apply (z : ℝ × ℝ) :
    euclideanPlaneEquivProdL.symm z = WithLp.toLp 2 ![z.1, z.2] :=
  (rfl)

/-- The first coordinate vector `(1, 0)` of `ℝ × ℝ` is the first basis vector of the plane. -/
theorem euclideanPlaneEquivProdL_symm_one_zero :
    euclideanPlaneEquivProdL.symm (1, 0) = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i <;> simp

/-- The second coordinate vector `(0, 1)` of `ℝ × ℝ` is the second basis vector of the plane. -/
theorem euclideanPlaneEquivProdL_symm_zero_one :
    euclideanPlaneEquivProdL.symm (0, 1) = EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp

/-- A function on real Euclidean space that vanishes at every point with some coordinate `x i`
outside `[a i, b i]`, that is, outside the coordinate box `∏ i, [a i, b i]`, has compact
support. -/
theorem hasCompactSupport_of_eq_zero_of_notMem_coordinate_Icc {ι α : Type*}
    [Zero α] {f : EuclideanSpace ℝ ι → α} (a b : ι → ℝ)
    (hf : ∀ x i, x i ∉ Set.Icc (a i) (b i) → f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro ((EuclideanSpace.equiv ι ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun i ↦ isCompact_Icc (a := a i) (b := b i))) fun x hx ↦ by
    simp only [Set.mem_preimage, Set.mem_univ_pi, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact hf x i hi

/-- A compactly supported function on real Euclidean space vanishes whenever some coordinate
has absolute value greater than a fixed positive bound. -/
theorem _root_.HasCompactSupport.exists_pos_eq_zero_of_lt_abs_apply {ι α : Type*}
    [Finite ι] [Zero α] {f : EuclideanSpace ℝ ι → α} (hf : HasCompactSupport f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, (∃ i, M < |x i|) → f x = 0 := by
  let := Fintype.ofFinite ι
  obtain ⟨M, hM, hm⟩ := hf.exists_pos_le_norm
  refine ⟨M, hM, fun x ⟨i, hi⟩ ↦ hm x (hi.le.trans ?_)⟩
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

variable {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Sum the coordinates of a Euclidean vector over each fibre of `f`.

This is Mathlib's `FunOnFinite.map` read in Euclidean coordinates. -/
def euclideanFiberSum (f : ι → κ) (x : EuclideanSpace 𝕜 ι) : EuclideanSpace 𝕜 κ :=
  (EuclideanSpace.equiv κ 𝕜).symm (FunOnFinite.map f (EuclideanSpace.equiv ι 𝕜 x))

@[simp]
theorem euclideanFiberSum_apply [DecidableEq κ] (f : ι → κ) (x : EuclideanSpace 𝕜 ι) (j : κ) :
    euclideanFiberSum f x j = ∑ i with f i = j, x i := by
  simp [euclideanFiberSum, FunOnFinite.map_apply_apply]

/-- Fibrewise summation along an equivalence just reindexes the coordinates. -/
@[simp]
theorem euclideanFiberSum_equiv_apply (e : ι ≃ κ) (x : EuclideanSpace 𝕜 ι) (j : κ) :
    euclideanFiberSum e x j = x (e.symm j) := by
  classical
  rw [euclideanFiberSum_apply, e.sum_fiber_eq]

/-- Fibrewise summation is continuous. -/
@[fun_prop]
theorem continuous_euclideanFiberSum (f : ι → κ) :
    Continuous (euclideanFiberSum (𝕜 := 𝕜) (ι := ι) f) :=
  (EuclideanSpace.equiv κ 𝕜).symm.continuous.comp <|
    (FunOnFinite.continuous_map 𝕜 f).comp (EuclideanSpace.equiv ι 𝕜).continuous

/-- Fibrewise summation is measurable. -/
@[fun_prop]
theorem measurable_euclideanFiberSum [MeasurableSpace 𝕜] [BorelSpace 𝕜] (f : ι → κ) :
    Measurable (euclideanFiberSum (𝕜 := 𝕜) (ι := ι) f) :=
  (continuous_euclideanFiberSum (𝕜 := 𝕜) f).measurable

/-- The image of the preimage of `s` under the projection onto coordinate `i`, composed with a
function `g` of that coordinate, is the image of `s` under `g`. -/
theorem image_comp_euclideanSpace_proj_preimage {ι : Type*} {α : Type*} (g : 𝕜 → α)
    (s : Set 𝕜) (i : ι) :
    (fun z : EuclideanSpace 𝕜 ι ↦ g (z i)) '' (EuclideanSpace.proj (𝕜 := 𝕜) i ⁻¹' s) =
      g '' s := by
  have hsurj : Function.Surjective (EuclideanSpace.proj (𝕜 := 𝕜) i : EuclideanSpace 𝕜 ι → 𝕜) :=
    fun t ↦ ⟨(EuclideanSpace.equiv ι 𝕜).symm fun _ ↦ t, rfl⟩
  exact (Set.image_comp g (EuclideanSpace.proj (𝕜 := 𝕜) i) _).trans
    (congrArg (g '' ·) (hsurj.image_preimage s))

/-- A function of the unique coordinate of a Euclidean line is injective on the preimage of `s`
if it is injective on `s`. -/
theorem injOn_comp_euclideanSpace_proj_preimage {ι : Type*} [Unique ι] {α : Type*} {g : 𝕜 → α}
    {s : Set 𝕜} (hg : Set.InjOn g s) (i : ι) :
    Set.InjOn (fun z : EuclideanSpace 𝕜 ι ↦ g (z i)) (EuclideanSpace.proj (𝕜 := 𝕜) i ⁻¹' s) := by
  have hinj : Function.Injective (EuclideanSpace.proj (𝕜 := 𝕜) i : EuclideanSpace 𝕜 ι → 𝕜) :=
    fun x y h ↦ by ext j; rw [Subsingleton.elim j i]; exact h
  exact hg.comp hinj.injOn (Set.mapsTo_preimage _ _)

variable (𝕜 ι) in
/-- A unitary transformation of `EuclideanSpace 𝕜 ι`, as a linear automorphism of `ι → 𝕜`. -/
def euclideanLinearEquivHom :
    unitary (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) →* (ι → 𝕜) ≃ₗ[𝕜] (ι → 𝕜) where
  toFun g := (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm.trans
    ((Unitary.linearIsometryEquiv g).toLinearEquiv.trans (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)))
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp]
theorem euclideanLinearEquivHom_apply
    (g : unitary (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι)) (v : ι → 𝕜) :
    euclideanLinearEquivHom 𝕜 ι g v =
      WithLp.ofLp ((g : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) (WithLp.toLp 2 v)) :=
  (rfl)

end TauCeti

namespace LinearEquiv

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- A linear automorphism of `ι → 𝕜` preserving the Euclidean norm, as a linear isometric
automorphism of `EuclideanSpace 𝕜 ι`. -/
def toEuclideanIsometry (A : (ι → 𝕜) ≃ₗ[𝕜] (ι → 𝕜))
    (hA : ∀ v, ‖WithLp.toLp 2 (A v)‖ = ‖WithLp.toLp 2 v‖) :
    EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι where
  toLinearEquiv := A.withLpCongr 2
  norm_map' w := hA w.ofLp

/-- `LinearEquiv.toEuclideanIsometry A hA` acts on coordinates by `A`. -/
@[simp]
theorem toEuclideanIsometry_toLp (A : (ι → 𝕜) ≃ₗ[𝕜] (ι → 𝕜))
    (hA : ∀ v, ‖WithLp.toLp 2 (A v)‖ = ‖WithLp.toLp 2 v‖) (v : ι → 𝕜) :
    A.toEuclideanIsometry hA (WithLp.toLp 2 v) = WithLp.toLp 2 (A v) :=
  (rfl)

end LinearEquiv

namespace PiLp

open scoped InnerProductSpace

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {F : ι → Type*}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]

/-- The inner product of `PiLp.single 2 i v` with `w` picks out the `i`-th coordinate. -/
@[simp] theorem inner_single_left (i : ι) (v : F i) (w : PiLp 2 F) :
    ⟪PiLp.single 2 i v, w⟫_𝕜 = ⟪v, w i⟫_𝕜 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (by simp),
    PiLp.single_eq_same]

/-- The inner product of `w` with `PiLp.single 2 i v` picks out the `i`-th coordinate. -/
@[simp] theorem inner_single_right (i : ι) (v : F i) (w : PiLp 2 F) :
    ⟪w, PiLp.single 2 i v⟫_𝕜 = ⟪w i, v⟫_𝕜 := by
  rw [← inner_conj_symm, inner_single_left, inner_conj_symm]

omit [DecidableEq ι] in
/-- The squared norm of an element of a finite Hilbert sum is the sum of the inner products of its
components with themselves: `‖x‖² = ∑ᵢ ⟪xᵢ, xᵢ⟫`. -/
theorem norm_sq_eq_sum_inner (x : PiLp 2 F) : (‖x‖ : 𝕜) ^ 2 = ∑ i, ⟪x i, x i⟫_𝕜 :=
  (inner_self_eq_norm_sq_to_K x).symm.trans (PiLp.inner_apply x x)

section Adjoint

/-! These are stated for a constant family `fun _ ↦ H`: for a dependent family `F`, the coordinate
`F i` is the first implicit argument of `ContinuousLinearMap.adjoint`, and `rw` and `simp` cannot
solve `H =?= ?F ?i` to apply a dependent version to a constant family. -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The adjoint of a coordinate inclusion into a Hilbert sum is the coordinate projection. -/
@[simp]
theorem adjoint_singleCLM (i : ι) :
    ContinuousLinearMap.adjoint (singleCLM 2 𝕜 (fun _ : ι ↦ H) i) = proj 2 (fun _ : ι ↦ H) i :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v h ↦ by simp).symm

/-- The adjoint of a coordinate projection of a Hilbert sum is the coordinate inclusion. -/
@[simp]
theorem adjoint_proj (i : ι) :
    ContinuousLinearMap.adjoint (proj 2 (fun _ : ι ↦ H) i : PiLp 2 (fun _ : ι ↦ H) →L[𝕜] H) =
      singleCLM 2 𝕜 (fun _ : ι ↦ H) i := by
  rw [← adjoint_singleCLM, ContinuousLinearMap.adjoint_adjoint]

end Adjoint

end PiLp

namespace LinearIsometry

variable {ι κ 𝕜 H : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The adjoint of the zero extension along an embedding `f : ι ↪ κ` restricts a vector of the
Hilbert sum over `κ` to the coordinates in the range of `f`. -/
@[simp]
theorem adjoint_piLpExtendByZero_apply (f : ι ↪ κ) (v : PiLp 2 fun _ : κ ↦ H) (i : ι) :
    ContinuousLinearMap.adjoint (piLpExtendByZero 2 𝕜 H f).toContinuousLinearMap v i =
      v (f i) := by
  classical
  refine ext_inner_right 𝕜 fun h ↦ ?_
  rw [← PiLp.inner_single_right, ContinuousLinearMap.adjoint_inner_left, coe_toContinuousLinearMap,
    piLpExtendByZero_apply_single, PiLp.inner_single_right]

end LinearIsometry

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Taking the first `m` coordinates is the adjoint of the zero extension along `Fin.castLE`. -/
@[simp]
theorem adjoint_piLpExtendByZero_castLEEmb_apply (hm : m ≤ n) (x : EuclideanSpace 𝕜 (Fin n)) :
    ContinuousLinearMap.adjoint
        (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hm)).toContinuousLinearMap x =
      take hm x := by
  ext i
  simp [take_apply]

end EuclideanSpace

namespace EuclideanSpace

section Truncation

variable {ι : Type*}

/-- Coordinatewise truncation of a real Euclidean vector to `[-t, t]`. -/
def truncVec (t : ℝ) (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  PiLp.coordIndicator {r : ℝ | |r| ≤ t} g

/-- Defining formula for `EuclideanSpace.truncVec`. -/
theorem truncVec_def (t : ℝ) (g : EuclideanSpace ℝ ι) :
    truncVec t g = PiLp.coordIndicator {r : ℝ | |r| ≤ t} g :=
  (rfl)

/-- Coordinatewise tail of a real Euclidean vector outside `[-t, t]`. -/
def tailVec (t : ℝ) (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  PiLp.coordIndicator {r : ℝ | t < |r|} g

/-- Defining formula for `EuclideanSpace.tailVec`. -/
theorem tailVec_def (t : ℝ) (g : EuclideanSpace ℝ ι) :
    tailVec t g = PiLp.coordIndicator {r : ℝ | t < |r|} g :=
  (rfl)

@[simp]
theorem truncVec_apply (t : ℝ) (g : EuclideanSpace ℝ ι) (i : ι) :
    truncVec t g i = if |g i| ≤ t then g i else 0 := by
  simp [truncVec, Set.indicator_apply]

@[simp]
theorem tailVec_apply (t : ℝ) (g : EuclideanSpace ℝ ι) (i : ι) :
    tailVec t g i = if t < |g i| then g i else 0 := by
  simp [tailVec, Set.indicator_apply]

/-- Splitting a real Euclidean vector into its coordinatewise truncation and tail. -/
theorem truncVec_add_tailVec (t : ℝ) (g : EuclideanSpace ℝ ι) :
    truncVec t g + tailVec t g = g := by
  have hcompl : {r : ℝ | |r| ≤ t}ᶜ = {r : ℝ | t < |r|} := by
    ext r
    simp [not_le]
  simpa only [truncVec, tailVec, hcompl] using
    PiLp.coordIndicator_add_compl {r : ℝ | |r| ≤ t} g

/-- Each coordinate of `EuclideanSpace.truncVec t g` has absolute value at most `t` when `0 ≤ t`. -/
theorem abs_truncVec_apply_le {t : ℝ} (ht : 0 ≤ t) (g : EuclideanSpace ℝ ι) (i : ι) :
    |truncVec t g i| ≤ t := by
  simp only [truncVec_apply]
  split_ifs with h
  · exact h
  · simpa using ht

end Truncation

end EuclideanSpace

namespace LinearIsometryEquiv

open scoped InnerProductSpace

variable {ι 𝕜 X : Type*} [Fintype ι] [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
  (e : X ≃ₗᵢ[𝕜] PiLp 2 F)

/-- Under `e.submodulePiLp M N hMN`, orthogonal projection onto `M` acts coordinatewise as
orthogonal projection onto each `N i`. -/
@[simp] theorem submodulePiLp_orthogonalProjectionOnto (M : Submodule 𝕜 X)
    (N : ∀ i, Submodule 𝕜 (F i)) (hMN : ∀ x, x ∈ M ↔ ∀ i, e x i ∈ N i)
    [M.HasOrthogonalProjection] [∀ i, (N i).HasOrthogonalProjection] (x : X) (i : ι) :
    e.submodulePiLp M N hMN (M.orthogonalProjectionOnto x) i =
      (N i).orthogonalProjectionOnto (e x i) := by
  let p : PiLp 2 (fun j ↦ ↥(N j)) := WithLp.toLp 2 fun j ↦ (N j).orthogonalProjectionOnto (e x j)
  suffices h : M.orthogonalProjectionOnto x = (e.submodulePiLp M N hMN).symm p by
    rw [h, LinearIsometryEquiv.apply_symm_apply, PiLp.toLp_apply]
  refine ext_inner_left 𝕜 fun w ↦ ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Submodule.coe_inner,
    ← e.inner_map_map, PiLp.inner_apply, ← e.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [e.apply_coe_submodulePiLp_symm M N hMN, PiLp.toLp_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, ← (N j).inner_starProjection_left_eq_right,
    (N j).starProjection_eq_self_iff.mpr ((hMN w.val).mp w.property j)]

/-- If `e : X ≃ₗᵢ[𝕜] PiLp 2 F` characterizes `M` coordinatewise by `N`, then `M.starProjection`
acts coordinatewise as `(N i).starProjection`. -/
theorem map_starProjection_apply {M : Submodule 𝕜 X} {N : ∀ i, Submodule 𝕜 (F i)}
    (hMN : ∀ x, x ∈ M ↔ ∀ i, e x i ∈ N i) [M.HasOrthogonalProjection]
    [∀ i, (N i).HasOrthogonalProjection] (x : X) (i : ι) :
    e (M.starProjection x) i = (N i).starProjection (e x i) := by
  simp only [← Submodule.coe_orthogonalProjectionOnto_apply,
    ← e.coe_submodulePiLp_apply M N hMN, e.submodulePiLp_orthogonalProjectionOnto M N hMN]

/-- If `e : X ≃ₗᵢ[𝕜] PiLp 2 F` characterizes `M` coordinatewise by `N`, then `e` characterizes
`Mᗮ` coordinatewise by `(N i)ᗮ`. -/
theorem mem_orthogonal_iff_forall_mem_orthogonal {M : Submodule 𝕜 X} {N : ∀ i, Submodule 𝕜 (F i)}
    (hMN : ∀ x, x ∈ M ↔ ∀ i, e x i ∈ N i) (x : X) : x ∈ Mᗮ ↔ ∀ i, e x i ∈ (N i)ᗮ := by
  classical
  refine ⟨fun hx i ↦ (Submodule.mem_orthogonal _ _).mpr fun v hv ↦ ?_,
    fun hx ↦ (Submodule.mem_orthogonal _ _).mpr fun y hy ↦ ?_⟩
  · have hy : e.symm (PiLp.single 2 i v) ∈ M := (hMN _).mpr fun j ↦ by
      rw [e.apply_symm_apply]; rcases eq_or_ne j i with rfl | hji <;> simp [*]
    simpa [← e.inner_map_map] using (Submodule.mem_orthogonal _ _).mp hx _ hy
  · rw [← e.inner_map_map, PiLp.inner_apply]
    exact Finset.sum_eq_zero fun i _ ↦ (Submodule.mem_orthogonal _ _).mp (hx i) _ ((hMN y).mp hy i)

end LinearIsometryEquiv

namespace LinearIsometry

open scoped InnerProductSpace

variable {𝕜 W : Type*} [RCLike 𝕜] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] {n : ℕ}
  (ψ : EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] W) {t : W} (ht : ‖t‖ = 1) (hψ : ∀ v, ⟪t, ψ v⟫_𝕜 = 0)

/-- **A unit vector put in front of a Euclidean linear isometry.** For a linear isometry
`ψ : 𝕜ⁿ → W` and a unit vector `t` orthogonal to its range, the linear isometry `𝕜ⁿ⁺¹ → W`,
`v ↦ v₀ t + ψ (v₁, …, vₙ)` (`LinearIsometry.cons_toLp_cons`). Read on orthonormal frames, it puts
`t` in front of the orthonormal family `ψ e₀, …, ψ eₙ₋₁`. -/
def cons : EuclideanSpace 𝕜 (Fin (n + 1)) →ₗᵢ[𝕜] W where
  toLinearMap := (LinearMap.coprod (LinearMap.toSpanSingleton 𝕜 W t) ψ.toLinearMap) ∘ₗ
    (EuclideanSpace.consEquivL 𝕜 n).symm.toLinearEquiv.toLinearMap
  norm_map' v := by
    obtain ⟨z, rfl⟩ := (EuclideanSpace.consEquivL 𝕜 n).surjective v
    have hz : ⟪z.1 • t, ψ z.2⟫_𝕜 = 0 := by rw [inner_smul_left, hψ, mul_zero]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
        ContinuousLinearEquiv.coe_toLinearEquiv,
      Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, LinearMap.coprod_apply,
      LinearMap.toSpanSingleton_apply, coe_toLinearMap]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_consEquivL_sq, sq, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz, norm_smul, ht, mul_one,
      ψ.norm_map]

/-- `LinearIsometry.cons` sends `(r, w)` to `r t + ψ w`. -/
@[simp]
theorem cons_toLp_cons (r : 𝕜) (w : Fin n → 𝕜) :
    ψ.cons ht hψ (WithLp.toLp 2 (Fin.cons r w)) = r • t + ψ (WithLp.toLp 2 w) := by
  have h : WithLp.toLp 2 (Fin.cons r w : Fin (n + 1) → 𝕜) =
      EuclideanSpace.consEquivL 𝕜 n (r, WithLp.toLp 2 w) := by
    rw [EuclideanSpace.consEquivL_apply]
  simp [cons, h]

/-- `LinearIsometry.cons` sends `v` to `v₀ t + ψ (v₁, …, vₙ)`. -/
theorem cons_apply (v : EuclideanSpace 𝕜 (Fin (n + 1))) :
    ψ.cons ht hψ v = v 0 • t + ψ (WithLp.toLp 2 (Fin.tail (WithLp.ofLp v))) := by
  rw [← cons_toLp_cons ψ ht hψ, Fin.cons_self_tail, WithLp.toLp_ofLp]

/-- `LinearIsometry.cons` sends the first coordinate vector to `t`. -/
@[simp]
theorem cons_single_zero : ψ.cons ht hψ (EuclideanSpace.single 0 1) = t := by
  simp [cons_apply]

/-- `LinearIsometry.cons` sends the coordinate vector `eᵢ₊₁` to `ψ eᵢ`. -/
@[simp]
theorem cons_single_succ (i : Fin n) :
    ψ.cons ht hψ (EuclideanSpace.single i.succ 1) = ψ (EuclideanSpace.single i 1) := by
  simp [cons_apply]

end LinearIsometry

namespace EuclideanSpace

section Bessel

open scoped ComplexConjugate InnerProductSpace

variable {𝕜 ι m : Type*} [RCLike 𝕜] [Fintype ι] [Fintype m]

/-- For a family `x` satisfying Bessel's inequality, the squared moduli of the `r`-th coordinates
sum to at most `1`: Bessel's inequality at the `r`-th standard basis vector. -/
theorem sum_sq_norm_apply_le_one {x : ι → EuclideanSpace 𝕜 m}
    (hx : ∀ w, ∑ i, ‖⟪x i, w⟫_𝕜‖ ^ 2 ≤ ‖w‖ ^ 2) (r : m) : ∑ i, ‖x i r‖ ^ 2 ≤ 1 := by
  classical
  simpa [EuclideanSpace.inner_single_right] using hx (EuclideanSpace.single r 1)

/-- For a family `z` satisfying Bessel's inequality and vectors `u`, `x`,
`∑ⱼ ‖∑ᵣ conj (u r) x r zⱼ r‖² ≤ ∑ᵣ ‖u r‖² ‖x r‖²`: Bessel's inequality at the vector with the
coordinates `u r * conj (x r)`. -/
theorem sum_sq_norm_sum_conj_mul_mul_le {z : ι → EuclideanSpace 𝕜 m}
    (hz : ∀ w, ∑ j, ‖⟪z j, w⟫_𝕜‖ ^ 2 ≤ ‖w‖ ^ 2) (u x : EuclideanSpace 𝕜 m) :
    ∑ j, ‖∑ r, conj (u r) * (x r * z j r)‖ ^ 2 ≤ ∑ r, ‖u r‖ ^ 2 * ‖x r‖ ^ 2 := by
  have h := hz (WithLp.toLp 2 fun r ↦ u r * conj (x r))
  simp only [EuclideanSpace.norm_sq_eq, norm_mul, RCLike.norm_conj, mul_pow] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) h
  rw [← RCLike.norm_conj, map_sum, PiLp.inner_apply]
  simp only [map_mul, RCLike.conj_conj, RCLike.inner_apply, mul_assoc]

end Bessel

end EuclideanSpace
