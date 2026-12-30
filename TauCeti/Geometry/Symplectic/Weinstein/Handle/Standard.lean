/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.ProdLp
public import TauCeti.Geometry.Symplectic.Prod.Metric
public import TauCeti.Geometry.Symplectic.Standard.L2
public import TauCeti.Geometry.Symplectic.Weinstein.Handle.Linear
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Geometry.Manifold.Flow.NormedSpace

/-!
# The standard Weinstein handle

Let `V` and `U` be finite-dimensional real inner product spaces and `τ` a linear symplectic form on
`U`. For `a > 0`, the **standard Weinstein handle** of index `k = dim V` is the space `(V × V) × U`,
with the symplectic form `dx ∧ dy ⊕ τ` and the linear Liouville field

`Z (x, y, u) = (-a x, (1 + a) y, u / 2)`

(`TauCeti.weinsteinHandleField`). For `a = 1 / 2` it is the model of Ganatra, Pardon and Shende,
`½ (-x ∂ₓ + 3 y ∂_y) + ½ u ∂ᵤ`, and for `a = 1` that of Weinstein. The dimension is `2 n` for
`2 n = 2 k + dim U`, so `k ≤ n`, with equality when `U = 0`.

The flow is `(e ^ (-a t) x, e ^ ((1 + a) t) y, e ^ (t / 2) u)`. So the core, the stable set of the
origin, is the `k`-dimensional subspace `{y = 0, u = 0}`, which is isotropic, and the cocore, the
unstable set, is the `(2 n - k)`-dimensional subspace `{x = 0}`, which is coisotropic. They are
transverse, and both are Lagrangian when `U = 0`. The field is gradient-like near the origin for a
function with a nondegenerate critical point of index `k`, so the model is a Weinstein `k`-handle in
the sense of `TauCeti.IsWeinsteinHandleAt`.

The formulas for the flow, the core and the cocore, and the transversality of the two, hold for all
real Hilbert spaces `V` and `U`.

## Main definitions

* `TauCeti.WeinsteinHandleModel`: the Euclidean product `(V × V) × U`.
* `TauCeti.weinsteinHandleField`: the field `(x, y, u) ↦ (-a x, (1 + a) y, u / 2)`.

## Main results

* `TauCeti.isLinearLiouvilleField_weinsteinHandleField`: it is a Liouville field of `dx ∧ dy ⊕ τ`.
* `TauCeti.flowOf_weinsteinHandleField`: its flow.
* `TauCeti.tendsto_flowOf_weinsteinHandleField_atTop_iff`,
  `TauCeti.tendsto_flowOf_weinsteinHandleField_atBot_iff`: the core is `{y = 0, u = 0}` and the
  cocore is `{x = 0}`.
* `TauCeti.isCompl_stableSubspace_unstableSubspace_weinsteinHandleField`: the core and the cocore
  are transverse.
* `TauCeti.isIsotropic_stableSubspace_weinsteinHandleField`,
  `TauCeti.isCoisotropic_unstableSubspace_weinsteinHandleField`: the core is isotropic and the
  cocore is coisotropic. Both are Lagrangian if `U = 0`
  (`TauCeti.isLagrangian_stableSubspace_weinsteinHandleField`,
  `TauCeti.isLagrangian_unstableSubspace_weinsteinHandleField`).
* `TauCeti.isWeinsteinHandleAt_weinsteinHandleField`: the model is a Weinstein handle of index
  `dim V`.

## References

* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), arXiv:1809.03427, §5.2, (5.4).
* A. Weinstein, *Contact surgery and symplectic handlebodies*, Hokkaido Math. J. 20 (1991).
-/

public section

open Filter Module Topology
open scoped InnerProductSpace Manifold

namespace TauCeti

variable (V U : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]

/-- The space `(V × V) × U` of the standard Weinstein handle of index `dim V`, with the norm
`√(‖x‖² + ‖y‖² + ‖u‖²)` of the Euclidean product. -/
abbrev WeinsteinHandleModel : Type _ := WithLp 2 (WithLp 2 (V × V) × U)

/-- The linear field `(x, y, u) ↦ (-a x, (1 + a) y, u / 2)` of the standard Weinstein handle, a
block sum of three multiples of the identity. -/
noncomputable def weinsteinHandleField (a : ℝ) :
    WeinsteinHandleModel V U →L[ℝ] WeinsteinHandleModel V U :=
  (((-a) • ContinuousLinearMap.id ℝ V).withLpProdMap 2
    ((1 + a) • ContinuousLinearMap.id ℝ V)).withLpProdMap 2
      ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ U)

variable {V U} {a : ℝ}

/-- The coordinate formula for the field of the standard Weinstein handle. -/
@[simp]
theorem weinsteinHandleField_apply (a : ℝ) (v : WeinsteinHandleModel V U) :
    weinsteinHandleField V U a v =
      WithLp.toLp 2 (WithLp.toLp 2 (-a • v.fst.fst, (1 + a) • v.fst.snd), (2⁻¹ : ℝ) • v.snd) := by
  simp [weinsteinHandleField]

/-- **The field of the standard Weinstein handle is a Liouville field** of the form
`dx ∧ dy ⊕ τ`, for every linear symplectic form `τ` on `U` and every real `a`. -/
theorem isLinearLiouvilleField_weinsteinHandleField (τ : SymplecticForm U) (a : ℝ) :
    (stdSymplecticFormL2.prodL2 τ).IsLinearLiouvilleField (weinsteinHandleField V U a) :=
  SymplecticForm.isLinearLiouvilleField_iff.2 fun v w ↦ by
    simp only [weinsteinHandleField_apply, SymplecticForm.prodL2_apply, stdSymplecticFormL2_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, real_inner_smul_left, real_inner_smul_right, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    ring

/-- The field of the standard Weinstein handle is a symmetric operator. -/
theorem isSymmetric_weinsteinHandleField (a : ℝ) :
    (weinsteinHandleField V U a : WeinsteinHandleModel V U →ₗ[ℝ] _).IsSymmetric := fun v w ↦ by
  simp [WithLp.prod_inner_apply, real_inner_smul_left, real_inner_smul_right]

/-- For `a ≠ 0` and `a ≠ -1`, in particular for `a > 0`, the field of the standard Weinstein handle
has a Lyapunov form, so it is hyperbolic. -/
theorem hasLyapunovForm_weinsteinHandleField (ha : a ≠ 0) (ha' : a ≠ -1) :
    (weinsteinHandleField V U a).HasLyapunovForm := by
  have h1 : 1 + a ≠ 0 := fun h ↦ ha' (by linarith)
  -- The field is bounded below by the smallest absolute value of its three factors.
  set α := min (min |a| |1 + a|) 2⁻¹
  have hα : 0 < α := lt_min (lt_min (abs_pos.2 ha) (abs_pos.2 h1)) (by norm_num)
  have hx : α ≤ |a| := (min_le_left _ _).trans (min_le_left _ _)
  have hy : α ≤ |1 + a| := (min_le_left _ _).trans (min_le_right _ _)
  refine ContinuousLinearMap.hasLyapunovForm_of_isSymmetric (isSymmetric_weinsteinHandleField a) hα
    fun v ↦ ?_
  rw [← one_mul ‖weinsteinHandleField V U a v‖, weinsteinHandleField_apply]
  refine WithLp.prod_mul_norm_le_mul_norm (WithLp.prod_mul_norm_le_mul_norm ?_ ?_) ?_
  · simpa [norm_smul] using mul_le_mul_of_nonneg_right hx (norm_nonneg v.fst.fst)
  · simpa [norm_smul] using mul_le_mul_of_nonneg_right hy (norm_nonneg v.fst.snd)
  · simpa [norm_smul] using mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg v.snd)

section Complete

variable [CompleteSpace V] [CompleteSpace U]

/-- **The flow of the standard Weinstein handle** is
`(x, y, u) ↦ (e ^ (-a t) x, e ^ ((1 + a) t) y, e ^ (t / 2) u)`. This is a `simp↓` lemma, so that it
applies before `TauCeti.weinsteinHandleField_apply` rewrites the field. -/
@[simp↓ high]
theorem flowOf_weinsteinHandleField (a t : ℝ) (v : WeinsteinHandleModel V U) :
    flowOf (I := 𝓘(ℝ, WeinsteinHandleModel V U)) (fun w ↦ weinsteinHandleField V U a w) t v =
      WithLp.toLp 2 (WithLp.toLp 2 (Real.exp (-a * t) • v.fst.fst,
        Real.exp ((1 + a) * t) • v.fst.snd), Real.exp (2⁻¹ * t) • v.snd) := by
  have hV (μ : ℝ) (x : V) :
      NormedSpace.exp (t • μ • ContinuousLinearMap.id ℝ V) x = Real.exp (μ * t) • x :=
    ContinuousLinearMap.exp_smul_apply_of_apply_eq_smul (by simp) t
  have hU (u : U) :
      NormedSpace.exp (t • (2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ U) u = Real.exp (2⁻¹ * t) • u :=
    ContinuousLinearMap.exp_smul_apply_of_apply_eq_smul (by simp) t
  rw [ContinuousLinearMap.flowOf_apply]
  simp only [weinsteinHandleField, ← ContinuousLinearMap.withLpProdMap_smul,
    ContinuousLinearMap.exp_withLpProdMap, ContinuousLinearMap.withLpProdMap_apply, hV, hU]

/-- A point is stable for the field of the standard Weinstein handle exactly when each of its
coordinates is `0` or is contracted. -/
private theorem mem_stable_iff {v : WeinsteinHandleModel V U} :
    v ∈ (weinsteinHandleField V U a).stableSubspace ↔
      ((v.fst.fst = 0 ∨ 0 < a) ∧ (v.fst.snd = 0 ∨ 1 + a < 0)) ∧ v.snd = 0 := by
  rw [weinsteinHandleField, ContinuousLinearMap.mem_stableSubspace_withLpProdMap,
    ContinuousLinearMap.mem_stableSubspace_withLpProdMap,
    ContinuousLinearMap.mem_stableSubspace_iff_of_apply_eq_smul (μ := -a) (by simp),
    ContinuousLinearMap.mem_stableSubspace_iff_of_apply_eq_smul (μ := 1 + a) (by simp),
    ContinuousLinearMap.mem_stableSubspace_iff_of_apply_eq_smul (μ := 2⁻¹) (by simp),
    neg_lt_zero, or_iff_left (by norm_num : ¬(2⁻¹ : ℝ) < 0)]

/-- A point is unstable for the field of the standard Weinstein handle exactly when each of its
coordinates is `0` or is expanded. -/
private theorem mem_unstable_iff {v : WeinsteinHandleModel V U} :
    v ∈ (weinsteinHandleField V U a).unstableSubspace ↔
      (v.fst.fst = 0 ∨ a < 0) ∧ (v.fst.snd = 0 ∨ 0 < 1 + a) := by
  rw [weinsteinHandleField, ContinuousLinearMap.mem_unstableSubspace_withLpProdMap,
    ContinuousLinearMap.mem_unstableSubspace_withLpProdMap,
    ContinuousLinearMap.mem_unstableSubspace_iff_of_apply_eq_smul (μ := -a) (by simp),
    ContinuousLinearMap.mem_unstableSubspace_iff_of_apply_eq_smul (μ := 1 + a) (by simp),
    ContinuousLinearMap.mem_unstableSubspace_iff_of_apply_eq_smul (μ := 2⁻¹) (by simp),
    neg_pos, or_iff_right_of_imp (fun _ ↦ by norm_num : v.snd = 0 → (0 : ℝ) < 2⁻¹),
    and_iff_left (by norm_num)]

/-- **The core of the standard Weinstein handle** is the subspace `{y = 0, u = 0}`. The
priority makes `simp` use this before unfolding membership by
`ContinuousLinearMap.mem_stableSubspace`. -/
@[simp high]
theorem mem_stableSubspace_weinsteinHandleField (ha : 0 < a) {v : WeinsteinHandleModel V U} :
    v ∈ (weinsteinHandleField V U a).stableSubspace ↔ v.fst.snd = 0 ∧ v.snd = 0 := by
  simp [mem_stable_iff, ha, (by linarith : ¬1 + a < 0), -ContinuousLinearMap.mem_stableSubspace]

/-- **The cocore of the standard Weinstein handle** is the subspace `{x = 0}`. The priority makes
`simp` use this before unfolding membership by `ContinuousLinearMap.mem_unstableSubspace`. -/
@[simp high]
theorem mem_unstableSubspace_weinsteinHandleField (ha : 0 ≤ a) {v : WeinsteinHandleModel V U} :
    v ∈ (weinsteinHandleField V U a).unstableSubspace ↔ v.fst.fst = 0 := by
  simp [mem_unstable_iff, ha.not_gt, (by linarith : 0 < 1 + a),
    -ContinuousLinearMap.mem_unstableSubspace]

/-- **The core and the cocore of the standard Weinstein handle are transverse**: the model is the
direct sum of the stable and the unstable subspace. -/
theorem isCompl_stableSubspace_unstableSubspace_weinsteinHandleField (ha : a ≠ 0) (ha' : a ≠ -1) :
    IsCompl (weinsteinHandleField V U a).stableSubspace
      (weinsteinHandleField V U a).unstableSubspace := by
  refine ⟨Submodule.disjoint_def.2 fun v hs hu ↦ ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun v ↦ ?_⟩
  · rw [mem_stable_iff] at hs
    rw [mem_unstable_iff] at hu
    have hx : v.fst.fst = 0 := hs.1.1.elim id fun h ↦ hu.1.resolve_right h.not_gt
    have hy : v.fst.snd = 0 := hs.1.2.elim id fun h ↦ hu.2.resolve_right h.not_gt
    exact WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext hx hy)) hs.2)
  · -- Each coordinate goes to the summand which the sign of its eigenvalue selects.
    rcases ha.lt_or_gt with h | h
    · rcases ha'.lt_or_gt with h' | h'
      · exact ⟨WithLp.toLp 2 (WithLp.toLp 2 (0, v.fst.snd), 0),
          WithLp.toLp 2 (WithLp.toLp 2 (v.fst.fst, 0), v.snd),
          mem_stable_iff.2 (by simp [(by linarith : 1 + a < 0)]), mem_unstable_iff.2 (by simp [h]),
          by simp [WithLp.ext_iff, Prod.ext_iff]⟩
      · exact ⟨0, v, zero_mem _,
          mem_unstable_iff.2 (by simp [h, (by linarith : 0 < 1 + a)]), zero_add v⟩
    · exact ⟨WithLp.toLp 2 (WithLp.toLp 2 (v.fst.fst, 0), 0),
        WithLp.toLp 2 (WithLp.toLp 2 (0, v.fst.snd), v.snd),
        mem_stable_iff.2 (by simp [h]), mem_unstable_iff.2 (by simp [(by linarith : 0 < 1 + a)]),
        by simp [WithLp.ext_iff, Prod.ext_iff]⟩

/-- **The core of the standard Weinstein handle**, the stable set of the origin for the flow, is
`{y = 0, u = 0}`. -/
theorem tendsto_flowOf_weinsteinHandleField_atTop_iff (ha : 0 < a)
    {v : WeinsteinHandleModel V U} :
    Tendsto (fun t ↦ flowOf (I := 𝓘(ℝ, WeinsteinHandleModel V U))
      (fun w ↦ weinsteinHandleField V U a w) t v) atTop (𝓝 0) ↔ v.fst.snd = 0 ∧ v.snd = 0 := by
  simp only [ContinuousLinearMap.flowOf_apply, ← ContinuousLinearMap.mem_stableSubspace,
    mem_stableSubspace_weinsteinHandleField ha]

/-- **The cocore of the standard Weinstein handle**, the unstable set of the origin for the flow, is
`{x = 0}`. -/
theorem tendsto_flowOf_weinsteinHandleField_atBot_iff (ha : 0 ≤ a)
    {v : WeinsteinHandleModel V U} :
    Tendsto (fun t ↦ flowOf (I := 𝓘(ℝ, WeinsteinHandleModel V U))
      (fun w ↦ weinsteinHandleField V U a w) t v) atBot (𝓝 0) ↔ v.fst.fst = 0 := by
  simp only [ContinuousLinearMap.flowOf_apply, ← ContinuousLinearMap.mem_unstableSubspace,
    mem_unstableSubspace_weinsteinHandleField ha]

/-! ### Dimensions -/

/-- The core of the standard Weinstein handle has dimension `dim V`. -/
@[simp]
theorem finrank_stableSubspace_weinsteinHandleField (ha : 0 < a) :
    finrank ℝ (weinsteinHandleField V U a).stableSubspace = finrank ℝ V := by
  let ι : V →L[ℝ] WeinsteinHandleModel V U :=
    WithLp.inlL2 ℝ (WithLp 2 (V × V)) U ∘L WithLp.inlL2 ℝ V V
  have hι : (weinsteinHandleField V U a).stableSubspace = LinearMap.range (ι : V →ₗ[ℝ] _) := by
    ext v
    rw [mem_stableSubspace_weinsteinHandleField ha]
    simp [ι, WithLp.ext_iff, Prod.ext_iff, eq_comm]
  rw [hι, LinearMap.finrank_range_of_inj]
  exact fun x y h ↦ by simpa [ι] using h

end Complete

section FiniteDimensional

variable [FiniteDimensional ℝ V]

variable (V U) in
/-- The model of the standard Weinstein handle has dimension `2 dim V + dim U`. -/
theorem finrank_weinsteinHandleModel [FiniteDimensional ℝ U] :
    finrank ℝ (WeinsteinHandleModel V U) = 2 * finrank ℝ V + finrank ℝ U := by
  simp only [WeinsteinHandleModel, WithLp.finrank_prod, two_mul]

/-- The cocore of the standard Weinstein handle has dimension `dim V + dim U`. -/
@[simp]
theorem finrank_unstableSubspace_weinsteinHandleField [FiniteDimensional ℝ U] (ha : 0 ≤ a) :
    finrank ℝ (weinsteinHandleField V U a).unstableSubspace = finrank ℝ V + finrank ℝ U := by
  let π : WeinsteinHandleModel V U →L[ℝ] V :=
    WithLp.fstL 2 ℝ V V ∘L WithLp.fstL 2 ℝ (WithLp 2 (V × V)) U
  have hπ : (weinsteinHandleField V U a).unstableSubspace = LinearMap.ker (π : _ →ₗ[ℝ] V) := by
    ext v
    rw [mem_unstableSubspace_weinsteinHandleField ha]
    simp [π]
  have hsurj : Function.Surjective π :=
    (WithLp.fstL_surjective ℝ V V).comp (WithLp.fstL_surjective ℝ (WithLp 2 (V × V)) U)
  have h := LinearMap.finrank_range_add_finrank_ker (π : WeinsteinHandleModel V U →ₗ[ℝ] V)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_weinsteinHandleModel] at h
  rw [hπ]
  omega

/-! ### The symplectic form -/

/-- **The core of the standard Weinstein handle is isotropic.** -/
theorem isIsotropic_stableSubspace_weinsteinHandleField [FiniteDimensional ℝ U]
    (τ : SymplecticForm U) (a : ℝ) :
    (stdSymplecticFormL2.prodL2 τ).IsIsotropic (weinsteinHandleField V U a).stableSubspace :=
  (isLinearLiouvilleField_weinsteinHandleField τ a).isIsotropic_stableSubspace

/-- **The cocore of the standard Weinstein handle is coisotropic.** -/
theorem isCoisotropic_unstableSubspace_weinsteinHandleField [FiniteDimensional ℝ U]
    (τ : SymplecticForm U) (a : ℝ) :
    (stdSymplecticFormL2.prodL2 τ).IsCoisotropic (weinsteinHandleField V U a).unstableSubspace :=
  (isLinearLiouvilleField_weinsteinHandleField τ a).isCoisotropic_unstableSubspace

/-- **The core of the standard critical Weinstein handle is Lagrangian**: the case `U = 0`, of index
half the dimension. -/
theorem isLagrangian_stableSubspace_weinsteinHandleField [Subsingleton U] (τ : SymplecticForm U)
    (ha : 0 < a) :
    (stdSymplecticFormL2.prodL2 τ).IsLagrangian (weinsteinHandleField V U a).stableSubspace :=
  (isLinearLiouvilleField_weinsteinHandleField τ a).isLagrangian_stableSubspace <| by
    rw [finrank_stableSubspace_weinsteinHandleField ha, finrank_weinsteinHandleModel,
      finrank_zero_of_subsingleton (M := U), add_zero]

/-- **The cocore of the standard critical Weinstein handle is Lagrangian**: the case `U = 0`, of
index half the dimension. -/
theorem isLagrangian_unstableSubspace_weinsteinHandleField [Subsingleton U] (τ : SymplecticForm U)
    (ha : 0 ≤ a) :
    (stdSymplecticFormL2.prodL2 τ).IsLagrangian (weinsteinHandleField V U a).unstableSubspace :=
  (isLinearLiouvilleField_weinsteinHandleField τ a).isLagrangian_unstableSubspace <| by
    rw [finrank_unstableSubspace_weinsteinHandleField ha, finrank_weinsteinHandleModel,
      finrank_zero_of_subsingleton (M := U), add_zero, add_zero]

/-- **The standard Weinstein handle is a Weinstein handle** of index `dim V` at the origin, for the
flat metric. -/
theorem isWeinsteinHandleAt_weinsteinHandleField [FiniteDimensional ℝ U] (τ : SymplecticForm U)
    (ha : 0 < a) :
    IsWeinsteinHandleAt (stdSymplecticFormL2.prodL2 τ).constSmooth
      ((stdSymplecticFormL2.prodL2 τ).linearPrimitive (weinsteinHandleField V U a))
      (fun v ↦ weinsteinHandleField V U a v) 0 (finrank ℝ V) :=
  finrank_stableSubspace_weinsteinHandleField (V := V) (U := U) ha ▸
    (isLinearLiouvilleField_weinsteinHandleField τ a).isWeinsteinHandleAt
      (hasLyapunovForm_weinsteinHandleField ha.ne' (by linarith))

end FiniteDimensional

end TauCeti
