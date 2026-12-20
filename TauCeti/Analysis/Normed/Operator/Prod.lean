/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Prod
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Shear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Operator norms of maps into and out of a product

The continuous linear map `(x, y) ↦ f x + g y` out of a product (`ContinuousLinearMap.coprod`) has
operator norm at most `‖f‖ + ‖g‖` (`ContinuousLinearMap.opNorm_coprod_le`) and at least `‖f‖` and
`‖g‖` (`ContinuousLinearMap.opNorm_le_opNorm_coprod_left`,
`ContinuousLinearMap.opNorm_le_opNorm_coprod_right`). The upper bound bounds solution
operators assembled from separate operators for each component of the data, for instance the
forcing and the initial datum of an evolution equation. Changing the first component from `f'`
to `f` moves the map by at most `‖f - f'‖` (`ContinuousLinearMap.opNorm_coprod_sub_coprod_le`), as
when a stabilized operator `(x, σ) ↦ T x + B σ` is perturbed through `T`. A continuous linear map
out of `𝕜 × 𝕜` is determined by its values on the coordinate vectors
(`ContinuousLinearMap.apply_mk_eq_smul_add_smul`), so it vanishes once it vanishes on them
(`ContinuousLinearMap.eq_zero_of_apply_one_zero_of_apply_zero_one`); a vector `(a, b)` is in the
kernel of a functional `f` exactly when `a f(1, 0) + b f(0, 1) = 0`
(`ContinuousLinearMap.mk_mem_ker_iff`). It has operator norm at most `‖f (1, 0)‖ + ‖f (0, 1)‖`
(`ContinuousLinearMap.opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one`). The map
`(x, y) ↦ (x, c • y)` on a product with `‖c‖ ≤ 1` is a contraction
(`ContinuousLinearMap.norm_inl_comp_fst_add_smul_inr_comp_snd_le`). Written as the product map
`(ContinuousLinearMap.id 𝕜 E).prodMap (c • ContinuousLinearMap.id 𝕜 F)`, the normal dilation of
a chart `E × F` adapted to a submanifold, it acts in coordinates as `(x, y) ↦ (x, c • y)`
(`ContinuousLinearMap.prodMap_id_smul_id_apply`), it is the map
`(ContinuousLinearMap.fst 𝕜 E F).prod (c • ContinuousLinearMap.snd 𝕜 E F)` into the product
(`ContinuousLinearMap.prodMap_id_smul_id_eq_fst_prod_smul_snd`), it is again a contraction for
`‖c‖ ≤ 1`
(`ContinuousLinearMap.norm_prodMap_id_smul_id_le`), and it commutes with every linear
endomorphism of `E × F` preserving both factors
(`ContinuousLinearMap.prodMap_id_smul_id_apply_comm`). For an endomorphism `L` of `E × F`, each
component of `L v - v` has norm at most `‖L - 1‖ ‖v‖`
(`ContinuousLinearMap.norm_apply_fst_sub_fst_le`, `ContinuousLinearMap.norm_apply_snd_sub_snd_le`),
so `L` moves each coordinate of `v` little when it is close to the identity.

The map `x ↦ (x, f x)` into a product, the derivative of a graph map, has operator norm at most
`max 1 ‖f‖` (`ContinuousLinearMap.opNorm_id_prod_le`). Padding a map with the zero second
component does not change its norm (`ContinuousLinearMap.opNorm_prod_zero`), and projecting a map
into a product to its first component does not increase it
(`ContinuousLinearMap.opNorm_fst_comp_le`). A map into a triple product `F × G × H` has operator
norm at most `C` once each of its three components is bounded by `C` times the norm of the argument
(`ContinuousLinearMap.opNorm_le_bound_of_components`).

The shears `(x₁, x₂) ↦ (x₁ + T x x₂, x₂)` (`ContinuousOn.clm_shearEquiv`) and the skew products
`(y₁, y₂) ↦ (e y₁, e' y₂ + T x y₁)` (`ContinuousOn.continuousLinearEquiv_skewProd`) along a family
of maps `T` continuous on a set of parameters are continuous on that set.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]

/-- The operator norm of `(x, y) ↦ f x + g y` is at most `‖f‖ + ‖g‖`. -/
theorem opNorm_coprod_le (f : E →L[𝕜] G) (g : F →L[𝕜] G) : ‖f.coprod g‖ ≤ ‖f‖ + ‖g‖ := by
  rw [← comp_fst_add_comp_snd]
  exact (opNorm_add_le _ _).trans (add_le_add
    ((f.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_fst_le _ _ _)))
    ((g.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_snd_le _ _ _))))

/-- Two coproducts with the same second component are within the operator norm of the difference
of their first components. -/
theorem opNorm_coprod_sub_coprod_le (f f' : E →L[𝕜] G) (g : F →L[𝕜] G) :
    ‖f.coprod g - f'.coprod g‖ ≤ ‖f - f'‖ := by
  rw [← coprod_sub, sub_self, coprod_zero_right]
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_fst_le _ _ _))

/-- The operator norm of `f` is at most that of `(x, y) ↦ f x + g y`, its restriction to the
first factor. -/
theorem opNorm_le_opNorm_coprod_left (f : E →L[𝕜] G) (g : F →L[𝕜] G) : ‖f‖ ≤ ‖f.coprod g‖ := by
  simpa using ((f.coprod g).opNorm_comp_le (inl 𝕜 E F)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_inl_le_one 𝕜 E F))

/-- The operator norm of `g` is at most that of `(x, y) ↦ f x + g y`, its restriction to the
second factor. -/
theorem opNorm_le_opNorm_coprod_right (f : E →L[𝕜] G) (g : F →L[𝕜] G) : ‖g‖ ≤ ‖f.coprod g‖ := by
  simpa using ((f.coprod g).opNorm_comp_le (inr 𝕜 E F)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_inr_le_one 𝕜 E F))

/-- A continuous linear map out of `𝕜 × 𝕜` at `(a, b)` is `a` times its value at `(1, 0)` plus `b`
times its value at `(0, 1)`. -/
theorem apply_mk_eq_smul_add_smul (f : 𝕜 × 𝕜 →L[𝕜] G) (a b : 𝕜) :
    f (a, b) = a • f (1, 0) + b • f (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp

/-- A continuous linear map out of `𝕜 × 𝕜` vanishing on the coordinate vectors `(1, 0)` and
`(0, 1)` is zero. -/
theorem eq_zero_of_apply_one_zero_of_apply_zero_one {f : 𝕜 × 𝕜 →L[𝕜] G} (h₁ : f (1, 0) = 0)
    (h₂ : f (0, 1) = 0) : f = 0 :=
  ext fun ⟨a, b⟩ ↦ by
    rw [f.apply_mk_eq_smul_add_smul, h₁, h₂, smul_zero, smul_zero, add_zero, zero_apply]

/-- A vector `(a, b)` lies in the kernel of a continuous linear functional `f` on `𝕜 × 𝕜` exactly
when `a f(1, 0) + b f(0, 1) = 0`. -/
theorem mk_mem_ker_iff {f : 𝕜 × 𝕜 →L[𝕜] 𝕜} {a b : 𝕜} :
    (a, b) ∈ LinearMap.ker (f : 𝕜 × 𝕜 →ₗ[𝕜] 𝕜) ↔ a * f (1, 0) + b * f (0, 1) = 0 := by
  rw [LinearMap.mem_ker, coe_coe, f.apply_mk_eq_smul_add_smul, smul_eq_mul, smul_eq_mul]

/-- A continuous linear map out of `𝕜 × 𝕜` has operator norm at most the sum of the norms of its
values on the coordinate vectors. -/
theorem opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one (f : 𝕜 × 𝕜 →L[𝕜] G) :
    ‖f‖ ≤ ‖f (1, 0)‖ + ‖f (0, 1)‖ := by
  refine f.opNorm_le_bound (by positivity) fun ⟨a, b⟩ ↦ ?_
  rw [f.apply_mk_eq_smul_add_smul a b, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, mul_comm]
  · exact mul_le_mul_of_nonneg_left (_root_.norm_fst_le (a, b)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left (_root_.norm_snd_le (a, b)) (norm_nonneg _)

/-- The operator norm of `x ↦ (x, f x)` is at most `max 1 ‖f‖`. -/
theorem opNorm_id_prod_le (f : E →L[𝕜] F) :
    ‖(ContinuousLinearMap.id 𝕜 E).prod f‖ ≤ max 1 ‖f‖ := by
  rw [opNorm_prod, Prod.norm_def]
  exact max_le_max norm_id_le le_rfl

/-- The operator norm of `x ↦ (f x, 0)` is that of `f`. -/
theorem opNorm_prod_zero (f : E →L[𝕜] F) : ‖f.prod (0 : E →L[𝕜] G)‖ = ‖f‖ := by
  rw [opNorm_prod, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg f)]

/-- The first component of a map into a product has operator norm at most that of the map. -/
theorem opNorm_fst_comp_le (f : E →L[𝕜] F × G) : ‖(fst 𝕜 F G).comp f‖ ≤ ‖f‖ :=
  (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_fst_le 𝕜 F G))

/-- A continuous linear map into a triple product `F × G × H` has operator norm at most `C ≥ 0`
once each of its three components at `x` has norm at most `C ‖x‖`. -/
theorem opNorm_le_bound_of_components {H : Type*} [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
    (T : E →L[𝕜] F × G × H) {C : ℝ} (hC : 0 ≤ C) (h₁ : ∀ x, ‖(T x).1‖ ≤ C * ‖x‖)
    (h₂ : ∀ x, ‖(T x).2.1‖ ≤ C * ‖x‖) (h₃ : ∀ x, ‖(T x).2.2‖ ≤ C * ‖x‖) : ‖T‖ ≤ C :=
  T.opNorm_le_bound hC fun x ↦ norm_prod_le_iff.2 ⟨h₁ x, norm_prod_le_iff.2 ⟨h₂ x, h₃ x⟩⟩

/-- The map `(x, y) ↦ (x, c • y)` on a product has operator norm at most `1` when `‖c‖ ≤ 1`. -/
theorem norm_inl_comp_fst_add_smul_inr_comp_snd_le {c : 𝕜} (hc : ‖c‖ ≤ 1) :
    ‖(inl 𝕜 E F).comp (fst 𝕜 E F) + c • (inr 𝕜 E F).comp (snd 𝕜 E F)‖ ≤ 1 := by
  have h : (inl 𝕜 E F).comp (fst 𝕜 E F) + c • (inr 𝕜 E F).comp (snd 𝕜 E F) =
      (fst 𝕜 E F).prod (c • snd 𝕜 E F) := by
    ext <;> simp
  rw [h, opNorm_prod, Prod.norm_def]
  refine max_le (norm_fst_le _ _ _) ?_
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (norm_snd_le _ _ _)

/-- The normal dilation `(x, y) ↦ (x, c • y)` of `E × F` in coordinates. -/
theorem prodMap_id_smul_id_apply (c : 𝕜) (v : E × F) :
    (ContinuousLinearMap.id 𝕜 E).prodMap (c • ContinuousLinearMap.id 𝕜 F) v = (v.1, c • v.2) :=
  rfl

/-- The normal dilation `(x, y) ↦ (x, c • y)` of `E × F`, written as a product map, is the map
`(fst 𝕜 E F).prod (c • snd 𝕜 E F)` into the product, the form whose determinant is
`ContinuousLinearMap.det_fst_prod_smul_snd`. -/
theorem prodMap_id_smul_id_eq_fst_prod_smul_snd (c : 𝕜) :
    (ContinuousLinearMap.id 𝕜 E).prodMap (c • ContinuousLinearMap.id 𝕜 F) =
      (fst 𝕜 E F).prod (c • snd 𝕜 E F) :=
  rfl

/-- The normal dilation `(x, y) ↦ (x, c • y)` of `E × F` has operator norm at most `1` when
`‖c‖ ≤ 1`. -/
theorem norm_prodMap_id_smul_id_le {c : 𝕜} (hc : ‖c‖ ≤ 1) :
    ‖(ContinuousLinearMap.id 𝕜 E).prodMap (c • ContinuousLinearMap.id 𝕜 F)‖ ≤ 1 := by
  have h : (ContinuousLinearMap.id 𝕜 E).prodMap (c • ContinuousLinearMap.id 𝕜 F) =
      (inl 𝕜 E F).comp (fst 𝕜 E F) + c • (inr 𝕜 E F).comp (snd 𝕜 E F) := by
    ext <;> simp
  rw [h]
  exact norm_inl_comp_fst_add_smul_inr_comp_snd_le hc

/-- A linear endomorphism `f` of `E × F` mapping `E × 0` into `E × 0` and `0 × F` into `0 × F`
commutes with the normal dilation `(x, y) ↦ (x, c • y)`. -/
theorem prodMap_id_smul_id_apply_comm (f : E × F →ₗ[𝕜] E × F) (hE : ∀ x : E, (f (x, 0)).2 = 0)
    (hF : ∀ y : F, (f (0, y)).1 = 0) (c : 𝕜) (v : E × F) :
    (ContinuousLinearMap.id 𝕜 E).prodMap (c • ContinuousLinearMap.id 𝕜 F) (f v) =
      f ((ContinuousLinearMap.id 𝕜 E).prodMap (c • ContinuousLinearMap.id 𝕜 F) v) := by
  have hv : v = (v.1, 0) + (0, v.2) := by simp
  have hcv : (v.1, c • v.2) = (v.1, 0) + c • ((0 : E), v.2) := by simp
  rw [prodMap_id_smul_id_apply, prodMap_id_smul_id_apply, hcv]
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul]
  ext
  · simp [hF v.2]
  · simp [hE v.1]

/-- The first component of `L v - v` has norm at most `‖L - 1‖ ‖v‖`. -/
theorem norm_apply_fst_sub_fst_le (L : E × F →L[𝕜] E × F) (v : E × F) :
    ‖(L v).1 - v.1‖ ≤ ‖L - 1‖ * ‖v‖ :=
  (_root_.norm_fst_le ((L - 1) v)).trans ((L - 1).le_opNorm v)

/-- The second component of `L v - v` has norm at most `‖L - 1‖ ‖v‖`. -/
theorem norm_apply_snd_sub_snd_le (L : E × F →L[𝕜] E × F) (v : E × F) :
    ‖(L v).2 - v.2‖ ≤ ‖L - 1‖ * ‖v‖ :=
  (_root_.norm_snd_le ((L - 1) v)).trans ((L - 1).le_opNorm v)

end ContinuousLinearMap

section Continuity

variable {𝕜 E₁ E₂ F₁ F₂ X : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace X] {s : Set X}

/-- The shears `(x₁, x₂) ↦ (x₁ + T x x₂, x₂)` along a family `T` continuous on `s` form a family
continuous on `s`. -/
theorem ContinuousOn.clm_shearEquiv {T : X → E₂ →L[𝕜] E₁} (hT : ContinuousOn T s) :
    ContinuousOn (fun x ↦ ((T x).shearEquiv : E₁ × E₂ →L[𝕜] E₁ × E₂)) s := by
  refine ContinuousOn.congr (f := fun x ↦ .id 𝕜 _ +
      ContinuousLinearMap.inl 𝕜 E₁ E₂ ∘L T x ∘L ContinuousLinearMap.snd 𝕜 E₁ E₂)
    (continuousOn_const.add (continuousOn_const.clm_comp (hT.clm_comp continuousOn_const)))
    fun x _ ↦ ?_
  ext <;> simp

/-- The skew products `(y₁, y₂) ↦ (e y₁, e' y₂ + T x y₁)` of fixed `e` and `e'` along a family `T`
continuous on `s` form a family continuous on `s`. -/
theorem ContinuousOn.continuousLinearEquiv_skewProd (e : E₁ ≃L[𝕜] F₁) (e' : E₂ ≃L[𝕜] F₂)
    {T : X → E₁ →L[𝕜] F₂} (hT : ContinuousOn T s) :
    ContinuousOn (fun x ↦ (e.skewProd e' (T x) : E₁ × E₂ →L[𝕜] F₁ × F₂)) s := by
  refine ContinuousOn.congr (f := fun x ↦ (e : E₁ →L[𝕜] F₁).prodMap (e' : E₂ →L[𝕜] F₂) +
      ContinuousLinearMap.inr 𝕜 F₁ F₂ ∘L T x ∘L ContinuousLinearMap.fst 𝕜 E₁ E₂)
    (continuousOn_const.add (continuousOn_const.clm_comp (hT.clm_comp continuousOn_const)))
    fun x _ ↦ ?_
  ext <;> simp

end Continuity

namespace ContinuousLinearMap

variable {𝕜 E N E' N' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup N] [NormedSpace 𝕜 N]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup N'] [NormedSpace 𝕜 N']

/-- The normal blocks of left-inverse product maps are left inverses when the
left inverse sends tangent vectors into tangent vectors. -/
theorem snd_block_leftInverse {A : (E × N) →L[𝕜] (E' × N')}
    {B : (E' × N') →L[𝕜] (E × N)}
    (hBA : B.comp A = ContinuousLinearMap.id 𝕜 (E × N))
    (hBT : ∀ v : E', (B (v, 0)).2 = 0) :
    Function.LeftInverse (fun v : N' ↦ (B (0, v)).2) (fun v : N ↦ (A (0, v)).2) := by
  intro v
  have h : (B (A (0, v))).2 = v := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg Prod.snd (DFunLike.congr_fun hBA (0, v))
  have hs : A (0, v) = ((A (0, v)).1, 0) + (0, (A (0, v)).2) := by simp
  rw [hs, map_add, Prod.snd_add, hBT, zero_add] at h
  exact h

end ContinuousLinearMap
