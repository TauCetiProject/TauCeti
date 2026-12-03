/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry

/-!
# Extending isometries of a nondegenerate subspace by the identity

Let `t : W → V` be a linear map from a finite-dimensional bilinear space `(W, B')` to a bilinear
space `(V, B)`, and suppose that `B'` is nondegenerate. The linear map
`π = B.orthogonalProjection t hB' : V → W` is the adjoint of `t`: the vector `π v` is
characterized by `B' (π v) w = B v (t w)` for every `w`. It vanishes exactly on the vectors
`v` with `B v (t w) = 0` for every `w`.

When `t` pulls `B` back to `B'`, for instance for an isometric embedding `ι : (W, B') → (V, B)`,
`π` is a left inverse of `t`. Then `V` is the orthogonal sum of the image of `t` and its
orthogonal complement, and `π` is the projection onto the first summand, read in `W`.

For an endomorphism `g` of `W`, the linear map `v ↦ v + t (g (π v) - π v)`
(`LinearMap.BilinForm.orthogonalExtension`) acts as `g` on the image of `t`, read through `π`,
and as the identity on its orthogonal complement. If moreover `B` is symmetric and `t = ι` is an
isometric embedding, the extension of an isometry `g` of `B'` is an isometry of `B`. The
extensions form an injective group homomorphism
`ι.isometryGroupExtend : Aut(W, B') →* Aut(V, B)`.

For an integral lattice this is how isometries of a sublattice spanning a nondegenerate rational
subspace become rational isometries of the whole lattice; a congruence condition then makes them
preserve the lattice itself.

## Main definitions

* `LinearMap.BilinForm.orthogonalProjection`: the adjoint `π : V → W` of `t`.
* `LinearMap.BilinForm.orthogonalExtension`: the extension `v ↦ v + t (g (π v) - π v)`.
* `LinearMap.BilinForm.Isometry.isometryGroupExtend`: the extension homomorphism.

## Main results

* `LinearMap.BilinForm.apply_orthogonalProjection`: `B' (π v) w = B v (t w)`.
* `LinearMap.BilinForm.orthogonalProjection_apply_left`: `π (t w) = w` when `t` pulls `B` back
  to `B'`.
* `LinearMap.BilinForm.orthogonalProjection_orthogonalExtension`: `π (v + t (g (π v) - π v))`
  is `g (π v)`.
* `LinearMap.BilinForm.Isometry.isometryGroupExtend_apply`: the formula for the extension.
* `LinearMap.BilinForm.Isometry.isometryGroupExtend_apply_left` and
  `LinearMap.BilinForm.Isometry.isometryGroupExtend_apply_of_forall_eq_zero`: the extension acts
  as `g` on the image of `ι` and fixes its orthogonal complement.
* `LinearMap.BilinForm.Isometry.isometryGroupExtend_injective`: the extension is injective.
-/

public section

open Module TauCeti.BilinForm
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] {B : BilinForm K V} {B' : BilinForm K W} {t : W →ₗ[K] V}

/-! ## The orthogonal projection -/

variable (B t) in
/-- The orthogonal projection `π : V → W` along a linear map `t : W → V`, for a nondegenerate
form `B'` on the finite-dimensional space `W`: the adjoint of `t`, with `π v` the unique vector
such that `B' (π v) w = B v (t w)` for every `w`. When `t` is an isometric embedding, `t ∘ π` is
the orthogonal projection onto the image of `t`. -/
noncomputable def orthogonalProjection (hB' : B'.Nondegenerate) : V →ₗ[K] W :=
  (B'.toDual hB').symm.toLinearMap ∘ₗ t.dualMap ∘ₗ B

/-- The defining property of the orthogonal projection. -/
@[simp]
theorem apply_orthogonalProjection (hB' : B'.Nondegenerate) (v : V) (w : W) :
    B' (B.orthogonalProjection t hB' v) w = B v (t w) := by
  simp [orthogonalProjection]

/-- The orthogonal projection is the adjoint of `t` for the forms `B` on `V` and `B'` on `W`. -/
theorem isAdjointPair_orthogonalProjection (hB' : B'.Nondegenerate) :
    IsAdjointPair B B' (B.orthogonalProjection t hB') t :=
  apply_orthogonalProjection hB'

/-- The orthogonal projection is the unique map with its defining property. -/
theorem eq_orthogonalProjection_iff (hB' : B'.Nondegenerate) (v : V) (x : W) :
    x = B.orthogonalProjection t hB' v ↔ ∀ w, B' x w = B v (t w) := by
  refine ⟨fun h w ↦ h ▸ apply_orthogonalProjection hB' v w, fun h ↦ ?_⟩
  rw [← sub_eq_zero]
  exact hB'.1 _ fun w ↦ by simp [h]

/-- When `t` pulls `B` back to `B'`, for instance for an isometric embedding, the orthogonal
projection is a left inverse of `t`. -/
@[simp]
theorem orthogonalProjection_apply_left (hB' : B'.Nondegenerate)
    (htt : ∀ w w', B (t w) (t w') = B' w w') (w : W) :
    B.orthogonalProjection t hB' (t w) = w :=
  ((eq_orthogonalProjection_iff hB' (t w) w).mpr fun w' ↦ (htt w w').symm).symm

/-- The orthogonal projection vanishes exactly on the orthogonal complement of the image. -/
theorem orthogonalProjection_eq_zero_iff (hB' : B'.Nondegenerate) (v : V) :
    B.orthogonalProjection t hB' v = 0 ↔ ∀ w, B v (t w) = 0 := by
  rw [eq_comm, eq_orthogonalProjection_iff]
  exact ⟨fun h w ↦ by simpa using (h w).symm, fun h w ↦ by simp [h w]⟩

/-! ## The extension -/

variable (B t) in
/-- The linear map `v ↦ v + t (g (π v) - π v)` extending an endomorphism `g` of `W` by the
identity on the orthogonal complement of the image of `t`, for the orthogonal projection `π`. -/
noncomputable def orthogonalExtension (hB' : B'.Nondegenerate) (g : W →ₗ[K] W) : V →ₗ[K] V :=
  LinearMap.id + t ∘ₗ (g - LinearMap.id) ∘ₗ B.orthogonalProjection t hB'

/-- The extension of `g` acts by `v ↦ v + t (g (π v) - π v)`. -/
theorem orthogonalExtension_apply (hB' : B'.Nondegenerate) (g : W →ₗ[K] W) (v : V) :
    B.orthogonalExtension t hB' g v =
      v + t (g (B.orthogonalProjection t hB' v) - B.orthogonalProjection t hB' v) := by
  simp [orthogonalExtension]

/-- When `t` pulls `B` back to `B'`, the orthogonal projection intertwines the extension of `g`
with `g`. -/
theorem orthogonalProjection_orthogonalExtension (hB' : B'.Nondegenerate)
    (htt : ∀ w w', B (t w) (t w') = B' w w') (g : W →ₗ[K] W) (v : V) :
    B.orthogonalProjection t hB' (B.orthogonalExtension t hB' g v) =
      g (B.orthogonalProjection t hB' v) := by
  rw [orthogonalExtension_apply, map_add, orthogonalProjection_apply_left hB' htt, add_sub_cancel]

private theorem orthogonalExtension_comp (hB' : B'.Nondegenerate)
    (htt : ∀ w w', B (t w) (t w') = B' w w') (f g : W →ₗ[K] W) :
    B.orthogonalExtension t hB' f ∘ₗ B.orthogonalExtension t hB' g =
      B.orthogonalExtension t hB' (f ∘ₗ g) := by
  ext v
  simp only [LinearMap.comp_apply, orthogonalExtension_apply _ _ (B.orthogonalExtension t hB' g v),
    orthogonalProjection_orthogonalExtension hB' htt]
  rw [orthogonalExtension_apply, orthogonalExtension_apply, add_assoc, ← map_add]
  congr 2
  abel

private theorem orthogonalExtension_id (hB' : B'.Nondegenerate) :
    B.orthogonalExtension t hB' LinearMap.id = LinearMap.id := by
  ext v
  simp [orthogonalExtension_apply]

end LinearMap.BilinForm

namespace LinearMap.BilinForm.Isometry

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] {B : BilinForm K V} {B' : BilinForm K W}

/-- If `B` is symmetric, the extension of an isometry of `B'` along an isometric embedding is an
isometry of `B`. -/
private theorem isIsometry_orthogonalExtension (ι : B' →bᵢ B) (hB : B.IsSymm)
    (hB' : B'.Nondegenerate) {g : W →ₗ[K] W} (hg : IsIsometry B' g) :
    IsIsometry B (B.orthogonalExtension ι.toLinearMap hB' g) := by
  have hB's : ∀ x y, B' x y = B' y x := fun x y ↦ by
    rw [← ι.map_app, ← ι.map_app, hB.eq]
  refine isIsometry_iff.mpr fun v u ↦ ?_
  have hv (z : W) : B v (ι z) = B' (B.orthogonalProjection ι.toLinearMap hB' v) z :=
    (apply_orthogonalProjection hB' v z).symm
  have hu (z : W) : B (ι z) u = B' z (B.orthogonalProjection ι.toLinearMap hB' u) := by
    rw [hB.eq, hB's]
    exact (apply_orthogonalProjection hB' u z).symm
  rw [orthogonalExtension_apply, orthogonalExtension_apply]
  simp only [coe_toLinearMap, map_add, LinearMap.add_apply, hv, hu, ι.map_app, map_sub,
    LinearMap.sub_apply, hg.apply]
  ring

private theorem orthogonalExtension_mul (ι : B' →bᵢ B) (hB' : B'.Nondegenerate)
    (g h : isometryGroup B') :
    B.orthogonalExtension ι.toLinearMap hB' ((g * h : isometryGroup B') : W ≃ₗ[K] W) =
      B.orthogonalExtension ι.toLinearMap hB' (g : W ≃ₗ[K] W) ∘ₗ
        B.orthogonalExtension ι.toLinearMap hB' (h : W ≃ₗ[K] W) := by
  rw [orthogonalExtension_comp hB' ι.map_app, Subgroup.coe_mul, LinearEquiv.mul_eq_trans,
    LinearEquiv.coe_trans]

private theorem orthogonalExtension_one (ι : B' →bᵢ B) (hB' : B'.Nondegenerate) :
    B.orthogonalExtension ι.toLinearMap hB' ((1 : isometryGroup B') : W ≃ₗ[K] W) =
      LinearMap.id :=
  orthogonalExtension_id hB'

/-- **Extension of isometries by the identity.** For an isometric embedding `ι` of a
nondegenerate finite-dimensional bilinear space `(W, B')` into a symmetric bilinear space
`(V, B)`, the isometry `g` of `B'` extends to the isometry of `B` acting as `g` on the image of
`ι` and as the identity on its orthogonal complement. -/
noncomputable def isometryGroupExtend (ι : B' →bᵢ B) (hB : B.IsSymm) (hB' : B'.Nondegenerate) :
    isometryGroup B' →* isometryGroup B where
  toFun g := ⟨LinearEquiv.ofLinearMap
      (B.orthogonalExtension ι.toLinearMap hB' (g : W ≃ₗ[K] W))
      (B.orthogonalExtension ι.toLinearMap hB' ((g⁻¹ : isometryGroup B') : W ≃ₗ[K] W))
      (by rw [← orthogonalExtension_mul, mul_inv_cancel, orthogonalExtension_one])
      (by rw [← orthogonalExtension_mul, inv_mul_cancel, orthogonalExtension_one]),
    mem_isometryGroup_iff.mpr (isIsometry_orthogonalExtension ι hB hB'
        (mem_isometryGroup.mp g.property)).apply⟩
  map_one' := by
    ext v
    exact LinearMap.congr_fun (orthogonalExtension_one ι hB') v
  map_mul' g h := by
    ext v
    exact LinearMap.congr_fun (orthogonalExtension_mul ι hB' g h) v

/-- The extension acts by `v ↦ v + ι (g (π v) - π v)`. -/
theorem isometryGroupExtend_apply (ι : B' →bᵢ B) (hB : B.IsSymm) (hB' : B'.Nondegenerate)
    (g : isometryGroup B') (v : V) :
    (ι.isometryGroupExtend hB hB' g : V ≃ₗ[K] V) v =
      v + ι ((g : W ≃ₗ[K] W) (B.orthogonalProjection ι.toLinearMap hB' v) -
        B.orthogonalProjection ι.toLinearMap hB' v) :=
  orthogonalExtension_apply hB' _ v

/-- On the image of `ι`, the extension of `g` acts as `g`. -/
@[simp]
theorem isometryGroupExtend_apply_left (ι : B' →bᵢ B) (hB : B.IsSymm) (hB' : B'.Nondegenerate)
    (g : isometryGroup B') (w : W) :
    (ι.isometryGroupExtend hB hB' g : V ≃ₗ[K] V) (ι w) = ι ((g : W ≃ₗ[K] W) w) := by
  rw [isometryGroupExtend_apply, ← coe_toLinearMap ι,
    orthogonalProjection_apply_left hB' ι.map_app, map_sub, add_sub_cancel]

/-- On the orthogonal complement of the image of `ι`, the extension of `g` is the identity. -/
theorem isometryGroupExtend_apply_of_forall_eq_zero (ι : B' →bᵢ B) (hB : B.IsSymm)
    (hB' : B'.Nondegenerate) (g : isometryGroup B') {v : V} (hv : ∀ w, B v (ι w) = 0) :
    (ι.isometryGroupExtend hB hB' g : V ≃ₗ[K] V) v = v := by
  rw [isometryGroupExtend_apply, (orthogonalProjection_eq_zero_iff hB' v).mpr hv, map_zero,
    sub_zero, map_zero, add_zero]

/-- Distinct isometries of `B'` have distinct extensions. -/
theorem isometryGroupExtend_injective (ι : B' →bᵢ B) (hB : B.IsSymm) (hB' : B'.Nondegenerate) :
    Function.Injective (ι.isometryGroupExtend hB hB') := by
  intro g h hgh
  ext w
  apply ι.injective hB'.1
  rw [← isometryGroupExtend_apply_left ι hB hB', hgh, isometryGroupExtend_apply_left]

end LinearMap.BilinForm.Isometry
