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
`π = B.leftAdjoint t hB' : V → W` is the left adjoint of `t`: the vector `π v` is characterized
by `B' (π v) w = B v (t w)` for every `w`. It vanishes exactly on the vectors `v` with
`B v (t w) = 0` for every `w`.

When `t` pulls `B` back to `B'`, for instance for an isometric embedding `ι : (W, B') → (V, B)`,
`π` is a left inverse of `t`. Then `V` is the orthogonal sum of the image of `t` and its
orthogonal complement, and `π` is the orthogonal projection onto the first summand, read in `W`.

For an endomorphism `g` of `W`, the linear map `v ↦ v + t (g (π v) - π v)`
(`LinearMap.BilinForm.adjointExtension`) is the identity on the vectors killed by `π`. When `t`
pulls `B` back to `B'`, it also acts as `g` on the image of `t`, read through `π`. If moreover `B`
is symmetric and `t = ι` is an isometric embedding, the extension of an isometry `g` of `B'` is an
isometry of `B`. The extensions form an injective group homomorphism
`ι.isometryGroupExtend : Aut(W, B') →* Aut(V, B)`.

For an integral lattice this is how isometries of a sublattice spanning a nondegenerate rational
subspace become rational isometries of the whole lattice; a congruence condition then makes them
preserve the lattice itself.

## Main definitions

* `LinearMap.BilinForm.leftAdjoint`: the left adjoint `π : V → W` of `t`.
* `LinearMap.BilinForm.adjointExtension`: the linear map `v ↦ v + t (g (π v) - π v)`.
* `LinearMap.BilinForm.Isometry.isometryGroupExtend`: the extension homomorphism.

## Main results

* `LinearMap.BilinForm.apply_leftAdjoint`: `B' (π v) w = B v (t w)`.
* `LinearMap.BilinForm.leftAdjoint_apply_left`: `π (t w) = w` when `t` pulls `B` back
  to `B'`.
* `LinearMap.BilinForm.leftAdjoint_adjointExtension`: `π (v + t (g (π v) - π v))` is `g (π v)`
  when `t` pulls `B` back to `B'`.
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

/-! ## The left adjoint -/

variable (B t) in
/-- The left adjoint `π : V → W` of a linear map `t : W → V`, for a nondegenerate form `B'` on the
finite-dimensional space `W`: `π v` is the unique vector such that `B' (π v) w = B v (t w)` for
every `w`. When `t` is an isometric embedding, `π` is a left inverse of `t` and `t ∘ π` is the
orthogonal projection onto the image of `t`. -/
noncomputable def leftAdjoint (hB' : B'.Nondegenerate) : V →ₗ[K] W :=
  (B'.toDual hB').symm.toLinearMap ∘ₗ t.dualMap ∘ₗ B

/-- The defining property of the left adjoint. -/
@[simp]
theorem apply_leftAdjoint (hB' : B'.Nondegenerate) (v : V) (w : W) :
    B' (B.leftAdjoint t hB' v) w = B v (t w) := by
  simp [leftAdjoint]

/-- The left adjoint and `t` form an adjoint pair for the forms `B` on `V` and `B'` on `W`. -/
theorem isAdjointPair_leftAdjoint (hB' : B'.Nondegenerate) :
    IsAdjointPair B B' (B.leftAdjoint t hB') t :=
  apply_leftAdjoint hB'

/-- The left adjoint is the unique map with its defining property. -/
theorem eq_leftAdjoint_iff (hB' : B'.Nondegenerate) (v : V) (x : W) :
    x = B.leftAdjoint t hB' v ↔ ∀ w, B' x w = B v (t w) := by
  refine ⟨fun h w ↦ h ▸ apply_leftAdjoint hB' v w, fun h ↦ ?_⟩
  rw [← sub_eq_zero]
  exact hB'.1 _ fun w ↦ by simp [h]

/-- When `t` pulls `B` back to `B'`, for instance for an isometric embedding, the left adjoint is
a left inverse of `t`. -/
@[simp]
theorem leftAdjoint_apply_left (hB' : B'.Nondegenerate)
    (htt : ∀ w w', B (t w) (t w') = B' w w') (w : W) :
    B.leftAdjoint t hB' (t w) = w :=
  ((eq_leftAdjoint_iff hB' (t w) w).mpr fun w' ↦ (htt w w').symm).symm

/-- The left adjoint vanishes exactly on the orthogonal complement of the image. -/
theorem leftAdjoint_eq_zero_iff (hB' : B'.Nondegenerate) (v : V) :
    B.leftAdjoint t hB' v = 0 ↔ ∀ w, B v (t w) = 0 := by
  rw [eq_comm, eq_leftAdjoint_iff]
  exact ⟨fun h w ↦ by simpa using (h w).symm, fun h w ↦ by simp [h w]⟩

/-! ## The extension -/

variable (B t) in
/-- The linear map `v ↦ v + t (g (π v) - π v)` for an endomorphism `g` of `W` and the left
adjoint `π` of `t`. It is the identity on the orthogonal complement of the image of `t`, and when
`t` pulls `B` back to `B'` it extends `g` (`LinearMap.BilinForm.leftAdjoint_adjointExtension`). -/
noncomputable def adjointExtension (hB' : B'.Nondegenerate) (g : W →ₗ[K] W) : V →ₗ[K] V :=
  LinearMap.id + t ∘ₗ (g - LinearMap.id) ∘ₗ B.leftAdjoint t hB'

/-- The extension of `g` acts by `v ↦ v + t (g (π v) - π v)`. -/
theorem adjointExtension_apply (hB' : B'.Nondegenerate) (g : W →ₗ[K] W) (v : V) :
    B.adjointExtension t hB' g v =
      v + t (g (B.leftAdjoint t hB' v) - B.leftAdjoint t hB' v) := by
  simp [adjointExtension]

/-- When `t` pulls `B` back to `B'`, the left adjoint intertwines the extension of `g` with
`g`. -/
theorem leftAdjoint_adjointExtension (hB' : B'.Nondegenerate)
    (htt : ∀ w w', B (t w) (t w') = B' w w') (g : W →ₗ[K] W) (v : V) :
    B.leftAdjoint t hB' (B.adjointExtension t hB' g v) =
      g (B.leftAdjoint t hB' v) := by
  rw [adjointExtension_apply, map_add, leftAdjoint_apply_left hB' htt, add_sub_cancel]

private theorem adjointExtension_comp (hB' : B'.Nondegenerate)
    (htt : ∀ w w', B (t w) (t w') = B' w w') (f g : W →ₗ[K] W) :
    B.adjointExtension t hB' f ∘ₗ B.adjointExtension t hB' g =
      B.adjointExtension t hB' (f ∘ₗ g) := by
  ext v
  simp only [LinearMap.comp_apply, adjointExtension_apply _ _ (B.adjointExtension t hB' g v),
    leftAdjoint_adjointExtension hB' htt]
  rw [adjointExtension_apply, adjointExtension_apply, add_assoc, ← map_add]
  congr 2
  abel

private theorem adjointExtension_id (hB' : B'.Nondegenerate) :
    B.adjointExtension t hB' LinearMap.id = LinearMap.id := by
  ext v
  simp [adjointExtension_apply]

end LinearMap.BilinForm

namespace LinearMap.BilinForm.Isometry

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] {B : BilinForm K V} {B' : BilinForm K W}

/-- If `B` is symmetric, the extension of an isometry of `B'` along an isometric embedding is an
isometry of `B`. -/
private theorem isIsometry_adjointExtension (ι : B' →bᵢ B) (hB : B.IsSymm)
    (hB' : B'.Nondegenerate) {g : W →ₗ[K] W} (hg : IsIsometry B' g) :
    IsIsometry B (B.adjointExtension ι.toLinearMap hB' g) := by
  have hB's : ∀ x y, B' x y = B' y x := fun x y ↦ by
    rw [← ι.map_app, ← ι.map_app, hB.eq]
  refine isIsometry_iff.mpr fun v u ↦ ?_
  have hv (z : W) : B v (ι z) = B' (B.leftAdjoint ι.toLinearMap hB' v) z :=
    (apply_leftAdjoint hB' v z).symm
  have hu (z : W) : B (ι z) u = B' z (B.leftAdjoint ι.toLinearMap hB' u) := by
    rw [hB.eq, hB's]
    exact (apply_leftAdjoint hB' u z).symm
  rw [adjointExtension_apply, adjointExtension_apply]
  simp only [coe_toLinearMap, map_add, LinearMap.add_apply, hv, hu, ι.map_app, map_sub,
    LinearMap.sub_apply, hg.apply]
  ring

private theorem adjointExtension_mul (ι : B' →bᵢ B) (hB' : B'.Nondegenerate)
    (g h : isometryGroup B') :
    B.adjointExtension ι.toLinearMap hB' ((g * h : isometryGroup B') : W ≃ₗ[K] W) =
      B.adjointExtension ι.toLinearMap hB' (g : W ≃ₗ[K] W) ∘ₗ
        B.adjointExtension ι.toLinearMap hB' (h : W ≃ₗ[K] W) := by
  rw [adjointExtension_comp hB' ι.map_app, Subgroup.coe_mul, LinearEquiv.mul_eq_trans,
    LinearEquiv.coe_trans]

private theorem adjointExtension_one (ι : B' →bᵢ B) (hB' : B'.Nondegenerate) :
    B.adjointExtension ι.toLinearMap hB' ((1 : isometryGroup B') : W ≃ₗ[K] W) =
      LinearMap.id :=
  adjointExtension_id hB'

/-- **Extension of isometries by the identity.** For an isometric embedding `ι` of a
nondegenerate finite-dimensional bilinear space `(W, B')` into a symmetric bilinear space
`(V, B)`, the isometry `g` of `B'` extends to the isometry of `B` acting as `g` on the image of
`ι` and as the identity on its orthogonal complement. -/
noncomputable def isometryGroupExtend (ι : B' →bᵢ B) (hB : B.IsSymm) (hB' : B'.Nondegenerate) :
    isometryGroup B' →* isometryGroup B where
  toFun g := ⟨LinearEquiv.ofLinearMap
      (B.adjointExtension ι.toLinearMap hB' (g : W ≃ₗ[K] W))
      (B.adjointExtension ι.toLinearMap hB' ((g⁻¹ : isometryGroup B') : W ≃ₗ[K] W))
      (by rw [← adjointExtension_mul, mul_inv_cancel, adjointExtension_one])
      (by rw [← adjointExtension_mul, inv_mul_cancel, adjointExtension_one]),
    mem_isometryGroup_iff.mpr (isIsometry_adjointExtension ι hB hB'
        (mem_isometryGroup.mp g.property)).apply⟩
  map_one' := by
    ext v
    exact LinearMap.congr_fun (adjointExtension_one ι hB') v
  map_mul' g h := by
    ext v
    exact LinearMap.congr_fun (adjointExtension_mul ι hB' g h) v

/-- The extension acts by `v ↦ v + ι (g (π v) - π v)`. -/
theorem isometryGroupExtend_apply (ι : B' →bᵢ B) (hB : B.IsSymm) (hB' : B'.Nondegenerate)
    (g : isometryGroup B') (v : V) :
    (ι.isometryGroupExtend hB hB' g : V ≃ₗ[K] V) v =
      v + ι ((g : W ≃ₗ[K] W) (B.leftAdjoint ι.toLinearMap hB' v) -
        B.leftAdjoint ι.toLinearMap hB' v) :=
  adjointExtension_apply hB' _ v

/-- On the image of `ι`, the extension of `g` acts as `g`. -/
@[simp]
theorem isometryGroupExtend_apply_left (ι : B' →bᵢ B) (hB : B.IsSymm) (hB' : B'.Nondegenerate)
    (g : isometryGroup B') (w : W) :
    (ι.isometryGroupExtend hB hB' g : V ≃ₗ[K] V) (ι w) = ι ((g : W ≃ₗ[K] W) w) := by
  rw [isometryGroupExtend_apply, ← coe_toLinearMap ι,
    leftAdjoint_apply_left hB' ι.map_app, map_sub, add_sub_cancel]

/-- On the orthogonal complement of the image of `ι`, the extension of `g` is the identity. -/
theorem isometryGroupExtend_apply_of_forall_eq_zero (ι : B' →bᵢ B) (hB : B.IsSymm)
    (hB' : B'.Nondegenerate) (g : isometryGroup B') {v : V} (hv : ∀ w, B v (ι w) = 0) :
    (ι.isometryGroupExtend hB hB' g : V ≃ₗ[K] V) v = v := by
  rw [isometryGroupExtend_apply, (leftAdjoint_eq_zero_iff hB' v).mpr hv, map_zero,
    sub_zero, map_zero, add_zero]

/-- Distinct isometries of `B'` have distinct extensions. -/
theorem isometryGroupExtend_injective (ι : B' →bᵢ B) (hB : B.IsSymm) (hB' : B'.Nondegenerate) :
    Function.Injective (ι.isometryGroupExtend hB hB') := by
  intro g h hgh
  ext w
  apply ι.injective hB'.1
  rw [← isometryGroupExtend_apply_left ι hB hB', hgh, isometryGroupExtend_apply_left]

end LinearMap.BilinForm.Isometry
