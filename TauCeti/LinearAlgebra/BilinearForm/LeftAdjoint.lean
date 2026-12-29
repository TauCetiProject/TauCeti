/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The left adjoint of a linear map between bilinear spaces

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
pulls `B` back to `B'`, it also acts as `g` on the image of `t`, read through `π`, and it is
multiplicative in `g`.

## Main definitions

* `LinearMap.BilinForm.leftAdjoint`: the left adjoint `π : V → W` of `t`.
* `LinearMap.BilinForm.adjointExtension`: the linear map `v ↦ v + t (g (π v) - π v)`.

## Main results

* `LinearMap.BilinForm.eq_adjointExtension_iff`: when `t` pulls `B` back to `B'`, the
  extension is the unique linear endomorphism of `V` sending each `t w` to `t (g w)` and
  fixing the kernel of the left adjoint `π` pointwise.
* `LinearMap.BilinForm.apply_leftAdjoint`: `B' (π v) w = B v (t w)`.
* `LinearMap.BilinForm.leftAdjoint_apply_left`: `π (t w) = w` when `t` pulls `B` back
  to `B'`.
* `LinearMap.BilinForm.leftAdjoint_adjointExtension`: `π (v + t (g (π v) - π v))` is `g (π v)`
  when `t` pulls `B` back to `B'`.
* `LinearMap.BilinForm.adjointExtension_apply_left` and
  `LinearMap.BilinForm.adjointExtension_apply_of_leftAdjoint_eq_zero`: the extension of `g` acts
  as `g` on the image of `t` when `t` pulls `B` back to `B'`, and fixes the vectors killed by `π`.
* `LinearMap.BilinForm.adjointExtension_comp` and `LinearMap.BilinForm.adjointExtension_id`: the
  extension is multiplicative when `t` pulls `B` back to `B'`, and sends the identity to the
  identity.
-/

public section

open Module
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

/-- When `t` pulls `B` back to `B'`, the extension of `g` acts as `g` on the image of `t`. -/
@[simp]
theorem adjointExtension_apply_left (hB' : B'.Nondegenerate)
    (htt : ∀ w w', B (t w) (t w') = B' w w') (g : W →ₗ[K] W) (w : W) :
    B.adjointExtension t hB' g (t w) = t (g w) := by
  rw [adjointExtension_apply, leftAdjoint_apply_left hB' htt, map_sub, add_sub_cancel]

/-- The extension of `g` fixes every vector killed by the left adjoint. -/
theorem adjointExtension_apply_of_leftAdjoint_eq_zero (hB' : B'.Nondegenerate) (g : W →ₗ[K] W)
    {v : V} (hv : B.leftAdjoint t hB' v = 0) :
    B.adjointExtension t hB' g v = v := by
  rw [adjointExtension_apply, hv, map_zero, sub_zero, map_zero, add_zero]

/-- An endomorphism is the extension of `g` exactly when it acts by `g` on the image
of the embedding and fixes the kernel of the left adjoint pointwise. -/
theorem eq_adjointExtension_iff (hB' : B'.Nondegenerate)
    (htt : ∀ w w', B (t w) (t w') = B' w w') (g : W →ₗ[K] W) (u : V →ₗ[K] V) :
    u = B.adjointExtension t hB' g ↔
      (∀ w, u (t w) = t (g w)) ∧ ∀ v, B.leftAdjoint t hB' v = 0 → u v = v := by
  constructor
  · rintro rfl
    exact ⟨adjointExtension_apply_left hB' htt g,
      fun _ hv ↦ adjointExtension_apply_of_leftAdjoint_eq_zero hB' g hv⟩
  rintro ⟨hu, ho⟩
  ext v
  have he := ho (v - t (B.leftAdjoint t hB' v)) (by
    rw [map_sub, leftAdjoint_apply_left hB' htt, sub_self])
  rw [map_sub, hu] at he
  rw [adjointExtension_apply, map_sub, sub_eq_iff_eq_add.mp he]
  abel


/-- When `t` pulls `B` back to `B'`, the left adjoint intertwines the extension of `g` with
`g`. -/
theorem leftAdjoint_adjointExtension (hB' : B'.Nondegenerate)
    (htt : ∀ w w', B (t w) (t w') = B' w w') (g : W →ₗ[K] W) (v : V) :
    B.leftAdjoint t hB' (B.adjointExtension t hB' g v) =
      g (B.leftAdjoint t hB' v) := by
  rw [adjointExtension_apply, map_add, leftAdjoint_apply_left hB' htt, add_sub_cancel]

/-- When `t` pulls `B` back to `B'`, the extension of a composite is the composite of the
extensions. -/
theorem adjointExtension_comp (hB' : B'.Nondegenerate)
    (htt : ∀ w w', B (t w) (t w') = B' w w') (f g : W →ₗ[K] W) :
    B.adjointExtension t hB' f ∘ₗ B.adjointExtension t hB' g =
      B.adjointExtension t hB' (f ∘ₗ g) := by
  ext v
  simp only [LinearMap.comp_apply, adjointExtension_apply _ _ (B.adjointExtension t hB' g v),
    leftAdjoint_adjointExtension hB' htt]
  rw [adjointExtension_apply, adjointExtension_apply, add_assoc, ← map_add]
  congr 2
  abel

/-- The extension of the identity is the identity. -/
@[simp]
theorem adjointExtension_id (hB' : B'.Nondegenerate) :
    B.adjointExtension t hB' LinearMap.id = LinearMap.id := by
  ext v
  simp [adjointExtension_apply]

end LinearMap.BilinForm
