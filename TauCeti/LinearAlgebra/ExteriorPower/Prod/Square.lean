/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Square
import TauCeti.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The exterior square of a product

For modules `M` and `N` over a commutative ring `R`, the exterior square of `M × N` splits as

`⋀²(M × N) ≃ ⋀²M × ⋀²N × (M ⊗ N)`,

with the three components of `u ∧ v` given by `u.1 ∧ v.1`, `u.2 ∧ v.2` and the mixed term
`u.1 ⊗ v.2 - v.1 ⊗ u.2`. The inverse sends `x ∈ ⋀²M` and `y ∈ ⋀²N` to their images under the
two inclusions, and `m ⊗ n` to `(m, 0) ∧ (0, n)`.

This is the degree-two case of the exterior sum comparison
`⋀ⁿ (M × N) ≃ ⨁ᵢ ⋀ⁱ M ⊗ ⋀ⁿ⁻ⁱ N` (`TauCeti.exteriorPower.prodEquivTensor`), written as a product of
three modules with the summands `⋀⁰ M ⊗ ⋀² N`, `⋀¹ M ⊗ ⋀¹ N` and `⋀² M ⊗ ⋀⁰ N` identified with
`⋀²N`, `M ⊗ N` and `⋀²M`. Here the components are explicit linear maps: `⋀² fst`, `⋀² snd`, and
the antisymmetrization `⋀²(M × N) → (M × N) ⊗ (M × N)` followed by `fst ⊗ snd`. This is the form
in which the decomposition enters the Schur multiplier of a product of commutative groups.

## Main declarations

* `TauCeti.exteriorPower.prodSquareEquiv`: the decomposition
  `⋀²(M × N) ≃ ⋀²M × ⋀²N × (M ⊗ N)`.
* `TauCeti.exteriorPower.prodSquareEquiv_ιMulti`: its value on `u ∧ v`.
* `TauCeti.exteriorPower.prodSquareEquiv_apply_fst`, `prodSquareEquiv_apply_snd_fst` and
  `prodSquareEquiv_apply_snd_snd`: its three components as linear maps.
* `TauCeti.exteriorPower.prodSquareEquiv_symm_apply`: its inverse.
* `TauCeti.exteriorPower.prodSquareEquiv_map_inl`, `prodSquareEquiv_map_inr` and
  `prodSquareEquiv_ιMulti_inl_inr`: the images of the three summands.

## References

* N. Bourbaki, *Algebra I*, Chapter III, §7.7 (the exterior algebra of a direct sum).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.exteriorPower

open _root_.exteriorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Inverse of the decomposition, before it is bundled. -/
private def prodSquareInv : ⋀[R]^2 M × ⋀[R]^2 N × (M ⊗[R] N) →ₗ[R] ⋀[R]^2 (M × N) :=
  (map 2 (LinearMap.inl R M N)).coprod ((map 2 (LinearMap.inr R M N)).coprod
    (wedgeTwo ∘ₗ TensorProduct.map (LinearMap.inl R M N) (LinearMap.inr R M N)))

/-- The decomposition, before it is bundled. -/
private def prodSquareHom : ⋀[R]^2 (M × N) →ₗ[R] ⋀[R]^2 M × ⋀[R]^2 N × (M ⊗[R] N) :=
  (map 2 (LinearMap.fst R M N)).prod ((map 2 (LinearMap.snd R M N)).prod
    (TensorProduct.map (LinearMap.fst R M N) (LinearMap.snd R M N) ∘ₗ antisymmetrizeTwo))

private theorem prodSquareHom_ιMulti (u v : M × N) :
    prodSquareHom (ιMulti R 2 ![u, v]) =
      (ιMulti R 2 ![u.1, v.1], ιMulti R 2 ![u.2, v.2], u.1 ⊗ₜ v.2 - v.1 ⊗ₜ u.2) := by
  simp [prodSquareHom, Matrix.comp_vec2]

private theorem prodSquareInv_apply (x : ⋀[R]^2 M) (y : ⋀[R]^2 N) (t : M ⊗[R] N) :
    prodSquareInv (x, y, t) = map 2 (LinearMap.inl R M N) x + map 2 (LinearMap.inr R M N) y +
      wedgeTwo (TensorProduct.map (LinearMap.inl R M N) (LinearMap.inr R M N) t) := by
  simp [prodSquareInv, add_assoc]

private theorem prodSquareHom_comp_prodSquareInv :
    (prodSquareHom (R := R) (M := M) (N := N)) ∘ₗ prodSquareInv = LinearMap.id := by
  refine LinearMap.prod_ext (linearMap_ext_ιMulti_two fun u v ↦ ?_)
    (LinearMap.prod_ext (linearMap_ext_ιMulti_two fun u v ↦ ?_)
      (TensorProduct.ext' fun m n ↦ ?_))
  · simp [prodSquareInv, prodSquareHom_ιMulti, Matrix.comp_vec2]
  · simp [prodSquareInv, prodSquareHom_ιMulti, Matrix.comp_vec2]
  · have hm : ιMulti R 2 ![m, 0] = 0 := (ιMulti R 2).map_coord_zero 1 rfl
    have hn : ιMulti R 2 ![0, n] = 0 := (ιMulti R 2).map_coord_zero 0 rfl
    simp [prodSquareInv_apply, prodSquareHom_ιMulti, hm, hn]

private theorem prodSquareInv_comp_prodSquareHom :
    (prodSquareInv (R := R) (M := M) (N := N)) ∘ₗ prodSquareHom = LinearMap.id := by
  refine linearMap_ext_ιMulti_two fun u v ↦ ?_
  -- split `u` and `v` into their components and expand `u ∧ v` into four wedges
  have hu : u = (u.1, 0) + (0, u.2) := by simp
  have hv : v = (v.1, 0) + (0, v.2) := by simp
  conv_rhs => rw [LinearMap.id_apply, hu, hv, ιMulti_two_add_left, ιMulti_two_add_right,
    ιMulti_two_add_right, ιMulti_two_swap (v.1, 0) (0, u.2)]
  simp only [LinearMap.comp_apply, prodSquareHom_ιMulti, prodSquareInv_apply,
    map_apply_ιMulti_two, map_sub, TensorProduct.map_tmul, wedgeTwo_tmul, LinearMap.inl_apply,
    LinearMap.inr_apply]
  abel

variable (R M N) in
/-- **The exterior square of a product**: `⋀²(M × N) ≃ ⋀²M × ⋀²N × (M ⊗ N)`, sending `u ∧ v` to
`(u.1 ∧ v.1, u.2 ∧ v.2, u.1 ⊗ v.2 - v.1 ⊗ u.2)` (`prodSquareEquiv_ιMulti`). Its inverse sends
`(x, y, m ⊗ n)` to `⋀²inl x + ⋀²inr y + (m, 0) ∧ (0, n)` (`prodSquareEquiv_symm_apply`). -/
def prodSquareEquiv : ⋀[R]^2 (M × N) ≃ₗ[R] ⋀[R]^2 M × ⋀[R]^2 N × (M ⊗[R] N) :=
  .ofLinearMap prodSquareHom prodSquareInv prodSquareHom_comp_prodSquareInv
    prodSquareInv_comp_prodSquareHom

/-- The decomposition of `⋀²(M × N)` sends `u ∧ v` to `u.1 ∧ v.1`, `u.2 ∧ v.2` and the mixed
term `u.1 ⊗ v.2 - v.1 ⊗ u.2`. -/
@[simp]
theorem prodSquareEquiv_ιMulti (u v : M × N) :
    prodSquareEquiv R M N (ιMulti R 2 ![u, v]) =
      (ιMulti R 2 ![u.1, v.1], ιMulti R 2 ![u.2, v.2], u.1 ⊗ₜ v.2 - v.1 ⊗ₜ u.2) :=
  prodSquareHom_ιMulti u v

/-- The first component of the decomposition of `⋀²(M × N)` is the map induced by the first
projection. -/
@[simp]
theorem prodSquareEquiv_apply_fst (x : ⋀[R]^2 (M × N)) :
    (prodSquareEquiv R M N x).1 = map 2 (LinearMap.fst R M N) x :=
  (rfl)

/-- The second component of the decomposition of `⋀²(M × N)` is the map induced by the second
projection. -/
@[simp]
theorem prodSquareEquiv_apply_snd_fst (x : ⋀[R]^2 (M × N)) :
    (prodSquareEquiv R M N x).2.1 = map 2 (LinearMap.snd R M N) x :=
  (rfl)

/-- The mixed component of the decomposition of `⋀²(M × N)` is the antisymmetrization
`u ∧ v ↦ u ⊗ v - v ⊗ u`, followed by `fst ⊗ snd`. -/
@[simp]
theorem prodSquareEquiv_apply_snd_snd (x : ⋀[R]^2 (M × N)) :
    (prodSquareEquiv R M N x).2.2 =
      TensorProduct.map (LinearMap.fst R M N) (LinearMap.snd R M N) (antisymmetrizeTwo x) :=
  (rfl)

/-- The inverse of the decomposition of `⋀²(M × N)`: it sends `x ∈ ⋀²M` and `y ∈ ⋀²N` to their
images under the inclusions, and `m ⊗ n ∈ M ⊗ N` to `(m, 0) ∧ (0, n)`. -/
theorem prodSquareEquiv_symm_apply (x : ⋀[R]^2 M) (y : ⋀[R]^2 N) (t : M ⊗[R] N) :
    (prodSquareEquiv R M N).symm (x, y, t) = map 2 (LinearMap.inl R M N) x +
      map 2 (LinearMap.inr R M N) y +
        wedgeTwo (TensorProduct.map (LinearMap.inl R M N) (LinearMap.inr R M N) t) :=
  prodSquareInv_apply x y t

/-- The decomposition of `⋀²(M × N)` sends the image of `x ∈ ⋀²M` to `(x, 0, 0)`. -/
@[simp]
theorem prodSquareEquiv_map_inl (x : ⋀[R]^2 M) :
    prodSquareEquiv R M N (map 2 (LinearMap.inl R M N) x) = (x, 0, 0) := by
  rw [← LinearEquiv.eq_symm_apply, prodSquareEquiv_symm_apply]
  simp

/-- The decomposition of `⋀²(M × N)` sends the image of `y ∈ ⋀²N` to `(0, y, 0)`. -/
@[simp]
theorem prodSquareEquiv_map_inr (y : ⋀[R]^2 N) :
    prodSquareEquiv R M N (map 2 (LinearMap.inr R M N) y) = (0, y, 0) := by
  rw [← LinearEquiv.eq_symm_apply, prodSquareEquiv_symm_apply]
  simp

/-- The decomposition of `⋀²(M × N)` sends `(m, 0) ∧ (0, n)` to `(0, 0, m ⊗ n)`. -/
theorem prodSquareEquiv_ιMulti_inl_inr (m : M) (n : N) :
    prodSquareEquiv R M N (ιMulti R 2 ![((m, 0) : M × N), (0, n)]) = (0, 0, m ⊗ₜ n) := by
  have hm : ιMulti R 2 ![m, 0] = 0 := (ιMulti R 2).map_coord_zero 1 rfl
  have hn : ιMulti R 2 ![0, n] = 0 := (ιMulti R 2).map_coord_zero 0 rfl
  simp [hm, hn]

end TauCeti.exteriorPower
