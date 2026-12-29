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

Grouping the two pure summands gives the two-summand decomposition `⋀²(M × N) = W ⊕ W₀` into the
mixed summand `W ≅ M ⊗ N`, spanned by the wedges `(m, 0) ∧ (0, n)`, and the diagonal summand
`W₀ ≅ ⋀²M × ⋀²N`. Both are natural for maps of the form `f × g`. This is the decomposition along
which the exterior operator of an orthogonal sum of two planes splits
(`TauCeti.LinearAlgebra.ExteriorPower.Prod.ExteriorStar`).

## Main declarations

* `TauCeti.exteriorPower.prodSquareEquiv`: the decomposition
  `⋀²(M × N) ≃ ⋀²M × ⋀²N × (M ⊗ N)`.
* `TauCeti.exteriorPower.prodSquareEquiv_ιMulti`: its value on `u ∧ v`.
* `TauCeti.exteriorPower.prodSquareEquiv_apply_fst`, `prodSquareEquiv_apply_snd_fst` and
  `prodSquareEquiv_apply_snd_snd`: its three components as linear maps.
* `TauCeti.exteriorPower.prodSquareEquiv_symm_apply`: its inverse.
* `TauCeti.exteriorPower.prodSquareEquiv_map_inl`, `prodSquareEquiv_map_inr` and
  `prodSquareEquiv_ιMulti_inl_inr`: the images of the three summands.
* `TauCeti.exteriorPower.prodSquareMixed` and `TauCeti.exteriorPower.prodSquareDiag`: the mixed
  and diagonal summands, characterised by `mem_prodSquareMixed_iff` and `mem_prodSquareDiag_iff`.
* `TauCeti.exteriorPower.isCompl_prodSquareMixed_prodSquareDiag`: they are complementary.
* `TauCeti.exteriorPower.prodSquareMixedEquiv` and `TauCeti.exteriorPower.prodSquareDiagEquiv`:
  their identifications with `M ⊗ N` and `⋀²M × ⋀²N`, natural in `M` and `N`
  (`map_prodMap_prodSquareMixedEquiv`, `map_prodMap_prodSquareDiagEquiv`), with inverses given by
  the components of `prodSquareEquiv` (`prodSquareMixedEquiv_symm_apply`,
  `prodSquareDiagEquiv_symm_apply`). Their elements are the images of these identifications
  (`mem_prodSquareMixed_iff_exists`, `mem_prodSquareDiag_iff_exists`).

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
  · simp [prodSquareInv_apply, prodSquareHom_ιMulti]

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
  simp

/-! ### The mixed and diagonal summands -/

section Summands

variable (R M N) in
/-- The *mixed summand* of `⋀²(M × N)`: the image of `M ⊗ N` under `m ⊗ n ↦ (m, 0) ∧ (0, n)`.
It is the summand `M ⊗ N` of `prodSquareEquiv` (`mem_prodSquareMixed_iff`), and it is identified
with `M ⊗ N` by `prodSquareMixedEquiv`. -/
def prodSquareMixed : Submodule R (⋀[R]^2 (M × N)) :=
  LinearMap.range (wedgeTwo ∘ₗ TensorProduct.map (LinearMap.inl R M N) (LinearMap.inr R M N))

variable (R M N) in
/-- The *diagonal summand* `⋀²M ⊕ ⋀²N` of `⋀²(M × N)`: the image of `⋀²M × ⋀²N` under
`(x, y) ↦ ⋀²inl x + ⋀²inr y`. It is the sum of the summands `⋀²M` and `⋀²N` of
`prodSquareEquiv` (`mem_prodSquareDiag_iff`), and it is identified with `⋀²M × ⋀²N` by
`prodSquareDiagEquiv`. -/
def prodSquareDiag : Submodule R (⋀[R]^2 (M × N)) :=
  LinearMap.range ((map 2 (LinearMap.inl R M N)).coprod (map 2 (LinearMap.inr R M N)))

private theorem wedgeTwo_map_inl_inr (t : M ⊗[R] N) :
    wedgeTwo (TensorProduct.map (LinearMap.inl R M N) (LinearMap.inr R M N) t) =
      (prodSquareEquiv R M N).symm (0, 0, t) := by
  rw [prodSquareEquiv_symm_apply, map_zero, map_zero, zero_add, zero_add]

private theorem coprod_map_inl_map_inr (x : ⋀[R]^2 M) (y : ⋀[R]^2 N) :
    (map 2 (LinearMap.inl R M N)).coprod (map 2 (LinearMap.inr R M N)) (x, y) =
      (prodSquareEquiv R M N).symm (x, y, 0) := by
  rw [prodSquareEquiv_symm_apply, map_zero, map_zero, add_zero, LinearMap.coprod_apply]

/-- The wedge `(m, 0) ∧ (0, n)` lies in the mixed summand. -/
@[simp]
theorem ιMulti_inl_inr_mem_prodSquareMixed (m : M) (n : N) :
    ιMulti R 2 ![((m, 0) : M × N), (0, n)] ∈ prodSquareMixed R M N :=
  ⟨m ⊗ₜ n, by simp⟩

/-- The image of `x ∈ ⋀²M` lies in the diagonal summand. -/
@[simp]
theorem map_inl_mem_prodSquareDiag (x : ⋀[R]^2 M) :
    map 2 (LinearMap.inl R M N) x ∈ prodSquareDiag R M N :=
  ⟨(x, 0), by simp⟩

/-- The image of `y ∈ ⋀²N` lies in the diagonal summand. -/
@[simp]
theorem map_inr_mem_prodSquareDiag (y : ⋀[R]^2 N) :
    map 2 (LinearMap.inr R M N) y ∈ prodSquareDiag R M N :=
  ⟨(0, y), by simp⟩

/-- The diagonal summand is the sum of the images of `⋀²M` and `⋀²N`. -/
theorem prodSquareDiag_eq_sup : prodSquareDiag R M N =
    LinearMap.range (map 2 (LinearMap.inl R M N)) ⊔ LinearMap.range (map 2 (LinearMap.inr R M N)) :=
  LinearMap.range_coprod _ _

/-- An element of `⋀²(M × N)` lies in the mixed summand exactly when its components in `⋀²M` and
`⋀²N` vanish. -/
theorem mem_prodSquareMixed_iff {x : ⋀[R]^2 (M × N)} :
    x ∈ prodSquareMixed R M N ↔
      map 2 (LinearMap.fst R M N) x = 0 ∧ map 2 (LinearMap.snd R M N) x = 0 := by
  rw [← prodSquareEquiv_apply_fst, ← prodSquareEquiv_apply_snd_fst]
  refine ⟨?_, fun h ↦ ⟨(prodSquareEquiv R M N x).2.2, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    simp [wedgeTwo_map_inl_inr]
  · rw [LinearMap.comp_apply, wedgeTwo_map_inl_inr, LinearEquiv.symm_apply_eq, ← h.1, ← h.2]

/-- An element of `⋀²(M × N)` lies in the diagonal summand exactly when its mixed component in
`M ⊗ N` vanishes. -/
theorem mem_prodSquareDiag_iff {x : ⋀[R]^2 (M × N)} :
    x ∈ prodSquareDiag R M N ↔
      TensorProduct.map (LinearMap.fst R M N) (LinearMap.snd R M N) (antisymmetrizeTwo x) = 0 := by
  rw [← prodSquareEquiv_apply_snd_snd]
  refine ⟨?_, fun h ↦ ⟨((prodSquareEquiv R M N x).1, (prodSquareEquiv R M N x).2.1), ?_⟩⟩
  · rintro ⟨⟨x, y⟩, rfl⟩
    simp
  · rw [coprod_map_inl_map_inr, LinearEquiv.symm_apply_eq, ← h]

/-- **The two-summand decomposition of `⋀²(M × N)`**: the mixed summand and the diagonal summand
`⋀²M ⊕ ⋀²N` are complementary. -/
theorem isCompl_prodSquareMixed_prodSquareDiag :
    IsCompl (prodSquareMixed R M N) (prodSquareDiag R M N) := by
  refine ⟨Submodule.disjoint_def.2 fun x hx hx' ↦ ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun x ↦ ?_⟩
  · rw [mem_prodSquareMixed_iff] at hx
    rw [mem_prodSquareDiag_iff, ← prodSquareEquiv_apply_snd_snd] at hx'
    rw [← prodSquareEquiv_apply_fst, ← prodSquareEquiv_apply_snd_fst] at hx
    rw [← (prodSquareEquiv R M N).map_eq_zero_iff]
    exact Prod.ext hx.1 (Prod.ext hx.2 hx')
  · refine ⟨(prodSquareEquiv R M N).symm (0, 0, (prodSquareEquiv R M N x).2.2),
      (prodSquareEquiv R M N).symm ((prodSquareEquiv R M N x).1, (prodSquareEquiv R M N x).2.1, 0),
      ⟨_, wedgeTwo_map_inl_inr _⟩, ⟨_, coprod_map_inl_map_inr _ _⟩, ?_⟩
    rw [← map_add, LinearEquiv.symm_apply_eq, Prod.mk_add_mk, Prod.mk_add_mk, zero_add, zero_add,
      add_zero]

private theorem injective_wedgeTwo_comp_map_inl_inr :
    Function.Injective
      (wedgeTwo ∘ₗ TensorProduct.map (LinearMap.inl R M N) (LinearMap.inr R M N)) :=
  fun s t h ↦ by simpa [wedgeTwo_map_inl_inr] using h

private theorem injective_coprod_map_inl_map_inr :
    Function.Injective ((map 2 (LinearMap.inl R M N)).coprod (map 2 (LinearMap.inr R M N))) :=
  fun ⟨x, y⟩ ⟨x', y'⟩ h ↦ by
    rw [coprod_map_inl_map_inr, coprod_map_inl_map_inr] at h
    simpa using h

variable (R M N) in
/-- The mixed summand of `⋀²(M × N)` is a copy of `M ⊗ N`, embedded by
`m ⊗ n ↦ (m, 0) ∧ (0, n)`. -/
def prodSquareMixedEquiv : M ⊗[R] N ≃ₗ[R] prodSquareMixed R M N :=
  LinearEquiv.ofInjective _ injective_wedgeTwo_comp_map_inl_inr

/-- The embedding of `M ⊗ N` as the mixed summand is `inl ⊗ inr` followed by the wedge product. -/
theorem coe_prodSquareMixedEquiv_apply (t : M ⊗[R] N) :
    (prodSquareMixedEquiv R M N t : ⋀[R]^2 (M × N)) =
      wedgeTwo (TensorProduct.map (LinearMap.inl R M N) (LinearMap.inr R M N) t) :=
  (LinearEquiv.ofInjective_apply (h := injective_wedgeTwo_comp_map_inl_inr) _ t).trans
    (LinearMap.comp_apply _ _ t)

/-- The embedding of `M ⊗ N` as the mixed summand sends `m ⊗ n` to `(m, 0) ∧ (0, n)`, the factor
from `M` first. -/
@[simp]
theorem coe_prodSquareMixedEquiv_tmul (m : M) (n : N) :
    (prodSquareMixedEquiv R M N (m ⊗ₜ n) : ⋀[R]^2 (M × N)) =
      ιMulti R 2 ![((m, 0) : M × N), (0, n)] := by
  simp [coe_prodSquareMixedEquiv_apply]

/-- The inverse of the embedding of `M ⊗ N` as the mixed summand is the mixed component of
`prodSquareEquiv`. -/
theorem prodSquareMixedEquiv_symm_apply (x : prodSquareMixed R M N) :
    (prodSquareMixedEquiv R M N).symm x = (prodSquareEquiv R M N x).2.2 := by
  obtain ⟨h₁, h₂⟩ := mem_prodSquareMixed_iff.1 x.property
  rw [LinearEquiv.symm_apply_eq, Subtype.ext_iff, coe_prodSquareMixedEquiv_apply,
    wedgeTwo_map_inl_inr, LinearEquiv.eq_symm_apply]
  exact Prod.ext ((prodSquareEquiv_apply_fst _).trans h₁)
    (Prod.ext ((prodSquareEquiv_apply_snd_fst _).trans h₂) rfl)

/-- An element of `⋀²(M × N)` lies in the mixed summand exactly when it is the image of some
`t : M ⊗ N`. -/
theorem mem_prodSquareMixed_iff_exists {x : ⋀[R]^2 (M × N)} :
    x ∈ prodSquareMixed R M N ↔ ∃ t, (prodSquareMixedEquiv R M N t : ⋀[R]^2 (M × N)) = x := by
  simp only [coe_prodSquareMixedEquiv_apply]
  simp only [prodSquareMixed, LinearMap.mem_range, LinearMap.comp_apply]

variable (R M N) in
/-- The diagonal summand of `⋀²(M × N)` is a copy of `⋀²M × ⋀²N`, embedded by
`(x, y) ↦ ⋀²inl x + ⋀²inr y`. -/
def prodSquareDiagEquiv : (⋀[R]^2 M × ⋀[R]^2 N) ≃ₗ[R] prodSquareDiag R M N :=
  LinearEquiv.ofInjective _ injective_coprod_map_inl_map_inr

/-- The embedding of `⋀²M × ⋀²N` as the diagonal summand sends `(x, y)` to `⋀²inl x + ⋀²inr y`. -/
@[simp]
theorem coe_prodSquareDiagEquiv_apply (x : ⋀[R]^2 M × ⋀[R]^2 N) :
    (prodSquareDiagEquiv R M N x : ⋀[R]^2 (M × N)) =
      map 2 (LinearMap.inl R M N) x.1 + map 2 (LinearMap.inr R M N) x.2 :=
  (LinearEquiv.ofInjective_apply (h := injective_coprod_map_inl_map_inr) _ x).trans
    (LinearMap.coprod_apply _ _ x)

/-- The inverse of the embedding of `⋀²M × ⋀²N` as the diagonal summand consists of the components
of `prodSquareEquiv` in `⋀²M` and `⋀²N`. -/
theorem prodSquareDiagEquiv_symm_apply (x : prodSquareDiag R M N) :
    (prodSquareDiagEquiv R M N).symm x =
      ((prodSquareEquiv R M N x).1, (prodSquareEquiv R M N x).2.1) := by
  have h := mem_prodSquareDiag_iff.1 x.property
  rw [LinearEquiv.symm_apply_eq, Subtype.ext_iff, coe_prodSquareDiagEquiv_apply,
    ← LinearMap.coprod_apply, coprod_map_inl_map_inr, LinearEquiv.eq_symm_apply]
  exact Prod.ext rfl (Prod.ext rfl ((prodSquareEquiv_apply_snd_snd _).trans h))

/-- An element of `⋀²(M × N)` lies in the diagonal summand exactly when it is
`⋀²inl a + ⋀²inr b` for some `a : ⋀²M` and `b : ⋀²N`. -/
theorem mem_prodSquareDiag_iff_exists {x : ⋀[R]^2 (M × N)} :
    x ∈ prodSquareDiag R M N ↔
      ∃ a b, map 2 (LinearMap.inl R M N) a + map 2 (LinearMap.inr R M N) b = x := by
  simp only [prodSquareDiag, LinearMap.mem_range, Prod.exists, LinearMap.coprod_apply]

section map

variable {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- **Naturality of the mixed summand**: for linear maps `f : M → M'` and `g : N → N'`,
`⋀²(f × g)` acts on the mixed summand as `f ⊗ g` on `M ⊗ N`. -/
theorem map_prodMap_prodSquareMixedEquiv (f : M →ₗ[R] M') (g : N →ₗ[R] N') (t : M ⊗[R] N) :
    map 2 (f.prodMap g) (prodSquareMixedEquiv R M N t) =
      prodSquareMixedEquiv R M' N' (TensorProduct.map f g t) := by
  induction t using TensorProduct.inductionOn with
  | tmul m n => simp [Matrix.comp_vec2]
  | add s t hs ht => simp only [map_add, Submodule.coe_add, hs, ht]

/-- **Naturality of the diagonal summand**: for linear maps `f : M → M'` and `g : N → N'`,
`⋀²(f × g)` acts on the diagonal summand as `⋀²f × ⋀²g` on `⋀²M × ⋀²N`. -/
theorem map_prodMap_prodSquareDiagEquiv (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    (x : ⋀[R]^2 M × ⋀[R]^2 N) :
    map 2 (f.prodMap g) (prodSquareDiagEquiv R M N x) =
      prodSquareDiagEquiv R M' N' (map 2 f x.1, map 2 g x.2) := by
  simp only [coe_prodSquareDiagEquiv_apply, map_add, ← LinearMap.comp_apply, ← map_comp,
    LinearMap.prodMap_comp_inl, LinearMap.prodMap_comp_inr]

end map

end Summands

end TauCeti.exteriorPower
