/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.LinearAlgebra.Dual.Pi

/-!
# Perfect pairings of products

Multiplication pairs a commutative semiring `R` perfectly with itself, and the orthogonal sum of
two perfect pairings `p : M × N → R` and `q : M' × N' → R`,

```text
⟨(x, x'), (y, y')⟩ = p x y + q x' y',
```

is a perfect pairing of `M × M'` with `N × N'`. Curried, the sum is the product of the two
identifications `M ≃ Dual R N` and `M' ≃ Dual R N'` followed by the identification
`Module.dualProdDualEquivDual` of a product of duals with the dual of the product. Likewise the
orthogonal sum `⟨x, y⟩ = ∑ k, p k (x k) (y k)` of a finite family of perfect pairings
`p k : M k × N k → R` is a perfect pairing of `∀ k, M k` with `∀ k, N k`.

## Main declarations

* `LinearMap.IsPerfPair.mul`: multiplication is a perfect pairing of `R` with itself.
* `LinearMap.compl₁₂_fst_add_compl₁₂_snd_eq_dualProdDualEquivDual_comp_prodMap`: the curried
  orthogonal sum is the product of the two pairings followed by `Module.dualProdDualEquivDual`.
* `LinearMap.flip_compl₁₂_fst_add_compl₁₂_snd`: flipping the orthogonal sum flips each summand.
* `LinearMap.IsPerfPair.compl₁₂_fst_add_compl₁₂_snd`: the orthogonal sum of two perfect pairings
  is a perfect pairing.
* `LinearMap.IsPerfPair.sum_compl₁₂_proj`: the orthogonal sum of a finite family of perfect
  pairings is a perfect pairing.
* `LinearMap.sum_compl₁₂_proj_apply_single_left`, `LinearMap.sum_compl₁₂_proj_apply_single_right`:
  the orthogonal sum pairs a vector of one factor through the pairing of that factor.
-/

public section

open Function Module

namespace LinearMap

variable {R M N M' N' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']

/-- Multiplication is a perfect pairing of a commutative semiring with itself. -/
instance IsPerfPair.mul : (LinearMap.mul R R).IsPerfPair := by
  have h : Bijective (LinearMap.mul R R) :=
    ⟨fun a b h => by simpa using LinearMap.congr_fun h 1, fun f => ⟨f 1, by ext; simp⟩⟩
  exact ⟨h, by rwa [flip_mul]⟩

/-- Curried, the orthogonal sum of two pairings is their product followed by the identification of
a product of duals with the dual of the product. -/
theorem compl₁₂_fst_add_compl₁₂_snd_eq_dualProdDualEquivDual_comp_prodMap
    (p : M →ₗ[R] N →ₗ[R] R) (q : M' →ₗ[R] N' →ₗ[R] R) :
    p.compl₁₂ (fst R M M') (fst R N N') + q.compl₁₂ (snd R M M') (snd R N N') =
      (dualProdDualEquivDual R N N').toLinearMap ∘ₗ p.prodMap q := by
  ext <;> simp

/-- Flipping the orthogonal sum of two pairings flips each summand. -/
theorem flip_compl₁₂_fst_add_compl₁₂_snd (p : M →ₗ[R] N →ₗ[R] R) (q : M' →ₗ[R] N' →ₗ[R] R) :
    (p.compl₁₂ (fst R M M') (fst R N N') + q.compl₁₂ (snd R M M') (snd R N N')).flip =
      p.flip.compl₁₂ (fst R N N') (fst R M M') + q.flip.compl₁₂ (snd R N N') (snd R M M') := by
  ext <;> simp

/-- The orthogonal sum of two perfect pairings is a perfect pairing of the products. -/
instance IsPerfPair.compl₁₂_fst_add_compl₁₂_snd (p : M →ₗ[R] N →ₗ[R] R)
    (q : M' →ₗ[R] N' →ₗ[R] R) [p.IsPerfPair] [q.IsPerfPair] :
    (p.compl₁₂ (fst R M M') (fst R N N') + q.compl₁₂ (snd R M M') (snd R N N')).IsPerfPair := by
  refine ⟨?_, ?_⟩
  · rw [compl₁₂_fst_add_compl₁₂_snd_eq_dualProdDualEquivDual_comp_prodMap, coe_comp, coe_prodMap]
    exact (LinearEquiv.bijective _).comp
      ((IsPerfPair.bijective_left p).prodMap (IsPerfPair.bijective_left q))
  · rw [flip_compl₁₂_fst_add_compl₁₂_snd,
      compl₁₂_fst_add_compl₁₂_snd_eq_dualProdDualEquivDual_comp_prodMap, coe_comp, coe_prodMap]
    exact (LinearEquiv.bijective _).comp
      ((IsPerfPair.bijective_right p).prodMap (IsPerfPair.bijective_right q))

section Pi

variable {κ : Type*} [Fintype κ] {Mₖ Nₖ : κ → Type*} [∀ k, AddCommMonoid (Mₖ k)]
  [∀ k, Module R (Mₖ k)] [∀ k, AddCommMonoid (Nₖ k)] [∀ k, Module R (Nₖ k)]

/-- The orthogonal sum `⟨x, y⟩ = ∑ k, p k (x k) (y k)` of a finite family of perfect pairings is a
perfect pairing of the products. -/
instance IsPerfPair.sum_compl₁₂_proj (p : ∀ k, Mₖ k →ₗ[R] Nₖ k →ₗ[R] R)
    [∀ k, (p k).IsPerfPair] :
    (∑ k, (p k).compl₁₂ (proj k) (proj k)).IsPerfPair where
  bijective_left :=
    TauCeti.bijective_of_sum_component_dualPairings (.refl _) (.refl R _)
      (fun k ↦ .ofBijective _ (IsPerfPair.bijective_left (p k))) _ fun x y ↦ by simp
  bijective_right :=
    TauCeti.bijective_of_sum_component_dualPairings (.refl _) (.refl R _)
      (fun k ↦ .ofBijective _ (IsPerfPair.bijective_right (p k))) _ fun x y ↦ by simp

/-- The orthogonal sum of a finite family of pairings pairs a vector of one factor through the
pairing of that factor. -/
@[simp↓]
theorem sum_compl₁₂_proj_apply_single_left [DecidableEq κ] (p : ∀ k, Mₖ k →ₗ[R] Nₖ k →ₗ[R] R)
    (k : κ) (x : Mₖ k) (y : ∀ k, Nₖ k) :
    (∑ m, (p m).compl₁₂ (proj m) (proj m)) (Pi.single k x) y = p k x (y k) := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply,
    Fintype.sum_eq_single k fun l hl ↦ by simp [Pi.single_eq_of_ne hl]]
  simp

/-- The orthogonal sum of a finite family of pairings pairs a vector of one factor of the second
product through the pairing of that factor. -/
@[simp↓]
theorem sum_compl₁₂_proj_apply_single_right [DecidableEq κ] (p : ∀ k, Mₖ k →ₗ[R] Nₖ k →ₗ[R] R)
    (x : ∀ k, Mₖ k) (k : κ) (y : Nₖ k) :
    (∑ m, (p m).compl₁₂ (proj m) (proj m)) x (Pi.single k y) = p k (x k) y := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply,
    Fintype.sum_eq_single k fun l hl ↦ by simp [Pi.single_eq_of_ne hl]]
  simp

end Pi

end LinearMap
