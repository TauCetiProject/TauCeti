/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.Algebra.Exact.Basic

import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Right exactness for a two-piece Čech sequence

Let `B₁` and `B₂` be algebras over a commutative ring `R`, and let `r₁ : B₁ → C` and `r₂ : B₂ → C`
be `R`-linear maps. If `R → B₁ × B₂ → C → 0` is exact, where the second map is
`(u, v) ↦ r₂ v - r₁ u`, then so is

```text
M → (B₁ ⊗ M) × (B₂ ⊗ M) → C ⊗ M → 0
```

for every `R`-module `M`. This is `rTensor_exact` transported along `TensorProduct.lid` and
`TensorProduct.prodLeft`. It applies to the sections of a module on a cover with two pieces.

## Main results

* `TensorProduct.exact_prod_mk_one_sub_rTensor`: exactness at `(B₁ ⊗ M) × (B₂ ⊗ M)`, if
  `R → B₁ × B₂ → C → 0` is exact.
* `TensorProduct.sub_rTensor_surjective`: surjectivity of the second map, if `B₁ × B₂ → C` is
  surjective.
* `TensorProduct.lTensor_comp_sub_rTensor`: the second map is natural in `M`.

## References

* [N. Bourbaki, *Algebra, Chapter 2*], §3.6, for the right exactness of the tensor product.
-/

public section

open LinearMap

namespace TensorProduct

section Semiring

variable {R : Type*} (B₁ B₂ M : Type*) [CommSemiring R] [Semiring B₁] [Algebra R B₁]
  [Semiring B₂] [Algebra R B₂] [AddCommMonoid M] [Module R M]

/-- The map `m ↦ (1 ⊗ m, 1 ⊗ m)` is the structure map `R → B₁ × B₂` tensored with `M`, up to the
identifications `R ⊗ M ≃ M` and `(B₁ × B₂) ⊗ M ≃ (B₁ ⊗ M) × (B₂ ⊗ M)`. -/
theorem prod_mk_one_comp_lid :
    ((mk R B₁ M 1).prod (mk R B₂ M 1)) ∘ₗ (TensorProduct.lid R M).toLinearMap =
      (prodLeft R R B₁ B₂ M).toLinearMap ∘ₗ (Algebra.linearMap R (B₁ × B₂)).rTensor M := by
  refine TensorProduct.ext' fun a m ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, rTensor_tmul,
    Algebra.linearMap_apply, Prod.algebraMap_apply, prodLeft_tmul]
  simp [Algebra.algebraMap_eq_smul_one, smul_tmul']

end Semiring

section Ring

variable {R B₁ B₂ C : Type*} [CommRing R]

section Module

variable [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂] [AddCommGroup C]
  [Module R C] {r₁ : B₁ →ₗ[R] C} {r₂ : B₂ →ₗ[R] C} {d : B₁ × B₂ →ₗ[R] C}

/-- If `d (u, v) = r₂ v - r₁ u`, then `d` tensored with `M` is the difference of `r₂` and `r₁`
tensored with `M`, up to the identification `(B₁ × B₂) ⊗ M ≃ (B₁ ⊗ M) × (B₂ ⊗ M)`. -/
theorem sub_rTensor_comp_prodLeft (M : Type*) [AddCommMonoid M] [Module R M]
    (hd : ∀ u v, d (u, v) = r₂ v - r₁ u) :
    (r₂.rTensor M ∘ₗ snd R _ _ - r₁.rTensor M ∘ₗ fst R _ _) ∘ₗ
      (prodLeft R R B₁ B₂ M).toLinearMap = d.rTensor M := by
  refine TensorProduct.ext' ?_
  rintro ⟨u, v⟩ m
  simp [hd, sub_tmul]

/-- If `(u, v) ↦ r₂ v - r₁ u` is a surjective map `B₁ × B₂ → C`, then the difference of `r₂` and
`r₁` tensored with `M` is a surjective map `(B₁ ⊗ M) × (B₂ ⊗ M) → C ⊗ M`. -/
theorem sub_rTensor_surjective (M : Type*) [AddCommMonoid M] [Module R M]
    (hd : ∀ u v, d (u, v) = r₂ v - r₁ u) (hs : Function.Surjective d) :
    Function.Surjective (r₂.rTensor M ∘ₗ snd R (B₁ ⊗[R] M) (B₂ ⊗[R] M) -
      r₁.rTensor M ∘ₗ fst R (B₁ ⊗[R] M) (B₂ ⊗[R] M)) := by
  apply Function.Surjective.of_comp (g := prodLeft R R B₁ B₂ M)
  rw [← LinearEquiv.coe_toLinearMap, ← LinearMap.coe_comp, sub_rTensor_comp_prodLeft M hd]
  exact rTensor_surjective M hs

/-- The difference of `r₂` and `r₁` tensored with a module is natural in the module. -/
theorem lTensor_comp_sub_rTensor {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] (r₁ : B₁ →ₗ[R] C) (r₂ : B₂ →ₗ[R] C) (ψ : M →ₗ[R] N) :
    ψ.lTensor C ∘ₗ (r₂.rTensor M ∘ₗ snd R _ _ - r₁.rTensor M ∘ₗ fst R _ _) =
      (r₂.rTensor N ∘ₗ snd R _ _ - r₁.rTensor N ∘ₗ fst R _ _) ∘ₗ
        (ψ.lTensor B₁).prodMap (ψ.lTensor B₂) := by
  refine LinearMap.ext fun z ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, prodMap_apply, fst_apply,
    snd_apply]
  simp only [← LinearMap.comp_apply, lTensor_comp_rTensor, rTensor_comp_lTensor]

end Module

/-- If `R → B₁ × B₂ → C → 0` is exact, where `R → B₁ × B₂` is the structure map and the second map
is `(u, v) ↦ r₂ v - r₁ u`, then `M → (B₁ ⊗ M) × (B₂ ⊗ M) → C ⊗ M` is exact for every module `M`. -/
theorem exact_prod_mk_one_sub_rTensor [Ring B₁] [Algebra R B₁] [Ring B₂] [Algebra R B₂]
    [AddCommGroup C] [Module R C] {r₁ : B₁ →ₗ[R] C} {r₂ : B₂ →ₗ[R] C} {d : B₁ × B₂ →ₗ[R] C}
    (M : Type*) [AddCommGroup M] [Module R M] (hd : ∀ u v, d (u, v) = r₂ v - r₁ u)
    (h : Function.Exact (algebraMap R (B₁ × B₂)) d) (hs : Function.Surjective d) :
    Function.Exact ((mk R B₁ M 1).prod (mk R B₂ M 1))
      (r₂.rTensor M ∘ₗ snd R (B₁ ⊗[R] M) (B₂ ⊗[R] M) -
        r₁.rTensor M ∘ₗ fst R (B₁ ⊗[R] M) (B₂ ⊗[R] M)) := by
  apply Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := TensorProduct.lid R M) (e₂ := prodLeft R R B₁ B₂ M)
    (e₃ := LinearEquiv.refl R (C ⊗[R] M)) (prod_mk_one_comp_lid B₁ B₂ M)
    (by simpa using sub_rTensor_comp_prodLeft M hd)
  exact rTensor_exact M (f := Algebra.linearMap R (B₁ × B₂)) h hs

end Ring

end TensorProduct
