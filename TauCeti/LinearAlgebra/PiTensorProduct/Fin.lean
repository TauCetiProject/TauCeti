/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Prepending and appending on `Fin`-indexed tensor products

Prepending an initial factor `M 0` to a tensor product of `n` modules indexed by `Fin n` gives the
tensor product indexed by `Fin (n + 1)` along `Fin.cons` and `Fin.tail`:

```text
M 0 ⊗ (⨂ᵢ M (i.succ)) ≃ ⨂ᵢ Mᵢ,     x ⊗ₜ (⨂ₜ mᵢ) ↦ ⨂ₜ (Fin.cons x m)ᵢ.
```

This is the `Fin`-indexed counterpart of `PiTensorProduct.optionEquiv`, oriented to match
`Fin.consEquiv` and `Fin.consLinearEquiv` and built directly from `MultilinearMap.curryLeft` and
`LinearMap.uncurryLeft` without auxiliary index reindexings or decidable-equality assumptions. It
supplies the inductive step for tensor products indexed by ordered lists.

Symmetrically, `PiTensorProduct.finSnocEquiv` appends a final factor `M (Fin.last n)` along
`Fin.snoc` and `Fin.init`, `(⨂ᵢ M i.castSucc) ⊗ M (Fin.last n) ≃ ⨂ᵢ Mᵢ`, with curried bilinear map
`PiTensorProduct.finSnoc` sending `x` and `⨂ₜ mᵢ` to `⨂ₜ (Fin.snoc m x)ᵢ`.

## Main definitions

* `PiTensorProduct.finConsEquiv`: prepending a factor at `0` to a tensor product indexed by `Fin n`
  to obtain one indexed by `Fin (n + 1)`.
* `PiTensorProduct.finSnocEquiv`, `PiTensorProduct.finSnoc`: appending a factor at `Fin.last n` to
  a tensor product indexed by `Fin n` to obtain one indexed by `Fin (n + 1)`.

## Main results

* `PiTensorProduct.finConsEquiv_tmul` and `PiTensorProduct.finConsEquiv_symm_tprod`: the formula on
  pure tensors in both directions.
* `PiTensorProduct.finSnocEquiv_tmul`, `PiTensorProduct.finSnocEquiv_symm_tprod`,
  `PiTensorProduct.finSnoc_apply`, `PiTensorProduct.finSnoc_tprod`,
  `PiTensorProduct.map_finSnoc`, and `PiTensorProduct.map_finSnocEquiv`: pure-tensor formulas
  and naturality for appending at `Fin.last n`.

## Provenance

The `PiTensorProduct.finSnocEquiv`/`PiTensorProduct.finSnoc` append API (and its lemmas) is
adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/Lib/General/LinearAlgebra/TensorChains.lean` (`New.TensorChain` and its
API), rebuilt on Mathlib's `PiTensorProduct` and generalized to modules over an arbitrary
commutative semiring `R`.
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

universe u v

variable (R : Type u) [CommSemiring R] {n : ℕ}

/-- Prepending an initial factor `M 0` to the tensor product of the remaining factors `M i.succ`
gives the tensor product indexed by `Fin (n + 1)`. -/
noncomputable def finConsEquiv (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    M 0 ⊗[R] (⨂[R] i : Fin n, M i.succ) ≃ₗ[R] (⨂[R] i, M i) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift <| lift.toLinearMap.comp (tprod R (s := M)).curryLeft)
    (lift <| LinearMap.uncurryLeft
      { toFun x := (TensorProduct.mk R (M 0) (⨂[R] i : Fin n, M i.succ) x).compMultilinearMap
          (tprod R)
        map_add' x y := by ext; simp
        map_smul' r x := by ext; simp })
    (PiTensorProduct.ext <| MultilinearMap.ext fun m ↦ by
      simp)
    (TensorProduct.ext <| LinearMap.ext fun x ↦ PiTensorProduct.ext <| MultilinearMap.ext fun m ↦ by
      simp)

/-- Prepending a factor at `0` to a pure tensor indexed by `Fin n`. -/
@[simp]
theorem finConsEquiv_tmul (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (x : M 0) (m : ∀ i : Fin n, M i.succ) :
    finConsEquiv R M (x ⊗ₜ[R] tprod R m) = tprod R (Fin.cons x m) := by
  simp [finConsEquiv]

/-- Splitting off the initial factor of a pure tensor indexed by `Fin (n + 1)`. -/
@[simp]
theorem finConsEquiv_symm_tprod (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (m : ∀ i, M i) :
    (finConsEquiv R M).symm (tprod R m) = m 0 ⊗ₜ[R] tprod R (Fin.tail m) :=
  lift.tprod _

/-- Appending a final factor `M (Fin.last n)` to the tensor product of the preceding factors
`M i.castSucc` gives the tensor product indexed by `Fin (n + 1)`. -/
noncomputable def finSnocEquiv (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    (⨂[R] i : Fin n, M i.castSucc) ⊗[R] M (Fin.last n) ≃ₗ[R] (⨂[R] i, M i) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift <| lift (tprod R (s := M)).curryRight)
    (lift <| MultilinearMap.uncurryRight
      ((TensorProduct.mk R (⨂[R] i : Fin n, M i.castSucc) (M (Fin.last n))).compMultilinearMap
        (tprod R)))
    (PiTensorProduct.ext <| MultilinearMap.ext fun m ↦ by
      simp)
    (TensorProduct.ext <| PiTensorProduct.ext <| MultilinearMap.ext fun m ↦ LinearMap.ext fun x ↦ by
      simp)

/-- Appending a factor at `Fin.last n` to a pure tensor indexed by `Fin n`. -/
@[simp]
theorem finSnocEquiv_tmul (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (m : ∀ i : Fin n, M i.castSucc) (x : M (Fin.last n)) :
    finSnocEquiv R M (tprod R m ⊗ₜ[R] x) = tprod R (Fin.snoc m x) := by
  simp [finSnocEquiv]

/-- Splitting off the final factor of a pure tensor indexed by `Fin (n + 1)`. -/
@[simp]
theorem finSnocEquiv_symm_tprod (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (m : ∀ i, M i) :
    (finSnocEquiv R M).symm (tprod R m) = tprod R (Fin.init m) ⊗ₜ[R] m (Fin.last n) := by
  rw [finSnocEquiv, LinearEquiv.symm_ofLinearMap]
  simp

/-- Appending a final factor `M (Fin.last n)` to the tensor product of `M i.castSucc` (`i : Fin n`),
as a curried bilinear map. -/
noncomputable def finSnoc (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    M (Fin.last n) →ₗ[R] (⨂[R] i : Fin n, M i.castSucc) →ₗ[R] (⨂[R] i, M i) :=
  ((TensorProduct.mk R (⨂[R] i : Fin n, M i.castSucc) (M (Fin.last n))).compr₂
    (finSnocEquiv R M).toLinearMap).flip

/-- `finSnoc R M x z` is `finSnocEquiv R M (z ⊗ₜ[R] x)`. -/
theorem finSnoc_apply (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (x : M (Fin.last n))
    (z : ⨂[R] i : Fin n, M i.castSucc) :
    finSnoc R M x z = finSnocEquiv R M (z ⊗ₜ[R] x) := by
  simp only [finSnoc, LinearMap.flip_apply, LinearMap.compr₂_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_toLinearMap]

/-- Appending a factor at `Fin.last n` to a pure tensor indexed by `Fin n`. -/
@[simp]
theorem finSnoc_tprod (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (x : M (Fin.last n))
    (m : ∀ i : Fin n, M i.castSucc) :
    finSnoc R M x (tprod R m) = tprod R (Fin.snoc m x) := by
  rw [finSnoc_apply, finSnocEquiv_tmul]

/-- `PiTensorProduct.map` commutes with `finSnoc`. -/
@[simp]
theorem map_finSnoc {M : Fin (n + 1) → Type v} {N : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : Fin (n + 1), M i →ₗ[R] N i) (x : M (Fin.last n))
    (z : ⨂[R] i : Fin n, M i.castSucc) :
    map f (finSnoc R M x z) =
      finSnoc R N (f (Fin.last n) x) (map (fun i : Fin n ↦ f i.castSucc) z) := by
  have h : map f ∘ₗ finSnoc R M x =
      finSnoc R N (f (Fin.last n) x) ∘ₗ map (fun i : Fin n ↦ f i.castSucc) := by
    apply PiTensorProduct.ext
    ext m
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, finSnoc_tprod, map_tprod]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
  exact LinearMap.congr_fun h z

/-- `PiTensorProduct.map` commutes with `finSnocEquiv`. -/
@[simp]
theorem map_finSnocEquiv {M : Fin (n + 1) → Type v} {N : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : Fin (n + 1), M i →ₗ[R] N i)
    (z : (⨂[R] i : Fin n, M i.castSucc) ⊗[R] M (Fin.last n)) :
    map f (finSnocEquiv R M z) =
      finSnocEquiv R N
        (TensorProduct.map (map fun i : Fin n ↦ f i.castSucc) (f (Fin.last n)) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul y x =>
    simpa only [← finSnoc_apply, TensorProduct.map_tmul] using map_finSnoc R f x y
  | add x y hx hy => simp only [map_add, hx, hy]

end PiTensorProduct
