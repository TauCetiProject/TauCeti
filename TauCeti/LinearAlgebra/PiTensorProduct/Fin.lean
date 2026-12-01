/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Prepending, appending, and pair-flattening on `Fin`-indexed tensor products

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
`PiTensorProduct.finSnoc` sending `x` and `⨂ₜ mᵢ` to `⨂ₜ (Fin.snoc m x)ᵢ`. Iterating two appends
at a time gives the linear pair-flattening map
`TauCeti.PiTensorProduct.ofPairsMap : (⨂ᵢ (S (2 * i) ⊗ S (2 * i + 1))) →ₗ ⨂ₖ S k` and its
evaluation `TauCeti.PiTensorProduct.ofPairs` on pure tensors of pairs.

## Main definitions

* `PiTensorProduct.finConsEquiv`: prepending a factor at `0` to a tensor product indexed by `Fin n`
  to obtain one indexed by `Fin (n + 1)`.
* `PiTensorProduct.finSnocEquiv`, `PiTensorProduct.finSnoc`: appending a factor at `Fin.last n` to
  a tensor product indexed by `Fin n` to obtain one indexed by `Fin (n + 1)`.
* `TauCeti.PiTensorProduct.ofPairsMap`, `TauCeti.PiTensorProduct.ofPairs`: flattening a `Fin p`-
  indexed tensor product of adjacent pairs `S (2 * i) ⊗[R] S (2 * i + 1)` into
  `⨂[R] k : Fin (2 * p), S k`.

## Main results

* `PiTensorProduct.finConsEquiv_tmul` and `PiTensorProduct.finConsEquiv_symm_tprod`: the formula on
  pure tensors in both directions.
* `PiTensorProduct.finSnocEquiv_tmul`, `PiTensorProduct.finSnocEquiv_symm_tprod`,
  `PiTensorProduct.finSnoc_apply`, `PiTensorProduct.finSnoc_tprod`, and
  `PiTensorProduct.map_finSnoc`: pure-tensor formulas and naturality for appending at `Fin.last n`.
* `TauCeti.PiTensorProduct.ofPairsMap_tprod_tmul`, `TauCeti.PiTensorProduct.map_comp_ofPairsMap`,
  `TauCeti.PiTensorProduct.map_ofPairsMap_apply`, `TauCeti.PiTensorProduct.ofPairs_zero`,
  `TauCeti.PiTensorProduct.ofPairs_succ`, `TauCeti.PiTensorProduct.ofPairs_tmul`, and
  `TauCeti.PiTensorProduct.map_ofPairs`: evaluation and naturality of pair flattening.

## Provenance

The `PiTensorProduct.finSnocEquiv`/`PiTensorProduct.finSnoc` append API and the
`TauCeti.PiTensorProduct.{finSnocPair,ofPairsMap,ofPairs}` pair-flattening API (and their lemmas)
are adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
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

end PiTensorProduct

namespace TauCeti.PiTensorProduct

open _root_.PiTensorProduct

section OfPairs

variable {R : Type*} [CommSemiring R] {S : ℕ → Type*} [∀ j, AddCommMonoid (S j)]
  [∀ j, Module R (S j)] {S' : ℕ → Type*} [∀ j, AddCommMonoid (S' j)] [∀ j, Module R (S' j)]

/-- Appending a pair `τ : S (2 * p) ⊗[R] S (2 * p + 1)` to a tensor in
`⨂[R] k : Fin (2 * p), S k`. -/
noncomputable def finSnocPair (R : Type*) [CommSemiring R] (S : ℕ → Type*)
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)] (p : ℕ) :
    S (2 * p) ⊗[R] S (2 * p + 1) →ₗ[R]
      (⨂[R] k : Fin (2 * p), S k) →ₗ[R] ⨂[R] k : Fin (2 * (p + 1)), S k :=
  -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
  TensorProduct.lift
    ((LinearMap.llcomp R (⨂[R] k : Fin (2 * p), S k) (⨂[R] k : Fin (2 * p + 1), S k)
        (⨂[R] k : Fin (2 * p + 1 + 1), S k)).compl₁₂
      (finSnoc R (fun k : Fin (2 * p + 1 + 1) ↦ S k))
      (finSnoc R (fun k : Fin (2 * p + 1) ↦ S k))).flip

/-- Appending a pure pair `s ⊗ₜ s'` is the composite of two `finSnoc` appends. -/
@[simp]
theorem finSnocPair_tmul (p : ℕ) (s : S (2 * p)) (s' : S (2 * p + 1)) :
    finSnocPair R S p (s ⊗ₜ[R] s') =
      -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
      finSnoc R (fun k : Fin (2 * p + 1 + 1) ↦ S k) s' ∘ₗ
        finSnoc R (fun k : Fin (2 * p + 1) ↦ S k) s := by
  ext z
  simp [finSnocPair]

/-- `PiTensorProduct.map` commutes with `finSnocPair`. -/
@[simp]
theorem map_finSnocPair (t : ∀ j : ℕ, S j →ₗ[R] S' j) (p : ℕ)
    (τ : S (2 * p) ⊗[R] S (2 * p + 1)) (z : ⨂[R] k : Fin (2 * p), S k) :
    map (fun k : Fin (2 * (p + 1)) ↦ t k) (finSnocPair R S p τ z) =
      finSnocPair R S' p (TensorProduct.map (t (2 * p)) (t (2 * p + 1)) τ)
        (map (fun k : Fin (2 * p) ↦ t k) z) := by
  induction τ with
  | tmul s s' =>
    -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
    simp only [TensorProduct.map_tmul, finSnocPair_tmul, LinearMap.comp_apply]
    calc
      map (fun k : Fin (2 * p + 1 + 1) ↦ t k)
          (finSnoc R (fun k : Fin (2 * p + 1 + 1) ↦ S k) s'
            (finSnoc R (fun k : Fin (2 * p + 1) ↦ S k) s z))
        = finSnoc R (fun k : Fin (2 * p + 1 + 1) ↦ S' k) (t (2 * p + 1) s')
            (map (fun k : Fin (2 * p + 1) ↦ t k)
              (finSnoc R (fun k : Fin (2 * p + 1) ↦ S k) s z)) := by
          simpa only [Fin.val_last, Fin.val_castSucc] using
            map_finSnoc R (fun k : Fin (2 * p + 1 + 1) ↦ t k) s'
              (finSnoc R (fun k : Fin (2 * p + 1) ↦ S k) s z)
      _ = finSnoc R (fun k : Fin (2 * p + 1 + 1) ↦ S' k) (t (2 * p + 1) s')
            (finSnoc R (fun k : Fin (2 * p + 1) ↦ S' k) (t (2 * p) s)
              (map (fun k : Fin (2 * p) ↦ t k) z)) := by
          congr 1
          simpa only [Fin.val_last, Fin.val_castSucc] using
            map_finSnoc R (fun k : Fin (2 * p + 1) ↦ t k) s z
  | add τ₁ τ₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- The linear map flattening a `Fin p`-indexed tensor product of adjacent pairs
`S (2 * i) ⊗[R] S (2 * i + 1)` into `⨂[R] k : Fin (2 * p), S k`. -/
noncomputable def ofPairsMap (R : Type*) [CommSemiring R] (S : ℕ → Type*)
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)] :
    ∀ p : ℕ, (⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))) →ₗ[R] ⨂[R] k : Fin (2 * p), S k
  | 0 =>
    -- `2 * 0` is definitionally `0`.
    ((isEmptyEquiv (Fin 0) (R := R) (s := fun i : Fin 0 ↦ S (2 * i) ⊗[R] S (2 * i + 1))).trans
      (isEmptyEquiv (Fin 0) (R := R) (s := fun k : Fin 0 ↦ S k)).symm).toLinearMap
  | p + 1 =>
    (TensorProduct.lift ((finSnocPair R S p).flip.compl₁₂ (ofPairsMap R S p) LinearMap.id)).comp
      (finSnocEquiv R (fun i : Fin (p + 1) ↦ S (2 * i) ⊗[R] S (2 * i + 1))).symm.toLinearMap

/-- At `p = 0`, `ofPairsMap` transfers along `PiTensorProduct.isEmptyEquiv (Fin 0)`. -/
theorem ofPairsMap_zero :
    ofPairsMap R S 0 =
      ((isEmptyEquiv (Fin 0) (R := R)
          (s := fun i : Fin 0 ↦ S (2 * i) ⊗[R] S (2 * i + 1))).trans
        (isEmptyEquiv (Fin 0) (R := R) (s := fun k : Fin 0 ↦ S k)).symm).toLinearMap := by
  simp [ofPairsMap]

/-- At `p = 0`, `ofPairsMap` sends any empty pure tensor to `tprod R isEmptyElim`. -/
@[simp]
theorem ofPairsMap_zero_tprod (τ : ∀ i : Fin 0, S (2 * i) ⊗[R] S (2 * i + 1)) :
    ofPairsMap R S 0 (tprod R τ) = tprod R (isEmptyElim : ∀ k : Fin 0, S k) := by
  apply (isEmptyEquiv (Fin 0)).injective
  simp [ofPairsMap_zero]

/-- Flattening after appending a pair `τ` to an arbitrary prefix tensor `z` appends `τ` via
`finSnocPair` to `ofPairsMap R S p z`. -/
@[simp]
theorem ofPairsMap_finSnoc (p : ℕ) (τ : S (2 * p) ⊗[R] S (2 * p + 1))
    (z : ⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))) :
    ofPairsMap R S (p + 1)
        (finSnoc R (fun i : Fin (p + 1) ↦ S (2 * i) ⊗[R] S (2 * i + 1)) τ z) =
      finSnocPair R S p τ (ofPairsMap R S p z) := by
  simp only [ofPairsMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, finSnoc_apply,
    LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.flip_apply, LinearMap.id_apply]

/-- On a pure tensor of `p + 1` pairs, `ofPairsMap` appends the last pair `τ (Fin.last p)` to the
flattening of `Fin.init τ`. -/
theorem ofPairsMap_succ_tprod (p : ℕ)
    (τ : ∀ i : Fin (p + 1), S (2 * i) ⊗[R] S (2 * i + 1)) :
    ofPairsMap R S (p + 1) (tprod R τ) =
      finSnocPair R S p (τ (Fin.last p)) (ofPairsMap R S p (tprod R (Fin.init τ))) := by
  simpa only [finSnoc_tprod, Fin.snoc_init_self] using
    ofPairsMap_finSnoc p (τ (Fin.last p)) (tprod R (Fin.init τ))

/-- On a pure tensor of pure pairs `f (2 * i) ⊗ₜ f (2 * i + 1)`, `ofPairsMap` recovers
`PiTensorProduct.tprod R (fun k : Fin (2 * p) ↦ f k)`. -/
@[simp]
theorem ofPairsMap_tprod_tmul (f : ∀ j : ℕ, S j) (p : ℕ) :
    ofPairsMap R S p (tprod R fun i : Fin p ↦ f (2 * i) ⊗ₜ[R] f (2 * i + 1)) =
      tprod R (fun k : Fin (2 * p) ↦ f k) := by
  induction p with
  | zero =>
    -- `2 * 0` is definitionally `0`.
    rw [ofPairsMap_zero_tprod]
    congr 1; ext k; exact Fin.elim0 k
  | succ p ih =>
    -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
    rw [ofPairsMap_succ_tprod]
    simp only [Fin.init_def, Fin.val_castSucc, Fin.val_last, ih, finSnocPair_tmul,
      LinearMap.comp_apply, finSnoc_tprod]
    congr 1
    ext k
    refine Fin.lastCases ?_ (fun l ↦ Fin.lastCases ?_ (fun m ↦ ?_) l) k <;> simp

/-- Naturality of `ofPairsMap`: mapping each factor by `t k` after flattening agrees with mapping
each pair by `t (2 * i) ⊗ t (2 * i + 1)` before flattening. -/
theorem map_comp_ofPairsMap (t : ∀ j : ℕ, S j →ₗ[R] S' j) (p : ℕ) :
    map (fun k : Fin (2 * p) ↦ t k) ∘ₗ ofPairsMap R S p =
      ofPairsMap R S' p ∘ₗ
        map (fun i : Fin p ↦ TensorProduct.map (t (2 * i)) (t (2 * i + 1))) := by
  induction p with
  | zero =>
    apply PiTensorProduct.ext; ext τ
    -- `2 * 0` is definitionally `0`.
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, map_tprod,
      ofPairsMap_zero_tprod]
    congr 1; ext k; exact Fin.elim0 k
  | succ p ih =>
    apply PiTensorProduct.ext; ext τ
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, map_tprod,
      ofPairsMap_succ_tprod, map_finSnocPair, Fin.val_last, Fin.init_def, Fin.val_castSucc]
    have hprev := LinearMap.congr_fun ih (tprod R fun i : Fin p ↦ τ i.castSucc)
    simp only [LinearMap.comp_apply, map_tprod] at hprev
    rw [hprev]

/-- Pointwise naturality of `ofPairsMap` on an arbitrary grouped tensor `z`. -/
@[simp]
theorem map_ofPairsMap_apply (t : ∀ j : ℕ, S j →ₗ[R] S' j) (p : ℕ)
    (z : ⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))) :
    map (fun k : Fin (2 * p) ↦ t k) (ofPairsMap R S p z) =
      ofPairsMap R S' p
        (map (fun i : Fin p ↦ TensorProduct.map (t (2 * i)) (t (2 * i + 1))) z) :=
  LinearMap.congr_fun (map_comp_ofPairsMap t p) z

/-- `ofPairsMap R S p` applied to the pure tensor `tprod R (fun i : Fin p ↦ τ i)` of the first `p`
pair elements from a sequence `τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)`. -/
noncomputable def ofPairs (R : Type*) [CommSemiring R] {S : ℕ → Type*}
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
    (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) :
    ⨂[R] k : Fin (2 * p), S k :=
  ofPairsMap R S p (tprod R fun i : Fin p ↦ τ i)

/-- `ofPairs R τ p` is `ofPairsMap R S p` evaluated on the pure tensor of the first `p` pairs. -/
theorem ofPairs_eq_ofPairsMap (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) :
    ofPairs R τ p = ofPairsMap R S p (tprod R fun i : Fin p ↦ τ i) := by
  rfl

/-- Flattening `0` pairs gives `(PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1`. -/
@[simp]
theorem ofPairs_zero (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) :
    ofPairs R τ 0 = (isEmptyEquiv (Fin 0)).symm 1 := by
  rw [ofPairs_eq_ofPairsMap, ofPairsMap_zero_tprod]
  simp

/-- Flattening `p + 1` pairs appends the `p`-th pair `τ p` to `ofPairs R τ p`. -/
theorem ofPairs_succ (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) :
    ofPairs R τ (p + 1) = finSnocPair R S p (τ p) (ofPairs R τ p) := by
  simp only [ofPairs_eq_ofPairsMap, ofPairsMap_succ_tprod, Fin.val_last, Fin.init_def,
    Fin.val_castSucc]

/-- Flattening pure pairs `f (2 * i) ⊗ₜ f (2 * i + 1)` recovers
`PiTensorProduct.tprod R (fun k : Fin (2 * p) ↦ f k)`. -/
@[simp]
theorem ofPairs_tmul (f : ∀ j : ℕ, S j) (p : ℕ) :
    ofPairs R (fun i ↦ f (2 * i) ⊗ₜ[R] f (2 * i + 1)) p =
      tprod R (fun k : Fin (2 * p) ↦ f k) := by
  rw [ofPairs_eq_ofPairsMap, ofPairsMap_tprod_tmul]

/-- Acting by `t j` on each factor of `ofPairs R τ p` is acting by `t (2 * i) ⊗ t (2 * i + 1)`
on each `τ i`. -/
@[simp]
theorem map_ofPairs (t : ∀ j : ℕ, S j →ₗ[R] S' j)
    (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) :
    map (fun k : Fin (2 * p) ↦ t k) (ofPairs R τ p) =
      ofPairs R (fun i ↦ TensorProduct.map (t (2 * i)) (t (2 * i + 1)) (τ i)) p := by
  simp only [ofPairs_eq_ofPairsMap, map_ofPairsMap_apply, map_tprod]

end OfPairs

end TauCeti.PiTensorProduct
