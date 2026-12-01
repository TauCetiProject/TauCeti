/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Multilinear.Curry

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

Symmetrically, `TauCeti.PiTensorProduct.finSnocEquiv` appends a final factor `M (Fin.last n)` along
`Fin.snoc` and `Fin.init`, `(⨂ᵢ M i.castSucc) ⊗ M (Fin.last n) ≃ ⨂ᵢ Mᵢ`, with curried bilinear map
`TauCeti.PiTensorProduct.finSnoc` sending `x` and `⨂ₜ mᵢ` to `⨂ₜ (Fin.snoc m x)ᵢ`. Iterating two
appends at a time gives the linear pair-flattening map
`TauCeti.PiTensorProduct.ofPairsMap : (⨂ᵢ (S (2 * i) ⊗ S (2 * i + 1))) →ₗ ⨂ₖ S k` and its
evaluation `TauCeti.PiTensorProduct.ofPairs` on pure tensors of pairs.

## Main definitions

* `PiTensorProduct.finConsEquiv`: prepending a factor at `0` to a tensor product indexed by `Fin n`
  to obtain one indexed by `Fin (n + 1)`.
* `TauCeti.PiTensorProduct.finSnocEquiv`, `TauCeti.PiTensorProduct.finSnoc`: appending a factor at
  `Fin.last n` to a tensor product indexed by `Fin n` to obtain one indexed by `Fin (n + 1)`.
* `TauCeti.PiTensorProduct.ofPairsMap`, `TauCeti.PiTensorProduct.ofPairs`: flattening a `Fin p`-
  indexed tensor product of adjacent pairs `S (2 * i) ⊗[R] S (2 * i + 1)` into
  `⨂[R] k : Fin (2 * p), S k`.

## Main results

* `PiTensorProduct.finConsEquiv_tmul` and `PiTensorProduct.finConsEquiv_symm_tprod`: the formula on
  pure tensors in both directions.
* `TauCeti.PiTensorProduct.finSnocEquiv_tmul`, `TauCeti.PiTensorProduct.finSnocEquiv_symm_tprod`,
  `TauCeti.PiTensorProduct.finSnoc_apply`, `TauCeti.PiTensorProduct.finSnoc_tprod`, and
  `TauCeti.PiTensorProduct.map_finSnoc`: pure-tensor formulas and naturality for appending at
  `Fin.last n`.
* `TauCeti.PiTensorProduct.ofPairsMap_tprod_tmul`, `TauCeti.PiTensorProduct.map_ofPairsMap`,
  `TauCeti.PiTensorProduct.ofPairs_zero`, `TauCeti.PiTensorProduct.ofPairs_succ`,
  `TauCeti.PiTensorProduct.ofPairs_tmul`, and `TauCeti.PiTensorProduct.map_ofPairs`: evaluation and
  naturality of pair flattening.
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

end PiTensorProduct

namespace TauCeti.PiTensorProduct

open _root_.PiTensorProduct

universe u v

variable (R : Type u) [CommSemiring R] {n : ℕ}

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
    (finSnocEquiv R M).symm (tprod R m) = tprod R (Fin.init m) ⊗ₜ[R] m (Fin.last n) :=
  lift.tprod _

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

section OfPairs

variable {R} {S : ℕ → Type*} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {S' : ℕ → Type*} [∀ j, AddCommMonoid (S' j)] [∀ j, Module R (S' j)]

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

/-- Appending a pure pair `s ⊗ₜ s'` applies `finSnoc` twice. -/
@[simp]
theorem finSnocPair_tmul (p : ℕ) (s : S (2 * p)) (s' : S (2 * p + 1))
    (z : ⨂[R] k : Fin (2 * p), S k) :
    finSnocPair R S p (s ⊗ₜ[R] s') z =
      -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
      finSnoc R (fun k : Fin (2 * p + 1 + 1) ↦ S k) s'
        (finSnoc R (fun k : Fin (2 * p + 1) ↦ S k) s z) := by
  simp [finSnocPair]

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
@[simp]
theorem ofPairsMap_zero (z : ⨂[R] i : Fin 0, (S (2 * i) ⊗[R] S (2 * i + 1))) :
    ofPairsMap R S 0 z =
      (isEmptyEquiv (Fin 0) (R := R) (s := fun k : Fin 0 ↦ S k)).symm
        (isEmptyEquiv (Fin 0) z) := by
  simp only [ofPairsMap, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]

/-- On a pure tensor of `p + 1` pairs, `ofPairsMap` appends the last pair `τ (Fin.last p)` to the
flattening of `Fin.init τ`. -/
theorem ofPairsMap_succ_tprod (p : ℕ)
    (τ : ∀ i : Fin (p + 1), S (2 * i) ⊗[R] S (2 * i + 1)) :
    ofPairsMap R S (p + 1) (tprod R τ) =
      finSnocPair R S p (τ (Fin.last p)) (ofPairsMap R S p (tprod R (Fin.init τ))) := by
  simp only [ofPairsMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    finSnocEquiv_symm_tprod, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.flip_apply, LinearMap.id_apply, Fin.val_last]

/-- On a pure tensor of pure pairs `f (2 * i) ⊗ₜ f (2 * i + 1)`, `ofPairsMap` recovers
`PiTensorProduct.tprod R (fun k : Fin (2 * p) ↦ f k)`. -/
@[simp]
theorem ofPairsMap_tprod_tmul (f : ∀ j : ℕ, S j) (p : ℕ) :
    ofPairsMap R S p (tprod R fun i : Fin p ↦ f (2 * i) ⊗ₜ[R] f (2 * i + 1)) =
      tprod R (fun k : Fin (2 * p) ↦ f k) := by
  induction p with
  | zero =>
    -- `2 * 0` is definitionally `0`.
    rw [ofPairsMap_zero]
    apply (isEmptyEquiv (Fin 0)).injective
    simp
  | succ p ih =>
    -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
    rw [ofPairsMap_succ_tprod]
    have hinit : Fin.init (fun i : Fin (p + 1) ↦ f (2 * i) ⊗ₜ[R] f (2 * i + 1)) =
        fun i : Fin p ↦ f (2 * i) ⊗ₜ[R] f (2 * i + 1) := by
      ext i; simp [Fin.init_def]
    rw [hinit, ih]
    simp only [Fin.val_last, finSnocPair_tmul, finSnoc_tprod]
    congr 1
    ext k
    refine Fin.lastCases ?_ (fun l ↦ Fin.lastCases ?_ (fun m ↦ ?_) l) k <;> simp

/-- Naturality of `ofPairsMap`: mapping each factor by `t k` after flattening agrees with mapping
each pair by `t (2 * i) ⊗ t (2 * i + 1)` before flattening. -/
@[simp]
theorem map_ofPairsMap (t : ∀ j : ℕ, S j →ₗ[R] S' j) (p : ℕ) :
    map (fun k : Fin (2 * p) ↦ t k) ∘ₗ ofPairsMap R S p =
      ofPairsMap R S' p ∘ₗ
        map (fun i : Fin p ↦ TensorProduct.map (t (2 * i)) (t (2 * i + 1))) := by
  induction p with
  | zero =>
    apply PiTensorProduct.ext; ext τ
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, map_tprod]
    -- `2 * 0` is definitionally `0`.
    have h0 : ofPairsMap R S 0 (tprod R τ) = tprod R (isEmptyElim : ∀ k : Fin 0, S k) := by
      apply (isEmptyEquiv (Fin 0)).injective
      rw [ofPairsMap_zero]; simp
    have h0' : ofPairsMap R S' 0 (tprod R fun i : Fin 0 ↦
          TensorProduct.map (t (2 * i)) (t (2 * i + 1)) (τ i)) =
        tprod R (isEmptyElim : ∀ k : Fin 0, S' k) := by
      apply (isEmptyEquiv (Fin 0)).injective
      rw [ofPairsMap_zero]; simp
    rw [h0, h0', map_tprod]
    congr 1; ext k; exact Fin.elim0 k
  | succ p ih =>
    apply PiTensorProduct.ext; ext τ
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, map_tprod,
      ofPairsMap_succ_tprod]
    have hinit : Fin.init (fun i : Fin (p + 1) ↦
          TensorProduct.map (t (2 * i)) (t (2 * i + 1)) (τ i)) =
        fun i : Fin p ↦ TensorProduct.map (t (2 * i)) (t (2 * i + 1)) (Fin.init τ i) := by
      ext i; simp [Fin.init_def]
    rw [hinit, ← map_tprod, ← LinearMap.comp_apply (f := ofPairsMap R S' p), ← ih,
      LinearMap.comp_apply]
    set z := ofPairsMap R S p (tprod R (Fin.init τ))
    induction τ (Fin.last p) with
    | tmul s s' =>
      -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
      simp only [Fin.val_last, TensorProduct.map_tmul, finSnocPair_tmul]
      exact (map_finSnoc R (fun k : Fin (2 * p + 1 + 1) ↦ t k) s'
          (finSnoc R (fun k : Fin (2 * p + 1) ↦ S k) s z)).trans
        (by
          simp only [Fin.val_last, Fin.val_castSucc]
          exact congrArg (finSnoc R (fun k : Fin (2 * p + 1 + 1) ↦ S' k) (t (2 * p + 1) s'))
            (by simpa only [Fin.val_last, Fin.val_castSucc] using
              map_finSnoc R (fun k : Fin (2 * p + 1) ↦ t k) s z))
    | add τ₁ τ₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- For a sequence of pair elements `τ i : S (2 * i) ⊗[R] S (2 * i + 1)`, the flattened tensor in
`⨂[R] k : Fin (2 * p), S k` whose factors `2 * i`, `2 * i + 1` carry `τ i`, i.e.,
`τ 0 ⊗ ⋯ ⊗ τ (p - 1)`. -/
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
  rw [ofPairs, ofPairsMap_zero]
  simp

/-- Flattening `p + 1` pairs appends the `p`-th pair `τ p` to `ofPairs R τ p`. -/
theorem ofPairs_succ (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) :
    ofPairs R τ (p + 1) = finSnocPair R S p (τ p) (ofPairs R τ p) := by
  simp only [ofPairs, ofPairsMap_succ_tprod, Fin.val_last, Fin.init_def, Fin.val_castSucc]

/-- Flattening pure pairs `f (2 * i) ⊗ₜ f (2 * i + 1)` recovers
`PiTensorProduct.tprod R (fun k : Fin (2 * p) ↦ f k)`. -/
@[simp]
theorem ofPairs_tmul (f : ∀ j : ℕ, S j) (p : ℕ) :
    ofPairs R (fun i ↦ f (2 * i) ⊗ₜ[R] f (2 * i + 1)) p =
      tprod R (fun k : Fin (2 * p) ↦ f k) :=
  ofPairsMap_tprod_tmul f p

/-- Acting by `t j` on each factor of `ofPairs R τ p` is acting by `t (2 * i) ⊗ t (2 * i + 1)`
on each `τ i`. -/
@[simp]
theorem map_ofPairs (t : ∀ j : ℕ, S j →ₗ[R] S' j)
    (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) :
    map (fun k : Fin (2 * p) ↦ t k) (ofPairs R τ p) =
      ofPairs R (fun i ↦ TensorProduct.map (t (2 * i)) (t (2 * i + 1)) (τ i)) p := by
  have h := LinearMap.congr_fun (map_ofPairsMap t p) (tprod R fun i : Fin p ↦ τ i)
  simpa only [ofPairs, LinearMap.comp_apply, map_tprod] using h

end OfPairs

end TauCeti.PiTensorProduct
