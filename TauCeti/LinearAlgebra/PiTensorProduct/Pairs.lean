/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Pair steps and pair flattening on `Fin`-indexed tensor products

Given bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)` over a commutative semiring `R`,
`TauCeti.TensorChain.liftInPairs b i` composes the two adjacent steps `b (2 * i)` and
`b (2 * i + 1)` into a single linear map on `S (2 * i) ⊗[R] S (2 * i + 1)`, sending `s ⊗ₜ s'` to
`b (2 * i + 1) s' ∘ₗ b (2 * i) s`.

Applied to the append maps `PiTensorProduct.finSnoc`, this appends a pair
`S (2 * p) ⊗[R] S (2 * p + 1)` to a tensor in `⨂[R] k : Fin (2 * p), S k`
(`TauCeti.PiTensorProduct.finSnocPair`). Iterating it gives the linear pair-flattening map
`TauCeti.PiTensorProduct.ofPairsMap : (⨂ᵢ (S (2 * i) ⊗ S (2 * i + 1))) →ₗ ⨂ₖ S k`.

## Main definitions

* `TauCeti.TensorChain.liftInPairs`: composing two adjacent bilinear steps into a single linear map
  on the tensor product of their data.
* `TauCeti.PiTensorProduct.finSnocPair`, `TauCeti.PiTensorProduct.ofPairsMap`: flattening a
  `Fin p`-indexed tensor product of adjacent pairs `S (2 * i) ⊗[R] S (2 * i + 1)` into
  `⨂[R] k : Fin (2 * p), S k`.

## Main results

* `TauCeti.TensorChain.liftInPairs_tmul`, `TauCeti.TensorChain.liftInPairs_comp_map`: evaluation
  on pure pairs and precomposition with `TensorProduct.map`.
* `TauCeti.PiTensorProduct.ofPairsMap_tprod_tmul`, `TauCeti.PiTensorProduct.map_comp_ofPairsMap`,
  and `TauCeti.PiTensorProduct.map_ofPairsMap_apply`: evaluation and naturality of pair flattening.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/Lib/General/LinearAlgebra/TensorChains.lean` (`New.TensorChain` and its
API), rebuilt on Mathlib's `PiTensorProduct` and generalized to modules over an arbitrary
commutative semiring `R`.
-/

public section

open scoped TensorProduct

namespace TauCeti.TensorChain

variable {R : Type*} [CommSemiring R]
  {S : ℕ → Type*} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {S' : ℕ → Type*} [∀ j, AddCommMonoid (S' j)] [∀ j, Module R (S' j)]
  {M : ℕ → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]

/-- Composing two adjacent steps `b (2 * i)` and `b (2 * i + 1)` into a single linear map from
`S (2 * i) ⊗[R] S (2 * i + 1)` to `M (2 * i) →ₗ[R] M (2 * (i + 1))` sending `s ⊗ₜ s'` to
`b (2 * i + 1) s' ∘ₗ b (2 * i) s`. -/
def liftInPairs (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (i : ℕ) :
    S (2 * i) ⊗[R] S (2 * i + 1) →ₗ[R] M (2 * i) →ₗ[R] M (2 * (i + 1)) :=
  -- `2 * (i + 1)` is definitionally `(2 * i + 1) + 1`.
  TensorProduct.lift
    ((LinearMap.llcomp R (M (2 * i)) (M (2 * i + 1)) (M (2 * i + 1 + 1))).compl₁₂
      (b (2 * i + 1)) (b (2 * i))).flip

/-- The double step with pure datum `s ⊗ₜ s'` is the composite `b (2 * i + 1) s' ∘ₗ b (2 * i) s`. -/
@[simp]
theorem liftInPairs_tmul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (i : ℕ)
    (s : S (2 * i)) (s' : S (2 * i + 1)) :
    liftInPairs b i (s ⊗ₜ[R] s') =
      -- `2 * (i + 1)` is definitionally `(2 * i + 1) + 1`.
      b (2 * i + 1) s' ∘ₗ b (2 * i) s := by
  ext y
  simp [liftInPairs]

/-- Precomposing `liftInPairs b i` with `TensorProduct.map (t (2 * i)) (t (2 * i + 1))` replaces
each bilinear step `b j` by `b j ∘ₗ t j`. -/
theorem liftInPairs_comp_map (b : ∀ j : ℕ, S' j →ₗ[R] M j →ₗ[R] M (j + 1))
    (t : ∀ j : ℕ, S j →ₗ[R] S' j) (i : ℕ) :
    liftInPairs b i ∘ₗ TensorProduct.map (t (2 * i)) (t (2 * i + 1)) =
      liftInPairs (fun j ↦ b j ∘ₗ t j) i :=
  TensorProduct.ext' fun _ _ ↦ LinearMap.ext fun _ ↦ by simp

end TauCeti.TensorChain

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
  TauCeti.TensorChain.liftInPairs (M := fun k ↦ ⨂[R] i : Fin k, S i)
    (fun j ↦ finSnoc R (fun k : Fin (j + 1) ↦ S k)) p

/-- Appending a pure pair `s ⊗ₜ s'` is the composite of two `finSnoc` appends. -/
@[simp]
theorem finSnocPair_tmul (p : ℕ) (s : S (2 * p)) (s' : S (2 * p + 1)) :
    finSnocPair R S p (s ⊗ₜ[R] s') =
      -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
      finSnoc R (fun k : Fin (2 * p + 1 + 1) ↦ S k) s' ∘ₗ
        finSnoc R (fun k : Fin (2 * p + 1) ↦ S k) s :=
  TauCeti.TensorChain.liftInPairs_tmul (M := fun k ↦ ⨂[R] i : Fin k, S i)
    (fun j ↦ finSnoc R (fun k : Fin (j + 1) ↦ S k)) p s s'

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

end OfPairs

end TauCeti.PiTensorProduct
