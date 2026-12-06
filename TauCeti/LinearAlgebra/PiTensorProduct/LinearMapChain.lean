/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Composition of chains with multilinear data

If each arrow in a finite chain of modules depends linearly on its own datum, the composite
is multilinear in the data and therefore acts on their tensor product. Commuting squares at
all stages imply a commuting square for the composite, including for non-pure tensors.

This construction is used for composing theta lifts. See `New.chain` and
`New.chain_equivariant` in `New/UpperBound/Objects/LiftChains.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

open scoped TensorProduct

variable {R : Type*} [CommSemiring R]

namespace MultilinearMap

/-- The multilinear composite of a chain of linear maps that each depend linearly on their own
input datum. The empty chain is the identity. -/
noncomputable def linearMapChain (V : ℕ → Type*)
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] :
    {n : ℕ} → {D : Fin n → Type*} → [∀ i, AddCommMonoid (D i)] → [∀ i, Module R (D i)] →
    (∀ i, D i →ₗ[R] V i.val →ₗ[R] V (i.val + 1)) → (∀ i, D i) →ₘₗ[R] (V 0 →ₗ[R] V n)
  | 0, D, _, _, _ => MultilinearMap.constOfIsEmpty (RingHom.id R) D LinearMap.id
  | n + 1, _, _, _, L =>
    (((LinearMap.llcomp R (V 0) (V n) (V (n + 1))).flip.compl₂ (L (Fin.last n))).compMultilinearMap
      (linearMapChain V (fun i => L i.castSucc))).uncurryRight

/-- A chain of length zero acts by the identity. -/
@[simp] theorem linearMapChain_zero (V : ℕ → Type*)
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    {D : Fin 0 → Type*} [∀ i, AddCommMonoid (D i)] [∀ i, Module R (D i)]
    (L : ∀ i, D i →ₗ[R] V i.val →ₗ[R] V (i.val + 1)) (d : ∀ i, D i) :
    linearMapChain V L d = LinearMap.id := (rfl)

/-- A chain of positive length applies its final arrow after the composite of the prefix. -/
@[simp] theorem linearMapChain_succ {n : ℕ} (V : ℕ → Type*)
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    {D : Fin (n + 1) → Type*} [∀ i, AddCommMonoid (D i)] [∀ i, Module R (D i)]
    (L : ∀ i, D i →ₗ[R] V i.val →ₗ[R] V (i.val + 1)) (d : ∀ i, D i) :
    linearMapChain V L d =
      (L (Fin.last n) (d (Fin.last n))).comp
        (linearMapChain V (fun i => L i.castSucc) (Fin.init d)) := (rfl)

/-- Commuting squares between the individual arrows give a commuting square between the
composites, evaluated on a tuple of data. -/
theorem linearMapChain_comp_eq {n : ℕ} {V W : ℕ → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
    {D E : Fin n → Type*} [∀ i, AddCommMonoid (D i)] [∀ i, Module R (D i)]
    [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)]
    {L : ∀ i, D i →ₗ[R] V i.val →ₗ[R] V (i.val + 1)}
    {K : ∀ i, E i →ₗ[R] W i.val →ₗ[R] W (i.val + 1)}
    (a : ∀ i, V i →ₗ[R] W i) (d : ∀ i, D i) (e : ∀ i, E i)
    (h : ∀ i, (K i (e i)).comp (a i.val) = (a (i.val + 1)).comp (L i (d i))) :
    (linearMapChain W K e).comp (a 0) = (a n).comp (linearMapChain V L d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [linearMapChain_succ, LinearMap.comp_assoc]
    rw [ih (Fin.init d) (Fin.init e) (fun i => h i.castSucc)]
    have hlast := h (Fin.last n)
    simp only [Fin.val_last] at hlast
    rw [← LinearMap.comp_assoc, hlast, LinearMap.comp_assoc]

end MultilinearMap

namespace PiTensorProduct

variable {n : ℕ} {V W : ℕ → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  {D E : Fin n → Type*} [∀ i, AddCommMonoid (D i)] [∀ i, Module R (D i)]
  [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)]

/-- Composition of a chain of linear maps, extended linearly to tensors of their data. -/
noncomputable def linearMapChain (L : ∀ i, D i →ₗ[R] V i.val →ₗ[R] V (i.val + 1)) :
    (⨂[R] i, D i) →ₗ[R] V 0 →ₗ[R] V n :=
  PiTensorProduct.lift (MultilinearMap.linearMapChain V L)

/-- On a pure tensor, the tensor chain is the ordered composite of the individual arrows. -/
@[simp] theorem linearMapChain_tprod (L : ∀ i, D i →ₗ[R] V i.val →ₗ[R] V (i.val + 1))
    (d : ∀ i, D i) : linearMapChain L (tprod R d) = MultilinearMap.linearMapChain V L d := by
  rw [linearMapChain, PiTensorProduct.lift.tprod]

/-- Stagewise compatibility with transports of the data and of the module elements implies
compatibility of the composite for every tensor of data. -/
theorem linearMapChain_map_comp_eq
    {L : ∀ i, D i →ₗ[R] V i.val →ₗ[R] V (i.val + 1)}
    {K : ∀ i, E i →ₗ[R] W i.val →ₗ[R] W (i.val + 1)}
    (f : ∀ i, D i →ₗ[R] E i) (a : ∀ i, V i →ₗ[R] W i)
    (h : ∀ i d, (K i (f i d)).comp (a i.val) = (a (i.val + 1)).comp (L i d))
    (x : ⨂[R] i, D i) :
    (linearMapChain K (map f x)).comp (a 0) = (a n).comp (linearMapChain L x) := by
  let lhs := (LinearMap.lcomp R (W n) (a 0)).comp ((linearMapChain K).comp (map f))
  let rhs := (LinearMap.compRight R (a n)).comp (linearMapChain L)
  suffices heq : lhs = rhs from LinearMap.congr_fun heq x
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro d
  simpa only [lhs, rhs, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    map_tprod, linearMapChain_tprod, LinearMap.lcomp_apply', LinearMap.compRight_apply] using
    MultilinearMap.linearMapChain_comp_eq a d (fun i => f i (d i)) (fun i => h i (d i))

end PiTensorProduct
