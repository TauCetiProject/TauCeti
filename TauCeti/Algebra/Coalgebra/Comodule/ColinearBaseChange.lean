/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange

/-!
# Colinearity is reflected by faithfully flat base change

Let `S` be a faithfully flat commutative `R`-algebra and let `H` be an `R`-coalgebra. For right
`H`-comodules `M` and `N` over `R`, an `R`-linear map `f : M → N` is colinear when its coaction
equation holds. The base-changed coactions over `S ⊗[R] H` give the same equation for
`f.baseChange S`. This file proves that the equation for `f.baseChange S` implies
the equation for `f`.

## Main declarations

* `LinearMap.colinear_of_baseChange_colinear`: colinearity of `f.baseChange S` implies
  colinearity of `f`.
-/

public section

namespace TauCeti

open scoped TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
  {H : Type*} [AddCommMonoid H] [Module R H] [Coalgebra R H]
  {M N : Type*} [AddCommMonoid M] [Module R M] [Comodule R H M]
  [AddCommMonoid N] [Module R N] [Comodule R H N]

/-- **Reflection of colinearity under faithfully flat base change.** Let `S` be a faithfully flat
commutative `R`-algebra. An `R`-linear map `f : M → N` between right `H`-comodules is colinear
when its scalar extension `f.baseChange S` is colinear for the base-changed coactions over
`S ⊗[R] H`. -/
theorem _root_.LinearMap.colinear_of_baseChange_colinear (f : M →ₗ[R] N)
    (hS : TensorProduct.map (f.baseChange S) LinearMap.id ∘ₗ
        Comodule.baseChangeCoact (R := R) (H := H) (M := M) S =
      Comodule.baseChangeCoact (R := R) (H := H) (M := N) S ∘ₗ f.baseChange S) :
    TensorProduct.map f LinearMap.id ∘ₗ Comodule.coact (R := R) (C := H) (M := M) =
      Comodule.coact (R := R) (C := H) (M := N) ∘ₗ f := by
  -- The comparison of `S ⊗[R] (M ⊗[R] H)` with `(S ⊗[R] M) ⊗[S] (S ⊗[R] H)`
  -- commutes with `f`.
  have key : ∀ x : M ⊗[R] H,
      TensorProduct.AlgebraTensorModule.distribBaseChange R S N H
          ((1 : S) ⊗ₜ[R] TensorProduct.map f LinearMap.id x) =
        TensorProduct.map (f.baseChange S) LinearMap.id
          (TensorProduct.AlgebraTensorModule.distribBaseChange R S M H ((1 : S) ⊗ₜ[R] x)) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul m h => simp [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
    | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
  refine LinearMap.ext fun m => ?_
  have h1 := LinearMap.congr_fun hS ((1 : S) ⊗ₜ[R] m)
  simp only [LinearMap.comp_apply, Comodule.baseChangeCoact_tmul, LinearMap.baseChange_tmul]
    at h1
  have h2 := key (Comodule.coact (R := R) (C := H) (M := M) m)
  rw [h1] at h2
  have h3 := (TensorProduct.AlgebraTensorModule.distribBaseChange R S N H).injective h2
  -- A module over a ring is an additive group. The group structure on `N ⊗[R] H` is used only
  -- for subtraction; it does not change the addition.
  let : AddCommGroup (N ⊗[R] H) := Module.addCommMonoidToAddCommGroup R
  -- The difference of the two coaction maps vanishes after scalar extension to `S`.
  have h4 : (1 : S) ⊗ₜ[R] (TensorProduct.map f LinearMap.id
      (Comodule.coact (R := R) (C := H) (M := M) m) -
        Comodule.coact (R := R) (C := H) (M := N) (f m)) = 0 := by
    rw [TensorProduct.tmul_sub, sub_eq_zero]
    exact h3
  rw [Module.FaithfullyFlat.one_tmul_eq_zero_iff, sub_eq_zero] at h4
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  exact h4

end TauCeti
