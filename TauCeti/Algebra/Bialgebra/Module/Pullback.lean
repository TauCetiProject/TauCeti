/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import TauCeti.Algebra.Bialgebra.Module.TensorProduct

/-!
# Pullback of modules along a homomorphism of bialgebras

Let `φ : H → H'` be a homomorphism of bialgebras over `R`. An `H'`-module `M'` becomes an `H`-module
by `h • m = φ h • m`. This file shows that the pullback is compatible with tensor products and with
the trivial module.

A pullback of `M'` is described here by an `H`-module `M` and an `R`-linear equivalence
`e : M ≃ M'` such that `e (h • m) = φ h • e m`. So the results apply to an `H`-module structure on
the carrier of `M'`, with `e` the identity, and to `ModuleCat.restrictScalars`, whose scalar
multiplication by `R` agrees with the original one only propositionally.

## Main definitions

* `TauCeti.BialgebraModule.tensorPullbackEquiv`: if `M` and `N` are pullbacks of `M'` and `N'`, the
  equivalence of `M ⊗ N` with `M' ⊗ N'`.
* `TauCeti.BialgebraModule.trivialPullbackEquiv`: the equivalence of the trivial modules.

## Main results

* `TauCeti.BialgebraModule.tensorPullbackEquiv_smul`: `M ⊗ N` is the pullback of `M' ⊗ N'`.
* `TauCeti.BialgebraModule.tensorPullbackEquiv_tensorMap`: the equivalence is natural.
* `TauCeti.BialgebraModule.trivialPullbackEquiv_smul`: the trivial `H`-module is the pullback of the
  trivial `H'`-module.
-/

public section

open scoped TensorProduct

namespace TauCeti.BialgebraModule

variable {R H H' : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring H']
  [Bialgebra R H'] (φ : H →ₐc[R] H')

section Tensor

variable {M N M' N' : Type*}
  [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]
  [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N]
  [AddCommMonoid M'] [Module R M'] [Module H' M'] [IsScalarTower R H' M']
  [AddCommMonoid N'] [Module R N'] [Module H' N'] [IsScalarTower R H' N']

variable (H H') in
/-- The equivalence of `M ⊗ N`, with the coproduct action of `H`, and `M' ⊗ N'`, with the coproduct
action of `H'`, given by `R`-linear equivalences of the factors. -/
noncomputable def tensorPullbackEquiv (e : M ≃ₗ[R] M') (f : N ≃ₗ[R] N') :
    Tensor R H M N ≃ₗ[R] Tensor R H' M' N' :=
  ((tensorEquiv R H M N).trans (TensorProduct.congr e f)).trans (tensorEquiv R H' M' N').symm

@[simp]
theorem tensorPullbackEquiv_tmul (e : M ≃ₗ[R] M') (f : N ≃ₗ[R] N') (m : M) (n : N) :
    tensorPullbackEquiv H H' e f (tmul R H m n) = tmul R H' (e m) (f n) := by
  simp [tensorPullbackEquiv]

@[simp]
theorem tensorPullbackEquiv_symm_tmul (e : M ≃ₗ[R] M') (f : N ≃ₗ[R] N') (m : M') (n : N') :
    (tensorPullbackEquiv H H' e f).symm (tmul R H' m n) = tmul R H (e.symm m) (f.symm n) := by
  simp [tensorPullbackEquiv]

/-- **The pullback along a homomorphism of bialgebras respects tensor products**: if `M` and `N` are
the pullbacks of `M'` and `N'`, then `M ⊗ N` is the pullback of `M' ⊗ N'`. -/
theorem tensorPullbackEquiv_smul {e : M ≃ₗ[R] M'} (he : ∀ (h : H) (m : M), e (h • m) = φ h • e m)
    {f : N ≃ₗ[R] N'} (hf : ∀ (h : H) (n : N), f (h • n) = φ h • f n) (h : H)
    (x : Tensor R H M N) :
    tensorPullbackEquiv H H' e f (h • x) = φ h • tensorPullbackEquiv H H' e f x := by
  have key (t : H ⊗[R] H) (y : M ⊗[R] N) :
      TensorProduct.congr e f (tensorPairAction R M N t y) =
        tensorPairAction R M' N' (TensorProduct.map (φ : H →ₗ[R] H') (φ : H →ₗ[R] H') t)
          (TensorProduct.congr e f y) := by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | tmul m n => simp [he, hf]
      | add y z hy hz => simp only [map_add, hy, hz]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  refine (tensorEquiv R H' M' N').injective ?_
  simp only [tensorPullbackEquiv, LinearEquiv.trans_apply, tensorEquiv_smul,
    LinearEquiv.apply_symm_apply, tensorAction_apply, key]
  exact congrArg (fun t => tensorPairAction R M' N' t _) (CoalgHomClass.map_comp_comul_apply φ h)

variable {P Q P' Q' : Type*}
  [AddCommMonoid P] [Module R P] [Module H P] [IsScalarTower R H P]
  [AddCommMonoid Q] [Module R Q] [Module H Q] [IsScalarTower R H Q]
  [AddCommMonoid P'] [Module R P'] [Module H' P'] [IsScalarTower R H' P']
  [AddCommMonoid Q'] [Module R Q'] [Module H' Q'] [IsScalarTower R H' Q']

/-- The equivalence of the tensor products is natural. -/
theorem tensorPullbackEquiv_tensorMap {e : M ≃ₗ[R] M'} {f : N ≃ₗ[R] N'} {e' : P ≃ₗ[R] P'}
    {f' : Q ≃ₗ[R] Q'} {a : M →ₗ[H] P} {a' : M' →ₗ[H'] P'} (ha : ∀ m, e' (a m) = a' (e m))
    {b : N →ₗ[H] Q} {b' : N' →ₗ[H'] Q'} (hb : ∀ n, f' (b n) = b' (f n)) (x : Tensor R H M N) :
    tensorPullbackEquiv H H' e' f' (tensorMap R H a b x) =
      tensorMap R H' a' b' (tensorPullbackEquiv H H' e f x) := by
  induction x using Tensor.inductionOn with
  | htmul m n => simp [ha, hb]
  | hadd x y hx hy => simp only [map_add, hx, hy]

end Tensor

section Trivial

variable (R H H')

/-- The identity of `R`, from the trivial `H`-module to the trivial `H'`-module. -/
noncomputable def trivialPullbackEquiv : Trivial R H ≃ₗ[R] Trivial R H' :=
  (trivialEquiv R H).trans (trivialEquiv R H').symm

@[simp]
theorem trivialEquiv_trivialPullbackEquiv (x : Trivial R H) :
    trivialEquiv R H' (trivialPullbackEquiv R H H' x) = trivialEquiv R H x := by
  simp [trivialPullbackEquiv]

variable {R H H'}

/-- `H` acts on the trivial module through `φ`. -/
theorem trivialPullbackEquiv_smul (h : H) (x : Trivial R H) :
    trivialPullbackEquiv R H H' (h • x) = φ h • trivialPullbackEquiv R H H' x :=
  (trivialEquiv R H').injective (by simp)

end Trivial

end TauCeti.BialgebraModule
