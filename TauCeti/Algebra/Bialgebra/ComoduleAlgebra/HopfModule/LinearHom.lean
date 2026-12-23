/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Coalgebra.Comodule.LinearHom.Basic

/-!
# Linear maps into a relative Hopf module

Let `H` be a commutative Hopf algebra over `R`, let `A` be an `H`-comodule algebra, let `N` be a
relative Hopf module over `A`, and let `V` be a finite projective `H`-comodule. The `H`-comodule
`Hom_R(V, N)` of `TauCeti.Comodule.linearHom` has an action of `A` on the values of the maps. This
file proves that it is a relative Hopf module. Its coinvariants are the comodule morphisms `V → N`,
so statements on coinvariants of relative Hopf modules apply to comodule morphisms.

## Main results

* `TauCeti.IsRelativeHopfModule.linearHom`: `Hom_R(V, N)` is a relative Hopf module.
* `TauCeti.IsRelativeHopfModule.mem_coinvariants_linearHom_iff`: its coinvariants are the maps that
  respect the coactions.

## References

* M. Takeuchi, *Relative Hopf modules — equivalences and freeness criteria*, J. Algebra **60**
  (1979), 452–471.
-/

public section

open scoped TensorProduct

namespace TauCeti.IsRelativeHopfModule

variable {R H A N V : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  [AddCommMonoid V] [Module R V] [Comodule R H V] [Module.Finite R V] [Module.Projective R V]

-- These coactions are not global instances; see `Comodule.dual`, `Comodule.tensor` and
-- `Comodule.linearHom`.
attribute [local instance] Comodule.dual Comodule.tensor Comodule.linearHom

variable (R H A N V) in
/-- **Linear maps into a relative Hopf module form a relative Hopf module.** Here `A` acts on
`Hom_R(V, N)` through its action on `N`, and `V` is a finite projective comodule. -/
theorem linearHom [IsRelativeHopfModule R H A N] : IsRelativeHopfModule R H A (V →ₗ[R] N) where
  coact_smul a q := by
    have hco (t : Module.Dual R V ⊗[R] N) :
        Comodule.coact (R := R) (C := H) (dualTensorHom R V N t) =
          (dualTensorHom R V N).rTensor H (Comodule.tensorCoact t) := by
      rw [← toLinearMap_dualTensorHomEquiv, LinearEquiv.coe_toLinearMap, Comodule.linearHom_coact,
        LinearEquiv.symm_apply_apply, Comodule.tensor_coact, LinearMap.rTensor_def,
        toLinearMap_dualTensorHomEquiv]
    have hsmul (b : A) (φ : Module.Dual R V) (n : N) :
        b • dualTensorHom R V N (φ ⊗ₜ n) = dualTensorHom R V N (φ ⊗ₜ (b • n)) :=
      LinearMap.ext fun v ↦ by simp [smul_comm b]
    rw [Comodule.tensorCoact_tmul, rTensor_lsmul_tensorCombine_tmul]
    obtain ⟨t, rfl⟩ := (dualTensorHomEquiv R V N).surjective q
    rw [← LinearEquiv.coe_toLinearMap, toLinearMap_dualTensorHomEquiv]
    induction t with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul φ n =>
      rw [hsmul, hco, hco, Comodule.tensorCoact_tmul, Comodule.tensorCoact_tmul,
        coact_smul_eq_tensorSMul]
      -- It remains to compare the two sides on pure tensors.
      induction Comodule.coact (R := R) (C := H) φ with
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
      | tmul ψ h =>
        induction Comodule.coact (R := R) (C := H) n with
        | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
        | tmul m h' =>
          induction Comodule.coact (R := R) (C := H) a with
          | add x y hx hy =>
            simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, hx, hy]
          | tmul b h'' =>
            simp [hsmul, mul_left_comm]

variable {B : Type*} [CommSemiring B] [Algebra R B] [Algebra B A] [Module B N]
  [IsScalarTower B A N] [IsScalarTower R B N]

/-- The coinvariants of the relative Hopf module `Hom_R(V, N)` are the linear maps that respect the
coactions. -/
-- The rule applies before the subterms are simplified, so that the general description of
-- coinvariants does not unfold the coaction on `Hom_R(V, N)` first.
@[simp↓]
theorem mem_coinvariants_linearHom_iff [IsRelativeHopfModule R H A N]
    (hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R H A) {q : V →ₗ[R] N} :
    letI := linearHom R H A N V
    q ∈ coinvariants B (V →ₗ[R] N) hB ↔
      TensorProduct.map q LinearMap.id ∘ₗ Comodule.coact (R := R) (C := H) =
        Comodule.coact (R := R) (C := H) ∘ₗ q := by
  let := linearHom R H A N V
  rw [mem_coinvariants, ← Comodule.mem_fixedSubcomodule_linearHom_iff,
    Comodule.mem_fixedSubcomodule]

end TauCeti.IsRelativeHopfModule
