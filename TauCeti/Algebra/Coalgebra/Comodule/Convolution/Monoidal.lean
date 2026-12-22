/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic

/-!
# The convolution action on tensor products, trivial comodules and duals

A linear functional `f` on a coalgebra `C` acts on every right `C`-comodule by contracting the
coaction, `f ⇀ m = ∑ f(m₁) m₀` (`TauCeti.Comodule.convolutionAction`). This file computes this
action on the comodules that make up the monoidal and rigid structure of comodules over a
bialgebra or a Hopf algebra.

* On the comodule attached to a group-like element `g`, whose coaction is `m ↦ m ⊗ g`, the
  functional `f` acts by the scalar `f(g)`; on the trivial comodule it acts by `f(1)`.
* On the tensor product `M ⊗ N`, whose coaction is `m ⊗ n ↦ (m₀ ⊗ n₀) ⊗ m₁ n₁`, the action of
  `f` is read off from how `f` transforms products: if `f (c c') = ∑ᵢ gᵢ(c) hᵢ(c')`, then
  `f ⇀ (m ⊗ n) = ∑ᵢ (gᵢ ⇀ m) ⊗ (hᵢ ⇀ n)`.
* On the dual `M*` of a finite projective comodule over a Hopf algebra, whose coaction is
  `∑ φ₀(m) φ₁ = S(c(φ, m))`, the functional `f` acts as the transpose of the action of `f ∘ S`:
  `(f ⇀ φ)(m) = φ((f ∘ S) ⇀ m)`.

When the functionals come from a Hopf pairing `⟨x, -⟩` of a bialgebra `U` with `C`, the hypothesis
on products is the pairing equation `⟨x, c c'⟩ = ∑ ⟨x₍₁₎, c⟩ ⟨x₍₂₎, c'⟩`, and these statements say
that the induced `U`-action on comodules sends the tensor product of comodules to the tensor
product of `U`-modules and the trivial comodule to the counit representation; when the pairing
also satisfies `⟨x, S c⟩ = ⟨S x, c⟩`, the dual comodule goes to the contragredient module.

## Main results

* `TauCeti.Comodule.convolutionAction_groupLike`: the action on a group-like comodule.
* `TauCeti.Comodule.convolutionAction_trivial`: the action on the trivial comodule.
* `TauCeti.Comodule.convolutionAction_tensor_tmul`: the action on a pure tensor of the
  tensor-product comodule.
* `TauCeti.Comodule.convolutionAction_dual_apply`: the action on the dual comodule.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2, for comodules as modules over the dual algebra.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R C M N : Type*} [CommSemiring R]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

section GroupLike

variable [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- On the comodule attached to a group-like element `g`, a functional `f` acts by the scalar
`f(g)`. -/
theorem convolutionAction_groupLike (g : GroupLike R C) (f : WithConv (C →ₗ[R] R)) (m : M) :
    letI : Comodule R C M := groupLike g
    convolutionAction (R := R) (C := C) (M := M) f m = f.ofConv g • m := by
  let : Comodule R C M := groupLike g
  rw [convolutionAction_apply, groupLike_coact_apply, LinearMap.tensorComponent_tmul]

end GroupLike

section Bialgebra

variable [Semiring C] [Bialgebra R C]

/-- On the trivial comodule, a functional `f` acts by the scalar `f(1)`. -/
theorem convolutionAction_trivial (f : WithConv (C →ₗ[R] R)) (m : M) :
    letI : Comodule R C M := trivial
    convolutionAction (R := R) (C := C) (M := M) f m = f.ofConv 1 • m :=
  convolutionAction_groupLike (M := M) 1 f m

variable [Comodule R C M] [Comodule R C N]

/-- **The convolution action on a tensor product of comodules.** If a functional `f` transforms
products as `f (c c') = ∑ᵢ gᵢ(c) hᵢ(c')`, then on the tensor-product comodule
`f ⇀ (m ⊗ n) = ∑ᵢ (gᵢ ⇀ m) ⊗ (hᵢ ⇀ n)`. -/
theorem convolutionAction_tensor_tmul {ι : Type*} (s : Finset ι) {f : WithConv (C →ₗ[R] R)}
    {g h : ι → WithConv (C →ₗ[R] R)}
    (hf : ∀ c c' : C, f.ofConv (c * c') = ∑ i ∈ s, (g i).ofConv c * (h i).ofConv c')
    (m : M) (n : N) :
    letI : Comodule R C (M ⊗[R] N) := tensor R C M N
    convolutionAction (R := R) (C := C) (M := M ⊗[R] N) f (m ⊗ₜ[R] n) =
      ∑ i ∈ s, convolutionAction (R := R) (C := C) (M := M) (g i) m ⊗ₜ[R]
        convolutionAction (R := R) (C := C) (M := N) (h i) n := by
  let : Comodule R C (M ⊗[R] N) := tensor R C M N
  simp only [convolutionAction_apply, tensor_coact, tensorCoact_tmul]
  generalize coact (R := R) (C := C) (M := M) m = x
  generalize coact (R := R) (C := C) (M := N) n = y
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp [TensorProduct.add_tmul, hx, hx', Finset.sum_add_distrib]
  | tmul m c =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp [TensorProduct.tmul_add, hy, hy', Finset.sum_add_distrib]
    | tmul n c' =>
      simp only [tensorCombine_tmul_tmul, LinearMap.tensorComponent_tmul, hf, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.smul_tmul_smul, mul_comm]

end Bialgebra

section Dual

variable {H : Type*} [Semiring H] [HopfAlgebra R H] [Comodule R H M]
variable [Module.Finite R M] [Module.Projective R M]

/-- **The convolution action on the dual comodule.** A functional `f` acts on the dual of a finite
projective comodule over a Hopf algebra as the transpose of the action of `f ∘ S`:
`(f ⇀ φ)(m) = φ((f ∘ S) ⇀ m)`. -/
theorem convolutionAction_dual_apply (f : WithConv (H →ₗ[R] R)) (φ : Module.Dual R M) (m : M) :
    letI : Comodule R H (Module.Dual R M) := dual R H M
    convolutionAction (R := R) (C := H) (M := Module.Dual R M) f φ m =
      φ (convolutionAction (R := R) (C := H) (M := M)
        (WithConv.toConv (f.ofConv ∘ₗ HopfAlgebra.antipode R)) m) := by
  let : Comodule R H (Module.Dual R M) := dual R H M
  rw [convolutionAction_apply, convolutionAction_apply, ← coactComponent_apply (M := M),
    ← LinearMap.apply_matrixCoefficient, WithConv.ofConv_toConv, LinearMap.comp_apply,
    ← dualTensorHom_lTensor_dualCoact_apply, dual_coact]
  -- Contracting the coefficient leg and then evaluating at `m` is evaluation of the tensor.
  induction dualCoact (R := R) (H := H) (M := M) φ using TensorProduct.inductionOn with
  | tmul ψ h => simp [dualTensorHom_apply, mul_comm]
  | add z z' hz hz' => simp [hz, hz']

end Dual

end TauCeti.Comodule
