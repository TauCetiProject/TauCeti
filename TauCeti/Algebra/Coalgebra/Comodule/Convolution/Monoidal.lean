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
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Dual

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
* `TauCeti.Comodule.convolutionAction_comp_tensor`: for an algebra map from a bialgebra `U` that
  satisfies the pairing equation on products, the action of `U` on a tensor product of comodules
  is the tensor product action through the comultiplication of `U`.
* `TauCeti.Comodule.convolutionAction_dual_apply`: the action on the dual comodule.
* `TauCeti.Comodule.convolutionAction_dual`: the action on the dual comodule as the transpose of
  the action of a functional `g` with `f (S c) = g c`.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2, for comodules as modules over the dual algebra.
-/

public section

open scoped TensorProduct Coalgebra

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

/-- **The action of a bialgebra on a tensor product of comodules.** Let `Φ` be an algebra map from
a bialgebra `U` to the convolution algebra of functionals on `C` that turns products in `C` into
the comultiplication of `U`: `Φ x (c c') = ∑ Φ x₍₁₎ (c) Φ x₍₂₎ (c')`. Then the action of `U` on
`M ⊗ N` through `Φ` is the comultiplication of `U` followed by the actions on `M` and on `N`. -/
theorem convolutionAction_comp_tensor {U : Type*} [Semiring U] [Bialgebra R U]
    {Φ : U →ₐ[R] WithConv (C →ₗ[R] R)}
    (hΦ : ∀ (x : U) (c c' : C), (Φ x).ofConv (c * c') =
      ∑ i ∈ (ℛ R x).index, (Φ ((ℛ R x).left i)).ofConv c * (Φ ((ℛ R x).right i)).ofConv c') :
    letI : Comodule R C (M ⊗[R] N) := tensor R C M N
    (convolutionAction (R := R) (C := C) (M := M ⊗[R] N)).comp Φ =
      (Module.endTensorEndAlgHom (R := R) (S := R) (A := R)).comp
        ((Algebra.TensorProduct.map ((convolutionAction (R := R) (C := C) (M := M)).comp Φ)
            ((convolutionAction (R := R) (C := C) (M := N)).comp Φ)).comp
          (Bialgebra.comulAlgHom R U)) := by
  let : Comodule R C (M ⊗[R] N) := tensor R C M N
  refine AlgHom.ext fun x ↦ TensorProduct.ext' fun m n ↦ ?_
  rw [AlgHom.comp_apply, convolutionAction_tensor_tmul (ℛ R x).index (hΦ x), AlgHom.comp_apply,
    AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← (ℛ R x).eq]
  simp [map_sum, Module.endTensorEndAlgHom_apply]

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
  rw [convolutionAction_apply, convolutionAction_apply, ← coactComponent_apply,
    ← coactComponent_apply, ← Module.Dual.eval_apply,
    ← LinearMap.apply_matrixCoefficient (M := Module.Dual R M), matrixCoefficient_dual_eval,
    WithConv.ofConv_toConv, ← LinearMap.comp_apply, LinearMap.apply_matrixCoefficient]

/-- **The convolution action on the dual comodule is a transpose.** If `f (S c) = g c` for all
`c`, then `f` acts on the dual of a finite projective comodule over a Hopf algebra as the
transpose of the action of `g`: `(f ⇀ φ)(m) = φ(g ⇀ m)`. -/
theorem convolutionAction_dual {f g : WithConv (H →ₗ[R] R)}
    (hf : ∀ c : H, f.ofConv (HopfAlgebra.antipode R c) = g.ofConv c) :
    letI : Comodule R H (Module.Dual R M) := dual R H M
    convolutionAction (R := R) (C := H) (M := Module.Dual R M) f =
      (convolutionAction (R := R) (C := H) (M := M) g).dualMap := by
  let : Comodule R H (Module.Dual R M) := dual R H M
  have h : WithConv.toConv (f.ofConv ∘ₗ HopfAlgebra.antipode R) = g :=
    WithConv.ofConv_injective <| LinearMap.ext hf
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun m ↦ ?_
  rw [convolutionAction_dual_apply, LinearMap.dualMap_apply, h]

end Dual

end TauCeti.Comodule
