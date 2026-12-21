/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
public import TauCeti.RepresentationTheory.Coinduced.Semilinear.Basic

/-!
# Frobenius reciprocity for semilinear representations

Let `H` be a submonoid of `G`, let `E` be a semilinear representation of `G`, and let `D` be a
semilinear representation of `H`. The lift of an `H`-equivariant map `E → D` to the coinduced module
is a bijection onto the `G`-equivariant maps from `E` to the coinduced module. This file states the
bijection as an equivalence.

The lift of an injective map is injective. If `E` is irreducible, then the lift of every nonzero map
is injective. So an irreducible semilinear representation is a subrepresentation of the module that
is coinduced from each nonzero `H`-equivariant quotient of it. For `H` the trivial submonoid, the
coinduced module is the regular representation.

## Main definitions

* `TauCeti.SemilinearCoind.liftEquiv`: **Frobenius reciprocity**.

## Main results

* `TauCeti.SemilinearCoind.lift_injective`: the lift of an injective map is injective.
* `TauCeti.SemilinearCoind.lift_injective_of_ne_zero`: for an irreducible representation, the lift
  of a nonzero map is injective.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview* (2005),
  Lemma 4.2.7 and Corollary 4.2.9.
-/

public section

namespace TauCeti.SemilinearCoind

section Equiv

variable {G S L D E : Type*} [Monoid G] [SetLike S G] [SubmonoidClass S G] {H : S}
  [Semiring L] [MulSemiringAction G L]
  [AddCommMonoid D] [Module L D] [DistribMulAction H D] [SMulDistribClass H L D]
  [AddCommMonoid E] [Module L E] [DistribMulAction G E] [SMulDistribClass G L E]

/-- **Frobenius reciprocity** for semilinear representations: the `H`-equivariant linear maps from
`E` to `D` correspond to the `G`-equivariant linear maps from `E` to the coinduced module. -/
def liftEquiv :
    {f : E →ₗ[L] D // ∀ (h : H) (x : E), f (h • x) = h • f x} ≃
      {Φ : E →ₗ[L] SemilinearCoind L H D // ∀ (k : G) (x : E), Φ (k • x) = k • Φ x} where
  toFun f := ⟨lift f.val f.property, lift_smul f.val f.property⟩
  invFun Φ := ⟨evalOne L H D ∘ₗ Φ.val, evalOne_comp_map_smul Φ.property⟩
  left_inv f := Subtype.ext (evalOne_comp_lift f.val f.property)
  right_inv Φ := Subtype.ext (lift_evalOne_comp Φ.property)

/-- Frobenius reciprocity sends an `H`-equivariant map to its lift. -/
@[simp]
theorem coe_liftEquiv_apply (f : {f : E →ₗ[L] D // ∀ (h : H) (x : E), f (h • x) = h • f x}) :
    (liftEquiv f : E →ₗ[L] SemilinearCoind L H D) = lift f.val f.property :=
  (rfl)

/-- The inverse of Frobenius reciprocity is the composite with evaluation at `1`. -/
@[simp]
theorem coe_liftEquiv_symm_apply
    (Φ : {Φ : E →ₗ[L] SemilinearCoind L H D // ∀ (k : G) (x : E), Φ (k • x) = k • Φ x}) :
    (liftEquiv.symm Φ : E →ₗ[L] D) = evalOne L H D ∘ₗ Φ.val :=
  (rfl)

/-- The lift of an injective map is injective. -/
theorem lift_injective {f : E →ₗ[L] D} (hf : ∀ (h : H) (x : E), f (h • x) = h • f x)
    (hinj : Function.Injective f) : Function.Injective (lift f hf) :=
  .of_comp (f := evalOne L H D) <| by
    rwa [← LinearMap.coe_comp, evalOne_comp_lift]

end Equiv

/-- If `⊥` and `⊤` are the only invariant submodules of `E`, then the lift of a nonzero
`H`-equivariant map from `E` is injective. -/
theorem lift_injective_of_ne_zero {G S L D E : Type*} [Monoid G] [SetLike S G]
    [SubmonoidClass S G] {H : S} [Ring L] [MulSemiringAction G L]
    [AddCommGroup D] [Module L D] [DistribMulAction H D] [SMulDistribClass H L D]
    [AddCommGroup E] [Module L E] [DistribMulAction G E] [SMulDistribClass G L E]
    (hirr : ∀ W : Submodule L E, (∀ (g : G), ∀ w ∈ W, g • w ∈ W) → W = ⊥ ∨ W = ⊤)
    {f : E →ₗ[L] D} (hf : ∀ (h : H) (x : E), f (h • x) = h • f x) (h₀ : f ≠ 0) :
    Function.Injective (lift f hf) := by
  rw [← LinearMap.ker_eq_bot]
  refine (hirr _ fun g w hw ↦ ?_).resolve_right fun htop ↦ h₀ ?_
  · rw [LinearMap.mem_ker] at hw ⊢
    rw [lift_smul, hw, smul_zero]
  · rw [← evalOne_comp_lift f hf, LinearMap.ker_eq_top.1 htop, LinearMap.comp_zero]

end TauCeti.SemilinearCoind
