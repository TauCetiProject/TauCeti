/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import TauCeti.Algebra.AlgebraicGroup.Distribution.FirstOrder
public import TauCeti.Algebra.AlgebraicGroup.Distribution.HopfAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Monoidal
public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing

/-!
# The Hopf pairing of distributions with functions

Let `A` be a commutative bialgebra over `R`, the coordinate ring of an affine monoid scheme `G`
over `R`, whose jets at the identity are finite projective, so that the algebra of distributions
`Dist(G)` is a cocommutative bialgebra (`TauCeti.Bialgebra.instBialgebraDistributionAlgebra`).
Evaluating a distribution on a function is a pairing `⟨a, μ⟩ = μ a` of `A` with `Dist(G)`, and it
is a Hopf pairing:

* `⟨a, μ * ν⟩ = ∑ ⟨a₍₁₎, μ⟩ ⟨a₍₂₎, ν⟩` and `⟨a, 1⟩ = ε a`: the product of distributions is dual to
  the comultiplication of functions;
* `⟨a * b, μ⟩ = ∑ ⟨a, μ₍₁₎⟩ ⟨b, μ₍₂₎⟩` and `⟨1, μ⟩ = ε μ`: the comultiplication of distributions is
  dual to the product of functions;
* `⟨S a, μ⟩ = ⟨a, S μ⟩` when `G` is a group scheme.

Since `A` is commutative, the order of the two legs in the second equation is immaterial, and the
pairing is bundled as a skew-Hopf pairing `TauCeti.Bialgebra.distributionAlgebraPairing`. The
general theory of such pairings then applies to it: for instance
`TauCeti.SkewHopfPairing.contractRight` makes `A` a module algebra over the co-opposite of
`Dist(G)` by `μ ⇀ a = ∑ a₍₁₎ ⟨a₍₂₎, μ⟩`, and for a group scheme
`TauCeti.SkewHopfPairing.contractLeft` makes `A` a module algebra over `Dist(G)` by
`μ · a = ∑ ⟨a₍₁₎, S μ⟩ a₍₂₎`.

The second equation identifies the primitive elements of `Dist(G)`: they are the distributions of
order at most one vanishing at the constant function `1`, that is, the tangent vectors of `G` at
the identity.

A distribution `μ` acts on every `A`-comodule `M`, a representation of `G`, by contracting the
coaction, `μ ⇀ m = ∑ μ(m₍₁₎) m₍₀₎` (`TauCeti.Comodule.convolutionAction`). The pairing equations
compute this action on the comodules that make up the monoidal and rigid structure of
representations:

* on `M ⊗ N` it is the tensor product action through the comultiplication of `Dist(G)`,
  `μ ⇀ (m ⊗ n) = ∑ (μ₍₁₎ ⇀ m) ⊗ (μ₍₂₎ ⇀ n)`;
* on the trivial representation `μ` acts by its counit;
* on the dual of a finite projective representation of a group scheme it is the contragredient
  action through the antipode, `(μ ⇀ φ)(m) = φ(S μ ⇀ m)`.

## Main declarations

* `TauCeti.Bialgebra.ofConv_coe_mul`: the value of a distribution on a product of functions.
* `TauCeti.Bialgebra.distributionAlgebraPairing`: the evaluation pairing of `A` with `Dist(G)`,
  with `TauCeti.Bialgebra.distributionAlgebraPairing_antipode`.
* `TauCeti.Bialgebra.isPrimitiveElem_distributionAlgebra_iff`: the primitive elements of
  `Dist(G)` are the tangent vectors at the identity.
* `TauCeti.Comodule.convolutionAction_distributionAlgebra_tensor_tmul` and
  `TauCeti.Comodule.convolutionAction_comp_val_distributionAlgebra_tensor`: the action of
  distributions on a tensor product of comodules.
* `TauCeti.Comodule.convolutionAction_distributionAlgebra_trivial`: the action on the trivial
  comodule.
* `TauCeti.Comodule.convolutionAction_distributionAlgebra_dual`: the action on the dual
  comodule.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part I, §7.7–7.11, for
  the Hopf algebra of distributions, its relation to the Lie algebra and the action of
  distributions on representations.
-/

public section

open TensorProduct WithConv Coalgebra

namespace TauCeti

namespace Bialgebra

section Bialgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Bialgebra R A]
  [∀ n, Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
  [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]

/-! ### The pairing equations -/

/-- **The comultiplication of distributions is dual to the product of functions.** For any
representation `Δ μ = ∑ᵢ μᵢ' ⊗ μᵢ''` of the comultiplication of a distribution `μ`,
`μ (a * b) = ∑ᵢ μᵢ' a * μᵢ'' b`. -/
theorem ofConv_coe_mul {μ : distributionAlgebra R A} {ι : Type*} (r : Repr R μ ι) (a b : A) :
    (μ : ConvolutionDual R A).ofConv (a * b) =
      ∑ i ∈ r.index, (r.left i : ConvolutionDual R A).ofConv a *
        (r.right i : ConvolutionDual R A).ofConv b := by
  rw [← (distributionAlgebraComul_eq_iff (μ := μ)).1 rfl a b, ← comul_distributionAlgebra, ← r.eq]
  simp [map_sum]

variable (R A) in
/-- **The Hopf pairing of functions with distributions.** Evaluation `⟨a, μ⟩ = μ a` pairs the
coordinate ring `A` of an affine monoid scheme with its bialgebra of distributions: the product of
each is dual to the comultiplication of the other, and the units are dual to the counits. As `A`
is commutative, this Hopf pairing is also a skew-Hopf pairing. -/
noncomputable def distributionAlgebraPairing : SkewHopfPairing R A (distributionAlgebra R A) where
  toLinearMap := ((WithConv.linearEquiv R (Module.Dual R A)).toLinearMap ∘ₗ
    (distributionAlgebra R A).val.toLinearMap).flip
  one_left μ := by simp
  one_right a := by simp
  mul_left a a' μ := by
    rw [← (ℛ R μ).eq, mul_comm a a']
    simp [map_sum, ofConv_coe_mul (ℛ R μ)]
  mul_right a μ ν := by
    rw [← (ℛ R a).eq]
    simp [map_sum, (ℛ R a).convMul_apply]

/-- The pairing of a function with a distribution is the value of the distribution on the
function. -/
@[simp]
theorem distributionAlgebraPairing_apply (a : A) (μ : distributionAlgebra R A) :
    distributionAlgebraPairing R A a μ = (μ : ConvolutionDual R A).ofConv a :=
  (rfl)

/-- The algebra map `μ ↦ ⟨-, μ⟩` attached to the pairing of functions with distributions is the
inclusion of the distributions in the convolution dual. -/
@[simp]
theorem toConvAlgHom_distributionAlgebraPairing :
    (distributionAlgebraPairing R A).toConvAlgHom = (distributionAlgebra R A).val :=
  AlgHom.ext fun μ ↦ ofConv_injective <| LinearMap.ext fun a ↦ by simp

/-! ### Primitive elements -/

/-- **The primitive elements of the bialgebra of distributions are the tangent vectors at the
identity**: a distribution `μ` satisfies `Δ μ = 1 ⊗ μ + μ ⊗ 1` and `ε μ = 0` exactly when it has
order at most one and vanishes at the constant function `1`. -/
theorem isPrimitiveElem_distributionAlgebra_iff {μ : distributionAlgebra R A} :
    _root_.Bialgebra.IsPrimitiveElem R μ ↔
      (μ : ConvolutionDual R A) ∈ distributions R A 1 ∧
        (μ : ConvolutionDual R A).ofConv 1 = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h, h1⟩ ↦ ⟨by simpa using h1, ?_⟩⟩
  · have h1 : (μ : ConvolutionDual R A).ofConv 1 = 0 := by simpa using h.counit_eq_zero
    refine ⟨mem_distributions_one_iff.2 fun a b ↦ ?_, h1⟩
    have := (distributionAlgebraComul_eq_iff (μ := μ)).1 h.comul_eq_tmul_add_tmul a b
    simp [← this, h1]
  · rw [comul_distributionAlgebra, distributionAlgebraComul_eq_iff]
    intro a b
    simp [mem_distributions_one_iff.1 h a b, h1]

end Bialgebra

section HopfAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
  [∀ n, Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
  [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]

/-- The antipodes of the coordinate ring of an affine group scheme and of its Hopf algebra of
distributions are adjoint for the pairing of functions with distributions. -/
theorem distributionAlgebraPairing_antipode (a : A) (μ : distributionAlgebra R A) :
    distributionAlgebraPairing R A (HopfAlgebraStruct.antipode R a) μ =
      distributionAlgebraPairing R A a (HopfAlgebraStruct.antipode R μ) := by
  simp

end HopfAlgebra

end Bialgebra

/-! ### The action of distributions on tensor products, trivial comodules and duals -/

namespace Comodule

open _root_.TauCeti.Bialgebra

section Bialgebra

variable {R A M N : Type*} [CommRing R] [CommRing A] [Bialgebra R A]
  [∀ n, Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
  [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- On the trivial comodule, a distribution acts by its counit. -/
theorem convolutionAction_distributionAlgebra_trivial (μ : distributionAlgebra R A) (m : M) :
    letI : Comodule R A M := trivial
    convolutionAction (R := R) (C := A) (M := M) (μ : ConvolutionDual R A) m =
      counit (R := R) μ • m := by
  rw [convolutionAction_trivial, counit_distributionAlgebra]

variable [Comodule R A M] [Comodule R A N]

/-- **The action of distributions on a tensor product of comodules** is the tensor product action
through the comultiplication of distributions: for any representation `Δ μ = ∑ᵢ μᵢ' ⊗ μᵢ''`,
`μ ⇀ (m ⊗ n) = ∑ᵢ (μᵢ' ⇀ m) ⊗ (μᵢ'' ⇀ n)`. -/
theorem convolutionAction_distributionAlgebra_tensor_tmul {μ : distributionAlgebra R A}
    {ι : Type*} (r : Repr R μ ι) (m : M) (n : N) :
    letI : Comodule R A (M ⊗[R] N) := tensor R A M N
    convolutionAction (R := R) (C := A) (M := M ⊗[R] N) (μ : ConvolutionDual R A) (m ⊗ₜ[R] n) =
      ∑ i ∈ r.index,
        convolutionAction (R := R) (C := A) (M := M) (r.left i : ConvolutionDual R A) m ⊗ₜ[R]
          convolutionAction (R := R) (C := A) (M := N) (r.right i : ConvolutionDual R A) n :=
  convolutionAction_tensor_tmul r.index (ofConv_coe_mul r) m n

/-- **The action of distributions on a tensor product of comodules**, as an equality of algebra
maps: the action on `M ⊗ N` is the comultiplication of the bialgebra of distributions followed by
the actions on `M` and on `N`. -/
theorem convolutionAction_comp_val_distributionAlgebra_tensor :
    letI : Comodule R A (M ⊗[R] N) := tensor R A M N
    (convolutionAction (R := R) (C := A) (M := M ⊗[R] N)).comp (distributionAlgebra R A).val =
      (Module.endTensorEndAlgHom (R := R) (S := R) (A := R)).comp
        ((Algebra.TensorProduct.map
            ((convolutionAction (R := R) (C := A) (M := M)).comp (distributionAlgebra R A).val)
            ((convolutionAction (R := R) (C := A) (M := N)).comp
              (distributionAlgebra R A).val)).comp
          (_root_.Bialgebra.comulAlgHom R (distributionAlgebra R A))) := by
  let : Comodule R A (M ⊗[R] N) := tensor R A M N
  refine AlgHom.ext fun μ ↦ TensorProduct.ext' fun m n ↦ ?_
  rw [AlgHom.comp_apply, Subalgebra.coe_val,
    convolutionAction_distributionAlgebra_tensor_tmul (ℛ R μ), AlgHom.comp_apply,
    AlgHom.comp_apply, _root_.Bialgebra.comulAlgHom_apply, ← (ℛ R μ).eq]
  simp [map_sum, Module.endTensorEndAlgHom_apply]

end Bialgebra

section HopfAlgebra

variable {R A M : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
  [∀ n, Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
  [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
  [AddCommMonoid M] [Module R M] [Comodule R A M] [Module.Finite R M] [Module.Projective R M]

/-- **The action of distributions on the dual comodule** is the contragredient action through the
antipode of the Hopf algebra of distributions: `(μ ⇀ φ)(m) = φ(S μ ⇀ m)`. -/
theorem convolutionAction_distributionAlgebra_dual (μ : distributionAlgebra R A) :
    letI : Comodule R A (Module.Dual R M) := dual R A M
    convolutionAction (R := R) (C := A) (M := Module.Dual R M) (μ : ConvolutionDual R A) =
      (convolutionAction (R := R) (C := A) (M := M)
        ((HopfAlgebraStruct.antipode R μ : distributionAlgebra R A) :
          ConvolutionDual R A)).dualMap := by
  let : Comodule R A (Module.Dual R M) := dual R A M
  have h : toConv ((μ : ConvolutionDual R A).ofConv ∘ₗ HopfAlgebraStruct.antipode R) =
      ((HopfAlgebraStruct.antipode R μ : distributionAlgebra R A) : ConvolutionDual R A) :=
    ofConv_injective <| LinearMap.ext fun a ↦ by simp
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun m ↦ ?_
  rw [convolutionAction_dual_apply, LinearMap.dualMap_apply, h]

end HopfAlgebra

end Comodule

end TauCeti
