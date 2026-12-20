/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.RingTheory.Finiteness.Descent
import TauCeti.RingTheory.Flat.ProjectiveDimension

/-!
# The contracted product of a torsor with a representation

Let `H` be a commutative Hopf algebra over `R` and `G = Spec H`. Let `A` be a commutative
`H`-comodule algebra and `B` an algebra that acts on `A` by coinvariants, so that
`Q = Spec A → Spec B` is invariant under `G`. For an `H`-comodule `V`, that is, a representation
of `G`, the tensor product `A ⊗[R] V` with the diagonal coaction is a relative Hopf module. Its
coinvariants `(A ⊗[R] V)^{co H}` are the `B`-module of the **contracted product** `Q ×^G V`
(`TauCeti.ComoduleAlgebra.contractedProduct`).

If `Q` is a `G`-torsor, that is, if `A` is faithfully flat over `B` and the Galois map of `A` is
bijective, then the contracted product is a form of `V`: after the base change to `A` it becomes
`A ⊗[R] V` (`TauCeti.ComoduleAlgebra.baseChangeContractedProductEquiv`). By faithfully flat descent
the contracted product of a finite projective comodule is finite projective, and the contracted
product is an exact functor on the short exact sequences that stay exact after tensoring with `A`,
for instance on those with a projective quotient.

## Main definitions

* `TauCeti.ComoduleAlgebra.contractedProduct`: the `B`-module `(A ⊗[R] V)^{co H}`.
* `TauCeti.ComoduleAlgebra.contractedProductMap`: its action on morphisms of comodules.
* `TauCeti.ComoduleAlgebra.baseChangeContractedProductEquiv`: the isomorphism
  `A ⊗[B] (A ⊗[R] V)^{co H} ≃ₗ[A] A ⊗[R] V` for a torsor.

## Main results

* `TauCeti.ComoduleAlgebra.finite_contractedProduct` and
  `TauCeti.ComoduleAlgebra.projective_contractedProduct`: the contracted product of a torsor with a
  finite projective comodule is finite projective.
* `TauCeti.ComoduleAlgebra.contractedProductMap_injective`,
  `TauCeti.ComoduleAlgebra.exact_contractedProductMap` and
  `TauCeti.ComoduleAlgebra.contractedProductMap_surjective`: exactness of the contracted product.

## References

* P. Deligne and J. S. Milne, *Tannakian Categories*, in *Hodge Cycles, Motives, and Shimura
  Varieties*, LNM 900, Springer, 1982, Theorem 3.2.
* P. Scholze and J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Annals of Mathematics
  Studies 207, 2020, Appendix to Lecture 19, Theorem 19.5.1.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993, §8.5.
-/

public section

open scoped TensorProduct

namespace TauCeti

open Comodule (coact)

-- The diagonal coaction on a tensor product is not a global instance; see `Comodule.tensor`.
attribute [local instance] Comodule.tensor

attribute [local instance] IsRelativeHopfModule.tensor

namespace ComoduleAlgebra

section Semiring

variable {R H A : Type*} (B V : Type*) {W X : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommSemiring B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]
  [AddCommMonoid V] [Module R V] [Comodule R H V] [AddCommMonoid W] [Module R W] [Comodule R H W]
  [AddCommMonoid X] [Module R X] [Comodule R H X]
  (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)

/-- The **contracted product** of `Spec A` with the representation `V` of `Spec H`: the
`B`-submodule `(A ⊗[R] V)^{co H}` of the coinvariants of `A ⊗[R] V` for the diagonal coaction, for
an algebra `B` acting on `A` by coinvariants. -/
noncomputable def contractedProduct : Submodule B (A ⊗[R] V) :=
  IsRelativeHopfModule.coinvariants (A := A) B (A ⊗[R] V) hB

variable {B V}

@[simp]
theorem mem_contractedProduct {x : A ⊗[R] V} :
    x ∈ contractedProduct B V hB ↔
      Comodule.tensorCoact (R := R) (C := H) x = x ⊗ₜ (1 : H) := by
  rw [contractedProduct, IsRelativeHopfModule.mem_coinvariants, Comodule.tensor_coact]

/-- A morphism of comodules `f : V → W` maps the contracted product with `V` to the contracted
product with `W`. -/
theorem lTensor_mem_contractedProduct (f : Comodule.Hom R H V W) {x : A ⊗[R] V}
    (hx : x ∈ contractedProduct B V hB) :
    f.toLinearMap.lTensor A x ∈ contractedProduct B W hB := by
  rw [mem_contractedProduct] at hx ⊢
  have h := LinearMap.congr_fun (Comodule.tensorCoact_natural (Comodule.Hom.id R H A) f) x
  simp only [LinearMap.comp_apply, hx, TensorProduct.map_tmul, LinearMap.id_apply,
    Comodule.Hom.id_toLinearMap] at h
  exact h.symm

/-- The action of the contracted product on a morphism of comodules `f : V → W`, the restriction of
`a ⊗ v ↦ a ⊗ f v`. -/
noncomputable def contractedProductMap (f : Comodule.Hom R H V W) :
    contractedProduct B V hB →ₗ[B] contractedProduct B W hB :=
  (TensorProduct.AlgebraTensorModule.lTensor B A f.toLinearMap).restrict
    fun _ hx ↦ lTensor_mem_contractedProduct hB f hx

@[simp]
theorem coe_contractedProductMap (f : Comodule.Hom R H V W) (x : contractedProduct B V hB) :
    (contractedProductMap hB f x : A ⊗[R] W) = f.toLinearMap.lTensor A x :=
  (rfl)

/-- The identity of `V` acts as the identity. -/
-- Simplify before `ComoduleCat.ofHom_id` rewrites the identity in categorical form.
@[simp↓]
theorem contractedProductMap_id :
    contractedProductMap hB (Comodule.Hom.id R H V) = LinearMap.id := by
  ext x
  simp

/-- The contracted product is compatible with the composition of morphisms of comodules. -/
-- Simplify before `ComoduleCat.ofHom_comp` rewrites the composite in categorical form.
@[simp↓]
theorem contractedProductMap_comp (g : Comodule.Hom R H W X) (f : Comodule.Hom R H V W) :
    contractedProductMap hB (g.comp f) =
      contractedProductMap hB g ∘ₗ contractedProductMap hB f := by
  ext x
  simp [LinearMap.lTensor_comp_apply]

/-- The contracted product preserves the injectivity of `f` when tensoring with `A` does, for
instance when `A` is flat over `R` or `f` has a linear retraction. -/
theorem contractedProductMap_injective {f : Comodule.Hom R H V W}
    (hf : Function.Injective (f.toLinearMap.lTensor A)) :
    Function.Injective (contractedProductMap hB f) := fun x y hxy ↦
  Subtype.ext <| hf <| by simpa using congrArg Subtype.val hxy

end Semiring

section Torsor

variable {R H A B V W X : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]
  [AddCommMonoid V] [Module R V] [Comodule R H V] [AddCommMonoid W] [Module R W] [Comodule R H W]
  [AddCommMonoid X] [Module R X] [Comodule R H X]
  {hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A}

section Flat

variable [Module.Flat B A]

variable (V) in
/-- **The contracted product is a form of `V`.** If `A` is flat over `B` and the Galois map of `A`
is bijective, then `a ⊗ x ↦ a • x` is an isomorphism from the base change of the contracted product
to `A` onto `A ⊗[R] V`. -/
noncomputable def baseChangeContractedProductEquiv
    (hβ : Function.Bijective (galoisMap B hB)) :
    A ⊗[B] contractedProduct B V hB ≃ₗ[A] A ⊗[R] V :=
  IsRelativeHopfModule.baseChangeCoinvariantsEquiv hβ

@[simp]
theorem baseChangeContractedProductEquiv_tmul (hβ : Function.Bijective (galoisMap B hB)) (a : A)
    (x : contractedProduct B V hB) :
    baseChangeContractedProductEquiv V hβ (a ⊗ₜ x) = a • (x : A ⊗[R] V) :=
  IsRelativeHopfModule.baseChangeCoinvariantsEquiv_tmul hβ a x

/-- The isomorphism `TauCeti.ComoduleAlgebra.baseChangeContractedProductEquiv` is natural in the
comodule: it identifies the base change of `contractedProductMap hB f` with the base change of
`f`. -/
theorem baseChangeContractedProductEquiv_comp_lTensor (hβ : Function.Bijective (galoisMap B hB))
    (f : Comodule.Hom R H V W) :
    (baseChangeContractedProductEquiv W hβ).toLinearMap ∘ₗ
        TensorProduct.AlgebraTensorModule.lTensor A A (contractedProductMap hB f) =
      TensorProduct.AlgebraTensorModule.lTensor A A f.toLinearMap ∘ₗ
        (baseChangeContractedProductEquiv V hβ).toLinearMap := by
  ext x
  simp

/-- The isomorphism `TauCeti.ComoduleAlgebra.baseChangeContractedProductEquiv` is natural in the
comodule, on elements. -/
theorem baseChangeContractedProductEquiv_lTensor (hβ : Function.Bijective (galoisMap B hB))
    (f : Comodule.Hom R H V W) (x : A ⊗[B] contractedProduct B V hB) :
    baseChangeContractedProductEquiv W hβ ((contractedProductMap hB f).lTensor A x) =
      f.toLinearMap.lTensor A (baseChangeContractedProductEquiv V hβ x) :=
  LinearMap.congr_fun (baseChangeContractedProductEquiv_comp_lTensor hβ f) x

end Flat

variable [Module.FaithfullyFlat B A]

/-- The contracted product of a torsor with a finite projective comodule is a finitely presented
module. -/
private theorem finitePresentation_contractedProduct [Module.Finite R V] [Module.Projective R V]
    (hβ : Function.Bijective (galoisMap B hB)) :
    Module.FinitePresentation B (contractedProduct B V hB) := by
  -- The descent lemmas need an additive group.
  let _ : AddCommGroup (contractedProduct B V hB) := Module.addCommMonoidToAddCommGroup B
  let _ : AddCommGroup (A ⊗[R] V) := Module.addCommMonoidToAddCommGroup A
  have : Module.FinitePresentation A (A ⊗[R] V) := Module.finitePresentation_of_projective _ _
  have : Module.FinitePresentation A (A ⊗[B] contractedProduct B V hB) :=
    Module.FinitePresentation.of_equiv (baseChangeContractedProductEquiv V hβ).symm
  exact Module.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat A

/-- The contracted product of a torsor with a finite projective comodule is a finite module. -/
theorem finite_contractedProduct [Module.Finite R V] [Module.Projective R V]
    (hβ : Function.Bijective (galoisMap B hB)) : Module.Finite B (contractedProduct B V hB) :=
  have := finitePresentation_contractedProduct (V := V) hβ
  inferInstance

/-- The contracted product of a torsor with a finite projective comodule is a projective module. -/
theorem projective_contractedProduct [Module.Finite R V] [Module.Projective R V]
    (hβ : Function.Bijective (galoisMap B hB)) :
    Module.Projective B (contractedProduct B V hB) := by
  -- The descent lemmas need an additive group.
  let _ : AddCommGroup (contractedProduct B V hB) := Module.addCommMonoidToAddCommGroup B
  have := finitePresentation_contractedProduct (V := V) hβ
  have : Module.Projective A (A ⊗[B] contractedProduct B V hB) :=
    .of_equiv (baseChangeContractedProductEquiv V hβ).symm
  exact Module.Projective.of_projective_tensorProduct B _ A

/-- The contracted product with a torsor preserves the surjectivity of `f` when tensoring with `A`
does, in particular when `f` is surjective (`LinearMap.lTensor_surjective`). -/
theorem contractedProductMap_surjective (hβ : Function.Bijective (galoisMap B hB))
    {f : Comodule.Hom R H V W} (hf : Function.Surjective (f.toLinearMap.lTensor A)) :
    Function.Surjective (contractedProductMap hB f) := by
  -- The lemmas on faithfully flat modules need additive groups.
  let _ : AddCommGroup (contractedProduct B V hB) := Module.addCommMonoidToAddCommGroup B
  let _ : AddCommGroup (contractedProduct B W hB) := Module.addCommMonoidToAddCommGroup B
  rw [← Module.FaithfullyFlat.lTensor_surjective_iff_surjective B A,
    ← EquivLike.comp_surjective _ (baseChangeContractedProductEquiv W hβ)]
  simpa only [Function.comp_def, baseChangeContractedProductEquiv_lTensor] using
    hf.comp (baseChangeContractedProductEquiv V hβ).surjective

/-- The contracted product with a torsor preserves the exactness of `V → W → X` when tensoring with
`A` does, for instance when `A` is flat over `R`. -/
theorem exact_contractedProductMap (hβ : Function.Bijective (galoisMap B hB))
    {f : Comodule.Hom R H V W} {g : Comodule.Hom R H W X}
    (h : Function.Exact (f.toLinearMap.lTensor A) (g.toLinearMap.lTensor A)) :
    Function.Exact (contractedProductMap hB f) (contractedProductMap hB g) := by
  -- The lemmas on faithfully flat modules need additive groups.
  let _ : AddCommGroup (contractedProduct B V hB) := Module.addCommMonoidToAddCommGroup B
  let _ : AddCommGroup (contractedProduct B W hB) := Module.addCommMonoidToAddCommGroup B
  let _ : AddCommGroup (contractedProduct B X hB) := Module.addCommMonoidToAddCommGroup B
  rw [← Module.FaithfullyFlat.lTensor_exact_iff_exact B A]
  exact (Function.Exact.iff_of_ladder_linearEquiv
    (baseChangeContractedProductEquiv_comp_lTensor hβ f).symm
    (baseChangeContractedProductEquiv_comp_lTensor hβ g).symm).1 h

end Torsor

section Exact

variable {R H A B V W X : Type*} [CommRing R] [CommSemiring H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A] [Module.FaithfullyFlat B A]
  [AddCommGroup V] [Module R V] [Comodule R H V] [AddCommGroup W] [Module R W] [Comodule R H W]
  [AddCommGroup X] [Module R X] [Comodule R H X]
  {hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A}

/-- The contracted product with a torsor is right exact: it preserves the exactness of
`V → W → X → 0`. -/
theorem exact_contractedProductMap_of_surjective (hβ : Function.Bijective (galoisMap B hB))
    {f : Comodule.Hom R H V W} {g : Comodule.Hom R H W X} (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    Function.Exact (contractedProductMap hB f) (contractedProductMap hB g) :=
  exact_contractedProductMap hβ (lTensor_exact A hfg hg)

end Exact

end ComoduleAlgebra

end TauCeti
