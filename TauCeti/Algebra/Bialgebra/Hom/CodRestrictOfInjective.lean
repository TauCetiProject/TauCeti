/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Algebra.Hom.CodRestrictOfInjective

/-!
# Factoring a bialgebra morphism through an injective morphism

Let `A`, `B` and `C` be bialgebras over a commutative semiring `R`. Let `i : B → C` be a morphism of
bialgebras such that `i ⊗ i : B ⊗ B → C ⊗ C` is injective. Then `i` is injective too. A morphism of
bialgebras `f : A → C` whose values lie in the range of `i` factors uniquely through `i`, and the
factorization `A → B` is again a morphism of bialgebras. This is the bialgebra version of
`AlgHom.codRestrictOfInjective`. Injectivity of `i ⊗ i` is what transfers the compatibility with the
comultiplications from `f` to its factorization. It holds if `i` is injective and `B` and `C` are
flat, and also if `i` is faithfully flat.

For coordinate rings of affine groups, `i` presents a quotient `G → Q` and `f` a homomorphism
`G → K`; the factorization is the induced homomorphism `Q → K`.

## Main declarations

* `BialgHom.codRestrictOfInjectiveTensor`: the factorization of `f` through `i`, for injective
  `i ⊗ i`, with its composite `BialgHom.codRestrictOfInjectiveTensor_comp` with `i` and its
  uniqueness `BialgHom.eq_codRestrictOfInjectiveTensor`.
* `BialgHom.codRestrictOfInjective`: the factorization of `f` through an injective `i`, for flat
  `B` and `C`.
* `BialgHom.codRestrictOfInjective_toAlgHom`: on underlying algebras it is
  `AlgHom.codRestrictOfInjective`.
* `BialgHom.codRestrictOfInjective_comp_apply` and `BialgHom.codRestrictOfInjective_comp`:
  composing the factorization with `i` recovers `f`.
* `BialgHom.eq_codRestrictOfInjective`: the factorization is unique.
-/

public section

open scoped TensorProduct

namespace BialgHom

variable {R A B C : Type*} [CommSemiring R]
  [Semiring A] [Bialgebra R A]
  [Semiring B] [Bialgebra R B]
  [Semiring C] [Bialgebra R C]

section Tensor

/-- A morphism of bialgebras `i` is injective if `i ⊗ i` is. -/
theorem injective_of_injective_tensorProductMap (i : B →ₐc[R] C)
    (hinj : Function.Injective (Algebra.TensorProduct.map (i : B →ₐ[R] C) (i : B →ₐ[R] C))) :
    Function.Injective i := fun x y hxy ↦ by
  have h : x ⊗ₜ[R] (1 : B) = y ⊗ₜ[R] 1 := hinj (by simp [hxy])
  simpa using congrArg (TensorProduct.rid R B ∘ (Coalgebra.counit (R := R) (A := B)).lTensor B) h

/-- The factorization of a bialgebra morphism `f : A → C` through a bialgebra morphism `i : B → C`
whose range contains the values of `f`, as a morphism of bialgebras `A → B`, when `i ⊗ i` is
injective. For injective `i` and flat `B` and `C` use `BialgHom.codRestrictOfInjective`. -/
noncomputable def codRestrictOfInjectiveTensor (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hinj : Function.Injective (Algebra.TensorProduct.map (i : B →ₐ[R] C) (i : B →ₐ[R] C)))
    (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) : A →ₐc[R] B :=
  have hi := i.injective_of_injective_tensorProductMap hinj
  have hg := (f : A →ₐ[R] C).codRestrictOfInjective_comp (i : B →ₐ[R] C) hi hf
  .ofAlgHom ((f : A →ₐ[R] C).codRestrictOfInjective (i : B →ₐ[R] C) hi hf)
    (by rw [← counitAlgHom_comp i, AlgHom.comp_assoc, hg, counitAlgHom_comp])
    (by
      refine (AlgHom.cancel_left hinj).mp ?_
      rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, hg, map_comp_comulAlgHom,
        ← AlgHom.comp_assoc, map_comp_comulAlgHom, AlgHom.comp_assoc, hg])

variable (f : A →ₐc[R] C) (i : B →ₐc[R] C)
  (hinj : Function.Injective (Algebra.TensorProduct.map (i : B →ₐ[R] C) (i : B →ₐ[R] C)))
  (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range)

/-- The algebra homomorphism underlying the factorization of `f` through `i` is
`AlgHom.codRestrictOfInjective`. -/
@[simp]
theorem codRestrictOfInjectiveTensor_toAlgHom :
    (f.codRestrictOfInjectiveTensor i hinj hf : A →ₐ[R] B) =
      (f : A →ₐ[R] C).codRestrictOfInjective (i : B →ₐ[R] C)
        (i.injective_of_injective_tensorProductMap hinj) hf :=
  AlgHom.ext fun a ↦ by rw [coe_toAlgHom, codRestrictOfInjectiveTensor, ofAlgHom_apply]

/-- Applying `i` to the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjectiveTensor_comp_apply (a : A) :
    i (f.codRestrictOfInjectiveTensor i hinj hf a) = f a := by
  rw [codRestrictOfInjectiveTensor, ofAlgHom_apply]
  exact (f : A →ₐ[R] C).codRestrictOfInjective_comp_apply (i : B →ₐ[R] C) _ hf a

/-- Composing `i` with the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjectiveTensor_comp :
    i.comp (f.codRestrictOfInjectiveTensor i hinj hf) = f :=
  BialgHom.ext fun a ↦ codRestrictOfInjectiveTensor_comp_apply f i hinj hf a

variable {f i}

/-- The factorization of `f` through `i` is the only morphism whose composite with `i` is `f`. -/
theorem eq_codRestrictOfInjectiveTensor {g : A →ₐc[R] B} (hg : i.comp g = f) :
    g = f.codRestrictOfInjectiveTensor i hinj hf :=
  BialgHom.ext fun a ↦ i.injective_of_injective_tensorProductMap hinj <| by
    rw [codRestrictOfInjectiveTensor_comp_apply, ← hg, comp_apply]

end Tensor

variable [Module.Flat R B] [Module.Flat R C]

/-- The factorization of a bialgebra morphism `f : A → C` through an injective bialgebra morphism
`i : B → C` whose range contains the values of `f`, as a morphism of bialgebras `A → B`, for flat
`B` and `C`. -/
noncomputable def codRestrictOfInjective (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) : A →ₐc[R] B :=
  f.codRestrictOfInjectiveTensor i (TensorProduct.map_injective_of_flat_flat _ _ hi hi) hf

/-- The algebra homomorphism underlying the factorization of `f` through `i` is
`AlgHom.codRestrictOfInjective`. -/
@[simp]
theorem codRestrictOfInjective_toAlgHom (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) :
    (f.codRestrictOfInjective i hi hf : A →ₐ[R] B) =
      (f : A →ₐ[R] C).codRestrictOfInjective (i : B →ₐ[R] C) hi hf :=
  codRestrictOfInjectiveTensor_toAlgHom f i _ hf

/-- Applying `i` to the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjective_comp_apply (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) (a : A) :
    i (f.codRestrictOfInjective i hi hf a) = f a :=
  codRestrictOfInjectiveTensor_comp_apply f i _ hf a

/-- Composing `i` with the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjective_comp (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) :
    i.comp (f.codRestrictOfInjective i hi hf) = f :=
  BialgHom.ext fun a ↦ codRestrictOfInjective_comp_apply f i hi hf a

/-- The factorization of `f` through `i` is the only morphism whose composite with `i` is `f`. -/
theorem eq_codRestrictOfInjective {f : A →ₐc[R] C} {i : B →ₐc[R] C}
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) {g : A →ₐc[R] B}
    (hg : i.comp g = f) : g = f.codRestrictOfInjective i hi hf :=
  eq_codRestrictOfInjectiveTensor _ hf hg

end BialgHom
