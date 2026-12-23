/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Flat.Basic

/-!
# Factoring a bialgebra morphism through an injective morphism

Let `A`, `B` and `C` be bialgebras over a commutative semiring `R`, with `B` and `C` flat. A
morphism of bialgebras `f : A → C` whose values lie in the range of an injective morphism
`i : B → C` factors uniquely through `i`, and the factorization `A → B` is again a morphism of
bialgebras. This is the bialgebra version of `LinearMap.codRestrictOfInjective`. Flatness makes
`i ⊗ i : B ⊗ B → C ⊗ C` injective, which is what transfers the compatibility with the
comultiplications from `f` to its factorization.

For coordinate rings of affine groups, `i` presents a quotient `G → Q` and `f` a homomorphism
`G → K`; the factorization is the induced homomorphism `Q → K`.

## Main declarations

* `BialgHom.codRestrictOfInjective`: the factorization of `f` through `i`.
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

/-- The algebra map underlying `codRestrictOfInjective`. -/
private noncomputable def codRestrictOfInjectiveAlgHom (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) : A →ₐ[R] B :=
  (AlgEquiv.ofInjective (i : B →ₐ[R] C) hi).symm.toAlgHom.comp ((f : A →ₐ[R] C).codRestrict _ hf)

private theorem comp_codRestrictOfInjectiveAlgHom (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) :
    (i : B →ₐ[R] C).comp (codRestrictOfInjectiveAlgHom f i hi hf) = f := by
  ext a
  rw [AlgHom.comp_apply, codRestrictOfInjectiveAlgHom, AlgHom.comp_apply,
    ← AlgEquiv.ofInjective_apply (i : B →ₐ[R] C) hi, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply]
  exact AlgHom.coe_codRestrict (f : A →ₐ[R] C) _ hf a

variable [Module.Flat R B] [Module.Flat R C]

/-- The factorization of a bialgebra morphism `f : A → C` through an injective bialgebra morphism
`i : B → C` whose range contains the values of `f`, as a morphism of bialgebras `A → B`. -/
noncomputable def codRestrictOfInjective (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) : A →ₐc[R] B :=
  have hg := comp_codRestrictOfInjectiveAlgHom f i hi hf
  .ofAlgHom (codRestrictOfInjectiveAlgHom f i hi hf)
    (by rw [← counitAlgHom_comp i, AlgHom.comp_assoc, hg, counitAlgHom_comp])
    (by
      have hinj : Function.Injective
          (Algebra.TensorProduct.map (i : B →ₐ[R] C) (i : B →ₐ[R] C)) :=
        TensorProduct.map_injective_of_flat_flat _ _ hi hi
      refine (AlgHom.cancel_left hinj).mp ?_
      rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, hg, map_comp_comulAlgHom,
        ← AlgHom.comp_assoc, map_comp_comulAlgHom, AlgHom.comp_assoc, hg])

/-- Applying `i` to the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjective_comp_apply (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) (a : A) :
    i (f.codRestrictOfInjective i hi hf a) = f a := by
  rw [codRestrictOfInjective, ofAlgHom_apply]
  exact DFunLike.congr_fun (comp_codRestrictOfInjectiveAlgHom f i hi hf) a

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
  BialgHom.ext fun a ↦ hi <| by
    rw [codRestrictOfInjective_comp_apply, ← hg, comp_apply]

end BialgHom
