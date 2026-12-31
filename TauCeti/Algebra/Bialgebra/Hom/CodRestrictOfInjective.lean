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

Let `A`, `B` and `C` be bialgebras over a commutative semiring `R`. A morphism of bialgebras
`f : A → C` whose values lie in the range of an injective morphism `i : B → C` factors uniquely
through `i`. If `i ⊗ i : B ⊗ B → C ⊗ C` is injective too, then the factorization `A → B` is again a
morphism of bialgebras, since the compatibility with the comultiplications can be checked in
`C ⊗ C`. This is the bialgebra version of `AlgHom.codRestrictOfInjective`. The injectivity of
`i ⊗ i` is automatic if `B` and `C` are flat, and also if `i` is faithfully flat.

For coordinate rings of affine groups, `i` presents a quotient `G → Q` and `f` a homomorphism
`G → K`; the factorization is the induced homomorphism `Q → K`.

## Main declarations

* `BialgHom.injective_of_injective_tensorProductMap`: a morphism of bialgebras `i` is injective if
  `i ⊗ i` is.
* `BialgHom.codRestrictOfInjectiveTensorMap`: the factorization of `f` through `i`, if `i ⊗ i` is
  injective.
* `BialgHom.codRestrictOfInjective`: the same for flat `B` and `C`, if `i` is injective.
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

/-- A morphism of bialgebras `i : B → C` is injective if `i ⊗ i` is injective: the comultiplication
of `B` is injective by the counit law. -/
theorem injective_of_injective_tensorProductMap (i : B →ₐc[R] C)
    (hi : Function.Injective (Algebra.TensorProduct.map (i : B →ₐ[R] C) (i : B →ₐ[R] C))) :
    Function.Injective i := fun x y h ↦ by
  have key (b : B) : Algebra.TensorProduct.map (i : B →ₐ[R] C) (i : B →ₐ[R] C)
      (Coalgebra.comul (R := R) b) = Coalgebra.comul (R := R) (i b) :=
    AlgHom.congr_fun (map_comp_comulAlgHom i) b
  have hxy : Coalgebra.comul (R := R) x = Coalgebra.comul (R := R) y := hi (by rw [key, key, h])
  have h1 := congrArg (Coalgebra.counit.rTensor B) hxy
  rw [Coalgebra.rTensor_counit_comul, Coalgebra.rTensor_counit_comul] at h1
  simpa only [TensorProduct.lid_tmul, one_smul] using congrArg (TensorProduct.lid R B) h1

/-- The factorization of a bialgebra morphism `f : A → C` through a bialgebra morphism `i : B → C`
whose range contains the values of `f`, as a morphism of bialgebras `A → B`. The map `i ⊗ i` has to
be injective, and then `i` is injective too. For flat `B` and `C` see `codRestrictOfInjective`. -/
noncomputable def codRestrictOfInjectiveTensorMap (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective (Algebra.TensorProduct.map (i : B →ₐ[R] C) (i : B →ₐ[R] C)))
    (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) : A →ₐc[R] B :=
  have hi' := i.injective_of_injective_tensorProductMap hi
  have hg := (f : A →ₐ[R] C).codRestrictOfInjective_comp (i : B →ₐ[R] C) hi' hf
  .ofAlgHom ((f : A →ₐ[R] C).codRestrictOfInjective (i : B →ₐ[R] C) hi' hf)
    (by rw [← counitAlgHom_comp i, AlgHom.comp_assoc, hg, counitAlgHom_comp])
    (by
      refine (AlgHom.cancel_left hi).mp ?_
      rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, hg, map_comp_comulAlgHom,
        ← AlgHom.comp_assoc, map_comp_comulAlgHom, AlgHom.comp_assoc, hg])

/-- The algebra homomorphism underlying the factorization of `f` through `i` is
`AlgHom.codRestrictOfInjective`. -/
@[simp]
theorem codRestrictOfInjectiveTensorMap_toAlgHom (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective (Algebra.TensorProduct.map (i : B →ₐ[R] C) (i : B →ₐ[R] C)))
    (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) :
    (f.codRestrictOfInjectiveTensorMap i hi hf : A →ₐ[R] B) =
      (f : A →ₐ[R] C).codRestrictOfInjective (i : B →ₐ[R] C)
        (i.injective_of_injective_tensorProductMap hi) hf :=
  AlgHom.ext fun a ↦ by rw [coe_toAlgHom, codRestrictOfInjectiveTensorMap, ofAlgHom_apply]

/-- Applying `i` to the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjectiveTensorMap_comp_apply (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective (Algebra.TensorProduct.map (i : B →ₐ[R] C) (i : B →ₐ[R] C)))
    (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) (a : A) :
    i (f.codRestrictOfInjectiveTensorMap i hi hf a) = f a := by
  rw [codRestrictOfInjectiveTensorMap, ofAlgHom_apply]
  exact (f : A →ₐ[R] C).codRestrictOfInjective_comp_apply (i : B →ₐ[R] C) _ hf a

/-- Composing `i` with the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjectiveTensorMap_comp (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective (Algebra.TensorProduct.map (i : B →ₐ[R] C) (i : B →ₐ[R] C)))
    (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) :
    i.comp (f.codRestrictOfInjectiveTensorMap i hi hf) = f :=
  BialgHom.ext fun a ↦ codRestrictOfInjectiveTensorMap_comp_apply f i hi hf a

variable [Module.Flat R B] [Module.Flat R C]

/-- The factorization of a bialgebra morphism `f : A → C` through an injective bialgebra morphism
`i : B → C` whose range contains the values of `f`, as a morphism of bialgebras `A → B`, for flat
`B` and `C`. -/
noncomputable def codRestrictOfInjective (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) : A →ₐc[R] B :=
  f.codRestrictOfInjectiveTensorMap i (TensorProduct.map_injective_of_flat_flat _ _ hi hi) hf

/-- The algebra homomorphism underlying the factorization of `f` through `i` is
`AlgHom.codRestrictOfInjective`. -/
@[simp]
theorem codRestrictOfInjective_toAlgHom (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) :
    (f.codRestrictOfInjective i hi hf : A →ₐ[R] B) =
      (f : A →ₐ[R] C).codRestrictOfInjective (i : B →ₐ[R] C) hi hf :=
  codRestrictOfInjectiveTensorMap_toAlgHom ..

/-- Applying `i` to the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjective_comp_apply (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) (a : A) :
    i (f.codRestrictOfInjective i hi hf a) = f a :=
  codRestrictOfInjectiveTensorMap_comp_apply ..

/-- Composing `i` with the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjective_comp (f : A →ₐc[R] C) (i : B →ₐc[R] C)
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) :
    i.comp (f.codRestrictOfInjective i hi hf) = f :=
  codRestrictOfInjectiveTensorMap_comp ..

/-- The factorization of `f` through `i` is the only morphism whose composite with `i` is `f`. -/
theorem eq_codRestrictOfInjective {f : A →ₐc[R] C} {i : B →ₐc[R] C}
    (hi : Function.Injective i) (hf : ∀ a, f a ∈ (i : B →ₐ[R] C).range) {g : A →ₐc[R] B}
    (hg : i.comp g = f) : g = f.codRestrictOfInjective i hi hf :=
  BialgHom.ext fun a ↦ hi <| by
    rw [codRestrictOfInjective_comp_apply, ← hg, comp_apply]

end BialgHom
