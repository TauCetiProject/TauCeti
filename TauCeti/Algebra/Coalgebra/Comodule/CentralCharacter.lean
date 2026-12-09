/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Vector
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Convolution
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# The central character of a simple comodule

A morphism of coalgebras `f : C →ₗc[k] D` is *cocentral* (`LinearMap.IsCocentral`, applied to the
underlying linear map) when

```text
  (f ⊗ id) (Δ x) = (f ⊗ id) (τ (Δ x))    for all x : C,
```

where `τ` exchanges the two factors of `C ⊗ C`. For the coordinate Hopf algebras of affine
groups this says that `f` is the comorphism of a homomorphism `Spec D ⟶ Spec C` with central
image; the inclusion of a central closed subgroup is the main example.

Corestricting a `C`-comodule `M` along a cocentral morphism gives a `D`-coaction whose
contractions against the functionals of `D` commute with the whole convolution action of the
dual of `C` (`LinearMap.IsCocentral.commute_toConv`). When `M` is simple and the base field is
algebraically closed, Schur's lemma makes each of these contractions a scalar, so the
corestricted coaction is `m ↦ m ⊗ χ` for a unique group-like element `χ` of `D`. For groups this
is the statement that a central subgroup acts on an irreducible representation through a
character, its central character.

## Main declarations

* `CoalgHom.existsUnique_groupLike_corestrictCoact_eq_tmul`: over an algebraically closed field,
  the corestriction of a simple comodule along a cocentral morphism has a single weight.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 12.54, for the case of a commutative group.
* M. Sweedler, *Hopf Algebras* (1969), Chapter 2.
-/

public section

open scoped TensorProduct

open TauCeti TauCeti.Comodule

namespace CoalgHom

variable {k C D M : Type*} [Field k] [IsAlgClosed k]
  [AddCommMonoid C] [Module k C] [Coalgebra k C] [AddCommMonoid D] [Module k D] [Coalgebra k D]
  [AddCommMonoid M] [Module k M] [Comodule k C M] [IsSimpleOrder (Subcomodule k C M)]

/-- **The central character of a simple comodule.** Over an algebraically closed field, the
corestriction of a simple comodule along a cocentral coalgebra morphism `f : C →ₗc[k] D` is
`m ↦ m ⊗ χ` for a unique group-like element `χ` of `D`.

For the coordinate Hopf algebras of affine groups: a central subgroup acts on an irreducible
representation through a character. -/
theorem existsUnique_groupLike_corestrictCoact_eq_tmul (f : C →ₗc[k] D)
    (hf : f.toLinearMap.IsCocentral) :
    ∃! χ : GroupLike k D, ∀ m : M, corestrictCoact f m = m ⊗ₜ[k] (χ : D) := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup D := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have : Module.Finite k M := finite_of_isSimpleOrder (C := C)
  have : Nontrivial M := nontrivial_of_isSimpleOrder k C M
  let : Comodule k D M := Corestrict f
  -- A contraction of the corestricted coaction is a contraction of the original one.
  have hcomponent (φ : Module.Dual k D) (m : M) :
      coactComponent (C := D) φ m = coactComponent (C := C) (φ ∘ₗ f.toLinearMap) m := by
    rw [coactComponent_apply, coactComponent_apply, corestrict_coact_apply,
      LinearMap.tensorComponent_map, LinearMap.id_apply]
  -- By Schur's lemma each such contraction is a scalar: it commutes with the convolution action.
  have hcomm (φ : Module.Dual k D) (θ : WithConv (C →ₗ[k] k)) (m : M) :
      coactComponent (C := C) (φ ∘ₗ f.toLinearMap) (convolutionAction (R := k) (C := C) θ m) =
        convolutionAction (R := k) (C := C) θ
          (coactComponent (C := C) (φ ∘ₗ f.toLinearMap) m) := by
    have h := LinearMap.congr_fun (((hf.comp φ).commute_toConv θ).map
      (convolutionAction (R := k) (C := C) (M := M))).eq m
    simpa only [mul_apply_eq_comp, convolutionAction_apply, WithConv.ofConv_toConv,
      ← coactComponent_apply] using h
  have hscalar (φ : Module.Dual k D) : ∃ c : k, ∀ m : M, coactComponent (C := D) φ m = c • m := by
    obtain ⟨c, hc⟩ := isIrreducible_convolutionAction.exists_forall_apply_eq_smul
      (coactComponent (C := C) (M := M) (φ ∘ₗ f.toLinearMap)) (hcomm φ)
    exact ⟨c, fun m ↦ (hcomponent φ m).trans (hc m)⟩
  choose c hc using hscalar
  -- Read the scalars off a matrix coefficient of a nonzero vector.
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k hm₀
  have hχ (φ : Module.Dual k D) : φ (matrixCoefficient (C := D) ψ m₀) = c φ := by
    rw [LinearMap.apply_matrixCoefficient, hc, map_smul, hψ, smul_eq_mul, mul_one]
  have hcoact (m : M) :
      coact (R := k) (C := D) m = m ⊗ₜ[k] matrixCoefficient (C := D) ψ m₀ := by
    apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
    intro φ
    rw [← coactComponent_apply, hc, LinearMap.tensorComponent_tmul, hχ]
  refine ⟨⟨_, isGroupLikeElem_of_coact_eq_tmul hm₀ (hcoact m₀)⟩, hcoact, fun χ hχ' ↦ ?_⟩
  exact GroupLike.val_injective (eq_of_coact_eq_tmul hm₀ (hχ' m₀) (hcoact m₀))

end CoalgHom
