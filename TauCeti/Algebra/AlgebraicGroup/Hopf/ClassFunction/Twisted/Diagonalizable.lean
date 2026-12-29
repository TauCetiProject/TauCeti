/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Basic
public import TauCeti.GroupTheory.FixedSubgroup
import TauCeti.Algebra.Algebra.Subalgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Basis
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Twisted class functions of a diagonalizable group

Let `f` be an endomorphism of a commutative group `X`, and let `σ` be the endomorphism of the
diagonalizable group `D(X)` over a commutative semiring `R` that it induces. Twisted conjugation by
a point `s` multiplies a point `t` by `s / σ(s)`, and it scales the value of a character `x` by the
value of `x / f x` at `s`. So a function on `D(X)` is a twisted class function exactly when it is a
combination of characters fixed by `f`. The twisted class functions form the group algebra of the
subgroup `X ^ f` of fixed characters, the coordinate ring of the quotient of `D(X)` by the elements
`s / σ(s)`.

If `D(X)` is the maximal torus of the dual group of an unramified reductive group over a local field
and `σ` is the action of Frobenius, then this quotient is the relative dual torus.

## Main definitions

* `TauCeti.DiagonalizableGroup.fixedCharactersEquiv`: the isomorphism from `R[X ^ f]` to the algebra
  of twisted class functions.

## Main results

* `TauCeti.DiagonalizableGroup.mem_twistedClassFunctions_iff_forall_coeff`: twisted class
  functions are the combinations of fixed characters.
-/

public section

open BialgHom MonoidAlgebra WithConv
open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

variable {R X : Type*} [CommSemiring R] [CommGroup X] {f : X →* X}

/-- The coordinate map of twisted conjugation on a diagonalizable group: the conjugating variable
occurs through the character `x⁻¹ * f x`. -/
@[simp]
theorem twoSidedTranslationCoactAlgHom_single (x : X) (r : R) :
    BialgHom.twoSidedTranslationCoactAlgHom (.id R (MonoidAlgebra R X)) (mapDomainBialgHom R f)
      (single x r) = single x r ⊗ₜ[R] single (x⁻¹ * f x) 1 := by
  suffices h : BialgHom.twoSidedTranslationCoactAlgHom (.id R (MonoidAlgebra R X))
      (mapDomainBialgHom R f) (single x 1) = single x 1 ⊗ₜ[R] single (x⁻¹ * f x) 1 by
    rw [← mul_one r, ← smul_eq_mul, ← smul_single, map_smul, h, TensorProduct.smul_tmul']
  have h := congrArg (fun p ↦ (charOfPoint p.ofConv x : MonoidAlgebra R X ⊗[R] MonoidAlgebra R X))
    (BialgHom.toConv_twoSidedTranslationCoactAlgHom (.id R (MonoidAlgebra R X))
      (mapDomainBialgHom R f))
  simpa [Algebra.TensorProduct.tmul_mul_tmul, single_mul_single] using h

/-- **Twisted class functions of a diagonalizable group.** A function on `D(X)` is invariant under
twisted conjugation exactly when all characters that occur in it are fixed by `f`. -/
theorem mem_twistedClassFunctions_iff_forall_coeff {p : MonoidAlgebra R X} :
    p ∈ twistedClassFunctions (mapDomainBialgHom R f) ↔ ∀ x, p.coeff x ≠ 0 → f x = x := by
  -- The characters are a basis of weight vectors, and `x` has the weight `x⁻¹ * f x`.
  let := twoSidedTranslationComoduleAlgebra (.id R (MonoidAlgebra R X)) (mapDomainBialgHom R f)
  have hb (x : X) : MonoidAlgebra.basis X R x ∈
      Comodule.weightSpace R X (MonoidAlgebra R X) (x⁻¹ * f x) := by
    rw [Comodule.mem_weightSpace, twoSidedTranslationComoduleAlgebra_coact_apply, basis_apply,
      twoSidedTranslationCoactAlgHom_single]
  rw [mem_twistedClassFunctions_iff, ← twoSidedTranslationComoduleAlgebra_coact_apply, one_def,
    ← Comodule.mem_weightSpace, (MonoidAlgebra.basis X R).comoduleWeightSpace_eq_span _ hb,
    Module.Basis.mem_span_image]
  simp only [basis_repr, Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff,
    Set.mem_ofPred_eq, inv_mul_eq_one, eq_comm (b := f _)]

/-- A nonzero multiple of a character is a twisted class function exactly when the character is
fixed. -/
theorem single_mem_twistedClassFunctions_iff {x : X} {r : R} (hr : r ≠ 0) :
    single x r ∈ twistedClassFunctions (mapDomainBialgHom R f) ↔ f x = x := by
  classical
  rw [mem_twistedClassFunctions_iff_forall_coeff]
  simp [Finsupp.single_apply, hr]

variable (R f) in
/-- **The twisted class functions of `D(X)` are the functions on the quotient `D(X ^ f)`.** The
algebra of twisted class functions is the group algebra of the subgroup of characters fixed by
`f`. -/
noncomputable def fixedCharactersEquiv :
    MonoidAlgebra R (fixedSubgroup f) ≃ₐ[R] twistedClassFunctions (mapDomainBialgHom R f) :=
  (mapDomainAlgHom R R (fixedSubgroup f).subtype).equivOfRangeEq
    (fun _ _ h ↦ mapDomain_injective Subtype.val_injective (by simpa using h)) <|
    Subalgebra.ext fun p ↦ by
      rw [mem_twistedClassFunctions_iff_forall_coeff]
      simpa using mem_range_mapDomain_iff (f := (fixedSubgroup f).subtype) p

@[simp]
theorem _root_.MonoidAlgebra.coe_fixedCharactersEquiv (q : MonoidAlgebra R (fixedSubgroup f)) :
    (fixedCharactersEquiv R f q : MonoidAlgebra R X) = mapDomain Subtype.val q :=
  (AlgHom.coe_equivOfRangeEq_apply _ _ _ q).trans <| by
    rw [mapDomainAlgHom_apply, Subgroup.coe_subtype]

/-- The coefficients of the function on the quotient are the coefficients at the fixed
characters. -/
@[simp]
theorem coeff_fixedCharactersEquiv_symm (p : twistedClassFunctions (mapDomainBialgHom R f))
    (x : fixedSubgroup f) :
    ((fixedCharactersEquiv R f).symm p).coeff x = (p : MonoidAlgebra R X).coeff x := by
  obtain ⟨q, rfl⟩ := (fixedCharactersEquiv R f).surjective p
  rw [AlgEquiv.symm_apply_apply, coe_fixedCharactersEquiv, coeff_mapDomain]
  exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ _).symm

end TauCeti.DiagonalizableGroup
