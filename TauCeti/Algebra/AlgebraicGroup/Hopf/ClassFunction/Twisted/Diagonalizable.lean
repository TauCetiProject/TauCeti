/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Basic
public import TauCeti.GroupTheory.FixedSubgroup
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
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

open MonoidAlgebra TauCeti.HopfAlgebra WithConv
open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

variable {R X : Type*} [CommSemiring R] [CommGroup X] {f : X →* X}

/-- The coordinate map of twisted conjugation on a diagonalizable group: the conjugating variable
occurs through the character `x⁻¹ * f x`. -/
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
  classical
  refine ⟨fun hp x hx ↦ by_contra fun hfx ↦ hx ?_, fun h ↦ ?_⟩
  · -- Compare the coefficients at `x ⊗ (x⁻¹ * f x)`.
    let c (y z : X) : MonoidAlgebra R X ⊗[R] MonoidAlgebra R X →ₗ[R] R :=
      LinearMap.mul' R R ∘ₗ
        TensorProduct.map (Comodule.monoidCoeff R X y) (Comodule.monoidCoeff R X z)
    have hc : c x (x⁻¹ * f x) ∘ₗ (BialgHom.twoSidedTranslationCoactAlgHom
        (.id R (MonoidAlgebra R X)) (mapDomainBialgHom R f)).toLinearMap =
        Comodule.monoidCoeff R X x := by
      refine lhom_ext' fun y ↦ LinearMap.ext_ring ?_
      by_cases hy : y = x
      · subst hy
        simp [c, twoSidedTranslationCoactAlgHom_single]
      · simp [c, twoSidedTranslationCoactAlgHom_single, hy]
    have h := LinearMap.congr_fun hc p
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      mem_twistedClassFunctions_iff.mp hp] at h
    have hne : x⁻¹ * f x ≠ 1 := fun h ↦ hfx (inv_mul_eq_one.mp h).symm
    simpa [c, one_def, hne] using h.symm
  · rw [← sum_coeff_single p]
    refine Subalgebra.sum_mem _ fun x hx ↦ mem_twistedClassFunctions_iff.mpr ?_
    rw [twoSidedTranslationCoactAlgHom_single, h x (Finsupp.mem_support_iff.mp hx),
      inv_mul_cancel, one_def]

/-- A nonzero multiple of a character is a twisted class function exactly when the character is
fixed. -/
theorem single_mem_twistedClassFunctions_iff {x : X} {r : R} (hr : r ≠ 0) :
    single x r ∈ twistedClassFunctions (mapDomainBialgHom R f) ↔ f x = x := by
  classical
  simp [mem_twistedClassFunctions_iff_forall_coeff, Finsupp.single_apply, hr]

variable (R f) in
/-- **The twisted class functions of `D(X)` are the functions on the quotient `D(X ^ f)`.** The
algebra of twisted class functions is the group algebra of the subgroup of characters fixed by
`f`. -/
noncomputable def fixedCharactersEquiv :
    MonoidAlgebra R (fixedSubgroup f) ≃ₐ[R] twistedClassFunctions (mapDomainBialgHom R f) :=
  AlgEquiv.ofBijective
    ((mapDomainAlgHom R R (fixedSubgroup f).subtype).codRestrict _ fun q ↦
      mem_twistedClassFunctions_iff_forall_coeff.mpr fun x hx ↦ by
        obtain ⟨y, rfl⟩ := (mem_range_mapDomain_iff _).mp ⟨q, rfl⟩ x
          (Finsupp.mem_support_iff.mpr hx)
        exact y.property)
    ⟨fun q q' h ↦ mapDomain_injective Subtype.val_injective (congrArg Subtype.val h),
      fun p ↦ by
        obtain ⟨q, hq⟩ := (mem_range_mapDomain_iff (f := (fixedSubgroup f).subtype) _).mpr
          fun x hx ↦ ⟨⟨x, mem_twistedClassFunctions_iff_forall_coeff.mp p.property x
            (Finsupp.mem_support_iff.mp hx)⟩, rfl⟩
        exact ⟨q, Subtype.ext hq⟩⟩

@[simp]
theorem coe_fixedCharactersEquiv (q : MonoidAlgebra R (fixedSubgroup f)) :
    (fixedCharactersEquiv R f q : MonoidAlgebra R X) = mapDomain Subtype.val q :=
  (rfl)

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
