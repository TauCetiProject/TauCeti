/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.SemilinearEquiv

/-!
# Scalar extension of difference cohomology

An intertwining ring isomorphism preserves and reflects injectivity, surjectivity and
bijectivity of `frobeniusSubOne`. Injectivity descends along a faithful scalar extension
when the original module is flat.
-/

public noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (f : R →+* S) (h : f.comp σ = τ.comp f) (M : FrobeniusModuleCat σ)

/-- The map into the scalar extension intertwines the difference operator. -/
theorem extendScalars_frobeniusSubOne_one_tmul (m : M.carrier) :
    ((extendScalars f h).obj M).frobeniusSubOne ((1 : S) ⊗ₜ[R,f] m) =
      (1 : S) ⊗ₜ[R,f] M.frobeniusSubOne m := by
  let _ := f.toAlgebra
  -- Match the tensor product with the algebra structure induced by f.
  erw [frobeniusSubOne_apply, frobeniusSubOne_apply, extendScalars_frobenius_one_tmul]
  exact (TensorProduct.tmul_sub (R := R) (1 : S) (M.frobenius m) m).symm

/-- Injectivity descends when the canonical map to scalar extension is injective. -/
theorem frobeniusSubOne_injective_of_extendScalars [Algebra R S] [FaithfulSMul R S]
    (he : (algebraMap R S).comp σ = τ.comp (algebraMap R S))
    (N : FrobeniusModuleCat σ) [Module.Flat R N.carrier]
    (hi : Function.Injective ((extendScalars (algebraMap R S) he).obj N).frobeniusSubOne) :
    Function.Injective N.frobeniusSubOne := by
  intro x y hxy
  apply ModuleCat.ExtendScalars.oneTmul_injective (S := S) N.carrier
  rw [ModuleCat.ExtendScalars.oneTmul_apply, ModuleCat.ExtendScalars.oneTmul_apply]
  apply hi
  exact (extendScalars_frobeniusSubOne_one_tmul _ he N x).trans <|
    (congrArg (fun m ↦ (1 : S) ⊗ₜ[R,algebraMap R S] m) hxy).trans
      (extendScalars_frobeniusSubOne_one_tmul _ he N y).symm

end BaseChange

section RingEquiv

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (e : R ≃+* S) (h : (e : R →+* S).comp σ = τ.comp (e : R →+* S)) (M : FrobeniusModuleCat σ)

/-- `extendScalarsSemilinearEquivOfRingEquiv` intertwines `frobeniusSubOne`. -/
theorem extendScalarsSemilinearEquivOfRingEquiv_frobeniusSubOne (m : M.carrier) :
    ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier (M.frobeniusSubOne m) =
      ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne
        (ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier m) := by
  rw [ModuleCat.extendScalarsSemilinearEquivOfRingEquiv_apply,
    ModuleCat.extendScalarsSemilinearEquivOfRingEquiv_apply]
  exact (extendScalars_frobeniusSubOne_one_tmul _ h M m).symm

/-- The semilinear identification intertwines the two difference operators. -/
theorem extendScalarsSemilinearEquivOfRingEquiv_comp_frobeniusSubOne :
    ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier ∘ M.frobeniusSubOne =
      ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne ∘
        ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier :=
  funext (extendScalarsSemilinearEquivOfRingEquiv_frobeniusSubOne e h M)

/-- Scalar extension along an intertwining ring isomorphism preserves and reflects injectivity of
`frobeniusSubOne`. -/
theorem frobeniusSubOne_injective_extendScalars_iff_of_ringEquiv :
    Function.Injective ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne ↔
      Function.Injective M.frobeniusSubOne := by
  refine (EquivLike.injective_comp
    (ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier)
    ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne).symm.trans ?_
  refine (iff_of_eq (congrArg Function.Injective
    (extendScalarsSemilinearEquivOfRingEquiv_comp_frobeniusSubOne e h M).symm)).trans ?_
  exact EquivLike.comp_injective _ _

/-- Scalar extension along an intertwining ring isomorphism preserves and reflects surjectivity of
`frobeniusSubOne`. -/
theorem frobeniusSubOne_surjective_extendScalars_iff_of_ringEquiv :
    Function.Surjective ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne ↔
      Function.Surjective M.frobeniusSubOne := by
  refine (EquivLike.surjective_comp
    (ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier)
    ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne).symm.trans ?_
  refine (iff_of_eq (congrArg Function.Surjective
    (extendScalarsSemilinearEquivOfRingEquiv_comp_frobeniusSubOne e h M).symm)).trans ?_
  exact EquivLike.comp_surjective _ _

/-- Scalar extension along an intertwining ring isomorphism preserves and reflects bijectivity of
`frobeniusSubOne`. -/
theorem frobeniusSubOne_bijective_extendScalars_iff_of_ringEquiv :
    Function.Bijective ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne ↔
      Function.Bijective M.frobeniusSubOne :=
  and_congr (frobeniusSubOne_injective_extendScalars_iff_of_ringEquiv e h M)
    (frobeniusSubOne_surjective_extendScalars_iff_of_ringEquiv e h M)

end RingEquiv

end TauCeti.FrobeniusModuleCat
