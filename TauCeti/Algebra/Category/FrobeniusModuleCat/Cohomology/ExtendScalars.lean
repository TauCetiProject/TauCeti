/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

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

/-- The map into the scalar extension intertwines Frobenius. -/
theorem extendScalars_frobenius_one_tmul (m : M.carrier) :
    ((extendScalars f h).obj M).frobenius ((1 : S) ⊗ₜ[R,f] m) =
      (1 : S) ⊗ₜ[R,f] M.frobenius m := by
  rw [extendScalars_frobenius_tmul, map_one]

/-- The map into the scalar extension intertwines the difference operator. -/
theorem extendScalars_frobeniusSubOne_one_tmul (m : M.carrier) :
    ((extendScalars f h).obj M).frobeniusSubOne ((1 : S) ⊗ₜ[R,f] m) =
      (1 : S) ⊗ₜ[R,f] M.frobeniusSubOne m := by
  let _ := f.toAlgebra
  erw [frobeniusSubOne_apply, frobeniusSubOne_apply, extendScalars_frobenius_one_tmul]
  exact (TensorProduct.tmul_sub (R := R) (1 : S) (M.frobenius m) m).symm

/-- Injectivity descends when the canonical map to scalar extension is injective. -/
theorem frobeniusSubOne_injective_of_extendScalars [Algebra R S] [FaithfulSMul R S]
    (he : (algebraMap R S).comp σ = τ.comp (algebraMap R S))
    (N : FrobeniusModuleCat σ) [Module.Flat R N.carrier]
    (hi : Function.Injective ((extendScalars (algebraMap R S) he).obj N).frobeniusSubOne) :
    Function.Injective N.frobeniusSubOne := by
  intro x y hxy
  apply ModuleCat.extendScalars_one_tmul_injective (S := S) N.carrier
  apply hi
  exact (extendScalars_frobeniusSubOne_one_tmul _ he N x).trans <|
    (congrArg (fun m ↦ (1 : S) ⊗ₜ[R,algebraMap R S] m) hxy).trans
      (extendScalars_frobeniusSubOne_one_tmul _ he N y).symm

end BaseChange

section RingEquiv

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (e : R ≃+* S) (h : (e : R →+* S).comp σ = τ.comp (e : R →+* S)) (M : FrobeniusModuleCat σ)

/-- `extendScalarsRingEquivCarrier` intertwines `frobeniusSubOne`. -/
theorem extendScalarsRingEquivCarrier_frobeniusSubOne (m : M.carrier) :
    ModuleCat.extendScalarsRingEquivCarrier e M.carrier (M.frobeniusSubOne m) =
      ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne
        (ModuleCat.extendScalarsRingEquivCarrier e M.carrier m) := by
  rw [ModuleCat.extendScalarsRingEquivCarrier_apply,
    ModuleCat.extendScalarsRingEquivCarrier_apply]
  exact (extendScalars_frobeniusSubOne_one_tmul _ h M m).symm

/-- Scalar extension along an intertwining ring isomorphism preserves and reflects injectivity of
`frobeniusSubOne`. -/
theorem frobeniusSubOne_injective_extendScalars_iff_of_ringEquiv :
    Function.Injective ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne ↔
      Function.Injective M.frobeniusSubOne := by
  let φ := ModuleCat.extendScalarsRingEquivCarrier e M.carrier
  refine ⟨fun hi x₁ x₂ hx ↦ φ.injective (hi ?_), fun hi x₁ x₂ hx ↦ ?_⟩
  · rw [← extendScalarsRingEquivCarrier_frobeniusSubOne e h M,
      ← extendScalarsRingEquivCarrier_frobeniusSubOne e h M]
    exact congrArg φ hx
  · obtain ⟨y₁, rfl⟩ := φ.surjective x₁; obtain ⟨y₂, rfl⟩ := φ.surjective x₂
    exact congrArg φ (hi (φ.injective (by
      rwa [extendScalarsRingEquivCarrier_frobeniusSubOne e h M,
        extendScalarsRingEquivCarrier_frobeniusSubOne e h M])))

/-- Scalar extension along an intertwining ring isomorphism preserves and reflects surjectivity of
`frobeniusSubOne`. -/
theorem frobeniusSubOne_surjective_extendScalars_iff_of_ringEquiv :
    Function.Surjective ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne ↔
      Function.Surjective M.frobeniusSubOne := by
  let φ := ModuleCat.extendScalarsRingEquivCarrier e M.carrier
  refine ⟨fun hs y ↦ ?_, fun hs y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hs (φ y)
    exact ⟨φ.symm x, φ.injective (by
      rw [extendScalarsRingEquivCarrier_frobeniusSubOne e h M]
      exact (congrArg ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne
        (φ.apply_symm_apply x)).trans hx)⟩
  · obtain ⟨x, hx⟩ := hs (φ.symm y)
    exact ⟨φ x, by
      rw [← extendScalarsRingEquivCarrier_frobeniusSubOne e h M, hx]
      exact φ.apply_symm_apply y⟩

/-- Scalar extension along an intertwining ring isomorphism preserves and reflects bijectivity of
`frobeniusSubOne`. -/
theorem frobeniusSubOne_bijective_extendScalars_iff_of_ringEquiv :
    Function.Bijective ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne ↔
      Function.Bijective M.frobeniusSubOne :=
  and_congr (frobeniusSubOne_injective_extendScalars_iff_of_ringEquiv e h M)
    (frobeniusSubOne_surjective_extendScalars_iff_of_ringEquiv e h M)

end RingEquiv

end TauCeti.FrobeniusModuleCat
