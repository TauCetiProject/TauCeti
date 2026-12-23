/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Units
/-! # The complex quadratic Hecke character

For a quadratic extension of number fields this character squares to one and has the idele
class norm group as kernel. Its finite and infinite components are the corresponding local
norm signs included in the complex units by `Int.unitsCast`. -/
public noncomputable section
namespace TauCeti.ClassFieldTheory
open IsDedekindDomain _root_.NumberField GlobalNumberFields Algebra.IsQuadraticExtension
variable (K : Type) (L : Type*) [Field K] [NumberField K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]
/-- The quadratic idele class character with values in the complex units. -/
def quadraticHeckeCharacter : HeckeCharacter K :=
  (Int.unitsCast ℂ).comp (quadraticIdeleClassCharacterContinuous K L)
/-- The quadratic Hecke character includes the idele class sign into the complex units. -/
theorem quadraticHeckeCharacter_apply (c : IdeleClassGroup (𝓞 K) K) :
    quadraticHeckeCharacter K L c = Int.unitsCast ℂ (quadraticIdeleClassCharacter K L c) := by
  simp [quadraticHeckeCharacter]
/-- A Hecke value is 1 precisely on idele class norms. -/
@[simp] theorem quadraticHeckeCharacter_eq_one_iff {c : IdeleClassGroup (𝓞 K) K} :
    haveI := NumberField.of_module_finite K L
    quadraticHeckeCharacter K L c = 1 ↔ c ∈ (ideleClassNormMap K L).toMonoidHom.range := by
  rw [quadraticHeckeCharacter_apply, Int.unitsCast_eq_one_iff,
    quadraticIdeleClassCharacter_eq_one_iff]
/-- A Hecke value is −1 precisely off the idele class norm group. -/
@[simp] theorem quadraticHeckeCharacter_eq_neg_one_iff {c : IdeleClassGroup (𝓞 K) K} :
    haveI := NumberField.of_module_finite K L
    quadraticHeckeCharacter K L c = -1 ↔ c ∉ (ideleClassNormMap K L).toMonoidHom.range := by
  rw [quadraticHeckeCharacter_apply, Int.unitsCast_eq_neg_one_iff,
    quadraticIdeleClassCharacter_eq_neg_one_iff]
/-- The kernel of the complex character is the idele class norm group. -/
@[simp] theorem ker_quadraticHeckeCharacter :
    haveI := NumberField.of_module_finite K L
    (quadraticHeckeCharacter K L : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker =
      (ideleClassNormMap K L).toMonoidHom.range := by
  rw [quadraticHeckeCharacter, Int.ker_unitsCast_comp, ContinuousMonoidHom.coe_toMonoidHom,
    coe_quadraticIdeleClassCharacterContinuous, ker_quadraticIdeleClassCharacter]
/-- The quadratic Hecke character is trivial on idele class norms. -/
@[simp↓] theorem quadraticHeckeCharacter_ideleClassNormMap :
    haveI := NumberField.of_module_finite K L
    ∀ c : IdeleClassGroup (𝓞 L) L, quadraticHeckeCharacter K L (ideleClassNormMap K L c) = 1 := by
  intro c
  rw [quadraticHeckeCharacter_apply, quadraticIdeleClassCharacter_ideleClassNormMap, map_one]
/-- The square of every value of the quadratic Hecke character is one. -/
@[simp] theorem quadraticHeckeCharacter_apply_sq (c : IdeleClassGroup (𝓞 K) K) :
    quadraticHeckeCharacter K L c ^ 2 = 1 := by
  rw [quadraticHeckeCharacter_apply, ← map_pow, Int.units_sq, map_one]
/-- The quadratic Hecke character has finite order. -/
theorem isFiniteOrder_quadraticHeckeCharacter : (quadraticHeckeCharacter K L).IsFiniteOrder := by
  exact (HeckeCharacter.isFiniteOrder_iff _).mpr
    ⟨2, by decide, quadraticHeckeCharacter_apply_sq K L⟩
/-- At a finite place the Hecke character is the local norm sign included in the complex units. -/
@[simp↓] theorem finiteComponent_quadraticHeckeCharacter (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    (quadraticHeckeCharacter K L).finiteComponent v x =
      Int.unitsCast ℂ (finiteNormCharacter K L v x) := by
  rw [HeckeCharacter.finiteComponent_apply, quadraticHeckeCharacter_apply,
    quadraticIdeleClassCharacter_ofAdicCompletion]
/-- At infinity the Hecke character is the local norm sign included in the complex units. -/
@[simp↓] theorem infiniteComponent_quadraticHeckeCharacter (w : InfinitePlace K)
    (x : w.Completionˣ) :
    (quadraticHeckeCharacter K L).infiniteComponent w x =
      Int.unitsCast ℂ (infiniteNormCharacter K L w x) := by
  rw [HeckeCharacter.infiniteComponent_apply, quadraticHeckeCharacter_apply,
    quadraticIdeleClassCharacter_ofCompletion]
end TauCeti.ClassFieldTheory
