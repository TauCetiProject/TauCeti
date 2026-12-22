/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.IndexOverPairs
public import TauCeti.NumberTheory.Height.LatticeOverPairs.Covolume
import TauCeti.NumberTheory.Height.LatticeOverPairs.IntegralGram

/-!
# The standard line as a twisted lattice

The construction `TwistedLattice.ofIntegralGram` gives the complex line its trivial twist
and unit Gram matrix. Its local submodules are the valuation rings, and its squared norm at
a complex automorphism is the square of the norm of the image of the scalar.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.TwistedLattice

/-- The standard integral line with its usual complex norm and a single, trivial twist. -/
noncomputable def standardLine : TwistedLattice (fun _ : Unit ↦ ℂ) Unit ℂ :=
  ofIntegralGram (C := fun _ : Unit ↦ Unit) (fun _ ↦ LinearMap.id) (fun _ _ ↦ True)
    (fun _ ↦ LinearMap.const) (fun _ ↦ 1)
    (by simpa using (Matrix.PosDef.one : (1 : Matrix Unit Unit ℂ).PosDef))
    (by intro _ x y; simp [dotProduct, mul_comm])
    (by intro _ ι _ i j; simp)

/-- The standard lift is the identity. -/
@[simp] theorem standardLine_lift (t : Unit) : standardLine.lift t = LinearMap.id := by
  simp [standardLine]

/-- The standard twist is allowed at every prime. -/
@[simp] theorem standardLine_allowed (t : Unit) (p : Nat.Primes) : standardLine.allowed t p := by
  simp [standardLine]

/-- The unique coordinate of the standard line. -/
@[simp] theorem standardLine_coord (x : ℂ) (i : Unit) : standardLine.coord x i = x := by
  simp [standardLine]

/-- The Gram matrix of the standard line. -/
@[simp] theorem standardLine_gram : standardLine.gram = 1 := by
  simp [standardLine]

/-- The integral submodule of the trivial twist is the valuation ring. -/
@[simp] theorem integral_standardLine (t : Unit) (ι : PrimePadicIso)
    (ht : standardLine.allowed t ι.primeIndex) :
    standardLine.integral t ι ht = (1 : Submodule ι.integers ℂ) := by
  ext x
  simp [standardLine, Algebra.coe_algebraMap_ofSubsemiring]

/-- The integral-vector submodules of the standard line form the family of valuation rings. -/
@[simp] theorem integralVectors_standardLine :
    standardLine.integralVectors = fun ι : PrimePadicIso ↦ (1 : Submodule ι.integers ℂ) := by
  funext ι
  ext x
  simp [mem_integralVectors_iff]

/-- At a complex automorphism `σ`, the squared norm of `x` is `‖σ x‖²`. -/
@[simp] theorem normSqAt_standardLine (σ : ℂ ≃+* ℂ) (x : ℂ) :
    standardLine.normSqAt σ x = ‖σ x‖ ^ 2 := by
  rw [← norm_dotProduct_liftCoord]
  simp [dotProduct, sq]

/-- A singleton in the standard line satisfies the covolume bound exactly when every
automorphic image has squared norm at most `exp c`. -/
theorem covolumeLE_standardLine_iff {x : ℂ} {c : ℝ} :
    standardLine.CovolumeLE (fun _ : Unit ↦ x) c ↔
      ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ^ 2 ≤ Real.exp c := by
  simpa only [normSqAt_standardLine] using
    (standardLine.covolumeLE_iff_of_unique (y := fun _ : Unit ↦ x) (c := c))

/-- A finite family of algebraic integers has index at most zero on the standard line. -/
theorem indexLe_zero_standardLine_of_isIntegral {I : Type*} [Fintype I] [DecidableEq I]
    {y : I → ℂ} (hy : ∀ i, IsIntegral ℤ (y i)) :
    PrimePadicIso.IndexLe standardLine.integralVectors y 0 := by
  rw [PrimePadicIso.indexLe_zero_iff]
  intro ι i
  simpa [Algebra.coe_algebraMap_ofSubsemiring] using ι.mem_integers_of_isIntegral (hy i)

end TauCeti.TwistedLattice
