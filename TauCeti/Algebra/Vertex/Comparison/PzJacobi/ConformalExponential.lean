/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Comparison.PzJacobi.BlockEvaluation
public import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.Finiteness.Nilpotent

/-! Actual conformal exponentials on genuine finite generalized weight spaces,
following HLZ II (3.55) and the maintained Popov–Rastelli Lean_VOA (Apache-2.0). -/

public section

noncomputable section

open scoped DirectSum
open TauCeti.FormalVertexAxioms.WeakModule
open LinearMap

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M)

local instance (X : Type*) [AddCommGroup X] [Module ℂ X] : Module ℚ X :=
  Module.restrictScalars ℚ ℂ X

local instance (X : Type*) [AddCommGroup X] [Module ℂ X] : IsScalarTower ℚ ℂ X :=
  IsScalarTower.restrictScalars ℚ ℂ X

/-- The actual zero mode stabilizes every genuine generalized weight space. -/
theorem zeroMode_mapsTo_weight (c : ℂ) : Set.MapsTo (B.L 0) (Weight B c) (Weight B c) :=
  Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) c

/-- The nilpotent part on a single actual generalized weight block. -/
def nilpotentPart (c : ℂ) : Module.End ℂ (Weight B c) :=
  (B.L 0).restrict (zeroMode_mapsTo_weight B c) - c • 1

/-- The restricted nilpotent part acts as the ambient shifted zero mode. -/
@[simp] theorem coe_nilpotentPart_apply (c : ℂ) (x : Weight B c) :
    (↑(nilpotentPart B c x) : M) = B.L 0 x - c • (x : M) := by
  unfold nilpotentPart
  rfl

/-- Finite dimensionality of this weight alone gives an actual nilpotent operator. -/
theorem isNilpotent_nilpotentPart (c : ℂ) [FiniteDimensional ℂ (Weight B c)] :
    IsNilpotent (nilpotentPart B c) := by
  unfold nilpotentPart
  exact Module.End.isNilpotent_iff_of_finite.2 fun x ↦ Module.End.mem_genEigenspace_top.1
    (((B.L 0).genEigenspace_restrict (Weight B c) ⊤ c (zeroMode_mapsTo_weight B c)).ge x.property)

/-- The genuine scalar and Jordan factors of the conformal exponential on each weight. -/
def exponentialWeight (s c : ℂ) : Module.End ℂ (Weight B c) :=
  Complex.exp (s * c) • IsNilpotent.exp (s • nilpotentPart B c)

/-- On a single weight the scalar and nilpotent factors act on the original vector. -/
theorem exponentialWeight_apply (s c : ℂ) (x : Weight B c) :
    exponentialWeight B s c x =
      Complex.exp (s * c) • (IsNilpotent.exp (s • nilpotentPart B c)) x := by
  unfold exponentialWeight
  rfl

/-- The weight exponential at parameter zero is the identity. -/
theorem exponentialWeight_zero (c : ℂ) : exponentialWeight B 0 c = 1 := by
  simp [exponentialWeight]

/-- The weightwise conformal exponentials obey the additive group law. -/
theorem exponentialWeight_add (s t c : ℂ) [FiniteDimensional ℂ (Weight B c)] :
    exponentialWeight B (s + t) c = exponentialWeight B s c * exponentialWeight B t c := by
  let N := nilpotentPart B c
  have hN : IsNilpotent N := isNilpotent_nilpotentPart B c
  have he := IsNilpotent.exp_add_of_commute (((Commute.refl N).smul_left s).smul_right t)
    (hN.smul s) (hN.smul t)
  simp only [exponentialWeight, add_mul, Complex.exp_add, add_smul, smul_mul_smul_comm]
  exact congrArg (fun E : Module.End ℂ (Weight B c) ↦ (Complex.exp (s*c) * Complex.exp (t*c)) • E) he

/-- The conformal exponential on the entire completed product is coordinatewise. -/
def exponentialCompletion (s : ℂ) : Module.End ℂ (Completion B) :=
  LinearMap.pi fun c ↦ (exponentialWeight B s c).comp (projection B c)

@[simp] theorem exponentialCompletion_apply (s : ℂ) (q : Completion B) (c : ℂ) :
    exponentialCompletion B s q c = exponentialWeight B s c (q c) := by
  unfold exponentialCompletion
  rfl

theorem exponentialCompletion_add [∀ c, FiniteDimensional ℂ (Weight B c)] (s t : ℂ) :
    exponentialCompletion B (s + t) = exponentialCompletion B s * exponentialCompletion B t := by
  apply LinearMap.ext
  intro q
  funext c
  change exponentialCompletion B (s + t) q c =
    exponentialCompletion B s (exponentialCompletion B t q) c
  simp only [exponentialCompletion_apply, exponentialWeight_add]
  rfl

variable [DecidableEq ℂ]

/-- The genuine module exponential acts by the finite internal decomposition. -/
def exponentialModule (hB : DirectSum.IsInternal (Weight B)) (s : ℂ) : Module.End ℂ M :=
  (weightSumEquiv hB).toLinearMap ∘ₗ
    (DFinsupp.mapRange.linearMap fun c ↦ exponentialWeight B s c) ∘ₗ
      (weightSumEquiv hB).symm.toLinearMap

/-- The genuine finite internal sum stays inside the completion under exponential transport. -/
theorem toCompletion_exponentialModule (hB : DirectSum.IsInternal (Weight B))
    (s : ℂ) (x : M) :
    toCompletion hB (exponentialModule B hB s x) = exponentialCompletion B s (toCompletion hB x) := by
  funext c
  rw [toCompletion_apply, exponentialCompletion_apply, toCompletion_apply]
  simp only [exponentialModule, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  rw [DFinsupp.mapRange.linearMap_apply]
  rfl

/-- The module conformal exponential obeys the additive group law. -/
theorem exponentialModule_add [∀ c, FiniteDimensional ℂ (Weight B c)]
    (hB : DirectSum.IsInternal (Weight B)) (s t : ℂ) :
    exponentialModule B hB (s + t) = exponentialModule B hB s * exponentialModule B hB t := by
  ext x
  apply toCompletion_injective hB
  change toCompletion hB (exponentialModule B hB (s + t) x) =
    toCompletion hB (exponentialModule B hB s (exponentialModule B hB t x))
  rw [toCompletion_exponentialModule, toCompletion_exponentialModule,
    toCompletion_exponentialModule, exponentialCompletion_add]
  rfl

end TauCeti.VertexOperator.WeightCompletion
