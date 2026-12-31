/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.CStarAlgebra.Multiplier.ZeroAtInfty.ContinuousMap
import TauCeti.Topology.ContinuousMap.CocompactMap

/-!
# Restriction to the diagonal in `C₀(X × X)`

The diagonal gives a pullback on functions vanishing at infinity and, for locally compact
regular spaces, on their multipliers. Via the product coordinates
for the minimal tensor square, the pullback sends an elementary tensor to the pointwise
product of its factors.
-/

public noncomputable section

open scoped MultiplierAlgebra TensorProduct ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable (X : Type*) [TopologicalSpace X]

/-- Pullback along the diagonal on functions vanishing at infinity. -/
def diagonalRestriction : C₀(X × X, ℂ) →⋆ₙₐ[ℂ] C₀(X, ℂ) :=
  compNonUnitalStarAlgHom ℂ ℂ (CocompactMap.diagonal X)

@[simp]
theorem diagonalRestriction_apply (f : C₀(X × X, ℂ)) (x : X) :
    diagonalRestriction X f x = f (x, x) := by
  simp [diagonalRestriction]

section Multiplier

variable [LocallyCompactSpace X] [RegularSpace X]

/-- Diagonal restriction is nondegenerate when viewed as a map into multipliers. -/
theorem isMultiplierNondegenerate_diagonalRestriction :
    (DoubleCentralizer.coeHom.comp (diagonalRestriction X)).IsMultiplierNondegenerate :=
  (CocompactMap.compMultiplier_toContinuousMap (CocompactMap.diagonal X)) ▸
    (CocompactMap.diagonal X).toContinuousMap.isMultiplierNondegenerate_compMultiplier

/-- The diagonal restriction on multipliers. -/
def diagonalMultiplier : 𝓜(ℂ, C₀(X × X, ℂ)) →⋆ₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ)) :=
  let p := (CocompactMap.diagonal X).toContinuousMap
  p.compMultiplier.extendToMultiplier p.isMultiplierNondegenerate_compMultiplier

@[simp]
theorem multiplierStarAlgEquiv_diagonalMultiplier_apply (m : 𝓜(ℂ, C₀(X × X, ℂ))) (x : X) :
    multiplierStarAlgEquiv X (diagonalMultiplier X m) x =
      multiplierStarAlgEquiv (X × X) m (x, x) := by
  simp [diagonalMultiplier]

@[simp]
theorem diagonalMultiplier_coe (f : C₀(X × X, ℂ)) :
    diagonalMultiplier X (f : 𝓜(ℂ, C₀(X × X, ℂ))) =
      (diagonalRestriction X f : 𝓜(ℂ, C₀(X, ℂ))) := by
  apply (multiplierStarAlgEquiv X).injective
  ext x
  simp

end Multiplier

variable [LocallyCompactSpace X] [T2Space X]

open TauCeti.CStarTensorProduct TauCeti.MinTensorProduct in
/-- The diagonal restriction acts as multiplication on elementary tensors. -/
theorem diagonalRestriction_zeroAtInftyProdCoeffEquiv_of_tmul (f g : C₀(X, ℂ)) :
    diagonalRestriction X
      (zeroAtInftyProdCoeffEquiv X X ℂ
        (of (TauCeti.minCStarTensorNorm C₀(X, ℂ) C₀(X, ℂ)) (f ⊗ₜ[ℂ] g))) =
      f * g := by
  ext x
  simp

end ZeroAtInftyContinuousMap
