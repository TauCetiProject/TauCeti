/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.CStarAlgebra.Multiplier.ZeroAtInfty.ContinuousMap

/-!
# Restriction to the diagonal in `C₀(X × X)`

The closed diagonal of a Hausdorff space gives a pullback on functions vanishing at
infinity and, for locally compact spaces, on their multipliers. Via the product coordinates
for the minimal tensor square, the pullback sends an elementary tensor to the pointwise
product of its factors.
-/

public noncomputable section

open scoped MultiplierAlgebra TensorProduct ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable (X : Type*) [TopologicalSpace X] [T2Space X]

section Diagonal

private def diagonalMap : CocompactMap X (X × X) where
  toContinuousMap := (ContinuousMap.id X).prodMk (.id X)
  cocompact_tendsto' := by
    have h : Function.LeftInverse Prod.fst (fun x : X => (x, x)) := fun _ => rfl
    have he : Topology.IsClosedEmbedding (fun x : X => (x, x)) :=
      ⟨h.isEmbedding continuous_fst (continuous_id.prodMk continuous_id),
        Set.range_diag.symm ▸ isClosed_diagonal⟩
    exact CocompactMap.tendsto_of_forall_preimage fun _ hk => he.isProperMap.isCompact_preimage hk

/-- Pullback along the closed diagonal of a Hausdorff space. -/
def diagonalRestriction : C₀(X × X, ℂ) →⋆ₙₐ[ℂ] C₀(X, ℂ) :=
  compNonUnitalStarAlgHom ℂ ℂ (diagonalMap X)

@[simp]
theorem diagonalRestriction_apply (f : C₀(X × X, ℂ)) (x : X) :
    diagonalRestriction X f x = f (x, x) := by
  rw [diagonalRestriction, compNonUnitalStarAlgHom_apply]
  rfl

end Diagonal

variable [LocallyCompactSpace X]

/-- The diagonal restriction on multipliers. -/
def diagonalMultiplier : 𝓜(ℂ, C₀(X × X, ℂ)) →⋆ₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ)) :=
  let p := (diagonalMap X).toContinuousMap
  p.compMultiplier.extendToMultiplier p.isMultiplierNondegenerate_compMultiplier

@[simp]
theorem diagonalMultiplier_apply (m : 𝓜(ℂ, C₀(X × X, ℂ))) (x : X) :
    multiplierStarAlgEquiv X (diagonalMultiplier X m) x =
      multiplierStarAlgEquiv (X × X) m (x, x) := by
  simp [diagonalMultiplier, diagonalMap]

@[simp]
theorem diagonalMultiplier_coe (f : C₀(X × X, ℂ)) :
    diagonalMultiplier X (f : 𝓜(ℂ, C₀(X × X, ℂ))) =
      (diagonalRestriction X f : 𝓜(ℂ, C₀(X, ℂ))) := by
  apply (multiplierStarAlgEquiv X).injective
  ext x
  simp

open TauCeti.CStarTensorProduct TauCeti.MinTensorProduct in
/-- The diagonal restriction acts as multiplication on elementary tensors. -/
theorem diagonalRestriction_zeroAtInftyProdCoeffEquiv_of_tmul (f g : C₀(X, ℂ)) :
    diagonalRestriction X
      (zeroAtInftyProdCoeffEquiv X X ℂ
        (of (TauCeti.minCStarTensorNorm C₀(X, ℂ) C₀(X, ℂ)) (f ⊗ₜ[ℂ] g))) =
      f * g := by
  ext x
  rw [diagonalRestriction_apply, zeroAtInftyProdCoeffEquiv_of_tmul_apply]
  rfl

end ZeroAtInftyContinuousMap
