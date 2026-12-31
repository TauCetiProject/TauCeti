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

For a locally compact regular space, the diagonal restriction on functions vanishing at
infinity is nondegenerate and extends to multipliers by evaluating on the diagonal.
-/

public noncomputable section

open scoped MultiplierAlgebra TensorProduct ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable (X : Type*) [TopologicalSpace X]

variable [LocallyCompactSpace X]

section Regular

variable [RegularSpace X]

/-- Diagonal restriction is nondegenerate when viewed as a map into multipliers. -/
theorem isMultiplierNondegenerate_diagonalRestriction :
    (DoubleCentralizer.coeHom.comp (diagonalRestriction ℂ ℂ X)).IsMultiplierNondegenerate := by
  rw [diagonalRestriction_def]
  exact (CocompactMap.diagonal X).isMultiplierNondegenerate_compNonUnitalStarAlgHom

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
      (diagonalRestriction ℂ ℂ X f : 𝓜(ℂ, C₀(X, ℂ))) := by
  rw [diagonalRestriction_def]
  exact (CocompactMap.diagonal X).extendToMultiplier_compMultiplier_coe f

end Regular

open TauCeti CStarTensorProduct TauCeti.MinTensorProduct in
/-- Pulling a multiplier back along `x ↦ (e₁.symm x, e₂.symm x)` agrees with diagonal
restriction after reindexing the two minimal tensor factors by `e₁` and `e₂`. -/
theorem extendToMultiplier_compMultiplier_prodMk_eq_diagonalMultiplier_comp
    [T2Space X] (e₁ e₂ : X ≃ₜ X) :
    let p := e₁.symm.toContinuousMap.prodMk e₂.symm.toContinuousMap
    p.compMultiplier.extendToMultiplier p.isMultiplierNondegenerate_compMultiplier =
      (diagonalMultiplier X).comp (DoubleCentralizer.congr
        ((zeroAtInftyProdCoeffEquiv X X ℂ).symm.trans
          ((MinTensorProduct.congr (congrLeftStarAlgEquiv ℂ ℂ e₁)
            (congrLeftStarAlgEquiv ℂ ℂ e₂)).trans
              (zeroAtInftyProdCoeffEquiv X X ℂ)))).toStarAlgHom := by
  let p := e₁.symm.toContinuousMap.prodMk e₂.symm.toContinuousMap
  let coordinates := zeroAtInftyProdCoeffEquiv X X ℂ
  let tensorCongr :=
    MinTensorProduct.congr (congrLeftStarAlgEquiv ℂ ℂ e₁) (congrLeftStarAlgEquiv ℂ ℂ e₂)
  let ψ := (diagonalMultiplier X).comp (DoubleCentralizer.congr
    (coordinates.symm.trans (tensorCongr.trans coordinates))).toStarAlgHom
  let q := e₁.symm.toCocompactMap.prodMk e₂.symm.toContinuousMap
  have hp : q.toContinuousMap = p :=
    CocompactMap.prodMk_toContinuousMap _ _
  have h : (diagonalRestriction ℂ ℂ X).comp (coordinates.toNonUnitalStarAlgHom.comp
        tensorCongr.toNonUnitalStarAlgHom) =
      (compNonUnitalStarAlgHom ℂ ℂ q).comp coordinates.toNonUnitalStarAlgHom := by
    apply CStarTensorProduct.starAlgHom_ext (N := minCStarTensorNorm C₀(X, ℂ) C₀(X, ℂ))
    intro f g
    ext x
    simp [coordinates, tensorCongr, q]
  change p.compMultiplier.extendToMultiplier _ = ψ
  symm
  apply StarAlgHom.ext
  refine congrFun (NonUnitalStarAlgHom.eq_extendToMultiplier_of_apply_coe
    p.isMultiplierNondegenerate_compMultiplier ψ ?_)
  intro f
  obtain ⟨u, rfl⟩ := EquivLike.surjective coordinates f
  rw [← hp, q.compMultiplier_toContinuousMap]
  simp only [ψ, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
    NonUnitalStarAlgHom.comp_apply, DoubleCentralizer.coeHom_apply]
  rw [DoubleCentralizer.congr_coe, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply,
    StarAlgEquiv.trans_apply, diagonalMultiplier_coe]
  exact congrArg (DoubleCentralizer.coe ℂ) (DFunLike.congr_fun h u)

end ZeroAtInftyContinuousMap
