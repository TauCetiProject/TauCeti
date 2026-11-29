/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.ExteriorPowerCoords
public import TauCeti.Analysis.Normed.Operator.IntrinsicStar

/-!
# Conjugation of exterior powers of coordinate operators

Taking a compound matrix commutes with entrywise complex conjugation. In top degree this
compares the determinant of a complex bundle map with the determinant of its conjugate.
-/

public section

open WithConv

namespace ContinuousLinearMap

/-- The exterior power in coordinate spaces commutes with intrinsic conjugation. -/
theorem exteriorPowerCoords_intrinsicStar {m n : ℕ} (j : ℕ)
    (f : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) :
    ((star (toConv f)).ofConv).exteriorPowerCoords j =
      (star (toConv (f.exteriorPowerCoords j))).ofConv := by
  apply ContinuousLinearMap.coe_injective
  apply (Pi.basisFun ℂ (Fin (m.choose j))).ext
  intro t
  ext s
  simp only [Pi.basisFun_apply, ContinuousLinearMap.coe_coe, intrinsicStar_apply,
    Pi.star_single, star_one, Pi.star_apply, exteriorPowerCoords_apply,
    LinearMap.exteriorPowerCoords_single_apply]
  let M : Matrix (Fin j) (Fin j) ℂ := Matrix.of fun i k ↦ f
    (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm
      ((Set.powersetCard.finChooseEquiv m j).symm t) i) 1)
    (Set.powersetCard.ofFinEmbEquiv.symm ((Set.powersetCard.finChooseEquiv n j).symm s) k)
  change (M.map (starRingEnd ℂ)).det = (starRingEnd ℂ) M.det
  exact ((starRingEnd ℂ).map_det M).symm

end ContinuousLinearMap
