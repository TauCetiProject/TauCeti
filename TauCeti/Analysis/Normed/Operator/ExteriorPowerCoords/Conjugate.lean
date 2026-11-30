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

Taking a compound matrix commutes with the entrywise star of a normed star field. This
supplies the coordinate identity for exterior powers of doubled complex bundle cores.
-/

public section

open WithConv

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [StarRing 𝕜] [ContinuousStar 𝕜]

/-- The exterior power in coordinate spaces commutes with intrinsic conjugation. -/
theorem exteriorPowerCoords_intrinsicStar {m n : ℕ} (j : ℕ)
    (f : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)) :
    ((star (toConv f)).ofConv).exteriorPowerCoords j =
      (star (toConv (f.exteriorPowerCoords j))).ofConv := by
  apply ContinuousLinearMap.coe_injective
  apply (Pi.basisFun 𝕜 (Fin (m.choose j))).ext
  intro t
  ext s
  simp only [Pi.basisFun_apply, ContinuousLinearMap.coe_coe, intrinsicStar_apply,
    Pi.star_single, star_one, Pi.star_apply, exteriorPowerCoords_apply,
    LinearMap.exteriorPowerCoords_single_apply]
  let M : Matrix (Fin j) (Fin j) 𝕜 := Matrix.of fun i k ↦ f
    (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm
      ((Set.powersetCard.finChooseEquiv m j).symm t) i) 1)
    (Set.powersetCard.ofFinEmbEquiv.symm ((Set.powersetCard.finChooseEquiv n j).symm s) k)
  -- Matrix.map applies the scalar star to each entry of the minor just computed.
  change (M.map (starRingEnd 𝕜)).det = (starRingEnd 𝕜) M.det
  exact ((starRingEnd 𝕜).map_det M).symm

/-- Taking exterior powers preserves self-adjointness for the intrinsic star of coordinate
operators. -/
theorem isSelfAdjoint_exteriorPowerCoords {m n : ℕ} (k : ℕ)
    {f : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)} (hf : IsSelfAdjoint (toConv f)) :
    IsSelfAdjoint (toConv (f.exteriorPowerCoords k)) := by
  apply WithConv.ext
  rw [← exteriorPowerCoords_intrinsicStar]
  exact congrArg (exteriorPowerCoords k) (congrArg ofConv hf)

end ContinuousLinearMap
