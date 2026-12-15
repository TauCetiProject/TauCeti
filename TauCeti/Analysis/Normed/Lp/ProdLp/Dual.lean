/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Dual.Family
public import TauCeti.Analysis.Normed.Lp.ProdLp.FinTwo

/-!
# Dual pairing for binary ℓᵖ products

The coordinate evaluation pairing embeds a binary ℓᵖ product of continuous duals
isometrically into the dual of the binary `ℓ^q` product, for conjugate exponents.
Both endpoints are included. This permits transposition of operators on iterated
binary mixed norms without choosing norming vectors.

The norm calculation uses `lp.strongDualPairing`, the isometric sequence dual pairing
built from Mathlib's `lp.dualPairing` and coordinate-restriction estimates. The
two-coordinate identification `lp.finTwoLinearIsometryEquiv` and norm identity
`lp.norm_finTwo` are provided by `TauCeti.Analysis.Normed.Lp.ProdLp.FinTwo`.
-/

public section

noncomputable section

open WithLp
open scoped ENNReal NNReal

namespace WithLp

universe u v

/-- The product pairing preserves the norm when both factors lie in one universe,
so they can form the fibres of a single `lp` family. -/
private theorem norm_prodDualPairing_sameUniverse
    (𝕜 : Type*) (E F : Type u) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (a : WithLp p (StrongDual 𝕜 E × StrongDual 𝕜 F)) :
    ‖(a.fst.coprod a.snd).comp (prodContinuousLinearEquiv q 𝕜 E F).toContinuousLinearMap‖ =
      ‖a‖ := by
  -- Pattern matching makes each fibre and its instances reduce to the corresponding factor.
  let V : Fin 2 → Type u := fun i ↦ match i with
    | ⟨0, _⟩ => E
    | ⟨_ + 1, _⟩ => F
  let : ∀ i, NormedAddCommGroup (V i) := fun i ↦ match i with
    | ⟨0, _⟩ => inferInstance
    | ⟨_ + 1, _⟩ => inferInstance
  let : ∀ i, NormedSpace 𝕜 (V i) := fun i ↦ match i with
    | ⟨0, _⟩ => inferInstance
    | ⟨_ + 1, _⟩ => inferInstance
  let e := lp.finTwoLinearIsometryEquiv 𝕜 V q
  let d := lp.finTwoLinearIsometryEquiv 𝕜 (fun i ↦ StrongDual 𝕜 (V i)) p
  let P := lp.strongDualPairing 𝕜 V p q
  have hP : (a.fst.coprod a.snd).comp
      (prodContinuousLinearEquiv q 𝕜 E F).toContinuousLinearMap =
      (P (d.symm a)).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext x
    simp [P, lp.strongDualPairing_apply, tsum_fintype, Fin.sum_univ_two,
      e, d, lp.coe_finTwoLinearIsometryEquiv_symm, piFinTwoEquiv]
  rw [hP, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, P.norm_map, d.symm.norm_map]

variable (𝕜 : Type*) (E : Type u) (F : Type v)
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- Evaluation on the two coordinates is an isometry from the ℓᵖ product of duals
into the dual of the `ℓ^q` product, including `p = 1` or `q = 1`. -/
def prodDualPairing :
    WithLp p (StrongDual 𝕜 E × StrongDual 𝕜 F) →ₗᵢ[𝕜]
      StrongDual 𝕜 (WithLp q (E × F)) where
  toFun a := (a.fst.coprod a.snd).comp (prodContinuousLinearEquiv q 𝕜 E F).toContinuousLinearMap
  map_add' a b := by ext x; simp
  map_smul' c a := by ext x; simp [mul_add]
  norm_map' a := by
    -- `lp` requires fibres in one universe. Lift both factors to a common universe
    -- to apply the same-universe calculation without restricting the public pairing.
    let eE : ULift.{v} E ≃ₗᵢ[𝕜] E := LinearIsometryEquiv.ulift 𝕜 _
    let eF : ULift.{u} F ≃ₗᵢ[𝕜] F := LinearIsometryEquiv.ulift 𝕜 _
    let e := eE.withLpProdCongr q eF
    let b := toLp p (a.fst.comp eE.toContinuousLinearEquiv.toContinuousLinearMap,
      a.snd.comp eF.toContinuousLinearEquiv.toContinuousLinearMap)
    have hb : ‖b‖ = ‖a‖ := by
      rcases p.dichotomy with rfl | hp
      · simp [b, prod_norm_eq_sup, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
      · simp [b, prod_norm_eq_add (zero_lt_one.trans_le hp),
          ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    let T := (a.fst.coprod a.snd).comp
      (prodContinuousLinearEquiv q 𝕜 E F).toContinuousLinearMap
    have hT : T.comp e.toContinuousLinearEquiv.toContinuousLinearMap = (b.fst.coprod b.snd).comp
        (prodContinuousLinearEquiv q 𝕜 (ULift.{v} E) (ULift.{u} F)).toContinuousLinearMap := by
      ext x
      simp [T, e, b, LinearIsometryEquiv.withLpProdCongr_apply]
    exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv T e).symm.trans
      ((congrArg norm hT).trans ((norm_prodDualPairing_sameUniverse 𝕜 _ _ p q b).trans hb))

/-- The product dual pairing is the sum of its coordinate evaluations. -/
@[simp]
theorem prodDualPairing_apply (a : WithLp p (StrongDual 𝕜 E × StrongDual 𝕜 F))
    (x : WithLp q (E × F)) :
    prodDualPairing 𝕜 E F p q a x = a.fst x.fst + a.snd x.snd := (rfl)

end WithLp
