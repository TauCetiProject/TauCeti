/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Map
public import TauCeti.Analysis.Normed.Interpolation.Lebesgue
public import TauCeti.Analysis.Sobolev.JetOperator

/-!
# First-order operators on the jets common to two exponents

Let `S` be a space of `Lᵖ` jets and `T` a space of `L^q` jets for a measure `μ` on the plane, for
instance the Sobolev spaces `W^{1,p}` and `W^{1,q}` of one domain. They form a compatible couple
inside `L¹ + L^∞`, the restriction `TauCeti.CompatibleCouple.restrict` of the Lebesgue couple to `S`
and `T`, whose intersection `S ∩ T` consists of the pairs of jets that agree almost everywhere
(`TauCeti.CompatibleCouple.mem_lebesgue_restrict_inter_iff`).

The first-order operators `TauCeti.jetOperator p μ M` and `TauCeti.jetOperator q μ M` of one
coefficient field agree on `S ∩ T`, where they define one bounded operator into `Lᵖ ∩ L^q`,
`TauCeti.jetOperatorInter S T M`. It is the restriction of the operator on `S`
(`TauCeti.jetOperator_comp_subtypeL_interFst`) and of the operator on `T`
(`TauCeti.jetOperator_comp_subtypeL_interSnd`). These are the two commutative squares needed to
compare the kernels, cokernels and indices of the two operators by
`LinearMap.kerEquivOfRegularity`, `LinearMap.cokerEquivOfRegularity` and
`ContinuousLinearMap.IsFredholm.isFredholm_and_index_eq_of_regularity`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

open CompatibleCouple (lebesgue mem_lebesgue_restrict_inter_iff)

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {μ : Measure (ℝ × ℝ)}

variable {S : Submodule ℝ (Lp (V × V × V) p μ)} {T : Submodule ℝ (Lp (V × V × V) q μ)}

variable (M : ℝ × ℝ → V × V × V →L[ℝ] W)

variable (S T) in
/-- The first-order operator of a coefficient field on the jets common to `S` and `T`, as a bounded
operator into `Lᵖ ∩ L^q`. -/
def jetOperatorInter :
    ((lebesgue ℝ (V × V × V) μ p q).restrict S T).inter →L[ℝ] (lebesgue ℝ W μ p q).inter :=
  ((lebesgue ℝ (V × V × V) μ p q).restrict S T).interMap ((jetOperator p μ M).comp S.subtypeL)
    ((jetOperator q μ M).comp T.subtypeL) fun x ↦ by
      refine CompatibleCouple.sumSpace_ext _ ?_
      rw [CompatibleCouple.sumSpaceEmbed_fstToSum, CompatibleCouple.sumSpaceEmbed_sndToSum,
        CompatibleCouple.lebesgue_embed₀, CompatibleCouple.lebesgue_embed₁,
        L1AddLinfty.ofLp_eq_ofLp_iff, CompatibleCouple.interFst_apply,
        CompatibleCouple.interSnd_apply]
      exact jetOperator_ae_eq_of_ae_eq M (mem_lebesgue_restrict_inter_iff.1 x.property)

@[simp]
theorem coe_jetOperatorInter_fst (x : ((lebesgue ℝ (V × V × V) μ p q).restrict S T).inter) :
    (jetOperatorInter S T M x).val.1 = jetOperator p μ M x.val.1 := by
  simp [jetOperatorInter]

@[simp]
theorem coe_jetOperatorInter_snd (x : ((lebesgue ℝ (V × V × V) μ p q).restrict S T).inter) :
    (jetOperatorInter S T M x).val.2 = jetOperator q μ M x.val.2 := by
  simp [jetOperatorInter]

/-- The operator on `S ∩ T` is the restriction of the operator on `S`. -/
theorem jetOperator_comp_subtypeL_interFst
    (x : ((lebesgue ℝ (V × V × V) μ p q).restrict S T).inter) :
    (jetOperator p μ M).comp S.subtypeL
        (((lebesgue ℝ (V × V × V) μ p q).restrict S T).interFst x) =
      (lebesgue ℝ W μ p q).interFst (jetOperatorInter S T M x) := by
  simp

/-- The operator on `S ∩ T` is the restriction of the operator on `T`. -/
theorem jetOperator_comp_subtypeL_interSnd
    (x : ((lebesgue ℝ (V × V × V) μ p q).restrict S T).inter) :
    (jetOperator q μ M).comp T.subtypeL
        (((lebesgue ℝ (V × V × V) μ p q).restrict S T).interSnd x) =
      (lebesgue ℝ W μ p q).interSnd (jetOperatorInter S T M x) := by
  simp

end TauCeti
