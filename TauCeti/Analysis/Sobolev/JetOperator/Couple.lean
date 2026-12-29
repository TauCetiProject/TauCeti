/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.Lebesgue
public import TauCeti.Analysis.Sobolev.JetOperator

/-!
# First-order operators on the jets common to two exponents

Let `S` be a space of `Lᵖ` jets and `T` a space of `L^q` jets for a measure `μ` on the plane, for
instance the Sobolev spaces `W^{1,p}` and `W^{1,q}` of one domain. They form a compatible couple
`TauCeti.CompatibleCouple.lebesgueSubmodule S T` inside `L¹ + L^∞`, whose intersection `S ∩ T`
consists of the pairs of jets that agree almost everywhere
(`TauCeti.CompatibleCouple.mem_lebesgueSubmodule_inter_iff`).

The first-order operators `TauCeti.jetOperator p μ M` and `TauCeti.jetOperator q μ M` of one
coefficient field agree on `S ∩ T`, where they define one linear map into `Lᵖ ∩ L^q`, the operator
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

open CompatibleCouple (lebesgueSubmodule mem_lebesgueSubmodule_inter_iff)

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {μ : Measure (ℝ × ℝ)}

variable {S : Submodule ℝ (Lp (V × V × V) p μ)} {T : Submodule ℝ (Lp (V × V × V) q μ)}

variable (M : ℝ × ℝ → V × V × V →L[ℝ] W)

variable (S T) in
/-- The first-order operator of a coefficient field on the jets common to `S` and `T`, with values
in `Lᵖ ∩ L^q`. -/
def jetOperatorInter :
    (lebesgueSubmodule S T).inter →ₗ[ℝ] (CompatibleCouple.lebesgue ℝ W μ p q).inter :=
  (((jetOperator p μ M).comp S.subtypeL).toLinearMap.prodMap
    ((jetOperator q μ M).comp T.subtypeL).toLinearMap).restrict
      fun _ hx ↦ CompatibleCouple.mem_lebesgue_inter_iff.2
        (jetOperator_ae_eq_of_ae_eq M (mem_lebesgueSubmodule_inter_iff.1 hx))

/-- The operator on `S ∩ T` is the restriction of the operator on `S`. -/
theorem jetOperator_comp_subtypeL_interFst (x : (lebesgueSubmodule S T).inter) :
    (jetOperator p μ M).comp S.subtypeL ((lebesgueSubmodule S T).interFst x) =
      (CompatibleCouple.lebesgue ℝ W μ p q).interFst (jetOperatorInter S T M x) := by
  rw [CompatibleCouple.interFst_apply, CompatibleCouple.interFst_apply]
  rfl

/-- The operator on `S ∩ T` is the restriction of the operator on `T`. -/
theorem jetOperator_comp_subtypeL_interSnd (x : (lebesgueSubmodule S T).inter) :
    (jetOperator q μ M).comp T.subtypeL ((lebesgueSubmodule S T).interSnd x) =
      (CompatibleCouple.lebesgue ℝ W μ p q).interSnd (jetOperatorInter S T M x) := by
  rw [CompatibleCouple.interSnd_apply, CompatibleCouple.interSnd_apply]
  rfl

end TauCeti
