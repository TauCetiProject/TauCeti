/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.OfMulDistribMulAction

/-!
# Cohomological transport for relabelled group extensions

Given a group extension `S : GroupExtension M E G` with abelian kernel and action-intertwining
equivalences `eM : M' ≃* M` and `eG : G ≃* G'`, `MulEquiv.relabelCohomologyIso`
gives an isomorphism `Hⁿ(G, M) ≅ Hⁿ(G', M')`.

In degree `2`, this isomorphism sends the cohomology class of any normalized section of `S` to the
cohomology class of any normalized section of any extension `S'` equal to `S.relabel eM eG`
(`MulEquiv.relabelCohomologyIso_cohomologyClass_factorSet`). In particular, two
extensions whose kernels and quotients are identified with a common pair `(M', G')` inducing the
same action can have their classes compared directly inside the single group `H²(G', M')`.

## Main results

* `MulEquiv.relabelCohomologyIso_cohomologyClass_factorSet`: `relabelCohomologyIso`
  in degree `2` transports the cohomology class of an extension to that of any extension equal to
  its relabelling.
-/

public section

namespace MulEquiv

open CategoryTheory _root_.groupCohomology TauCeti TauCeti.GroupExtension

section Cohomology

variable {G M G' M' : Type} [Group G] [CommGroup M] [MulDistribMulAction G M]
  [Group G'] [CommGroup M'] [MulDistribMulAction G' M']

/-- **Cohomology class transport under relabelling.** In degree `2`, `relabelCohomologyIso` sends
the cohomology class of any normalized section of `S` to the cohomology class of any normalized
section of any extension `S'` equal to `S.relabel eM eG`. -/
theorem relabelCohomologyIso_cohomologyClass_factorSet {E : Type*} [Group E]
    {S : GroupExtension M E G} {S' : GroupExtension M' E G'}
    (eM : M' ≃* M) (eG : G ≃* G')
    (hsmul : ∀ (g : G) (m : M'), eM (eG g • m) = g • eM m)
    (hS : S' = S.relabel eM eG)
    (σ : S.Section) (hσ : σ 1 = 1) (hact : S.InducesAction)
    (σ' : S'.Section) (hσ' : σ' 1 = 1) (hact' : S'.InducesAction) :
    (eM.relabelCohomologyIso eG hsmul 2).hom (factorSet σ hσ hact).cohomologyClass =
      (factorSet σ' hσ' hact').cohomologyClass := by
  subst hS
  have hσr : (σ.relabel eM eG) 1 = 1 := (σ.relabel_one_eq_one_iff eM eG).2 hσ
  rw [← cohomologyClass_factorSet_eq (σ.relabel eM eG) σ' hσr hσ' hact',
    FactorSet.cohomologyClass_def, FactorSet.cohomologyClass_def]
  refine eM.relabelCohomologyIso_hom_H2π eG hsmul _ _ fun g₁' g₂' ↦ ?_
  rw [Rep.toAdditive_apply, Rep.toAdditive_apply]
  simp [FactorSet.coe_toCocycles₂, coe_factorSet, σ.factorSetFun_relabel]

end Cohomology

end MulEquiv
