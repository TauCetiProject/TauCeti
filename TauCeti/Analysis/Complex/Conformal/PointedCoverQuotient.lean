/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.PointedCoverDeck
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.UnitDiscAutIsometry
public import TauCeti.Geometry.Manifold.Quotient.Covering

/-!
# Quotient covering structure of a pointed cover

The covering map `F.coverMap : 𝔻 → Ω` of a pointed cover is a quotient covering map for the deck
group `deckSubgroup F` inside the disc automorphism group: each fibre is a single deck orbit, and
the deck action is continuous and free. This is the first step in descending invariant structures
(such as the hyperbolic metric) from the disc to `Ω`.

## Main results

* `PointedCover.isQuotientCoveringMap_coverMap`: `F.coverMap` is a quotient covering map for the
  deck group `deckSubgroup F`.
-/

public section

open _root_.Complex Metric Set
open scoped Topology Manifold MatrixGroups

noncomputable section

namespace TauCeti

namespace PointedCover

variable {Ω : Set ℂ} {a : ℂ} (F : PointedCover Ω a)

/-- The standard disc automorphisms act continuously on the disc. -/
instance unitDiscAut.continuousConstSMul : ContinuousConstSMul unitDiscAut Complex.UnitDisc where
  continuous_const_smul g := by
    obtain ⟨u, a, hg⟩ := mem_unitDiscAut_iff.mp g.property
    have hsmul : (fun x : Complex.UnitDisc => g • x) =
        fun x => unitDiscStandardAutomorphismEquiv u a x := by
      funext x
      rw [Subgroup.smul_def, hg, Equiv.Perm.smul_def]
    rw [hsmul]
    rw [Complex.UnitDisc.isEmbedding_coe.continuous_iff]
    have hcont : Continuous (fun z : Complex.UnitDisc =>
        (u : ℂ) * (((z : ℂ) - (a : ℂ)) /
          (1 - (starRingEnd ℂ) (a : ℂ) * (z : ℂ)))) := by
      rw [continuous_iff_continuousAt]
      intro z
      exact (continuousAt_unitDiscStandardAutomorphismFormula (u : ℂ) a.norm_lt_one
        z.norm_lt_one.le).comp continuous_subtypeVal.continuousAt
    convert hcont using 1
    funext z
    exact coe_unitDiscStandardAutomorphismEquiv_apply u a z

/-- The deck group acts continuously on the disc. -/
instance deckSubgroup.continuousConstSMul :
    ContinuousConstSMul (deckSubgroup F) Complex.UnitDisc where
  continuous_const_smul g := by
    have h := (continuous_const_smul (g : unitDiscAut) :
      Continuous (fun z : Complex.UnitDisc => (g : unitDiscAut) • z))
    simpa [Subgroup.smul_def] using h

/-- The deck action is free on the disc. -/
instance deckSubgroup.isCancelSMul : IsCancelSMul (deckSubgroup F) Complex.UnitDisc := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro g x hx
  have hx' : ((g : unitDiscAut) : Equiv.Perm Complex.UnitDisc) x = x := by
    simpa [Subgroup.smul_def] using hx
  exact Subtype.ext (deckAut_eq_one_of_fix F (g : unitDiscAut)
    ((mem_deckSubgroup_iff F (g : unitDiscAut)).mp g.property) hx')

/-- `F.coverMap` is a quotient covering map for the deck group `deckSubgroup F`. -/
theorem isQuotientCoveringMap_coverMap :
    IsQuotientCoveringMap (F.coverMap : Complex.UnitDisc → Ω) (deckSubgroup F) := by
  rw [isQuotientCoveringMap_iff_isCoveringMap_and]
  refine ⟨F.isCoveringMap_coverMap, F.coverMap_surjective, inferInstance, inferInstance, ?_⟩
  intro x y
  constructor
  · intro hxy
    -- `F x = F y` gives a deck automorphism taking `y` to `x`.
    have hxy' : F.toFun (x : ℂ) = F.toFun (y : ℂ) := by
      simpa using congrArg Subtype.val hxy
    obtain ⟨g, hg⟩ := F.exists_deckSubgroup_smul_eq hxy'.symm
    exact ⟨g, by simpa [Subgroup.smul_def] using hg⟩
  · rintro ⟨g, rfl⟩
    have hgz := (mem_deckSubgroup_iff F (g : unitDiscAut)).mp g.property y
    exact Subtype.ext (by simpa [Subgroup.smul_def] using hgz)

/-- The image of the deck group under the explicit `PSL(2, ℝ)` realization of the disc
automorphism group. -/
noncomputable def deckPSLSubgroup : Subgroup PSL(2, ℝ) :=
  (deckSubgroup F).map UnitDiscHyperbolic.unitDiscAutToPSL

lemma mem_deckPSLSubgroup_iff (q : PSL(2, ℝ)) :
    q ∈ deckPSLSubgroup F ↔
      ∃ g : deckSubgroup F, UnitDiscHyperbolic.unitDiscAutToPSL (g : unitDiscAut) = q := by
  rw [deckPSLSubgroup, Subgroup.mem_map]
  exact ⟨fun ⟨g, hg, hq⟩ => ⟨⟨g, hg⟩, hq⟩, fun ⟨g, hq⟩ => ⟨g, g.property, hq⟩⟩

/-- The map from the deck group to its `PSL(2, ℝ)` image is injective. -/
lemma deckSubgroup_toPSL_injective :
    Function.Injective
      (fun g : deckSubgroup F => UnitDiscHyperbolic.unitDiscAutToPSL (g : unitDiscAut)) :=
  fun _ _ h => Subtype.ext (UnitDiscHyperbolic.unitDiscAutToPSL_injective h)

end PointedCover

end TauCeti

end

end
