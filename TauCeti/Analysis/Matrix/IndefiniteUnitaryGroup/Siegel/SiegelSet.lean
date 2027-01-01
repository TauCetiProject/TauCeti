/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelDomain.SiegelSet
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HyperbolicBall
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Siegel.Distance

/-!
# Siegel sets as subsets of the complex ball

Let `e` be a unitary splitting of the coordinates of the complex unit ball, so that
`w ↦ siegelCayley (e w)` maps the ball onto the Siegel domain. A Siegel set
`TauCeti.siegelSet` of the Siegel domain then corresponds to a subset of the ball
`TauCeti.HyperbolicBall` with its invariant metric.

## Main results

* `TauCeti.isCompact_setOf_siegelCayley_mem_siegelSet`: for a Siegel set over a compact set, the
  subset of the ball corresponding to its part of bounded height is compact.

## References

* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  Ann. of Math. 197 (2023), §3.4.
-/

public section

open Metric Set Topology TauCeti.Matrix.indefiniteUnitaryGroup

namespace TauCeti

attribute [local instance] trivialMulDistribMulAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {q : Type*} [Fintype q]

/-- **The part of bounded height of a Siegel set over a compact set, as a subset of the ball with
its invariant metric, is compact.** -/
theorem isCompact_setOf_siegelCayley_mem_siegelSet
    (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ)) {Ω : Set (SiegelHeisenberg E)}
    (hΩ : IsCompact Ω) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    IsCompact {y : HyperbolicBall ℂ q | siegelCayley (e y.toBall) ∈ siegelSet Ω c ∧
      siegelHeight (siegelCayley (e y.toBall)) ≤ C} := by
  have hind : IsInducing fun y : HyperbolicBall ℂ q ↦ (y.toBall : EuclideanSpace ℂ q) := by
    simpa only [Function.comp_def, HyperbolicBall.homeomorphBall_apply] using
      IsInducing.subtypeVal.comp (HyperbolicBall.homeomorphBall (𝕜 := ℂ) (q := q)).isInducing
  have hsub : siegelSet Ω c ∩ {p | siegelHeight p ≤ C} ⊆ siegelCayley.target :=
    inter_subset_left.trans
      ((siegelSet_subset_siegelDomain hc).trans siegelDomain_subset_siegelCayley_target)
  refine hind.isCompact_iff.2 ?_
  convert ((isCompact_siegelSet_inter (c := c) hΩ C).image_of_continuousOn
    (siegelCayley.symm.continuousOn.mono hsub)).image e.symm.continuous using 1
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨_, hy, siegelCayley.left_inv (apply_mem_siegelCayley_source e y.toBall.property)⟩,
      e.symm_apply_apply _⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨y, rfl⟩ := exists_siegelCayley_toBall_eq e (siegelSet_subset_siegelDomain hc hp.1)
    refine ⟨y, hp, ?_⟩
    rw [siegelCayley.left_inv (apply_mem_siegelCayley_source e y.toBall.property),
      e.symm_apply_apply]

end TauCeti
