/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import TauCeti.RingTheory.AlgebraicIndependent.Topological
import TauCeti.RingTheory.Valuation.Abhyankar

/-!
# The Abhyankar inequality for the topological transcendence degree

Let `L / K` be a field extension, `vL` a valuation on `L` that extends a valuation `vK` on `K`, and
suppose that every nonzero `y : L` has a neighbourhood on which `vL (x - y) < vL y`, as in the
topology of `vL` or of a norm whose order `vL` refines. The rational rank of the quotient of the
value groups plus the transcendence degree of the residue field extension is at most the
topological transcendence degree of `L` over `K`. The Abhyankar inequality bounds this sum by
`Algebra.trdeg K L`, which is usually infinite when `L` is complete; here the bound is the
transcendence degree of a dense intermediate field, because such a field has the same nonzero
values and the same residue field as `L`. The same argument applies to a dense intermediate field
of a valued extension `M` of `L` whose topology is compatible with `vM` in the same sense (every
nonzero `y : M` has a neighbourhood on which `vM (x - y) < vM y`), so the sum also bounds the
topological transcendence degree of `M` over `K`. This inequality is used to bound the
cohomological dimension of points of diamonds.

## Main results

* `Valuation.HasExtension.toENat_rank_add_toENat_trdeg_le_topologicalTrdeg`: the Abhyankar
  inequality for the topological transcendence degree.
* `Valuation.HasExtension.toENat_rank_add_toENat_trdeg_le_topologicalTrdeg_of_hasExtension`: the
  same quantity for `L / K` bounds the topological transcendence degree over `K` of every valued
  extension `M` of `L` whose topology is compatible with `vM` (every nonzero `y` has a
  neighbourhood on which `vM (x - y) < vM y`).
* `Valuation.HasExtension.toENat_rank_add_toENat_trdeg_le_topologicalTrdeg_of_norm`: the case of a
  normed field `L` and a valuation `vL` that refines the order of the norm.

## References

* P. Scholze, *Étale cohomology of diamonds*, Definition 21.2 and the proof of Proposition 21.16.
-/

public section

open Cardinal IsLocalRing TauCeti Topology

namespace Valuation.HasExtension

variable {K L Γ₀ Γ₁ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Γ₁]

/-- **The Abhyankar inequality for the topological transcendence degree of an extension.** Let
`vL` extend `vK` and `vM` extend `vL`, and let `M` have a topology in which every nonzero `y` has a
neighbourhood of elements `x` with `vM (x - y) < vM y`. Then the rational rank of the quotient of
the value groups of `L` and `K` plus the transcendence degree of the residue field extension of
`L / K` is at most the topological transcendence degree of `M` over `K`. Here the rational rank of
an abelian group is its rank as a `ℤ`-module, and infinite cardinals count as `⊤`. -/
theorem toENat_rank_add_toENat_trdeg_le_topologicalTrdeg_of_hasExtension [Field L] [Algebra K L]
    {M Γ₂ : Type*} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [TopologicalSpace M] [LinearOrderedCommGroupWithZero Γ₂] (vK : Valuation K Γ₀)
    (vL : Valuation L Γ₁) (vM : Valuation M Γ₂) [vK.HasExtension vL] [vL.HasExtension vM]
    (hvM : ∀ y : M, y ≠ 0 → ∀ᶠ x in 𝓝 y, vM (x - y) < vM y) :
    toENat (Module.rank ℤ (Additive (vL.valueGroup ⧸
      (vL.comap (algebraMap K L)).valueGroup.subgroupOf vL.valueGroup))) +
      toENat (Algebra.trdeg (ResidueField vK.valuationSubring)
        (ResidueField vL.valuationSubring)) ≤ topologicalTrdeg K M := by
  refine le_topologicalTrdeg fun A hA ↦ ?_
  have h := lift_rank_add_lift_trdeg_le_of_forall_exists_map_sub_algebraMap_lt vK vL vM A.val
    fun y hy ↦ by
      obtain ⟨a, ha, hay⟩ := hA.inter_nhds_nonempty (hvM _ ((map_ne_zero (algebraMap L M)).2 hy))
      exact ⟨⟨a, ha⟩, hay⟩
  simpa only [_root_.map_add, toENat_lift] using OrderHomClass.mono toENat h

/-- **The Abhyankar inequality for the topological transcendence degree.** Let `vL` extend `vK`,
and let `L` have a topology in which every nonzero `y` has a neighbourhood of elements `x` with
`vL (x - y) < vL y`. Then the rational rank of the quotient of the value groups plus the
transcendence degree of the residue field extension is at most the topological transcendence degree
of `L` over `K`. Here the rational rank of an abelian group is its rank as a `ℤ`-module, and
infinite cardinals count as `⊤`. -/
theorem toENat_rank_add_toENat_trdeg_le_topologicalTrdeg [Field L] [Algebra K L]
    [TopologicalSpace L] (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) [vK.HasExtension vL]
    (hvL : ∀ y : L, y ≠ 0 → ∀ᶠ x in 𝓝 y, vL (x - y) < vL y) :
    toENat (Module.rank ℤ (Additive (vL.valueGroup ⧸
      (vL.comap (algebraMap K L)).valueGroup.subgroupOf vL.valueGroup))) +
      toENat (Algebra.trdeg (ResidueField vK.valuationSubring)
        (ResidueField vL.valuationSubring)) ≤ topologicalTrdeg K L :=
  toENat_rank_add_toENat_trdeg_le_topologicalTrdeg_of_hasExtension vK vL vL hvL

/-- The Abhyankar inequality for the topological transcendence degree of a normed field `L` over
`K`, for a valuation `vL` on `L` that extends `vK` and refines the order of the norm: `‖x‖ < ‖y‖`
implies `vL x < vL y`. This includes a `vL` with the same order as the norm, and valuations of
higher rank that have the norm as a coarsening. -/
theorem toENat_rank_add_toENat_trdeg_le_topologicalTrdeg_of_norm [NormedField L] [Algebra K L]
    (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) [vK.HasExtension vL]
    (hvL : ∀ x y : L, ‖x‖ < ‖y‖ → vL x < vL y) :
    toENat (Module.rank ℤ (Additive (vL.valueGroup ⧸
      (vL.comap (algebraMap K L)).valueGroup.subgroupOf vL.valueGroup))) +
      toENat (Algebra.trdeg (ResidueField vK.valuationSubring)
        (ResidueField vL.valuationSubring)) ≤ topologicalTrdeg K L := by
  refine toENat_rank_add_toENat_trdeg_le_topologicalTrdeg vK vL fun y hy ↦ ?_
  filter_upwards [Metric.ball_mem_nhds y (_root_.norm_pos_iff.2 hy)] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  exact hvL _ _ hx

end Valuation.HasExtension
