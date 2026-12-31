/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Extension
public import TauCeti.Analysis.Normed.Field.TopologicalTrdeg.Modified.Basic
import Mathlib.Topology.Algebra.Valued.NormedValued
import TauCeti.Analysis.Normed.Field.TopologicalTrdeg.Abhyankar

/-!
# The Abhyankar inequality for the modified topological transcendence degree

Let `L / K` be a field extension, where `L` is a normed field, and let `vL` be a valuation on `L`
with the same order as the norm that extends a valuation `vK` on `K`. The rational rank of the
quotient of the value groups plus the transcendence degree of the residue field extension is at
most the modified topological transcendence degree `TauCeti.modifiedTopologicalTrdeg K L`.

For such `vL` this strengthens the bound by the topological transcendence degree
(`Valuation.HasExtension.toENat_rank_add_toENat_trdeg_le_topologicalTrdeg_of_norm`), since the
modified degree is at most the topological one. Unlike that bound, it does not cover valuations of
higher rank that only refine the order of the norm. The modified degree is the least topological
transcendence degree of a complete algebraically closed nonarchimedean field `E` extending `L`, and
the valuation of the norm of `E` extends `vL`. Every dense intermediate field of `E` approximates
the image of `L` for this valuation, so the Abhyankar inequality for an approximating algebra
bounds the sum by the topological transcendence degree of `E`
(`Valuation.HasExtension.toENat_rank_add_toENat_trdeg_le_topologicalTrdeg_of_hasExtension`).

For an extension `C ⊆ C'` of complete algebraically closed nonarchimedean fields, with residue
fields `k ⊆ k'` and value groups `Γ ⊆ Γ'`, this is the inequality
`trdeg(k' / k) + dim_ℚ (Γ' / Γ) ≤ trdeg.mod(C' / C)` in the proof of Scholze's bound on the
cohomological dimension at the points of a diamond. The rational rank of an abelian group is its
rank as a `ℤ`-module.

## Main results

* `Valuation.HasExtension.toENat_rank_add_toENat_trdeg_le_modifiedTopologicalTrdeg`: the Abhyankar
  inequality for the modified topological transcendence degree.

## References

* P. Scholze, *Étale cohomology of diamonds*, the paragraph before Definition 21.5 and the proof of
  Proposition 21.16.
-/

public section

open Cardinal IsLocalRing TauCeti

namespace Valuation.HasExtension

variable {K L Γ₀ Γ₁ : Type*} [Field K] [NormedField L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]

/-- **The Abhyankar inequality for the modified topological transcendence degree.** Let `L` be a
normed field and `vL` a valuation on `L` with the same order as the norm, extending a valuation
`vK` on `K`. Then the rational rank of the quotient of the value groups plus the transcendence
degree of the residue field extension is at most `modifiedTopologicalTrdeg K L`. Here the rational
rank of an abelian group is its rank as a `ℤ`-module, and infinite cardinals count as `⊤`. -/
theorem toENat_rank_add_toENat_trdeg_le_modifiedTopologicalTrdeg (vK : Valuation K Γ₀)
    (vL : Valuation L Γ₁) [vK.HasExtension vL] (hvL : ∀ x y : L, vL x ≤ vL y ↔ ‖x‖ ≤ ‖y‖) :
    toENat (Module.rank ℤ (Additive (vL.valueGroup ⧸
      (vL.comap (algebraMap K L)).valueGroup.subgroupOf vL.valueGroup))) +
      toENat (Algebra.trdeg (ResidueField vK.valuationSubring)
        (ResidueField vL.valuationSubring)) ≤ modifiedTopologicalTrdeg K L := by
  refine le_modifiedTopologicalTrdeg fun E ↦ ?_
  intros
  -- The valuation of the norm of `E` extends `vL`, because `L → E` is isometric.
  have : vL.HasExtension (NormedField.valuation (K := E)) :=
    ⟨fun x y ↦ by simp [hvL, ← NNReal.coe_le_coe]⟩
  refine toENat_rank_add_toENat_trdeg_le_topologicalTrdeg_of_hasExtension vK vL
    NormedField.valuation fun y hy ↦ ?_
  filter_upwards [Metric.ball_mem_nhds y (norm_pos_iff.2 hy)] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  simpa [← NNReal.coe_lt_coe] using hx

end Valuation.HasExtension
