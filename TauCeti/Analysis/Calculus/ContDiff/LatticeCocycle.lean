/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.DiscreteSubgroupPartition

/-!
# Smooth additive cocycles of a discrete subgroup are coboundaries

Let `L` be a discrete subgroup of a finite-dimensional real normed space `V`, for instance a full
lattice, and let `c l`, for `l ∈ L`, be `Cⁿ` functions on `V`, `n ≤ ∞`, with
`c (l + m) z = c l (z + m) + c m z`. Then there is one `Cⁿ` function `θ` with
`θ (z + l) - θ z = c l z` for all `l` and `z`
(`Submodule.exists_contDiff_forall_add_sub_eq_of_cocycle`): the first cohomology of `L` with values
in the smooth functions on `V` vanishes. With `χ` a smooth function whose translates by `L` are
locally finite and sum to `1` (`Submodule.exists_contDiff_locallyFinite_finsum_translates_eq_one`),
the function `θ z = -∑ a, χ (z - a) • c (-a) z` works.

## Main results

* `Submodule.exists_contDiff_forall_add_sub_eq_of_cocycle`: a `Cⁿ` additive cocycle of a discrete
  subgroup is a `Cⁿ` coboundary.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §2.1.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace Submodule

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Smooth additive cocycles of a discrete subgroup are coboundaries.** If `c l` is `Cⁿ` for every
`l` in the discrete subgroup `L`, and `c (l + m) z = c l (z + m) + c m z`, then there is a `Cⁿ`
function `θ` with `θ (z + l) - θ z = c l z`. -/
theorem exists_contDiff_forall_add_sub_eq_of_cocycle {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (L : Submodule ℤ V) [DiscreteTopology L] {n : ℕ∞} {c : L → V → W}
    (hc : ∀ l, ContDiff ℝ n (c l)) (hcocycle : ∀ l m z, c (l + m) z = c l (z + m) + c m z) :
    ∃ θ : V → W, ContDiff ℝ n θ ∧ ∀ (l : L) (z : V), θ (z + l) - θ z = c l z := by
  obtain ⟨χ, hχ, hlf, hone⟩ := L.exists_contDiff_locallyFinite_finsum_translates_eq_one
  have hfin (z : V) : (support fun a : L ↦ χ (z - a)).Finite := hlf.point_finite z
  have hsmul (z : V) (g : L → W) : (support fun a : L ↦ χ (z - a) • g a).Finite :=
    (hfin z).subset (support_smul_subset_left _ _)
  refine ⟨fun z ↦ -∑ᶠ a : L, χ (z - a) • c (-a) z, ?_, fun l z ↦ ?_⟩
  · refine (contMDiff_iff_contDiff.1 (contMDiff_finsum (fun a ↦ ?_)
      (hlf.subset fun a ↦ support_smul_subset_left _ _))).neg
    exact (((hχ.of_le (mod_cast le_top)).comp
      (contDiff_id.sub contDiff_const)).smul (hc (-a))).contMDiff
  · -- Translating by `l` shifts the index and adds `c l z` times the sum of the translates.
    have h : ∑ᶠ a : L, χ (z + l - a) • c (-a) (z + l) =
        ∑ᶠ a : L, (χ (z - a) • c (-a) z - χ (z - a) • c l z) := by
      rw [← finsum_comp_equiv (Equiv.addRight l)]
      refine finsum_congr fun a ↦ ?_
      have hca := hcocycle (-(a + l)) l z
      rw [neg_add, neg_add_cancel_right] at hca
      rw [Equiv.coe_addRight, neg_add, hca, ← smul_sub, add_sub_cancel_right, Submodule.coe_add,
        add_sub_add_right_eq_sub]
    beta_reduce
    rw [h, finsum_sub_distrib (hsmul z _) (hsmul z _), ← finsum_smul' (hfin z), hone, one_smul]
    abel

end Submodule
