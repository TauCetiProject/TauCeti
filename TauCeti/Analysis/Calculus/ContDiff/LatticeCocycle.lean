/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition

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

* `Submodule.exists_contDiff_locallyFinite_finsum_translates_eq_one`: a smooth function whose
  translates by a discrete subgroup are a partition of unity.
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

private theorem exists_translates_eq_one_of_isZLattice (L : Submodule ℤ V) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ (LocallyFinite fun a : L ↦ support fun z ↦ χ (z - a)) ∧
      ∀ z, ∑ᶠ a : L, χ (z - a) = 1 := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨χ, hχ, hχc, -, hsum⟩ := ZLattice.exists_hasSum_translates_eq_one L
  -- Only finitely many translates of `χ` meet a given ball.
  have hlf : LocallyFinite fun a : L ↦ support fun z ↦ χ (z - a) := fun x ↦ by
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
    have hK : IsCompact ((fun p : V × V ↦ p.1 - p.2) '' (Metric.closedBall x 1 ×ˢ tsupport χ)) :=
      ((isCompact_closedBall x 1).prod hχc.isCompact).image (by fun_prop)
    have hL : IsClosed (L : Set V) := by
      rw [← Submodule.coe_toAddSubgroup]
      exact AddSubgroup.isClosed_of_discreteTopology
    refine ((Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hK.isBounded
      hL).preimage Subtype.val_injective.injOn).subset ?_
    rintro a ⟨y, hy, hyB⟩
    exact ⟨⟨(y, y - a), ⟨hyB, subset_tsupport _ hy⟩, sub_sub_cancel y (a : V)⟩, a.property⟩
  exact ⟨χ, hχ, hlf, fun z ↦ by
    rw [← tsum_eq_finsum (L := .unconditional L) (hlf.point_finite z), (hsum z).tsum_eq]⟩

/-- **A partition of unity by translates.** For a discrete subgroup `L` of a finite-dimensional real
normed space there is a smooth function whose translates by `L` are locally finite and sum
to `1`. -/
theorem exists_contDiff_locallyFinite_finsum_translates_eq_one (L : Submodule ℤ V)
    [DiscreteTopology L] :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ (LocallyFinite fun a : L ↦ support fun z ↦ χ (z - a)) ∧
      ∀ z, ∑ᶠ a : L, χ (z - a) = 1 := by
  -- `L` is a full lattice in its real span `F`; compose with a projection `p` to `F`.
  let F := span ℝ (L : Set V)
  let L₀ := ZLattice.comap ℝ L F.subtype
  have : DiscreteTopology L₀ :=
    ZLattice.comap_discreteTopology ℝ L F.subtypeL.continuous F.injective_subtype
  have : IsZLattice ℝ L₀ := ⟨by
    rw [ZLattice.coe_comap, ← (map_injective_of_injective F.injective_subtype).eq_iff, map_span,
      map_top, range_subtype, image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, subset_span hx⟩, rfl⟩]⟩
  obtain ⟨p₀, hp₀⟩ := F.subtype.exists_leftInverse_of_injective F.ker_subtype
  let p : V →L[ℝ] F := p₀.toContinuousLinearMap
  let e : L ≃ L₀ :=
    { toFun a := ⟨⟨a, subset_span a.property⟩, a.property⟩
      invFun a := ⟨a, a.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hp (a : L) : p a = e a := LinearMap.congr_fun hp₀ (e a : F)
  obtain ⟨χ, hχ, hlf, hsum⟩ := exists_translates_eq_one_of_isZLattice L₀
  refine ⟨χ ∘ p, hχ.comp p.contDiff, ?_, fun z ↦ ?_⟩
  · have h := (hlf.comp_injective e.injective).preimage_continuous p.continuous
    simpa only [comp_apply, map_sub, hp, ← support_comp_eq_preimage, comp_def] using h
  · simpa only [comp_apply, map_sub, hp] using
      (finsum_comp_equiv e (f := fun a : L₀ ↦ χ (p z - a))).trans (hsum (p z))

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
