/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.FixedPoints.Topology
import TauCeti.Analysis.Convex.AffineOn
import TauCeti.Dynamics.BirkhoffSum.Average

/-!
# The Markov–Kakutani fixed-point theorem

Let `K` be a convex subset of a vector space `E`. A self-map `T : K → K` is *affine* when
`T (a • x + b • y) = a • T x + b • T y` in `E` for all `x y ∈ K` and `a b ≥ 0` with `a + b = 1`;
it is not assumed to be the restriction of an affine map of `E`. This file proves the
**Markov–Kakutani theorem** (`TauCeti.exists_forall_isFixedPt_of_commute`): a family of pairwise
commuting continuous affine self-maps of a nonempty compact convex subset `K` of a Hausdorff real
topological vector space has a common fixed point. The family may be infinite or empty, the maps
need not be invertible, and no local convexity is assumed.

* `TauCeti.exists_mem_isFixedPt_of_mapsTo`: a continuous affine self-map of `K` has a fixed point
  in every nonempty compact subset `S` of `K` that it maps into itself and whose image in `E` is
  convex.
* `TauCeti.exists_forall_isFixedPt_of_commute`: the Markov–Kakutani theorem.

The proofs rest on facts about affine self-maps that need no topology: such a map sends Birkhoff
averages of an orbit to Birkhoff averages (`TauCeti.apply_birkhoffAverage_of_affine`, in
`TauCeti.Dynamics.BirkhoffSum.Average`), and the common fixed points of a family of them form a
convex set (`TauCeti.convex_image_biInter_fixedPoints`, in `TauCeti.Analysis.Convex.AffineOn`).

## References

* A. Markov, *Quelques théorèmes sur les ensembles abéliens*, Doklady Akad. Nauk SSSR (N.S.) 10
  (1936), 311–314.
* S. Kakutani, *Two fixed-point theorems concerning bicompact convex sets*, Proc. Imp. Acad.
  Tokyo 14 (1938), 242–245.
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991, Theorem 5.23.
-/

public section

open Filter Finset Function Set Topology

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] {K : Set E}

/-- An affine self-map `T` of a convex set `K` in a Hausdorff real topological vector space has a
fixed point in every nonempty compact `S ⊆ K` that `T` maps into itself, on which `T` is
continuous, and whose image in `E` is convex. -/
theorem exists_mem_isFixedPt_of_mapsTo {hKc : Convex ℝ K} {T : K → K}
    (haff : ∀ (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      (T ⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : E) =
        a • (T x : E) + b • (T y : E))
    {S : Set K} (hS : IsCompact S) (hSc : Convex ℝ (Subtype.val '' S)) (hSne : S.Nonempty)
    (hTS : MapsTo T S S) (hT : ContinuousOn T S) : ∃ z ∈ S, IsFixedPt T z := by
  obtain ⟨x, hx⟩ := hSne
  -- The Birkhoff averages `y n` of the orbit of `x`, over `n + 1` terms, lie in `S`.
  choose y hyS hy using fun n : ℕ ↦
    hSc.birkhoffAverage_mem n.succ_ne_zero fun k _ ↦ mem_image_of_mem _ (hTS.iterate k hx)
  -- `T` moves `y n` by `(n + 1)⁻¹ • (T^[n + 1] x - x)`, which tends to `0` because these
  -- differences stay in the von Neumann bounded set `S - S`.
  set D : K → E := fun w ↦ (T w : E) - w with hD
  have hdisp (n : ℕ) : D (y n) = ((n + 1 : ℕ) : ℝ)⁻¹ • ((T^[n + 1] x : E) - x) := by
    simp only [hD]
    rw [apply_birkhoffAverage_of_affine haff n.succ_ne_zero (hy n), hy n,
      birkhoffAverage_apply_sub_birkhoffAverage]
  have hSE : IsCompact (Subtype.val '' S) := hS.image continuous_subtypeVal
  have hdiff := (hSE.isVonNBounded ℝ).sub (hSE.isVonNBounded ℝ)
  have hlim : Tendsto (D ∘ y) atTop (𝓝 0) := by
    refine Tendsto.congr (fun n ↦ ?_) (hdiff.smul_tendsto_zero (Eventually.of_forall fun n ↦
      sub_mem_sub (mem_image_of_mem _ (hTS.iterate (n + 1) hx)) (mem_image_of_mem _ hx))
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)))
    rw [Pi.smul_apply', comp_apply, comp_apply, hdisp n]
  -- A cluster point `z ∈ S` of the averages is fixed: `D z` is a cluster point of `D ∘ y`.
  obtain ⟨z, hzS, hz⟩ :=
    hS.exists_mapClusterPt_of_frequently (l := atTop) (Frequently.of_forall hyS)
  have hDz : ContinuousWithinAt D S z := by
    rw [hD]
    exact ((continuous_subtypeVal.comp_continuousOn hT).sub
      continuous_subtypeVal.continuousOn) z hzS
  have hmap : map y atTop ≤ 𝓟 S := tendsto_principal.2 (Eventually.of_forall hyS)
  have hcl : MapClusterPt (D z) atTop (D ∘ y) :=
    hz.tendsto_comp' (hDz.tendsto.mono_left (inf_le_inf_left _ hmap))
  exact ⟨z, hzS, Subtype.ext (sub_eq_zero.1 (eq_of_nhds_neBot (hcl.clusterPt.mono hlim).neBot))⟩

/-- **The Markov–Kakutani theorem.** A family of pairwise commuting continuous affine self-maps
of a nonempty compact convex subset `K` of a Hausdorff real topological vector space has a common
fixed point. -/
theorem exists_forall_isFixedPt_of_commute (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {ι : Type*} (T : ι → K → K) (hT : ∀ i, Continuous (T i))
    (haff : ∀ i (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      (T i ⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : E) =
        a • (T i x : E) + b • (T i y : E))
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) :
    ∃ x : K, ∀ i, Function.IsFixedPt (T i) x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hclosed (i : ι) : IsClosed (fixedPoints (T i)) := isClosed_fixedPoints (hT i)
  -- Every finite subfamily has a common fixed point, by induction on the subfamily: the next map
  -- preserves the compact convex set of common fixed points of the earlier ones.
  have hfin (u : Finset ι) : (univ ∩ ⋂ i ∈ u, fixedPoints (T i)).Nonempty := by
    classical
    rw [univ_inter]
    induction u using Finset.induction_on with
    | empty =>
      have := hne.to_subtype
      simp
    | insert j u _ ih =>
      have hconv := convex_image_biInter_fixedPoints haff (u : Set ι)
      rw [set_biInter_coe] at hconv
      obtain ⟨x, hxu, hxj⟩ := exists_mem_isFixedPt_of_mapsTo (haff j)
        (isClosed_biInter fun i _ ↦ hclosed i).isCompact hconv ih
        (mapsTo_iInter₂.2 fun i hi ↦ (hcomm j i).semiconj.mapsTo_fixedPoints.mono_left
          (biInter_subset_of_mem hi)) (hT j).continuousOn
      rw [set_biInter_insert]
      exact ⟨x, hxj, hxu⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.inter_iInter_nonempty _ hclosed hfin
  exact ⟨x, mem_iInter.1 hx⟩

end TauCeti
