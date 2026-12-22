/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.FixedPoints.Topology
import TauCeti.Analysis.Convex.AffineOn
import TauCeti.Dynamics.BirkhoffSum.Average
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.MapClusterPt

/-!
# The Markov–Kakutani fixed-point theorem

Let `K` be a convex subset of a vector space `E`. A self-map `T : K → K` is *affine* when
`T (a • x + b • y) = a • T x + b • T y` in `E` for all `x y ∈ K` and `a b ≥ 0` with `a + b = 1`;
it is not assumed to be the restriction of an affine map of `E`. This file proves the
**Markov–Kakutani theorem** (`IsCompact.exists_forall_isFixedPt_of_commute`): a family of pairwise
commuting continuous affine self-maps of a nonempty compact convex subset `K` of a Hausdorff real
topological vector space has a common fixed point. The family may be infinite or empty, the maps
need not be invertible, and no local convexity is assumed.

* `TauCeti.exists_mem_isFixedPt_of_mapsTo`: a continuous affine self-map of `K` has a fixed point
  in every nonempty compact subset `S` of `K` that it maps into itself and whose image in `E` is
  convex.
* `TauCeti.exists_mem_forall_isFixedPt_of_mapsTo`: the relative form of the theorem. Continuous
  affine self-maps of `K` that map such a set `S` into itself and commute pairwise on `S` have a
  common fixed point in `S`.
* `IsCompact.exists_forall_isFixedPt_of_commute`: the Markov–Kakutani theorem.
* `TauCeti.exists_forall_smul_eq_of_isSolvable`: a solvable group acting on `K` by continuous
  affine maps has a fixed point. The group carries no topology.

The proofs rest on facts about affine self-maps that need no topology: such a map sends Birkhoff
averages of an orbit to Birkhoff averages (`TauCeti.apply_birkhoffAverage_of_affine`, in
`TauCeti.Dynamics.BirkhoffSum.Average`), and the common fixed points of a family of them form a
convex set (`TauCeti.convex_image_biInter_fixedPoints`, in `TauCeti.Analysis.Convex.AffineOn`).

For a solvable group `G`, the points of `K` fixed by a normal subgroup form a nonempty compact set
with convex image, mapped into itself by `G`, as soon as they exist. Going down the derived series
`G⁽ᵏ⁾`, the elements of `G⁽ᵏ⁾` commute on the points fixed by `G⁽ᵏ⁺¹⁾ = ⁅G⁽ᵏ⁾, G⁽ᵏ⁾⁆`, and
the relative form of the theorem gives a point fixed by `G⁽ᵏ⁾`. Since `G⁽ⁿ⁾` is trivial for some
`n`, this reaches `G⁽⁰⁾ = G`.

## References

* A. Markov, *Quelques théorèmes sur les ensembles abéliens*, Doklady Akad. Nauk SSSR (N.S.) 10
  (1936), 311–314.
* S. Kakutani, *Two fixed-point theorems concerning bicompact convex sets*, Proc. Imp. Acad.
  Tokyo 14 (1938), 242–245.
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991, Theorem 5.23.
-/

public section

open Filter Finset Function Set Topology
open scoped commutatorElement

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] {K : Set E}

namespace TauCeti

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
  have hdisp (n : ℕ) :
      (T (y n) : E) - y n = ((n + 1 : ℕ) : ℝ)⁻¹ • ((T^[n + 1] x : E) - x) := by
    rw [apply_birkhoffAverage_of_affine haff n.succ_ne_zero (hy n), hy n,
      birkhoffAverage_apply_sub_birkhoffAverage]
  have hSE : IsCompact (Subtype.val '' S) := hS.image continuous_subtypeVal
  have hdiff := (hSE.isVonNBounded ℝ).sub (hSE.isVonNBounded ℝ)
  have hlim : Tendsto ((fun w : K ↦ (T w : E) - w) ∘ y) atTop (𝓝 0) := by
    refine Tendsto.congr (fun n ↦ ?_) (hdiff.smul_tendsto_zero (Eventually.of_forall fun n ↦
      sub_mem_sub (mem_image_of_mem _ (hTS.iterate (n + 1) hx)) (mem_image_of_mem _ hx))
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)))
    rw [Pi.smul_apply', comp_apply, comp_apply, hdisp n]
  -- A cluster point `z ∈ S` of the averages is fixed: `T z - z` is a cluster point of the
  -- displacements, which converge to `0`.
  obtain ⟨z, hzS, -, hz⟩ := hS.exists_mapClusterPt_of_comp (Eventually.of_forall hyS)
    ((continuous_subtypeVal.comp_continuousOn hT).sub continuous_subtypeVal.continuousOn)
    hlim.mapClusterPt
  exact ⟨z, hzS, Subtype.ext (sub_eq_zero.1 hz)⟩

/-- **The Markov–Kakutani theorem**, relative to an invariant subset. Let `T i` be affine
self-maps of a convex set `K` in a Hausdorff real topological vector space, and let `S ⊆ K` be a
nonempty compact set with convex image in `E` that every `T i` maps into itself, on which every
`T i` is continuous, and on which the `T i` commute pairwise. Then some point of `S` is fixed by
every `T i`. The maps need only commute on `S`, not on all of `K`. -/
theorem exists_mem_forall_isFixedPt_of_mapsTo {hKc : Convex ℝ K} {ι : Type*} {T : ι → K → K}
    (haff : ∀ i (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      (T i ⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : E) =
        a • (T i x : E) + b • (T i y : E))
    {S : Set K} (hS : IsCompact S) (hSc : Convex ℝ (Subtype.val '' S)) (hSne : S.Nonempty)
    (hTS : ∀ i, MapsTo (T i) S S) (hT : ∀ i, ContinuousOn (T i) S)
    (hcomm : ∀ i j, EqOn (T i ∘ T j) (T j ∘ T i) S) :
    ∃ z ∈ S, ∀ i, IsFixedPt (T i) z := by
  -- The points of `S` fixed by `T i` form a closed set.
  have hclosed (i : ι) : IsClosed {x ∈ S | T i x = x} :=
    hS.isClosed.isClosed_eq (hT i) continuousOn_id
  have hfix (u : Finset ι) :
      S ∩ ⋂ i ∈ u, {x ∈ S | T i x = x} = S ∩ ⋂ i ∈ u, fixedPoints (T i) := by
    ext x
    simp +contextual [IsFixedPt]
  -- Every finite subfamily has a common fixed point in `S`, by induction on the subfamily: the
  -- next map preserves the compact convex set of points of `S` fixed by the earlier ones.
  have hfin (u : Finset ι) : (S ∩ ⋂ i ∈ u, {x ∈ S | T i x = x}).Nonempty := by
    classical
    induction u using Finset.induction_on with
    | empty => simpa using hSne
    | insert j u _ ih =>
      have hconv : Convex ℝ (Subtype.val '' (S ∩ ⋂ i ∈ u, {x ∈ S | T i x = x})) := by
        have h := convex_image_biInter_fixedPoints haff (u : Set ι)
        rw [set_biInter_coe] at h
        rw [hfix, image_inter Subtype.val_injective]
        exact hSc.inter h
      have hmaps : MapsTo (T j) (S ∩ ⋂ i ∈ u, {x ∈ S | T i x = x})
          (S ∩ ⋂ i ∈ u, {x ∈ S | T i x = x}) := by
        rintro x ⟨hxS, hx⟩
        exact ⟨hTS j hxS, mem_iInter₂.2 fun i hi ↦ ⟨hTS j hxS,
          (hcomm i j hxS).trans (congrArg (T j) (mem_iInter₂.1 hx i hi).2)⟩⟩
      obtain ⟨x, ⟨hxS, hxu⟩, hxj⟩ := exists_mem_isFixedPt_of_mapsTo (haff j)
        (hS.inter_right (isClosed_biInter fun i _ ↦ hclosed i)) hconv ih hmaps
        ((hT j).mono inter_subset_left)
      rw [set_biInter_insert]
      exact ⟨x, hxS, ⟨hxS, hxj⟩, hxu⟩
  obtain ⟨z, hzS, hz⟩ := hS.inter_iInter_nonempty _ hclosed hfin
  exact ⟨z, hzS, fun i ↦ (mem_iInter.1 hz i).2⟩

end TauCeti

/-- **The Markov–Kakutani theorem.** A family of pairwise commuting continuous affine self-maps
of a nonempty compact convex subset `K` of a Hausdorff real topological vector space has a common
fixed point. -/
theorem IsCompact.exists_forall_isFixedPt_of_commute (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {ι : Type*} (T : ι → K → K) (hT : ∀ i, Continuous (T i))
    (haff : ∀ i (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      (T i ⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : E) =
        a • (T i x : E) + b • (T i y : E))
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) :
    ∃ x : K, ∀ i, Function.IsFixedPt (T i) x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have := hne.to_subtype
  obtain ⟨x, -, hx⟩ := TauCeti.exists_mem_forall_isFixedPt_of_mapsTo haff isCompact_univ
    (by rwa [image_univ, Subtype.range_coe]) univ_nonempty (fun i ↦ mapsTo_univ _ _)
    (fun i ↦ (hT i).continuousOn) fun i j x _ ↦ hcomm i j x
  exact ⟨x, hx⟩

namespace TauCeti

/-- **The Markov–Kakutani theorem for solvable groups.** A solvable group acting on a nonempty
compact convex subset `K` of a Hausdorff real topological vector space by continuous affine maps
has a fixed point in `K`. The group carries no topology, and `E` need not be locally convex. -/
theorem exists_forall_smul_eq_of_isSolvable {G : Type*} [Group G] [Group.IsSolvable G]
    (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty) [MulAction G K]
    [ContinuousConstSMul G K]
    (haff : ∀ (g : G) (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      ((g • (⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : K) : K) : E) =
        a • ((g • x : K) : E) + b • ((g • y : K) : E)) :
    ∃ x : K, ∀ g : G, g • x = x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- If the `(k + 1)`-th derived subgroup has a fixed point, so does the `k`-th: its elements
  -- map the compact convex set of points fixed by the next derived subgroup into itself, and act
  -- there by commuting maps, since their commutators lie in the next derived subgroup.
  have hstep (k : ℕ)
      (hk : (MulAction.fixedPoints (Subgroup.derivedSeries G (k + 1)) K).Nonempty) :
      (MulAction.fixedPoints (Subgroup.derivedSeries G k) K).Nonempty := by
    -- Two elements `a, b` of the `k`-th derived subgroup commute on the points fixed by the
    -- next one: `a * b = b * a * ⁅a⁻¹, b⁻¹⁆`, and the commutator lies in the next one.
    have hcomm (a b : Subgroup.derivedSeries G k) {x : K}
        (hx : x ∈ MulAction.fixedPoints (Subgroup.derivedSeries G (k + 1)) K) :
        (a : G) • (b : G) • x = (b : G) • (a : G) • x := by
      have hc : ⁅(a : G)⁻¹, (b : G)⁻¹⁆ • x = x := hx ⟨_, by
        rw [Subgroup.derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator (inv_mem a.property) (inv_mem b.property)⟩
      have hab : (a : G) * b = b * a * ⁅(a : G)⁻¹, (b : G)⁻¹⁆ := by
        simp [commutatorElement_def, mul_assoc]
      rw [smul_smul, smul_smul, hab, mul_smul, hc]
    obtain ⟨x, -, hx⟩ := exists_mem_forall_isFixedPt_of_mapsTo (hKc := hKc)
      (T := fun (h : Subgroup.derivedSeries G k) (x : K) ↦ (h : G) • x)
      (S := MulAction.fixedPoints (Subgroup.derivedSeries G (k + 1)) K) (fun h ↦ haff h)
      isClosed_fixedPoints_of_continuousConstSMul.isCompact
      (convex_image_fixedPoints fun g ↦ haff g) hk
      (fun h _ hx ↦ smul_mem_fixedPoints_of_normal (h : G) hx)
      (fun h ↦ (continuous_const_smul _).continuousOn) fun a b _ hx ↦ hcomm a b hx
    exact ⟨x, fun h ↦ hx h⟩
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  obtain ⟨x₀, hx₀⟩ := hne
  -- The `n`-th derived subgroup is trivial, so it fixes every point.
  have hFn : (MulAction.fixedPoints (Subgroup.derivedSeries G n) K).Nonempty :=
    ⟨⟨x₀, hx₀⟩, fun g ↦ by
      rw [Subgroup.smul_def, (Subgroup.mem_bot.1 (hn ▸ g.property) : (g : G) = 1), one_smul]⟩
  obtain ⟨x, hx⟩ := Nat.decreasingInduction
    (motive := fun k _ ↦ (MulAction.fixedPoints (Subgroup.derivedSeries G k) K).Nonempty)
    (fun k _ ↦ hstep k) hFn n.zero_le
  exact ⟨x, fun g ↦ hx ⟨g, by rw [Subgroup.derivedSeries_zero]; exact Subgroup.mem_top g⟩⟩

end TauCeti
