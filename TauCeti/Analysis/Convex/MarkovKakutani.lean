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
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Tactic.Group
import TauCeti.Analysis.Convex.AffineOn
import TauCeti.Dynamics.BirkhoffSum.Average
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

The same holds for a group acting on `K` by continuous affine maps when the group is solvable
rather than commutative (`TauCeti.exists_forall_smul_eq_of_isSolvable`); the group carries no
topology. If `H` normalizes a subgroup `N` containing `⁅H, H⁆`, the points of `K` fixed by `N`
form a compact set with convex image on which the elements of `H` act by commuting maps, so a
fixed point of `N` yields one of `H` (`TauCeti.fixedPoints_nonempty_of_commutator_le`). Downward
induction along the derived series, which reaches `⊥`, then gives a point fixed by the whole group.

* `TauCeti.exists_mem_isFixedPt_of_mapsTo`: a continuous affine self-map of `K` has a fixed point
  in every nonempty compact subset `S` of `K` that it maps into itself and whose image in `E` is
  convex.
* `TauCeti.exists_mem_forall_isFixedPt_of_mapsTo`: a family of such maps that commute on `S` has a
  common fixed point in `S`.
* `IsCompact.exists_forall_isFixedPt_of_commute`: the Markov–Kakutani theorem.
* `TauCeti.fixedPoints_nonempty_of_commutator_le`: passing from a fixed point of `N` to one of
  `H` when `H` normalizes `N` and `⁅H, H⁆ ≤ N`.
* `TauCeti.exists_forall_smul_eq_of_isSolvable`: solvable groups acting by continuous affine maps
  on nonempty compact convex sets have fixed points.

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
* M. M. Day, *Fixed-point theorems for compact convex sets*, Illinois J. Math. 5 (1961), 585–590.
-/

public section

open Filter Finset Function Set Topology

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

/-- A family of affine self-maps of a convex set `K` in a Hausdorff real topological vector space
has a common fixed point in every nonempty compact `S ⊆ K` whose image in `E` is convex, provided
each map sends `S` into itself and is continuous on `S`, and any two of the maps commute on `S`. -/
theorem exists_mem_forall_isFixedPt_of_mapsTo {hKc : Convex ℝ K} {ι : Type*} {T : ι → K → K}
    (haff : ∀ i (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      (T i ⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : E) =
        a • (T i x : E) + b • (T i y : E))
    {S : Set K} (hS : IsCompact S) (hSc : Convex ℝ (Subtype.val '' S)) (hSne : S.Nonempty)
    (hTS : ∀ i, MapsTo (T i) S S) (hT : ∀ i, ContinuousOn (T i) S)
    (hcomm : ∀ i j, EqOn (T i ∘ T j) (T j ∘ T i) S) : ∃ z ∈ S, ∀ i, IsFixedPt (T i) z := by
  -- The fixed points of `T i` in `S` form a closed set, since `K` is Hausdorff.
  have hC (i : ι) : IsClosed {x ∈ S | T i x = x} := hS.isClosed.isClosed_eq (hT i) continuousOn_id
  have hCS (u : Finset ι) :
      S ∩ ⋂ i ∈ u, {x ∈ S | T i x = x} = S ∩ ⋂ i ∈ u, fixedPoints (T i) := by
    ext x
    simp +contextual [mem_fixedPoints, IsFixedPt]
  -- Every finite subfamily has a common fixed point in `S`, by induction on the subfamily: the next
  -- map preserves the compact set of common fixed points of the earlier ones in `S`, whose image
  -- in `E` is convex.
  have hfin (u : Finset ι) : (S ∩ ⋂ i ∈ u, {x ∈ S | T i x = x}).Nonempty := by
    classical
    induction u using Finset.induction_on with
    | empty => simpa using hSne
    | insert j u _ ih =>
      have hconv : Convex ℝ (Subtype.val '' (S ∩ ⋂ i ∈ u, {x ∈ S | T i x = x})) := by
        have hu := convex_image_biInter_fixedPoints haff (u : Set ι)
        rw [set_biInter_coe] at hu
        rw [hCS, image_inter Subtype.val_injective]
        exact hSc.inter hu
      have hmaps : MapsTo (T j) (S ∩ ⋂ i ∈ u, {x ∈ S | T i x = x})
          (S ∩ ⋂ i ∈ u, {x ∈ S | T i x = x}) := by
        intro x hx
        rw [hCS] at hx ⊢
        refine ⟨hTS j hx.1, mem_iInter₂.2 fun i hi ↦ ?_⟩
        have hxi : T i x = x := mem_iInter₂.1 hx.2 i hi
        rw [mem_fixedPoints, IsFixedPt, ← comp_apply (f := T i), hcomm i j hx.1, comp_apply, hxi]
      obtain ⟨x, hxF, hxj⟩ := exists_mem_isFixedPt_of_mapsTo (haff j)
        (hS.inter_right (isClosed_biInter fun i _ ↦ hC i)) hconv ih hmaps
        ((hT j).mono inter_subset_left)
      rw [Finset.set_biInter_insert]
      exact ⟨x, hxF.1, ⟨hxF.1, hxj⟩, hxF.2⟩
  obtain ⟨z, hzS, hz⟩ := hS.inter_iInter_nonempty _ hC hfin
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
    (fun i ↦ (hT i).continuousOn) fun i j x _ ↦ congrFun (hcomm i j).comp_eq x
  exact ⟨x, hx⟩

namespace TauCeti

open scoped commutatorElement

variable {G : Type*} [Group G] [MulAction G K] [ContinuousConstSMul G K]

/-- Let a group `G` act on a compact convex set `K` by continuous affine maps, and let `H` and `N`
be subgroups of `G` such that `H` normalizes `N` and the commutator subgroup `⁅H, H⁆` is contained
in `N`. If some point of `K` is fixed by `N`, then some point of `K` is fixed by `H`. -/
theorem fixedPoints_nonempty_of_commutator_le (hK : IsCompact K) (hKc : Convex ℝ K)
    (haff : ∀ (g : G) (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      ((g • (⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : K) : K) : E) =
        a • ((g • x : K) : E) + b • ((g • y : K) : E))
    {H N : Subgroup G} (hHN : H ≤ Subgroup.normalizer (N : Set G)) (hcomm : ⁅H, H⁆ ≤ N)
    (hN : (MulAction.fixedPoints N K).Nonempty) : (MulAction.fixedPoints H K).Nonempty := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- The points fixed by `N` form a closed, hence compact, subset of `K` with convex image.
  have hclosed : IsClosed (MulAction.fixedPoints N K) := by
    have hfix : MulAction.fixedPoints N K = ⋂ n : N, {x : K | (n : G) • x = x} := by
      ext x
      simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
    rw [hfix]
    exact isClosed_iInter fun n ↦ isClosed_eq (continuous_const_smul (n : G)) continuous_id
  -- Since `H` normalizes `N`, `n • h • x = h • (h⁻¹ * n * h) • x = h • x`.
  have hmaps (h : H) : MapsTo (h • ·) (MulAction.fixedPoints N K) (MulAction.fixedPoints N K) := by
    intro x hx n
    have hc : (h : G)⁻¹ * n * h ∈ N := (Subgroup.mem_normalizer_iff''.1 (hHN h.property) n).1
      n.property
    simp only [Subgroup.smul_def]
    calc (n : G) • (h : G) • x = (h : G) • ((h : G)⁻¹ * n * h) • x := by
          rw [smul_smul, smul_smul]
          group
      _ = (h : G) • x := by rw [← Subgroup.mk_smul _ hc, MulAction.mem_fixedPoints.1 hx]
  -- Since `a * b = b * a * ⁅a⁻¹, b⁻¹⁆` and the commutator lies in `N`, the elements of `H` act
  -- on the points fixed by `N` by commuting maps.
  have hcomm' (a b : H) : EqOn ((a • ·) ∘ (b • ·)) ((b • ·) ∘ (a • ·))
      (MulAction.fixedPoints N K) := by
    intro x hx
    have hc : ⁅(a : G)⁻¹, (b : G)⁻¹⁆ ∈ N :=
      hcomm (Subgroup.commutator_mem_commutator (inv_mem a.property) (inv_mem b.property))
    simp only [comp_apply, Subgroup.smul_def]
    calc (a : G) • (b : G) • x = (b : G) • (a : G) • ⁅(a : G)⁻¹, (b : G)⁻¹⁆ • x := by
          rw [smul_smul, smul_smul, smul_smul]
          group
      _ = (b : G) • (a : G) • x := by rw [← Subgroup.mk_smul _ hc, MulAction.mem_fixedPoints.1 hx]
  obtain ⟨z, -, hz⟩ := exists_mem_forall_isFixedPt_of_mapsTo (T := fun (h : H) (x : K) ↦ h • x)
    (fun h ↦ haff h) hclosed.isCompact (convex_image_fixedPoints fun n ↦ haff n) hN hmaps
    (fun h ↦ (continuous_const_smul (h : G)).continuousOn) hcomm'
  exact ⟨z, hz⟩

/-- **Fixed points of solvable groups.** A solvable group acting on a nonempty compact convex
subset `K` of a Hausdorff real topological vector space by continuous affine maps has a fixed
point. The group carries no topology. -/
theorem exists_forall_smul_eq_of_isSolvable [Group.IsSolvable G] (hK : IsCompact K)
    (hKc : Convex ℝ K) (hne : K.Nonempty)
    (haff : ∀ (g : G) (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      ((g • (⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : K) : K) : E) =
        a • ((g • x : K) : E) + b • ((g • y : K) : E)) :
    ∃ x : K, ∀ g : G, g • x = x := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  -- Downward induction along the derived series: `G⁽ⁿ⁾ = ⊥` fixes every point, and if `G⁽ᵏ⁺¹⁾`
  -- has a fixed point then so does `G⁽ᵏ⁾`, since `⁅G⁽ᵏ⁾, G⁽ᵏ⁾⁆ = G⁽ᵏ⁺¹⁾` is normal in `G`.
  have key (j : ℕ) :
      (MulAction.fixedPoints (Subgroup.derivedSeries G (n - j)) K).Nonempty := by
    induction j with
    | zero =>
      obtain ⟨x, hx⟩ := hne
      refine ⟨⟨x, hx⟩, fun g ↦ ?_⟩
      have hg : (g : G) = 1 := by simpa [hn] using g.property
      rw [Subgroup.smul_def, hg, one_smul]
    | succ j ih =>
      obtain hj | hj := lt_or_ge j n
      · rw [show n - j = n - (j + 1) + 1 by omega] at ih
        have := Subgroup.derivedSeries_normal G (n - (j + 1) + 1)
        exact fixedPoints_nonempty_of_commutator_le hK hKc haff
          Subgroup.le_normalizer_of_normal le_rfl ih
      · rwa [show n - (j + 1) = n - j by omega]
  obtain ⟨x, hx⟩ := key n
  rw [Nat.sub_self, Subgroup.derivedSeries_zero] at hx
  exact ⟨x, fun g ↦ hx ⟨g, Subgroup.mem_top g⟩⟩

end TauCeti
