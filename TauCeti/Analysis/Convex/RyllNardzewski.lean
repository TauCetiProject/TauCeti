/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Algebra.Free
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WeakDual
import TauCeti.Analysis.Convex.AffineOn
import TauCeti.Analysis.Convex.MarkovKakutani
import TauCeti.Analysis.Convex.SmallComplement
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic

/-!
# The Ryll-Nardzewski fixed-point theorem

Let `Q` be a nonempty weakly compact convex set in a Hausdorff locally convex space, and let a
semigroup `S` act on `Q` by weakly continuous affine maps. If the action is distal for the original
topology, meaning that for `x ≠ y` in `Q` the differences `s • x - s • y` stay away from zero, then
`S` has a common fixed point in `Q` (`TauCeti.exists_forall_smul_eq_of_distal`). Unlike in the
Markov–Kakutani theorem, the maps need not commute; isometries of a normed space are the main
example of a distal action.

As for the Markov–Kakutani theorem (`IsCompact.exists_forall_isFixedPt_of_commute`), affineness is
an identity in the ambient space for the points of `Q` only: the maps need not extend to affine maps
of the whole space. The set `Q` is a subset of `WeakSpace 𝕜 E`, so that its subspace topology is the
weak one.

The proof is that of Namioka and Asplund. By compactness it is enough to find a common fixed point
of a finite set `u ⊆ S`. The average of the maps in `u` has a fixed point `x`. If some of the maps
move `x`, then `x` is the average of its images under those. The closed convex hull `K` of the orbit
of `x` under the countable semigroup they generate is separable, so there is a closed convex proper
subset `C` of `K` such that any two points of `K \ C` are close to each other
(`IsCompact.exists_isCompact_convex_ssubset_forall_seminorm_sub_lt`). Some `t • x` is not in `C`; it
is the average of the points `t • s • x`, so one of these is not in `C` either, and
`t • s • x - t • x` is small although `s • x ≠ x`. This contradicts distality.

## References

* C. Ryll-Nardzewski, *On fixed points of semigroups of endomorphisms of linear spaces*, Proc. Fifth
  Berkeley Sympos. Math. Statist. and Probability, Vol. II, Part 1 (1967), 55–61.
* I. Namioka and E. Asplund, *A geometric proof of Ryll-Nardzewski's fixed point theorem*,
  Bull. Amer. Math. Soc. 73 (1967), 443–445.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- The closed convex hull of a countable set in a real topological vector space is covered by
countably many balls of any given positive radius for a continuous seminorm. -/
private theorem exists_countable_closure_convexHull_subset {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {p : Seminorm ℝ E} (hp : Continuous p) {A : Set E} (hA : A.Countable) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : Set E, D.Countable ∧ closure (convexHull ℝ A) ⊆ ⋃ d ∈ D, p.closedBall d δ := by
  obtain ⟨D, hD, hAD⟩ := ((hA.isSeparable.span (R := ℝ)).mono
    (convexHull_min Submodule.subset_span (Submodule.span ℝ A).convex)).closure
  refine ⟨D, hD, fun x hx ↦ ?_⟩
  have hopen : IsOpen {y | p (x - y) < δ} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨d, hdx, hdD⟩ := mem_closure_iff.1 (hAD hx) _ hopen (by simpa using hδ)
  exact mem_iUnion₂.2 ⟨d, hdD, (p.mem_closedBall).2 (le_of_lt hdx)⟩

/-- A point is the average of a nonempty finite family if and only if the differences sum to
zero. -/
private theorem eq_sum_inv_card_smul_iff {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {u : Finset ι} (hu : u.Nonempty) {x : E} {y : ι → E} :
    x = ∑ i ∈ u, (u.card : ℝ)⁻¹ • y i ↔ ∑ i ∈ u, (y i - x) = 0 := by
  have hcard : (u.card : ℝ) ≠ 0 := by simp [hu.ne_empty]
  rw [← Finset.smul_sum, eq_inv_smul_iff₀ hcard, Finset.sum_sub_distrib, Finset.sum_const,
    Nat.cast_smul_eq_nsmul, sub_eq_zero, eq_comm]

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
  [T2Space E] {Q : Set (WeakSpace 𝕜 E)}

/-- The Namioka–Asplund lemma for the weak topology: if `Q` is weakly compact and convex and `O ⊆ Q`
is countable and nonempty, then for every neighbourhood `U` of zero in the original topology, the
weakly closed convex hull of `O` has a weakly closed convex proper subset `C` such that the
differences of points outside `C` lie in `U`. -/
private theorem exists_isClosed_convex_ssubset_forall_sub_mem (hQ : IsCompact Q)
    (hQc : Convex ℝ Q) {O : Set (WeakSpace 𝕜 E)} (hOQ : O ⊆ Q) (hO : O.Countable)
    (hne : O.Nonempty) {U : Set E} (hU : U ∈ 𝓝 0) :
    ∃ C ⊂ closure (convexHull ℝ O), IsClosed C ∧ Convex ℝ C ∧
      ∀ x ∈ closure (convexHull ℝ O) \ C, ∀ y ∈ closure (convexHull ℝ O) \ C,
        (toWeakSpace 𝕜 E).symm x - (toWeakSpace 𝕜 E).symm y ∈ U := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : ContinuousSMul ℝ (WeakSpace 𝕜 E) := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace ℝ (WeakSpace 𝕜 E) :=
    LinearMap.IsWeak.locallyConvexSpace (WeakSpace.pairing 𝕜 E)
  obtain ⟨p, hp, hpU⟩ := (PolynormableSpace.hasBasis_zero_ball (𝕜 := ℝ) (E := E)).mem_iff.1 hU
  let j : WeakSpace 𝕜 E →ₗ[ℝ] E := (toWeakSpace 𝕜 E).symm.toLinearMap.restrictScalars ℝ
  -- The hull is separable for `p`, since its closures in the two topologies agree.
  have hcov (δ : ℝ) (hδ : 0 < δ) : ∃ A : Set (WeakSpace 𝕜 E), A.Countable ∧
      closure (convexHull ℝ O) ⊆ ⋃ a ∈ A, (p.comp j).closedBall a δ := by
    obtain ⟨A, hA, hOA⟩ := exists_countable_closure_convexHull_subset hp (hO.image j) hδ
    have hOj : closure (convexHull ℝ O) = toWeakSpace 𝕜 E '' closure (convexHull ℝ (j '' O)) := by
      rw [(convex_convexHull ℝ _).toWeakSpace_closure 𝕜, ← j.image_convexHull, image_image]
      simp [j]
    refine ⟨toWeakSpace 𝕜 E '' A, hA.image _, ?_⟩
    rw [hOj, biUnion_image]
    exact image_subset_iff.2 fun y hy ↦ by simpa [j] using hOA hy
  have hlsc : LowerSemicontinuous (p.comp j) :=
    p.convexOn.quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm hp.lowerSemicontinuous
  have hK : IsCompact (closure (convexHull ℝ O)) := hQ.of_isClosed_subset isClosed_closure
    (closure_minimal (convexHull_min hOQ hQc) hQ.isClosed)
  obtain ⟨C, hCK, hC, hCc, hsmall⟩ :=
    hK.exists_isCompact_convex_ssubset_forall_seminorm_sub_lt (convex_convexHull ℝ O).closure
      hne.convexHull.closure hlsc hcov one_pos
  refine ⟨C, hCK, hC.isClosed, hCc, fun x hx y hy ↦ hpU ?_⟩
  rw [Seminorm.mem_ball_zero]
  simpa [j] using hsmall x hx y hy

/-- Every finite subset `v` of a semigroup lies in a countable set that is closed under right
multiplication by the elements of `v`. -/
private theorem exists_countable_forall_mul_mem {S : Type*} [Semigroup S] (v : Finset S) :
    ∃ D : Set S, D.Countable ∧ (∀ s ∈ v, s ∈ D) ∧ ∀ t ∈ D, ∀ s ∈ v, t * s ∈ D := by
  have : Countable (FreeSemigroup v) := Function.Injective.countable
    (f := fun w ↦ (w.head, w.tail)) fun a b h ↦ FreeSemigroup.ext (congrArg Prod.fst h)
      (congrArg Prod.snd h)
  refine ⟨range (FreeSemigroup.lift ((↑) : v → S)), countable_range _,
    fun s hs ↦ ⟨FreeSemigroup.of ⟨s, hs⟩, by simp⟩, ?_⟩
  rintro _ ⟨w, rfl⟩ s hs
  exact ⟨w * FreeSemigroup.of ⟨s, hs⟩, by simp⟩

section SemigroupAction

variable {S : Type*} [Semigroup S] [SemigroupAction S Q]

/-- The average of the maps in a nonempty finite set `u ⊆ S` has a fixed point in `Q`. -/
private theorem exists_eq_sum_smul [ContinuousConstSMul S Q] (hQ : IsCompact Q) (hQc : Convex ℝ Q)
    (hne : Q.Nonempty)
    (haff : ∀ (s : S) (x y : Q) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      ((s • (⟨a • (x : WeakSpace 𝕜 E) + b • (y : WeakSpace 𝕜 E),
        hQc x.property y.property ha hb hab⟩ : Q) : Q) : WeakSpace 𝕜 E) =
        a • ((s • x : Q) : WeakSpace 𝕜 E) + b • ((s • y : Q) : WeakSpace 𝕜 E))
    {u : Finset S} (hu : u.Nonempty) :
    ∃ x : Q, (x : WeakSpace 𝕜 E) =
      ∑ s ∈ u, (u.card : ℝ)⁻¹ • ((s • x : Q) : WeakSpace 𝕜 E) := by
  have : ContinuousSMul ℝ (WeakSpace 𝕜 E) := IsScalarTower.continuousSMul 𝕜
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  have := hne.to_subtype
  have hcard : (u.card : ℝ) ≠ 0 := by simp [hu.ne_empty]
  let T (x : Q) : Q := ⟨∑ s ∈ u, (u.card : ℝ)⁻¹ • ((s • x : Q) : WeakSpace 𝕜 E),
    hQc.sum_mem (fun _ _ ↦ by positivity) (by simp [hcard]) fun s _ ↦ (s • x).property⟩
  have hT : Continuous T := by
    refine Continuous.subtype_mk (continuous_finsetSum _ fun s _ ↦ ?_) _
    exact (continuous_subtypeVal.comp (continuous_const_smul s)).const_smul _
  obtain ⟨x, -, hx⟩ := exists_mem_isFixedPt_of_mapsTo (hKc := hQc) (T := T)
    (fun x y a b ha hb hab ↦ by
      simp only [T, haff _ x y a b ha hb hab, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
      simp only [smul_comm (u.card : ℝ)⁻¹])
    isCompact_univ (by simpa) univ_nonempty (mapsTo_univ _ _) hT.continuousOn
  exact ⟨x, (congrArg Subtype.val hx).symm⟩

/-- If `x` is the average of its images under a finite set `v`, then for every neighbourhood `U` of
zero in the original topology some difference `t • s • x - t • x` with `s ∈ v` lies in `U`. -/
private theorem exists_smul_sub_smul_mem_of_eq_sum (hQ : IsCompact Q) (hQc : Convex ℝ Q)
    (haff : ∀ (s : S) (x y : Q) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      ((s • (⟨a • (x : WeakSpace 𝕜 E) + b • (y : WeakSpace 𝕜 E),
        hQc x.property y.property ha hb hab⟩ : Q) : Q) : WeakSpace 𝕜 E) =
        a • ((s • x : Q) : WeakSpace 𝕜 E) + b • ((s • y : Q) : WeakSpace 𝕜 E))
    {v : Finset S} (hv : v.Nonempty) {x : Q}
    (hx : (x : WeakSpace 𝕜 E) = ∑ s ∈ v, (v.card : ℝ)⁻¹ • ((s • x : Q) : WeakSpace 𝕜 E))
    {U : Set E} (hU : U ∈ 𝓝 0) :
    ∃ s ∈ v, ∃ t : S, (toWeakSpace 𝕜 E).symm (t • s • x : Q) -
      (toWeakSpace 𝕜 E).symm (t • x : Q) ∈ U := by
  obtain ⟨D, hD, hvD, hDv⟩ := exists_countable_forall_mul_mem v
  -- `K` is the closed convex hull of the countable set `O = D • x`.
  let O : Set (WeakSpace 𝕜 E) := (fun t : S ↦ ((t • x : Q) : WeakSpace 𝕜 E)) '' D
  obtain ⟨s₀, hs₀⟩ := hv
  obtain ⟨C, hCK, hC, hCc, hsmall⟩ := exists_isClosed_convex_ssubset_forall_sub_mem hQ hQc
    (O := O) (image_subset_iff.2 fun t _ ↦ (t • x).property) (hD.image _)
    ⟨_, mem_image_of_mem _ (hvD s₀ hs₀)⟩ hU
  have hmem {t : S} (ht : t ∈ D) : ((t • x : Q) : WeakSpace 𝕜 E) ∈ closure (convexHull ℝ O) :=
    subset_closure (subset_convexHull ℝ O (mem_image_of_mem _ ht))
  -- Some `t • x` with `t ∈ D` lies outside `C`; it is the average of the points `t • s • x`, so one
  -- of these lies outside `C` as well.
  obtain ⟨t, htD, htC⟩ : ∃ t ∈ D, ((t • x : Q) : WeakSpace 𝕜 E) ∉ C := by
    by_contra! h
    exact hCK.2 (closure_minimal (convexHull_min (image_subset_iff.2 h) hCc) hC)
  obtain ⟨s, hs, hsC⟩ : ∃ s ∈ v, ((t • s • x : Q) : WeakSpace 𝕜 E) ∉ C := by
    by_contra! h
    refine htC ?_
    have hcard : (v.card : ℝ) ≠ 0 := by simp [Finset.ne_empty_of_mem hs₀]
    have hsum : ∑ _s ∈ v, (v.card : ℝ)⁻¹ = 1 := by simp [hcard]
    rw [apply_eq_sum_smul_of_affine (T := fun y : Q ↦ t • y) (haff t) v (fun _ _ ↦ by positivity)
      hsum hx]
    exact hCc.sum_mem (fun _ _ ↦ by positivity) hsum h
  have hts := hmem (hDv t htD s hs)
  rw [mul_smul] at hts
  exact ⟨s, hs, t, hsmall _ ⟨hts, hsC⟩ _ ⟨hmem htD, htC⟩⟩

/-- **The Ryll-Nardzewski fixed-point theorem.** Let `Q` be a nonempty weakly compact convex set in
a Hausdorff locally convex space over `ℝ` or `ℂ`, and let a semigroup `S` act on `Q` by weakly
continuous affine maps. Suppose that the action is distal for the original topology of the space:
for `x ≠ y` in `Q`, zero is not in the closure of the differences `s • x - s • y`. Then `S` has a
common fixed point in `Q`.

In a normed space the closure of the differences is the norm closure, while compactness and
continuity refer to the weak topology. -/
theorem exists_forall_smul_eq_of_distal [ContinuousConstSMul S Q] (hQ : IsCompact Q)
    (hQc : Convex ℝ Q) (hne : Q.Nonempty)
    (haff : ∀ (s : S) (x y : Q) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      ((s • (⟨a • (x : WeakSpace 𝕜 E) + b • (y : WeakSpace 𝕜 E),
        hQc x.property y.property ha hb hab⟩ : Q) : Q) : WeakSpace 𝕜 E) =
        a • ((s • x : Q) : WeakSpace 𝕜 E) + b • ((s • y : Q) : WeakSpace 𝕜 E))
    (hdist : ∀ x y : Q, x ≠ y → (0 : E) ∉ closure (range fun s : S ↦
      (toWeakSpace 𝕜 E).symm (s • x : Q) - (toWeakSpace 𝕜 E).symm (s • y : Q))) :
    ∃ x : Q, ∀ s : S, s • x = x := by
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  -- By compactness, it suffices to find a common fixed point of a finite subset `u` of `S`.
  suffices hfin : ∀ u : Finset S, (univ ∩ ⋂ s ∈ u, {x : Q | s • x = x}).Nonempty by
    obtain ⟨x, -, hx⟩ := isCompact_univ.inter_iInter_nonempty _
      (fun s : S ↦ isClosed_eq (continuous_const_smul s) continuous_id) hfin
    exact ⟨x, mem_iInter.1 hx⟩
  intro u
  rcases u.eq_empty_or_nonempty with rfl | hu
  · have := hne.to_subtype
    simp
  obtain ⟨x, hx⟩ := exists_eq_sum_smul hQ hQc hne haff hu
  suffices h : ∀ s ∈ u, s • x = x from ⟨x, trivial, mem_iInter₂.2 h⟩
  -- Discard the elements fixing `x`: it is still the average of its images under the other ones.
  classical
  by_contra! h
  set v := u.filter fun s ↦ s • x ≠ x
  have hv : v.Nonempty := h.imp fun s hs ↦ Finset.mem_filter.2 hs
  have hxv : (x : WeakSpace 𝕜 E) = ∑ s ∈ v, (v.card : ℝ)⁻¹ • ((s • x : Q) : WeakSpace 𝕜 E) := by
    refine (eq_sum_inv_card_smul_iff hv).2 ?_
    refine (Finset.sum_filter_of_ne (p := fun s ↦ s • x ≠ x) fun s _ hs hsx ↦ hs ?_).trans
      ((eq_sum_inv_card_smul_iff hu).1 hx)
    rw [hsx, sub_self]
  -- By distality, all differences `t • s • x - t • x` stay outside a neighbourhood of zero.
  obtain ⟨s, hs, t, hst⟩ := exists_smul_sub_smul_mem_of_eq_sum hQ hQc haff hv hxv
    (U := ⋂ s ∈ v, (closure (range fun t : S ↦
      (toWeakSpace 𝕜 E).symm (t • s • x : Q) - (toWeakSpace 𝕜 E).symm (t • x : Q)))ᶜ)
    ((Finset.iInter_mem_sets _).2 fun s hs ↦
      isClosed_closure.isOpen_compl.mem_nhds (hdist _ _ (Finset.mem_filter.1 hs).2))
  exact mem_iInter₂.1 hst s hs (subset_closure (mem_range_self t))

end SemigroupAction

end TauCeti
