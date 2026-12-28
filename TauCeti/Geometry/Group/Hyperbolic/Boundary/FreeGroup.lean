/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.CommonPrefix
public import TauCeti.Geometry.Group.WordMetric.Space
public import TauCeti.Topology.Algebra.GroupAction.Convergence.GeometricallyFinite
public import TauCeti.Topology.FreeGroup.InfiniteReducedWord
public import TauCeti.Topology.MetricSpace.Hyperbolic.Boundary.Isometry
import TauCeti.Geometry.Group.Hyperbolic.Free
import TauCeti.GroupTheory.FreeGroup.Basis
import TauCeti.Topology.Algebra.GroupAction.Convergence.FreeGroup

/-!
# The Gromov boundary of a free group

Let `P` be a free basis of a group `G`, finite or not, and give `G` the word metric of `P`. This
file identifies the Gromov boundary of `G` with the space of infinite reduced words in the basis,
with the topology of pointwise convergence of letters. An infinite reduced word `ξ` corresponds to
the class of the sequence of its initial parts `ξ.initial n`. The identification is a homeomorphism
and commutes with the actions of the free group.

The reason is that Gromov products at `1` are lengths of common prefixes of reduced words. So a
sequence converges at infinity if and only if, for every `k`, its reduced words eventually have a
`k`-th letter that does not change; in particular their lengths tend to infinity. The basic
neighbourhoods `{a | R < (ξ | a)_1}` of a boundary point are the cylinder sets, which consist of the
words that start with a given initial part of `ξ`.

The hypothesis that `P` is a free basis is that `P.lift : FreeGroup ι →* G` is injective. The group
acting on the boundary is the copy `P.WithWordMetric` of `G`, by left multiplication.

## Main definitions

* `Group.Generators.homeomorphGromovBoundary`: the homeomorphism from the space of infinite reduced
  words to the Gromov boundary of a free group.

## Main results

* `Group.Generators.convergesAtInfinity_lift_iff_of_lift_injective`: a sequence converges at
  infinity if and only if, for every `k`, its reduced words eventually have a `k`-th letter that
  does not change.
* `Group.Generators.tendsto_ofSpace_lift_nhds_iff`: convergence to a boundary point in the
  bordification, letter by letter.
* `Group.Generators.natCast_lt_extGromovProduct_ofSpace_iff`,
  `Group.Generators.natCast_lt_extGromovProduct_ofBoundary_iff`: the basic neighbourhoods of a
  boundary point are cylinder sets.
* `Group.Generators.homeomorphGromovBoundary_smul`: the homeomorphism is equivariant.
* `Group.Generators.isConvergenceAction_gromovBoundary_of_lift_injective`: a free group acts on its
  Gromov boundary as a convergence action.
* `Group.Generators.isGeometricallyFiniteAction_gromovBoundary_of_lift_injective`: a free group of
  finite rank at least two acts geometrically finitely on its Gromov boundary. All points are
  conical (`Group.Generators.isConicalPoint_gromovBoundary_of_lift_injective`).
* `Group.Generators.natCard_gromovBoundary_of_lift_injective_of_subsingleton`: the boundary of
  an infinite cyclic group, for a generator, has two points.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, §11.12 and §11.15.
-/

public section

open Filter Metric Topology
open Metric.GromovBordification TauCeti TauCeti.FreeGroup
open scoped ENNReal

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι)

/-- In the word metric of a free basis, the Gromov product at `1` is the length of the longest
common prefix of the reduced words. -/
private theorem gromovProduct_one_lift_of_lift_injective [DecidableEq ι]
    (hP : Function.Injective P.lift) (g h : FreeGroup ι) :
    gromovProduct 1 (P.toWithWordMetric (P.lift g)) (P.toWithWordMetric (P.lift h)) =
      List.commonPrefixLength g.toWord h.toWord := by
  simpa using P.gromovProduct_toWithWordMetric_lift_of_lift_injective hP 1 g h

/-! ### The boundary point of an infinite reduced word -/

/-- In the word metric of a free basis, the initial parts of an infinite reduced word converge at
infinity. -/
theorem convergesAtInfinity_lift_initial_of_lift_injective (hP : Function.Injective P.lift)
    (ξ : InfiniteReducedWord ι) :
    ConvergesAtInfinity fun n ↦ P.toWithWordMetric (P.lift (ξ.initial n)) := by
  classical
  refine (convergesAtInfinity_iff 1).2 (tendsto_atTop.2 fun r ↦ ?_)
  obtain ⟨k, hk⟩ := exists_nat_ge r
  filter_upwards [eventually_ge_atTop (k, k)] with n hn
  rw [P.gromovProduct_one_lift_of_lift_injective hP, InfiniteReducedWord.toWord_initial]
  refine hk.trans (Nat.cast_le.2 (List.le_commonPrefixLength_map_range_iff.2 ⟨hn.1, fun i hi ↦ ?_⟩))
  simp [hi.trans_le hn.2]

section ExtGromovProduct

variable (hP : Function.Injective P.lift) (ξ η : InfiniteReducedWord ι) (g : FreeGroup ι)

/-- The extended Gromov product at `1` of the boundary point of `ξ` with an element `g` of a free
group is the length of the longest common prefix of `ξ` and the reduced word of `g`. -/
theorem extGromovProduct_ofBoundary_ofSpace_lift [DecidableEq ι] :
    extGromovProduct 1
      (ofBoundary (.mk _ (P.convergesAtInfinity_lift_initial_of_lift_injective hP ξ)))
      (ofSpace (P.toWithWordMetric (P.lift g))) =
        List.commonPrefixLength ((List.range g.norm).map ξ) g.toWord := by
  rw [(P.isHyperbolicWith_zero_of_lift_injective hP).extGromovProduct_eq_liminf
    (isRepresentedBy_mk _) (isRepresentedBy_const _)]
  refine (tendsto_const_nhds.congr' ?_).liminf_eq
  filter_upwards [eventually_ge_atTop g.norm] with n hn
  rw [P.gromovProduct_one_lift_of_lift_injective hP, ENNReal.ofReal_natCast, Nat.cast_inj]
  refine eq_of_forall_le_iff fun k ↦ ?_
  simp only [InfiniteReducedWord.toWord_initial, List.le_commonPrefixLength_map_range_iff]
  grind [FreeGroup.norm]

/-- The extended Gromov product at `1` of the boundary points of two infinite reduced words is the
first place in which they differ, and `∞` if they are equal. -/
theorem extGromovProduct_ofBoundary_ofBoundary :
    extGromovProduct 1
      (ofBoundary (.mk _ (P.convergesAtInfinity_lift_initial_of_lift_injective hP ξ)))
      (ofBoundary (.mk _ (P.convergesAtInfinity_lift_initial_of_lift_injective hP η))) =
        ⨅ (n : ℕ) (_ : ξ n ≠ η n), (n : ℝ≥0∞) := by
  classical
  have h := P.isHyperbolicWith_zero_of_lift_injective hP
  rcases eq_or_ne ξ η with rfl | hne
  · simp [h.isGromovHyperbolic]
  have hex : ∃ n, ξ n ≠ η n := DFunLike.ne_iff.1 hne
  have hinf : (⨅ (n : ℕ) (_ : ξ n ≠ η n), (n : ℝ≥0∞)) = Nat.find hex :=
    (iInf₂_le_of_le (Nat.find hex) (Nat.find_spec hex) le_rfl).antisymm
      (le_iInf₂ fun n hn ↦ Nat.cast_le.2 (Nat.find_min' hex hn))
  rw [h.extGromovProduct_eq_liminf (isRepresentedBy_mk _) (isRepresentedBy_mk _), hinf]
  refine (tendsto_const_nhds.congr' ?_).liminf_eq
  filter_upwards [eventually_gt_atTop (Nat.find hex)] with n hn
  rw [P.gromovProduct_one_lift_of_lift_injective hP, ENNReal.ofReal_natCast, Nat.cast_inj]
  refine eq_of_forall_le_iff fun k ↦ ?_
  rw [InfiniteReducedWord.toWord_initial, InfiniteReducedWord.toWord_initial,
    List.le_commonPrefixLength_map_range_iff, Nat.le_find_iff]
  grind

/-- **The basic neighbourhoods of a boundary point are cylinder sets**, for points of the group: the
extended Gromov product at `1` of the boundary point of `ξ` with `g` exceeds `k` if and only if the
reduced word of `g` starts with the first `k + 1` letters of `ξ`. -/
theorem natCast_lt_extGromovProduct_ofSpace_iff [DecidableEq ι] {k : ℕ} :
    (k : ℝ≥0∞) < extGromovProduct 1
      (ofBoundary (.mk _ (P.convergesAtInfinity_lift_initial_of_lift_injective hP ξ)))
      (ofSpace (P.toWithWordMetric (P.lift g))) ↔ ∀ i ≤ k, g.toWord[i]? = some (ξ i) := by
  rw [P.extGromovProduct_ofBoundary_ofSpace_lift hP, Nat.cast_lt, ← Nat.succ_le_iff,
    List.le_commonPrefixLength_map_range_iff]
  simp only [Nat.succ_eq_add_one, Nat.lt_succ_iff, and_iff_right_iff_imp]
  exact fun h ↦ (List.getElem?_eq_some_iff.1 (h k le_rfl)).1

/-- **The basic neighbourhoods of a boundary point are cylinder sets**, for boundary points: the
extended Gromov product at `1` of the boundary points of `ξ` and `η` exceeds `k` if and only if `ξ`
and `η` have the same first `k + 1` letters. -/
theorem natCast_lt_extGromovProduct_ofBoundary_iff {k : ℕ} :
    (k : ℝ≥0∞) < extGromovProduct 1
      (ofBoundary (.mk _ (P.convergesAtInfinity_lift_initial_of_lift_injective hP ξ)))
      (ofBoundary (.mk _ (P.convergesAtInfinity_lift_initial_of_lift_injective hP η))) ↔
        ∀ i ≤ k, ξ i = η i := by
  rw [P.extGromovProduct_ofBoundary_ofBoundary hP]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    exact (h.trans_le (iInf₂_le i hne)).not_ge (Nat.cast_le.2 hi)
  · refine (Nat.cast_lt.2 k.lt_succ_self).trans_le (le_iInf₂ fun n hn ↦ Nat.cast_le.2 ?_)
    exact Nat.succ_le_of_lt (lt_of_not_ge fun hnk ↦ hn (h n hnk))

end ExtGromovProduct

/-! ### Convergence to the boundary -/

section Convergence

variable [DecidableEq ι] (hP : Function.Injective P.lift)

/-- A family of elements of a free group converges in the bordification to the boundary point of an
infinite reduced word `ξ` if and only if each letter of their reduced words is eventually the
corresponding letter of `ξ`. -/
theorem tendsto_ofSpace_lift_nhds_iff {κ : Type*} {l : Filter κ} {w : κ → FreeGroup ι}
    {ξ : InfiniteReducedWord ι} :
    Tendsto (fun i ↦ ofSpace (P.toWithWordMetric (P.lift (w i)))) l
      (𝓝 (ofBoundary (.mk _ (P.convergesAtInfinity_lift_initial_of_lift_injective hP ξ)))) ↔
        ∀ k : ℕ, ∀ᶠ i in l, (w i).toWord[k]? = some (ξ k) := by
  rw [tendsto_nhds_ofBoundary_iff
    (P.isHyperbolicWith_zero_of_lift_injective hP).isGromovHyperbolic 1,
    ENNReal.tendsto_nhds_top_iff_nat]
  simp only [P.natCast_lt_extGromovProduct_ofSpace_iff hP]
  exact ⟨fun h k ↦ (h k).mono fun i hi ↦ hi k le_rfl,
    fun h k ↦ (eventually_all_finite (Set.finite_Iic k)).2 fun i _ ↦ h i⟩

/-- A sequence of elements of a free group defines the boundary point of an infinite reduced word
`ξ` if and only if each letter of its reduced words is eventually the corresponding letter of
`ξ`. -/
private theorem mk_lift_eq_mk_lift_initial_iff {w : ℕ → FreeGroup ι} {ξ : InfiniteReducedWord ι}
    (hw : ConvergesAtInfinity fun n ↦ P.toWithWordMetric (P.lift (w n))) :
    GromovBoundary.mk _ hw = .mk _ (P.convergesAtInfinity_lift_initial_of_lift_injective hP ξ) ↔
      ∀ k : ℕ, ∀ᶠ n in atTop, (w n).toWord[k]? = some (ξ k) := by
  rw [← P.tendsto_ofSpace_lift_nhds_iff hP, tendsto_ofSpace_nhds_iff
    (P.isHyperbolicWith_zero_of_lift_injective hP).isGromovHyperbolic, isRepresentedBy_ofBoundary]
  exact ⟨fun h ↦ ⟨hw, h⟩, fun ⟨_, h⟩ ↦ h⟩

include hP in
/-- **Convergence at infinity in a free group.** A sequence of elements of a free group converges at
infinity if and only if, for every `k`, its reduced words eventually have a `k`-th letter that does
not change. In particular their lengths tend to infinity. -/
theorem convergesAtInfinity_lift_iff_of_lift_injective {w : ℕ → FreeGroup ι} :
    ConvergesAtInfinity (fun n ↦ P.toWithWordMetric (P.lift (w n))) ↔
      ∀ k : ℕ, ∃ x, ∀ᶠ n in atTop, (w n).toWord[k]? = some x := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · -- From some index `N` on, any two terms have a common prefix of more than `k` letters.
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 ((h.tendsto 1).eventually_gt_atTop (k : ℝ))
    simp only [P.gromovProduct_one_lift_of_lift_injective hP, Nat.cast_lt] at hN
    have hk := (hN N N le_rfl le_rfl).trans_le (List.commonPrefixLength_le_length_left _ _)
    refine ⟨(w N).toWord[k], (eventually_ge_atTop N).mono fun n hn ↦ ?_⟩
    have := congrArg (·[k]?) (List.take_commonPrefixLength_eq (w N).toWord (w n).toWord)
    simpa [hN N n le_rfl hn, hk] using this.symm
  · obtain ⟨ξ, hξ⟩ := InfiniteReducedWord.exists_forall_eventually_getElem?_toWord_eq h
    exact (isRepresentedBy_ofBoundary.1 ((tendsto_ofSpace_nhds_iff
      (P.isHyperbolicWith_zero_of_lift_injective hP).isGromovHyperbolic).1
        ((P.tendsto_ofSpace_lift_nhds_iff hP).2 hξ))).1

end Convergence

/-! ### The homeomorphism -/

variable (hP : Function.Injective P.lift)

private theorem bijective_mk_lift_initial : Function.Bijective fun ξ : InfiniteReducedWord ι ↦
    GromovBoundary.mk _ (P.convergesAtInfinity_lift_initial_of_lift_injective hP ξ) := by
  classical
  refine ⟨fun ξ η h ↦ ?_, fun ζ ↦ ?_⟩
  · rw [← extGromovProduct_ofBoundary_eq_top_iff (p := 1)
      (P.isHyperbolicWith_zero_of_lift_injective hP).isGromovHyperbolic] at h
    ext1 k
    exact (P.natCast_lt_extGromovProduct_ofBoundary_iff hP ξ η).1
      (h ▸ ENNReal.natCast_lt_top k) k le_rfl
  · cases ζ with | mk x hx
    obtain ⟨w, rfl⟩ : ∃ w : ℕ → FreeGroup ι, x = fun n ↦ P.toWithWordMetric (P.lift (w n)) := by
      choose w hw using fun n ↦ (P.toWithWordMetric.surjective.comp P.lift_surjective) (x n)
      exact ⟨w, funext fun n ↦ (hw n).symm⟩
    obtain ⟨ξ, hξ⟩ := InfiniteReducedWord.exists_forall_eventually_getElem?_toWord_eq
      ((P.convergesAtInfinity_lift_iff_of_lift_injective hP).1 hx)
    exact ⟨ξ, ((P.mk_lift_eq_mk_lift_initial_iff hP hx).2 hξ).symm⟩

private theorem isInducing_mk_lift_initial : IsInducing fun ξ : InfiniteReducedWord ι ↦
    GromovBoundary.mk _ (P.convergesAtInfinity_lift_initial_of_lift_injective hP ξ) := by
  -- Convergence means on both sides that each letter is eventually constant.
  have key {l : Filter (InfiniteReducedWord ι)} {ξ : InfiniteReducedWord ι} :
      Tendsto
        (fun η ↦ GromovBoundary.mk _ (P.convergesAtInfinity_lift_initial_of_lift_injective hP η)) l
        (𝓝 (.mk _ (P.convergesAtInfinity_lift_initial_of_lift_injective hP ξ))) ↔ l ≤ 𝓝 ξ := by
    rw [GromovBoundary.tendsto_nhds_iff
      (P.isHyperbolicWith_zero_of_lift_injective hP).isGromovHyperbolic 1,
      ENNReal.tendsto_nhds_top_iff_nat, ← tendsto_id', InfiniteReducedWord.tendsto_nhds_iff]
    simp only [P.natCast_lt_extGromovProduct_ofBoundary_iff hP, id]
    exact ⟨fun h k ↦ (h k).mono fun η hη ↦ (hη k le_rfl).symm,
      fun h k ↦ (eventually_all_finite (Set.finite_Iic k)).2 fun i _ ↦ (h i).mono fun _ ↦ .symm⟩
  exact isInducing_iff_nhds.2 fun ξ ↦ (key.2 le_rfl).le_comap.antisymm (key.1 tendsto_comap)

/-- **The Gromov boundary of a free group is the space of infinite reduced words.** For the word
metric of a free basis, finite or not, this homeomorphism sends an infinite reduced word to the
class of the sequence of its initial parts. -/
noncomputable def homeomorphGromovBoundary :
    InfiniteReducedWord ι ≃ₜ GromovBoundary P.WithWordMetric :=
  (Equiv.ofBijective _ (P.bijective_mk_lift_initial hP)).toHomeomorphOfIsInducing
    (P.isInducing_mk_lift_initial hP)

@[simp]
theorem homeomorphGromovBoundary_apply (ξ : InfiniteReducedWord ι) :
    P.homeomorphGromovBoundary hP ξ =
      .mk _ (P.convergesAtInfinity_lift_initial_of_lift_injective hP ξ) :=
  (rfl)

/-- The infinite reduced word of the class of the sequence of initial parts of `ξ` is `ξ`. -/
@[simp]
theorem homeomorphGromovBoundary_symm_mk_lift_initial (ξ : InfiniteReducedWord ι) :
    (P.homeomorphGromovBoundary hP).symm
      (.mk _ (P.convergesAtInfinity_lift_initial_of_lift_injective hP ξ)) = ξ := by
  simp [Homeomorph.symm_apply_eq]

/-- The infinite reduced word of the class of a sequence is `ξ` if and only if each letter of the
reduced words of the sequence is eventually the corresponding letter of `ξ`. -/
theorem homeomorphGromovBoundary_symm_mk_eq_iff [DecidableEq ι] {w : ℕ → FreeGroup ι}
    {ξ : InfiniteReducedWord ι}
    (hw : ConvergesAtInfinity fun n ↦ P.toWithWordMetric (P.lift (w n))) :
    (P.homeomorphGromovBoundary hP).symm (.mk _ hw) = ξ ↔
      ∀ k : ℕ, ∀ᶠ n in atTop, (w n).toWord[k]? = some (ξ k) := by
  rw [Homeomorph.symm_apply_eq, homeomorphGromovBoundary_apply,
    P.mk_lift_eq_mk_lift_initial_iff hP]

/-- The homeomorphism from the infinite reduced words to the Gromov boundary commutes with the
actions of the free group. -/
theorem homeomorphGromovBoundary_smul (g : FreeGroup ι) (ξ : InfiniteReducedWord ι) :
    P.homeomorphGromovBoundary hP (g • ξ) =
      P.toWithWordMetric (P.lift g) • P.homeomorphGromovBoundary hP ξ := by
  obtain ⟨a, b, hab⟩ := InfiniteReducedWord.exists_forall_mul_initial_eq g ξ
  -- A shift of the indices does not change the class of a sequence.
  have hshift {x : ℕ → P.WithWordMetric} (hx : ConvergesAtInfinity x) (a : ℕ) :
      EquivalentAtInfinity x (x ∘ (· + a)) :=
    hx.equivalentAtInfinity_comp tendsto_id (tendsto_add_atTop_nat a)
  simp only [homeomorphGromovBoundary_apply, GromovBoundary.smul_mk]
  have hξ := (isometry_smul P.WithWordMetric
    (P.toWithWordMetric (P.lift g))).convergesAtInfinity_comp_iff.2
      (P.convergesAtInfinity_lift_initial_of_lift_injective hP ξ)
  refine GromovBoundary.mk_eq_mk ((hshift
    (P.convergesAtInfinity_lift_initial_of_lift_injective hP _) b).trans
    (P.isHyperbolicWith_zero_of_lift_injective hP).isGromovHyperbolic ?_)
  convert (hshift hξ a).symm using 1
  ext1 n
  simp [← map_mul, hab]

/-- The homeomorphism from the Gromov boundary to the infinite reduced words commutes with the
actions of the free group. -/
theorem homeomorphGromovBoundary_symm_smul (g : FreeGroup ι) (ζ : GromovBoundary P.WithWordMetric) :
    (P.homeomorphGromovBoundary hP).symm (P.toWithWordMetric (P.lift g) • ζ) =
      g • (P.homeomorphGromovBoundary hP).symm ζ := by
  rw [Homeomorph.symm_apply_eq, homeomorphGromovBoundary_smul, Homeomorph.apply_symm_apply]

/-! ### The action on the boundary -/

/-- The isomorphism from the free group to the group with its word metric that a free basis
defines. -/
private noncomputable abbrev liftEquiv : FreeGroup ι ≃* P.WithWordMetric :=
  (P.mulEquivOfLiftInjective hP).trans P.toWithWordMetric

private theorem homeomorphGromovBoundary_smul_eq (g : FreeGroup ι) (ξ : InfiniteReducedWord ι) :
    P.homeomorphGromovBoundary hP (g • ξ) =
      P.liftEquiv hP g • P.homeomorphGromovBoundary hP ξ := by
  simp only [P.homeomorphGromovBoundary_smul hP, MulEquiv.trans_apply,
    mulEquivOfLiftInjective_apply]

include hP in
/-- A free group, of finite or infinite rank, acts on its Gromov boundary as a convergence
action. -/
theorem isConvergenceAction_gromovBoundary_of_lift_injective :
    IsConvergenceAction P.WithWordMetric (GromovBoundary P.WithWordMetric) := by
  refine InfiniteReducedWord.isConvergenceAction.of_mulActionHom (P.liftEquiv hP).symm.injective
    ⟨(P.homeomorphGromovBoundary hP).symm, (P.liftEquiv hP).surjective.forall.2 fun g ζ ↦ ?_⟩
    (P.homeomorphGromovBoundary hP).symm.continuous (P.homeomorphGromovBoundary hP).symm.injective
  rw [MulEquiv.symm_apply_apply, Homeomorph.symm_apply_eq, homeomorphGromovBoundary_smul_eq,
    Homeomorph.apply_symm_apply]

include hP in
/-- For finitely many free generators, every point of the Gromov boundary of a free group is
conical. -/
theorem isConicalPoint_gromovBoundary_of_lift_injective [Finite ι]
    (ζ : GromovBoundary P.WithWordMetric) :
    IsConicalPoint P.WithWordMetric ζ := by
  obtain ⟨ξ, rfl⟩ := (P.homeomorphGromovBoundary hP).surjective ζ
  exact (isConicalPoint_congr (P.liftEquiv hP).surjective _
    (P.homeomorphGromovBoundary_smul_eq hP)).2 ξ.isConicalPoint

include hP in
/-- **A free group acts geometrically finitely on its Gromov boundary**, for finitely many, but at
least two, free generators. -/
theorem isGeometricallyFiniteAction_gromovBoundary_of_lift_injective [Finite ι] [Nontrivial ι] :
    IsGeometricallyFiniteAction P.WithWordMetric (GromovBoundary P.WithWordMetric) :=
  InfiniteReducedWord.isGeometricallyFiniteAction.map (P.liftEquiv hP)
    (P.homeomorphGromovBoundary hP) (P.homeomorphGromovBoundary_smul_eq hP)

/-! ### Infinite cyclic groups -/

include hP in
/-- The Gromov boundary of an infinite cyclic group, for the word metric of one generator, has
exactly two points. -/
theorem natCard_gromovBoundary_of_lift_injective_of_subsingleton [Nonempty ι] [Subsingleton ι] :
    Nat.card (GromovBoundary P.WithWordMetric) = 2 := by
  rw [← Nat.card_congr (P.homeomorphGromovBoundary hP).toEquiv,
    ← Nat.card_congr (Equiv.ofBijective _ InfiniteReducedWord.const_bijective_of_subsingleton)]
  simp

end Group.Generators
