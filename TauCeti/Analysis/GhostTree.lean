/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MarkCollision
public import TauCeti.Order.NestedOrDisjoint
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.EMetricSpace.Bounded
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The ghost tree of colliding marked points

In Gromov compactness for maps with marked points, finitely many marks `z k n`, `k ∈ S`, may
converge to the same point `z₀` of the domain while the maps converge near `z₀`. Rescaling at the
colliding marks by their spread gives one constant ghost component, on which the marks land at at
least two distinct points
(`TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_smul` in
`TauCeti.Analysis.MarkCollision`). Marks that land at the same point of that ghost collide
again, and rescaling at them gives a ghost component attached there, and so on. This file
constructs the whole tree of ghost components.

A ghost component is described by the cluster `T ⊆ S` of marks it carries. Its natural scale at
time `n` is the diameter `diam {z k n | k ∈ T}` of the cluster, which needs no choice of centre.
A family `𝒞` of clusters is a *ghost tree* of the marks (`TauCeti.IsGhostTree`) when

* it is laminar: two clusters are nested or disjoint (`TauCeti.NestedOrDisjoint`), so the
  clusters are the vertices of a forest, a cluster lying above the clusters it contains;
* for every cluster `T` the differences of its marks, divided by its diameter, converge: there is a
  limit configuration `ζ` with `(diam_T n)⁻¹ • (z k n - z l n) → ζ k - ζ l` for `k, l ∈ T`. These
  are the positions of the marks on the ghost component of `T`, up to translation;
* this configuration has diameter one, so the marks of `T` land at at least two distinct points of
  their ghost component, which with its node is therefore stable;
* two marks of `T` land at the same point exactly when they are equal or lie together in a smaller
  cluster of `𝒞`. So the clusters directly below `T` are exactly the sets of at least two marks
  landing at one point of the ghost component of `T`, the points where further ghost components
  are attached.

Along a ghost tree a smaller cluster lives at an infinitely smaller scale: for clusters `T ⊂ S`
the ratio `diam_T n / diam_S n` tends to `0`
(`TauCeti.IsGhostTree.tendsto_diam_div_diam_of_ssubset`).

Along a subsequence, finitely many marks, pairwise distinct at every time, have a ghost tree
containing the cluster of all marks when there are at least two
(`TauCeti.exists_strictMono_isGhostTree`); its top level is
`TauCeti.exists_strictMono_tendsto_inv_diam_smul_sub`. When the marks converge to a point near
which the maps converge locally uniformly to a map continuous there, every scale of the ghost tree
tends to `0`, and on every ghost component the rescaled maps converge to the constant map at the
limit value
(`TendstoLocallyUniformlyOn.exists_strictMono_isGhostTree`): the ghost tree of the collision.

## Main definitions

* `TauCeti.IsGhostTree`: a laminar family of clusters of marks, each with a limit configuration
  of diameter one whose coincidences are exactly the smaller clusters.

## Main results

* `TauCeti.exists_strictMono_tendsto_inv_diam_smul_sub`: marks rescaled by their diameter
  converge, along a subsequence, to a configuration of diameter one.
* `TauCeti.IsGhostTree.exists_tendsto_diam_eq_one`: the limit configuration of every cluster has
  diameter one.
* `TauCeti.IsGhostTree.tendsto_diam_div_diam_of_ssubset`: smaller clusters live at infinitely
  smaller scales.
* `TauCeti.exists_strictMono_isGhostTree`: pairwise distinct marks have a ghost tree along a
  subsequence.
* `TendstoLocallyUniformlyOn.exists_strictMono_isGhostTree`: the ghost tree at a collision of
  marks at a point of convergence of the maps, with constant ghost components.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 5.3 (Gromov convergence of stable maps with marked
  points) and the proof of Theorem 5.3.1, where colliding marked points create trees of ghost
  bubbles.
-/

public section

open Filter Function Metric Set Topology
open scoped Finset

namespace TauCeti

variable {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Ghost trees of colliding marks.** A family `𝒞` of finite sets of marks, the *clusters*, is a
ghost tree of the configurations `k ↦ w k n` when it is laminar, and for every cluster `S` the
differences `w k n - w l n` of its marks, divided by the diameter of the cluster at time `n`,
converge to the differences `ζ k - ζ l` of a limit configuration `ζ`. This configuration is the
position of the marks on the ghost component of `S`; it has diameter one, and two marks of `S` land
at the same point of it exactly when they are equal or lie together in a smaller cluster. -/
structure IsGhostTree (w : κ → ℕ → E) (𝒞 : Finset (Finset κ)) : Prop where
  /-- Two clusters are nested or disjoint. -/
  nestedOrDisjoint : ∀ S ∈ 𝒞, ∀ T ∈ 𝒞, NestedOrDisjoint S T
  /-- Every cluster has a limit configuration of diameter one, whose coincidences are exactly the
  smaller clusters. -/
  exists_tendsto : ∀ S ∈ 𝒞, ∃ ζ : κ → E,
    (∀ k ∈ S, ∀ l ∈ S, Tendsto (fun n ↦ (diam ((w · n) '' S))⁻¹ • (w k n - w l n)) atTop
      (𝓝 (ζ k - ζ l))) ∧
    (∃ k ∈ S, ∃ l ∈ S, ‖ζ k - ζ l‖ = 1) ∧
    ∀ k ∈ S, ∀ l ∈ S, (ζ k = ζ l ↔ k = l ∨ ∃ T ∈ 𝒞, T ⊂ S ∧ k ∈ T ∧ l ∈ T)

/-- The empty family of clusters is a ghost tree. -/
theorem isGhostTree_empty (w : κ → ℕ → E) : IsGhostTree w ∅ :=
  ⟨by simp, by simp⟩

/-- The difference of two points of a bounded set, rescaled by its diameter, has norm at most
one. -/
private theorem norm_inv_diam_smul_sub_le_one {s : Set E} (hs : Bornology.IsBounded s) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) : ‖(diam s)⁻¹ • (x - y)‖ ≤ 1 := by
  rw [norm_smul_of_nonneg (inv_nonneg.2 diam_nonneg), ← dist_eq_norm]
  exact inv_mul_le_one_of_le₀ (dist_le_diam_of_mem hs hx hy) diam_nonneg

namespace IsGhostTree

variable {w : κ → ℕ → E} {𝒞 : Finset (Finset κ)}

/-- A ghost tree remains one along every subsequence. -/
theorem comp_strictMono (h : IsGhostTree w 𝒞) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsGhostTree (fun k n ↦ w k (φ n)) 𝒞 where
  nestedOrDisjoint := h.nestedOrDisjoint
  exists_tendsto S hS := by
    obtain ⟨ζ, hlim, h1, hiff⟩ := h.exists_tendsto S hS
    exact ⟨ζ, fun k hk l hl ↦ (hlim k hk l hl).comp hφ.tendsto_atTop, h1, hiff⟩

/-- **The limit configuration of a cluster has diameter one.** Every cluster `S` of a ghost tree has
a limit configuration `ζ` as in `TauCeti.IsGhostTree.exists_tendsto` with
`diam {ζ k | k ∈ S} = 1`. -/
theorem exists_tendsto_diam_eq_one (h : IsGhostTree w 𝒞) {S : Finset κ} (hS : S ∈ 𝒞) :
    ∃ ζ : κ → E,
      (∀ k ∈ S, ∀ l ∈ S, Tendsto (fun n ↦ (diam ((w · n) '' S))⁻¹ • (w k n - w l n)) atTop
        (𝓝 (ζ k - ζ l))) ∧
      diam (ζ '' S) = 1 ∧
      ∀ k ∈ S, ∀ l ∈ S, (ζ k = ζ l ↔ k = l ∨ ∃ T ∈ 𝒞, T ⊂ S ∧ k ∈ T ∧ l ∈ T) := by
  obtain ⟨ζ, hlim, ⟨a, ha, b, hb, hab⟩, hiff⟩ := h.exists_tendsto S hS
  refine ⟨ζ, hlim, le_antisymm (diam_le_of_forall_dist_le zero_le_one ?_) ?_, hiff⟩
  · -- Each rescaled difference has norm at most one, and so does its limit.
    rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩
    rw [dist_eq_norm]
    exact le_of_tendsto' (hlim k hk l hl).norm fun n ↦ norm_inv_diam_smul_sub_le_one
      (S.finite_toSet.image _).isBounded (mem_image_of_mem _ hk) (mem_image_of_mem _ hl)
  · rw [← hab, ← dist_eq_norm]
    exact dist_le_diam_of_mem (S.finite_toSet.image _).isBounded (mem_image_of_mem _ ha)
      (mem_image_of_mem _ hb)

/-- **Smaller clusters live at infinitely smaller scales.** For clusters `T ⊂ S` of a ghost tree,
the ratio of the diameters of `T` and of `S` tends to `0`. -/
theorem tendsto_diam_div_diam_of_ssubset (h : IsGhostTree w 𝒞) {S T : Finset κ} (hS : S ∈ 𝒞)
    (hT : T ∈ 𝒞) (hTS : T ⊂ S) :
    Tendsto (fun n ↦ diam ((w · n) '' T) / diam ((w · n) '' S)) atTop (𝓝 0) := by
  obtain ⟨ζ, hlim, -, hiff⟩ := h.exists_tendsto S hS
  obtain ⟨η, hlimT, ⟨k, hk, l, hl, h1⟩, -⟩ := h.exists_tendsto T hT
  -- Two marks at distance one on the ghost component of `T` land together on that of `S`.
  have hζ : ζ k = ζ l :=
    (hiff k (hTS.subset hk) l (hTS.subset hl)).2 (Or.inr ⟨T, hT, hTS, hk, hl⟩)
  have hnum := (hlim k (hTS.subset hk) l (hTS.subset hl)).norm
  rw [hζ, sub_self, norm_zero] at hnum
  have hden := (hlimT k hk l hl).norm
  rw [h1] at hden
  have hquot : Tendsto (fun n ↦ ‖(diam ((w · n) '' S))⁻¹ • (w k n - w l n)‖ /
      ‖(diam ((w · n) '' T))⁻¹ • (w k n - w l n)‖) atTop (𝓝 0) := by
    have h := hnum.div hden one_ne_zero
    rw [zero_div] at h
    exact h
  refine Tendsto.congr' ?_ hquot
  filter_upwards [hden.eventually (lt_mem_nhds zero_lt_one)] with n hn
  have hbdd : Bornology.IsBounded ((w · n) '' S) := (S.finite_toSet.image _).isBounded
  rw [norm_smul_of_nonneg (inv_nonneg.2 diam_nonneg)] at hn
  have hT₀ : 0 < diam ((w · n) '' T) := by
    by_contra! h₀
    rw [le_antisymm h₀ diam_nonneg, inv_zero, zero_mul] at hn
    exact hn.false
  have hS₀ := hT₀.trans_le (diam_mono (image_mono (Finset.coe_subset.2 hTS.subset)) hbdd)
  have hv : ‖w k n - w l n‖ ≠ 0 := by
    rintro h₀
    rw [h₀, mul_zero] at hn
    exact hn.false
  simp only [norm_smul_of_nonneg (inv_nonneg.2 diam_nonneg)]
  field_simp

end IsGhostTree

/-- **One level of the ghost tree.** Let `w k n`, `k ∈ S`, be marks in a proper space, two of
which, `a` and `b`, are distinct for every `n`. Along a subsequence, the differences of the marks
divided by the diameter of `{w k n | k ∈ S}` converge to the differences of a configuration `ζ`
with two points at distance one. Unlike the rescaling by the spread about a chosen mark of
`TauCeti.exists_strictMono_tendsto_smul_sub`, the diameter needs no centre, and the marks need not
converge. -/
theorem exists_strictMono_tendsto_inv_diam_smul_sub [ProperSpace E] {w : κ → ℕ → E}
    {S : Finset κ} {a b : κ} (ha : a ∈ S) (hb : b ∈ S) (hab : ∀ n, w a n ≠ w b n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ζ : κ → E,
      (∀ k ∈ S, ∀ l ∈ S, Tendsto
        (fun n ↦ (diam ((w · (φ n)) '' S))⁻¹ • (w k (φ n) - w l (φ n))) atTop
          (𝓝 (ζ k - ζ l))) ∧
      ∃ k ∈ S, ∃ l ∈ S, ‖ζ k - ζ l‖ = 1 := by
  classical
  set d : ℕ → ℝ := fun n ↦ diam ((w · n) '' S)
  have hbdd (n : ℕ) : Bornology.IsBounded ((w · n) '' S) := (S.finite_toSet.image _).isBounded
  have hd (n : ℕ) : 0 < d n := diam_pos ⟨w a n, mem_image_of_mem _ ha, w b n,
    mem_image_of_mem _ hb, hab n⟩ (hbdd n)
  -- The marks rescaled at the mark `a` by the diameter lie in the closed unit ball.
  set y : ℕ → S → E := fun n k ↦ (d n)⁻¹ • (w k n - w a n)
  have hy (n : ℕ) : y n ∈ Set.pi univ fun _ ↦ closedBall (0 : E) 1 := fun k _ ↦
    mem_closedBall_zero_iff.2 <| norm_inv_diam_smul_sub_le_one (hbdd n)
      (mem_image_of_mem _ k.property) (mem_image_of_mem _ ha)
  obtain ⟨ζ', -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : E) 1).tendsto_subseq hy
  set ζ : κ → E := fun k ↦ if hk : k ∈ S then ζ' ⟨k, hk⟩ else 0
  have hconv : ∀ k ∈ S, ∀ l ∈ S,
      Tendsto (fun n ↦ (d (φ n))⁻¹ • (w k (φ n) - w l (φ n))) atTop (𝓝 (ζ k - ζ l)) := by
    intro k hk l hl
    have h := (tendsto_pi_nhds.1 hlim ⟨k, hk⟩).sub (tendsto_pi_nhds.1 hlim ⟨l, hl⟩)
    rw [show ζ k - ζ l = ζ' ⟨k, hk⟩ - ζ' ⟨l, hl⟩ by simp [ζ, hk, hl]]
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_apply, y]
    rw [← smul_sub, sub_sub_sub_cancel_right]
  refine ⟨φ, hφ, ζ, hconv, ?_⟩
  -- For every `n` some pair of marks realizes the diameter, so one pair does so infinitely often.
  have hpair (n : ℕ) : ∃ p : S × S, ‖(d n)⁻¹ • (w p.1 n - w p.2 n)‖ = 1 := by
    obtain ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, hkl⟩ :=
      (S.finite_toSet.image (w · n)).isCompact.exists_mem_ediam_eq_edist
        ((Finset.coe_nonempty.2 ⟨a, ha⟩).image _)
    have hdn : d n = ‖w k n - w l n‖ := by
      simp only [d]
      rw [diam, hkl, ← dist_edist, dist_eq_norm]
    exact ⟨(⟨k, hk⟩, ⟨l, hl⟩), by
      rw [norm_smul_of_nonneg (inv_nonneg.2 (hd n).le), ← hdn, inv_mul_cancel₀ (hd n).ne']⟩
  obtain ⟨⟨k, l⟩, hp⟩ :=
    frequently_exists.1 (Eventually.of_forall (f := atTop) fun n ↦ hpair (φ n)).frequently
  exact ⟨k, k.property, l, l.property, isClosed_singleton.mem_of_frequently_of_tendsto hp
    (hconv k k.property l l.property).norm⟩

/-- The marks of `S` whose limit position `ζ` is that of the mark `k`. -/
private noncomputable def levelClass {β : Type*} (S : Finset κ) (ζ : κ → β) (k : κ) :
    Finset κ := by
  classical exact S.filter (ζ · = ζ k)

private theorem mem_levelClass {β : Type*} {S : Finset κ} {ζ : κ → β} {k l : κ} :
    l ∈ levelClass S ζ k ↔ l ∈ S ∧ ζ l = ζ k := by
  classical
  simp [levelClass]

private theorem levelClass_subset {β : Type*} (S : Finset κ) (ζ : κ → β) (k : κ) :
    levelClass S ζ k ⊆ S :=
  fun _ hl ↦ (mem_levelClass.1 hl).1

omit [NormedSpace ℝ E] in
/-- A level class is a proper subset when the configuration is not constant on `S`. -/
private theorem levelClass_ssubset {S : Finset κ} {ζ : κ → E}
    (h1 : ∃ k ∈ S, ∃ l ∈ S, ‖ζ k - ζ l‖ = 1) (a : κ) : levelClass S ζ a ⊂ S := by
  obtain ⟨k, hk, l, hl, hkl⟩ := h1
  refine (levelClass_subset S ζ a).ssubset_of_not_subset fun h ↦ ?_
  rw [(mem_levelClass.1 (h hk)).2, (mem_levelClass.1 (h hl)).2, sub_self, norm_zero] at hkl
  exact zero_ne_one hkl

/-- Two level classes sharing a mark are equal. -/
private theorem levelClass_eq_of_mem {β : Type*} {S : Finset κ} {ζ : κ → β} {a b x : κ}
    (ha : x ∈ levelClass S ζ a) (hb : x ∈ levelClass S ζ b) :
    levelClass S ζ a = levelClass S ζ b := by
  ext l
  rw [mem_levelClass, mem_levelClass, ← (mem_levelClass.1 ha).2, (mem_levelClass.1 hb).2]

variable {w : κ → ℕ → E} {S : Finset κ} {ζ : κ → E} {𝒦 : Finset (Finset κ)}
  {𝒞 : Finset κ → Finset (Finset κ)}

omit [NormedSpace ℝ E] in
/-- The clusters of the trees `𝒞 C` attached at the level classes `C ∈ 𝒦` of `S` are proper
subsets of `S`, and two of them sharing a mark come from the same level class. -/
private theorem ssubset_and_eq_of_mem_of_mem (h1 : ∃ k ∈ S, ∃ l ∈ S, ‖ζ k - ζ l‖ = 1)
    (h𝒦 : ∀ C ∈ 𝒦, ∃ a ∈ S, C = levelClass S ζ a) (hsub : ∀ C ∈ 𝒦, ∀ T ∈ 𝒞 C, T ⊆ C)
    ⦃C C' T T' : Finset κ⦄ (hC : C ∈ 𝒦) (hC' : C' ∈ 𝒦) (hT : T ∈ 𝒞 C) (hT' : T' ∈ 𝒞 C') :
    T ⊂ S ∧ ∀ x ∈ T, x ∈ T' → C = C' := by
  obtain ⟨a, -, rfl⟩ := h𝒦 C hC
  obtain ⟨b, -, rfl⟩ := h𝒦 C' hC'
  exact ⟨(hsub _ hC T hT).trans_ssubset (levelClass_ssubset h1 a), fun x hx hx' ↦
    levelClass_eq_of_mem (hsub _ hC T hT hx) (hsub _ hC' T' hT' hx')⟩

/-- **Gluing a ghost tree from its top level.** Let `ζ` be a limit configuration of the marks of
`S` with two points at distance one, and attach to each of its level classes `C` with at least two
marks a ghost tree `𝒞 C` of clusters of `C` containing `C`. Together with `S` these clusters form a
ghost tree. -/
private theorem isGhostTree_insert_biUnion [DecidableEq κ]
    (hlim : ∀ k ∈ S, ∀ l ∈ S, Tendsto (fun n ↦ (diam ((w · n) '' S))⁻¹ • (w k n - w l n)) atTop
      (𝓝 (ζ k - ζ l)))
    (h1 : ∃ k ∈ S, ∃ l ∈ S, ‖ζ k - ζ l‖ = 1)
    (h𝒦 : ∀ C ∈ 𝒦, ∃ a ∈ S, C = levelClass S ζ a)
    (h𝒦' : ∀ k ∈ S, 1 < #(levelClass S ζ k) → levelClass S ζ k ∈ 𝒦)
    (h𝒞 : ∀ C ∈ 𝒦, IsGhostTree w (𝒞 C)) (hsub : ∀ C ∈ 𝒦, ∀ T ∈ 𝒞 C, T ⊆ C)
    (hmem : ∀ C ∈ 𝒦, C ∈ 𝒞 C) :
    IsGhostTree w (insert S (𝒦.biUnion 𝒞)) := by
  have key := ssubset_and_eq_of_mem_of_mem (𝒞 := 𝒞) h1 h𝒦 hsub
  constructor
  · simp only [Finset.mem_insert, Finset.mem_biUnion]
    rintro A (rfl | ⟨C, hC, hA⟩) B (rfl | ⟨C', hC', hB⟩)
    · exact .refl _
    · exact .of_ge (key hC' hC' hB hB).1.subset
    · exact .of_le (key hC hC hA hA).1.subset
    by_cases hCC' : C = C'
    · subst hCC'
      exact (h𝒞 C hC).nestedOrDisjoint A hA B hB
    · exact .of_disjoint
        (Finset.disjoint_left.2 fun x hx hx' ↦ hCC' ((key hC hC' hA hB).2 x hx hx'))
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  rintro A (hA | ⟨C, hC, hA⟩)
  · subst A
    -- The top level: marks landing together lie in a common level class.
    refine ⟨ζ, hlim, h1, fun k hk l hl ↦ ⟨fun he ↦ ?_, ?_⟩⟩
    · by_cases hkl : k = l
      · exact Or.inl hkl
      have hkC : k ∈ levelClass S ζ k := mem_levelClass.2 ⟨hk, rfl⟩
      have hlC : l ∈ levelClass S ζ k := mem_levelClass.2 ⟨hl, he.symm⟩
      have hC := h𝒦' k hk (Finset.one_lt_card.2 ⟨k, hkC, l, hlC, hkl⟩)
      exact Or.inr ⟨_, Or.inr ⟨_, hC, hmem _ hC⟩, levelClass_ssubset h1 k, hkC, hlC⟩
    rintro (rfl | ⟨T, hT | ⟨C, hC, hT⟩, hTA, hkT, hlT⟩)
    · rfl
    · subst T
      exact absurd hTA (ssubset_irrefl _)
    obtain ⟨a, -, rfl⟩ := h𝒦 C hC
    rw [(mem_levelClass.1 (hsub _ hC T hT hkT)).2, (mem_levelClass.1 (hsub _ hC T hT hlT)).2]
  · -- A lower level: its smaller clusters all lie in the tree of its own level class.
    obtain ⟨η, hlimA, h1A, hiff⟩ := (h𝒞 C hC).exists_tendsto A hA
    refine ⟨η, hlimA, h1A, fun k hk l hl ↦ (hiff k hk l hl).trans (or_congr_right ⟨?_, ?_⟩)⟩
    · rintro ⟨T, hT, hTA, hkT, hlT⟩
      exact ⟨T, Or.inr ⟨C, hC, hT⟩, hTA, hkT, hlT⟩
    rintro ⟨T, hT | ⟨C', hC', hT⟩, hTA, hkT, hlT⟩
    · subst T
      exact absurd (hTA.trans (key hC hC hA hA).1) (ssubset_irrefl _)
    obtain rfl := (key hC' hC hT hA).2 k hkT hk
    exact ⟨T, hT, hTA, hkT, hlT⟩

/-- **Ghost trees exist along a subsequence.** Let the marks `w k n`, `k ∈ S`, of a proper space be
pairwise distinct for every `n`. Along a subsequence they have a ghost tree `𝒞` of clusters of `S`
which contains `S` itself when `S` has at least two marks: the root ghost component carries all
the marks. -/
theorem exists_strictMono_isGhostTree [ProperSpace E] {w : κ → ℕ → E} {S : Finset κ}
    (hw : ∀ n, InjOn (w · n) S) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ 𝒞 : Finset (Finset κ),
      IsGhostTree (fun k n ↦ w k (φ n)) 𝒞 ∧ (∀ T ∈ 𝒞, T ⊆ S) ∧ (1 < #S → S ∈ 𝒞) := by
  classical
  induction S using Finset.strongInduction generalizing w with
  | H S ih =>
  by_cases hS : 1 < #S
  swap
  · exact ⟨id, strictMono_id, ∅, isGhostTree_empty _, by simp, fun h ↦ absurd h hS⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hS
  obtain ⟨φ, hφ, ζ, hlim, h1⟩ :=
    exists_strictMono_tendsto_inv_diam_smul_sub ha hb fun n h ↦ hab (hw n ha hb h)
  set 𝒦 := (S.image (levelClass S ζ)).filter (1 < #·)
  have h𝒦 : ∀ C ∈ 𝒦, ∃ a ∈ S, C = levelClass S ζ a := fun C hC ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hC).1
    exact ⟨a, ha, rfl⟩
  -- Each level class is a proper subset of `S`, so it has a ghost tree along every subsequence.
  have hex : ∀ C ∈ 𝒦, ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      ∃ 𝒞, IsGhostTree (fun k n ↦ w k (φ ((ψ ∘ ψ') n))) 𝒞 ∧ (∀ T ∈ 𝒞, T ⊆ C) ∧
        (1 < #C → C ∈ 𝒞) := fun C hC ψ _ ↦ by
    obtain ⟨a, -, rfl⟩ := h𝒦 C hC
    exact ih _ (levelClass_ssubset h1 a) (w := fun k n ↦ w k (φ (ψ n)))
      fun n ↦ (hw _).mono (levelClass_subset S ζ a)
  obtain ⟨ψ, hψ, hP⟩ := extraction_forall_mem_finset (P := fun C ψ ↦ ∃ 𝒞 : Finset (Finset κ),
      IsGhostTree (fun k n ↦ w k (φ (ψ n))) 𝒞 ∧ (∀ T ∈ 𝒞, T ⊆ C) ∧ (1 < #C → C ∈ 𝒞)) hex
    fun _ _ _ _ hψ' ⟨𝒞, h, hsub, hmem⟩ ↦ ⟨𝒞, h.comp_strictMono hψ', hsub, hmem⟩
  choose! 𝒞 h𝒞 hsub hmem using hP
  refine ⟨φ ∘ ψ, hφ.comp hψ, insert S (𝒦.biUnion 𝒞), ?_, ?_, fun _ ↦ Finset.mem_insert_self _ _⟩
  · exact isGhostTree_insert_biUnion (fun k hk l hl ↦ (hlim k hk l hl).comp hψ.tendsto_atTop) h1
      h𝒦 (fun k hk hk' ↦ Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hk, hk'⟩) h𝒞 hsub
      fun C hC ↦ hmem C hC (Finset.mem_filter.1 hC).2
  · simp only [Finset.mem_insert, Finset.mem_biUnion]
    rintro T (rfl | ⟨C, hC, hT⟩)
    · exact subset_rfl
    obtain ⟨a, -, rfl⟩ := h𝒦 C hC
    exact (hsub _ hC T hT).trans (levelClass_subset S ζ a)

end TauCeti

namespace TendstoLocallyUniformlyOn

open TauCeti

variable {κ E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformSpace X] {z₀ : E}
  {v : E → X} {U : Set E}

/-- **The ghost tree at a collision of marks.** Let `u n` converge locally uniformly on a
neighbourhood `U` of `z₀` to a map `v` continuous at `z₀`, and let the marks `z k n`, `k ∈ S`, of a
proper (for instance finite dimensional) domain converge to `z₀`, pairwise distinct for every `n`.
Then along a subsequence the marks have a ghost tree `𝒞` of clusters of `S`, containing `S` when
`S` has at least two marks, such that for every cluster `T ∈ 𝒞`

* the scale `diam {z k n | k ∈ T}` of its ghost component tends to `0`;
* the maps rescaled at any mark `c ∈ T` by this scale, `w ↦ u n (z c n + diam_T n • w)`, converge
  locally uniformly to the constant map at `v z₀`.

So every ghost component of the tree is a constant component at `v z₀`. -/
theorem exists_strictMono_isGhostTree [ProperSpace E] {u : ℕ → E → X} {S : Finset κ}
    {z : κ → ℕ → E} (hu : TendstoLocallyUniformlyOn u v atTop U) (hU : U ∈ 𝓝 z₀)
    (hv : ContinuousAt v z₀) (hz : ∀ k ∈ S, Tendsto (z k) atTop (𝓝 z₀))
    (hinj : ∀ n, InjOn (z · n) S) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ 𝒞 : Finset (Finset κ),
      IsGhostTree (fun k n ↦ z k (φ n)) 𝒞 ∧ (∀ T ∈ 𝒞, T ⊆ S) ∧ (1 < #S → S ∈ 𝒞) ∧
      ∀ T ∈ 𝒞, Tendsto (fun n ↦ diam ((z · (φ n)) '' T)) atTop (𝓝 0) ∧
        ∀ c ∈ T, TendstoLocallyUniformly
          (fun n w ↦ u (φ n) (z c (φ n) + diam ((z · (φ n)) '' T) • w)) (fun _ ↦ v z₀) atTop := by
  obtain ⟨φ, hφ, 𝒞, h𝒞, hsub, hmem⟩ := TauCeti.exists_strictMono_isGhostTree hinj
  refine ⟨φ, hφ, 𝒞, h𝒞, hsub, hmem, fun T hT ↦ ?_⟩
  have hdiam : Tendsto (fun n ↦ diam ((z · n) '' T)) atTop (𝓝 0) :=
    tendsto_diam_image_finset_of_tendsto fun k hk ↦ hz k (hsub T hT hk)
  refine ⟨hdiam.comp hφ.tendsto_atTop, fun c hc ↦ ?_⟩
  exact (hu.comp_tendsto hφ.tendsto_atTop).tendstoLocallyUniformly_comp_add_smul hU hv
    ((hz c (hsub T hT hc)).comp hφ.tendsto_atTop) (hdiam.comp hφ.tendsto_atTop)

end TendstoLocallyUniformlyOn
