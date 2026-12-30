/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The rank of a set

For a set `s` in a module `M` over `R`, `TauCeti.subspaceRank R s` is the supremum of the ranks
of the submodules of `M` contained in `s`, that is of the dimensions of the linear subspaces that
`s` contains. When `0 ∈ s` and this supremum is finite, it is attained by such a subspace
(`TauCeti.exists_finrank_eq_of_subspaceRank_eq`). It is `0` when `s` contains no submodule, that
is when `0 ∉ s`. Typical sets of interest are closed sets invariant under multiplication by
scalars, such as the union of two lines in the plane (rank `1`) or the set `{x² + y² ≥ z²}` in
`ℝ³` (rank `2`); such sets are not convex in general, so their rank is not the rank of a
submodule. A closed set invariant under all real scalars, of rank `k`, is a *cone of rank `k`* in
the sense of Sánchez and of Feng, Wang and Wu, and the rank controls the dynamics of flows that
are monotone with respect to such a set.

## Main results

* `TauCeti.rank_le_subspaceRank`, `TauCeti.subspaceRank_le_iff`: the rank of a set is the least
  upper bound of the ranks of the submodules inside it.
* `TauCeti.subspaceRank_coe`: the rank of (the carrier of) a submodule is its rank; in particular
  `TauCeti.subspaceRank_univ` and `TauCeti.subspaceRank_singleton_zero`.
* `TauCeti.subspaceRank_eq_zero_iff`: in a torsion-free module over a domain, a set invariant
  under all scalars has rank `0` if and only if it is contained in `{0}`.
* `TauCeti.exists_finrank_eq_of_subspaceRank_eq`: a finite rank of a set containing `0` is
  attained by a submodule.
* `TauCeti.subspaceRank_le_rank_quotient`, `TauCeti.subspaceRank_eq_rank_of_isCompl`: a set
  that meets a submodule `H` only at `0` has rank at most the rank of the quotient by `H`, and a
  set that also contains a complement `W` of `H` has the rank of `W`.
* `TauCeti.subspaceRank_eq_finrank_iff`: over a division ring, in finite dimension, a set
  containing `0` has rank `finrank K M` if and only if it is the whole space.
* `TauCeti.lift_subspaceRank_image_of_injective`: the rank is invariant under injective linear
  maps.
* `TauCeti.lift_subspaceRank_preimage_of_surjective`: under a surjective linear map, the rank of
  the preimage of a set containing `0` is the rank of the set plus the rank of the kernel.
* `TauCeti.subspaceRank_prod`: the rank of a product of sets containing `0` is the sum of the
  ranks.

## References

* L. A. Sánchez, *Cones of rank 2 and the Poincaré–Bendixson property for a new class of
  monotone systems*, J. Differential Equations 246 (2009), 1978–1990, Definition 1.
* L. Feng, Y. Wang, J. Wu, *Semiflows "monotone with respect to high-rank cones" on a Banach
  space*, SIAM J. Math. Anal. 49 (2017); arXiv:1603.05129, Definition 2.1.
-/

public section

universe u v v'

open Cardinal Module Set Submodule

namespace TauCeti

section Semiring

variable (R : Type u) {M : Type v} {N : Type v'} {M₁ : Type v} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid M₁] [Module R M₁]

/-- The rank of a set `s` in a module: the supremum of the ranks of the submodules contained
in `s`. It is `0` when `s` contains no submodule, that is when `0 ∉ s`. -/
noncomputable def subspaceRank (s : Set M) : Cardinal.{v} :=
  ⨆ W : {W : Submodule R M // (W : Set M) ⊆ s}, Module.rank R W

variable {R} {s t : Set M}

theorem subspaceRank_def (s : Set M) :
    subspaceRank R s = ⨆ W : {W : Submodule R M // (W : Set M) ⊆ s}, Module.rank R W :=
  (rfl)

/-- A submodule inside `s` has rank at most the rank of `s`. -/
theorem rank_le_subspaceRank {W : Submodule R M} (hW : (W : Set M) ⊆ s) :
    Module.rank R W ≤ subspaceRank R s :=
  le_ciSup (f := fun W : {W : Submodule R M // (W : Set M) ⊆ s} ↦ Module.rank R W)
    bddAbove_of_small ⟨W, hW⟩

/-- The rank of `s` is at most `c` if and only if every submodule inside `s` has rank at most
`c`. -/
theorem subspaceRank_le_iff {c : Cardinal.{v}} :
    subspaceRank R s ≤ c ↔ ∀ W : Submodule R M, (W : Set M) ⊆ s → Module.rank R W ≤ c :=
  ⟨fun h _ hW ↦ (rank_le_subspaceRank hW).trans h, fun h ↦ ciSup_le' fun W ↦ h W W.property⟩

variable (R) in
theorem subspaceRank_le_rank (s : Set M) : subspaceRank R s ≤ Module.rank R M :=
  subspaceRank_le_iff.2 fun W _ ↦ W.rank_le

@[gcongr]
theorem subspaceRank_mono (h : s ⊆ t) : subspaceRank R s ≤ subspaceRank R t :=
  subspaceRank_le_iff.2 fun _ hW ↦ rank_le_subspaceRank (hW.trans h)

/-- The rank of the carrier of a submodule is the rank of the submodule. -/
@[simp]
theorem subspaceRank_coe (W : Submodule R M) :
    subspaceRank R (W : Set M) = Module.rank R W :=
  le_antisymm (subspaceRank_le_iff.2 fun _ hV ↦ Submodule.rank_mono (SetLike.coe_subset_coe.1 hV))
    (rank_le_subspaceRank subset_rfl)

variable (R M) in
@[simp]
theorem subspaceRank_univ : subspaceRank R (univ : Set M) = Module.rank R M := by
  rw [← Submodule.top_coe (R := R), subspaceRank_coe, rank_top]

/-- A set containing no submodule, that is a set not containing `0`, has rank `0`. -/
theorem subspaceRank_eq_zero_of_zero_notMem (h : (0 : M) ∉ s) : subspaceRank R s = 0 :=
  nonpos_iff_eq_zero.1 <| subspaceRank_le_iff.2 fun W hW ↦ absurd (hW W.zero_mem) h

variable (R M) in
@[simp]
theorem subspaceRank_empty : subspaceRank R (∅ : Set M) = 0 :=
  subspaceRank_eq_zero_of_zero_notMem (notMem_empty 0)

variable (R M) in
@[simp]
theorem subspaceRank_singleton_zero [Nontrivial R] : subspaceRank R ({0} : Set M) = 0 := by
  rw [← Submodule.bot_coe (R := R), subspaceRank_coe, rank_bot]

/-- **Attainment.** If a set containing `0` has finite rank `k`, some submodule inside it has
dimension `k`. -/
theorem exists_finrank_eq_of_subspaceRank_eq {k : ℕ} (h0 : (0 : M) ∈ s)
    (h : subspaceRank R s = k) : ∃ W : Submodule R M, (W : Set M) ⊆ s ∧ finrank R W = k := by
  have : Nonempty {W : Submodule R M // (W : Set M) ⊆ s} :=
    ⟨⟨⊥, by simpa using h0⟩⟩
  obtain ⟨W, hW⟩ := exists_eq_ciSup_of_not_isSuccLimit
    (f := fun W : {W : Submodule R M // (W : Set M) ⊆ s} ↦ Module.rank R W) bddAbove_of_small
    (by rw [← subspaceRank_def, h]; exact not_isSuccLimit_natCast k)
  exact ⟨W, W.property, finrank_eq_of_rank_eq (hW.trans h)⟩

/-- The rank of the image of a set under an injective linear map is the rank of the set; the
modules may lie in different universes. -/
theorem lift_subspaceRank_image_of_injective {f : M →ₗ[R] N} (hf : Function.Injective f)
    (s : Set M) : lift.{v} (subspaceRank R (f '' s)) = lift.{v'} (subspaceRank R s) := by
  refine le_antisymm ?_ ?_
  · rw [subspaceRank_def, lift_iSup bddAbove_of_small]
    refine ciSup_le' fun W ↦ ?_
    -- `W` lies in the range of `f`, so it is the image of its preimage, which lies in `s`.
    have hWf : W.val ≤ LinearMap.range f := fun y hy ↦ by
      obtain ⟨x, -, rfl⟩ := W.property hy
      exact LinearMap.mem_range_self f x
    have he := (Submodule.equivMapOfInjective f hf (W.val.comap f)).lift_rank_eq
    rw [map_comap_eq, inf_of_le_right hWf] at he
    rw [← he, lift_le]
    refine rank_le_subspaceRank fun x hx ↦ ?_
    obtain ⟨y, hy, hyx⟩ := W.property (mem_comap.1 hx)
    exact hf hyx ▸ hy
  · rw [subspaceRank_def (s := s), lift_iSup bddAbove_of_small]
    refine ciSup_le' fun V ↦ ?_
    rw [(Submodule.equivMapOfInjective f hf V.val).lift_rank_eq, lift_le]
    refine rank_le_subspaceRank ?_
    rw [map_coe]
    exact image_mono V.property

/-- The rank of the image of a set under an injective linear map is the rank of the set. -/
theorem subspaceRank_image_of_injective {f : M →ₗ[R] M₁} (hf : Function.Injective f)
    (s : Set M) : subspaceRank R (f '' s) = subspaceRank R s := by
  simpa using lift_subspaceRank_image_of_injective hf s

end Semiring

/-- The rank of a set is invariant under linear equivalences; the modules may lie in different
universes. -/
theorem _root_.LinearEquiv.lift_subspaceRank_image {R : Type u} {M : Type v} {N : Type v'}
    [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) (s : Set M) :
    lift.{v} (subspaceRank R (e '' s)) = lift.{v'} (subspaceRank R s) :=
  lift_subspaceRank_image_of_injective (f := (e : M →ₗ[R] N)) e.injective s

/-- The rank of a set is invariant under linear equivalences. -/
theorem _root_.LinearEquiv.subspaceRank_image {R : Type u} {M M₁ : Type v} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M₁] [Module R M₁] (e : M ≃ₗ[R] M₁)
    (s : Set M) : subspaceRank R (e '' s) = subspaceRank R s :=
  subspaceRank_image_of_injective (f := (e : M →ₗ[R] M₁)) e.injective s

section IsCompl

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M] {s : Set M}

/-- If a set meets a submodule `H` only at `0`, its rank is at most the rank of `M ⧸ H`: every
submodule inside the set embeds in `M ⧸ H`. -/
theorem subspaceRank_le_rank_quotient {H : Submodule R M} (hH : (H : Set M) ∩ s ⊆ {0}) :
    subspaceRank R s ≤ Module.rank R (M ⧸ H) := by
  refine subspaceRank_le_iff.2 fun V hV ↦ ?_
  refine LinearMap.rank_le_of_injective (H.mkQ.domRestrict V) <|
    LinearMap.injective_domRestrict_iff.2 ?_
  rw [ker_mkQ]
  exact disjoint_def.2 fun _ hvV hvH ↦ hH ⟨hvH, hV hvV⟩

/-- A set that contains a submodule `W` and meets a complement of `W` only at `0` has the rank of
`W`. -/
theorem subspaceRank_eq_rank_of_isCompl {W H : Submodule R M} (hWH : IsCompl W H)
    (hW : (W : Set M) ⊆ s) (hH : (H : Set M) ∩ s ⊆ {0}) :
    subspaceRank R s = Module.rank R W :=
  ((subspaceRank_le_rank_quotient hH).trans_eq
    (quotientEquivOfIsCompl H W hWH.symm).rank_eq).antisymm (rank_le_subspaceRank hW)

end IsCompl

section Ring

variable {R : Type u} {M : Type v} {N : Type v'} {M₁ : Type v} [Ring R] [HasRankNullity.{v} R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M₁] [Module R M₁]

/-- Under a surjective linear map `f`, the rank of the preimage of a set `t` containing `0` is
the rank of `t` plus the rank of the kernel of `f`; the modules may lie in different
universes. -/
theorem lift_subspaceRank_preimage_of_surjective {f : M →ₗ[R] N}
    (hf : Function.Surjective f) {t : Set N} (h0 : (0 : N) ∈ t) :
    lift.{v'} (subspaceRank R (f ⁻¹' t)) =
      lift.{v} (subspaceRank R t) + lift.{v'} (Module.rank R (LinearMap.ker f)) := by
  have : Nonempty {W : Submodule R N // (W : Set N) ⊆ t} := ⟨⟨⊥, by simpa using h0⟩⟩
  rw [subspaceRank_def (s := t), lift_iSup bddAbove_of_small,
    Cardinal.ciSup_add _ bddAbove_of_small]
  refine le_antisymm ?_ ?_
  · -- A submodule `V` inside `f ⁻¹' t` maps into `t`, with kernel inside `ker f`.
    rw [subspaceRank_def, lift_iSup bddAbove_of_small]
    refine ciSup_le' fun V ↦ ?_
    rw [← f.lift_rank_map_add_rank_inf_ker V.val]
    have hV : (V.val.map f : Set N) ⊆ t := by
      rw [map_coe]
      exact image_subset_iff.2 V.property
    refine le_ciSup_of_le bddAbove_of_small ⟨V.val.map f, hV⟩ ?_
    gcongr
    exact Submodule.rank_mono inf_le_right
  · -- Conversely, the preimage of a submodule `W` inside `t` has rank `rank W + rank (ker f)`.
    refine ciSup_le' fun W ↦ ?_
    rw [← top_inf_eq W.val, ← LinearMap.range_eq_top.2 hf, ← f.lift_rank_comap W.val, lift_le]
    refine rank_le_subspaceRank ?_
    rw [comap_coe]
    exact preimage_mono W.property

/-- Under a surjective linear map `f`, the rank of the preimage of a set `t` containing `0` is
the rank of `t` plus the rank of the kernel of `f`. -/
theorem subspaceRank_preimage_of_surjective {f : M →ₗ[R] M₁} (hf : Function.Surjective f)
    {t : Set M₁} (h0 : (0 : M₁) ∈ t) :
    subspaceRank R (f ⁻¹' t) = subspaceRank R t + Module.rank R (LinearMap.ker f) := by
  simpa using lift_subspaceRank_preimage_of_surjective hf h0

end Ring

section Domain

variable {R : Type u} {M : Type v} [Ring R] [IsDomain R] [AddCommGroup M] [Module R M]
  [IsTorsionFree R M] {s : Set M}

/-- In a torsion-free module over a domain, a set invariant under multiplication by every scalar
has rank `0` if and only if it is contained in `{0}`. -/
theorem subspaceRank_eq_zero_iff (hs : MulAction.IsInvariantBlock R s) :
    subspaceRank R s = 0 ↔ s ⊆ {0} := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · -- The line through `x` lies in `s`, so it is zero.
    have hspan : ((R ∙ x : Submodule R M) : Set M) ⊆ s := by
      rintro _ hy
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy
      exact hs c (smul_mem_smul_set hx)
    have hrank := rank_le_subspaceRank hspan
    rw [h, nonpos_iff_eq_zero, Submodule.rank_eq_zero, span_singleton_eq_bot] at hrank
    exact hrank
  · exact nonpos_iff_eq_zero.1 <| (subspaceRank_mono h).trans_eq (subspaceRank_singleton_zero R M)

end Domain

section DivisionRing

variable {K : Type u} {M : Type v} {N : Type v'} {M₁ : Type v} [DivisionRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup M₁] [Module K M₁]
  {s : Set M}

/-- **Top rank.** In finite dimension, a set containing `0` has rank `finrank K M` if and only if
it is the whole space. -/
theorem subspaceRank_eq_finrank_iff [FiniteDimensional K M] (h0 : (0 : M) ∈ s) :
    subspaceRank K s = finrank K M ↔ s = Set.univ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, subspaceRank_univ, finrank_eq_rank]⟩
  obtain ⟨W, hWs, hW⟩ := exists_finrank_eq_of_subspaceRank_eq h0 h
  rw [Submodule.eq_top_of_finrank_eq hW, top_coe] at hWs
  exact univ_subset_iff.1 hWs

/-- The rank of a product of two sets containing `0` is the sum of their ranks; the modules may
lie in different universes. -/
theorem subspaceRank_prod {t : Set N} (h0s : (0 : M) ∈ s) (h0t : (0 : N) ∈ t) :
    subspaceRank K (s ×ˢ t) = lift.{v'} (subspaceRank K s) + lift.{v} (subspaceRank K t) := by
  have : Nonempty {W : Submodule K M // (W : Set M) ⊆ s} := ⟨⟨⊥, by simpa using h0s⟩⟩
  have : Nonempty {W : Submodule K N // (W : Set N) ⊆ t} := ⟨⟨⊥, by simpa using h0t⟩⟩
  rw [subspaceRank_def (s := s), subspaceRank_def (s := t), lift_iSup bddAbove_of_small,
    lift_iSup bddAbove_of_small, Cardinal.ciSup_add_ciSup _ bddAbove_of_small _ bddAbove_of_small]
  refine le_antisymm ?_ ?_
  · -- A submodule `V` inside `s ×ˢ t` lies in the product of its two projections.
    refine subspaceRank_le_iff.2 fun V hV ↦ ?_
    have hs : (V.map (LinearMap.fst K M N) : Set M) ⊆ s := by
      rw [map_coe]
      exact image_subset_iff.2 fun p hp ↦ (hV hp).1
    have ht : (V.map (LinearMap.snd K M N) : Set N) ⊆ t := by
      rw [map_coe]
      exact image_subset_iff.2 fun p hp ↦ (hV hp).2
    refine le_ciSup_of_le bddAbove_of_small ⟨_, hs⟩ <| le_ciSup_of_le bddAbove_of_small ⟨_, ht⟩ ?_
    rw [← rank_prod, ← (prodEquiv _ _).rank_eq]
    exact Submodule.rank_mono ((le_prod_iff K M N).2 ⟨le_rfl, le_rfl⟩)
  · refine ciSup_le' fun W₁ ↦ ciSup_le' fun W₂ ↦ ?_
    rw [← rank_prod, ← (prodEquiv _ _).rank_eq]
    refine rank_le_subspaceRank ?_
    rw [prod_coe]
    exact prod_mono W₁.property W₂.property

/-- The rank of a product of two sets containing `0` is the sum of their ranks. -/
theorem subspaceRank_prod' {t : Set M₁} (h0s : (0 : M) ∈ s) (h0t : (0 : M₁) ∈ t) :
    subspaceRank K (s ×ˢ t) = subspaceRank K s + subspaceRank K t := by
  simpa using subspaceRank_prod h0s h0t

end DivisionRing

end TauCeti
