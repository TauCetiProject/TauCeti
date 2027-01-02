/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Rank.Finite
public import Mathlib.Order.Copy
public import Mathlib.Order.Grade
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.ModularLattice
import TauCeti.Order.Chain
import TauCeti.Order.Flag.Grade

/-!
# The lattice of flats of a matroid

The flats of a matroid `M`, ordered by inclusion, form a complete lattice `Matroid.Flat M`. Its
meet is intersection, its join is the closure of the union, its bottom is the closure of `∅`
(the set of loops `M.loops`, which is empty when `M` is loopless) and its top is the ground set
`M.E`. These flats are exactly the closed elements of the closure operator `M.subtypeClosure` on
the subsets of `M.E` (`Matroid.Flat.orderIsoCloseds`). Intersecting a flat with any subset of
the ground set gives a flat of the restriction to that subset.

A flat `G` covers a flat `F` exactly when `G` is the closure of `F` with one further element of
the ground set added (`Matroid.Flat.covBy_iff`). This is the exchange property of the closure
in lattice form, and it makes the lattice of flats upper semimodular: if `F ⊓ G ⋖ F`, then
`G ⋖ F ⊔ G`. Adding one element to a flat raises its rank by one, so covers raise the rank by
one, while a flat of finite rank has strictly smaller rank than any flat strictly containing it.
Hence, for a matroid of finite rank, the rank `(M.eRk F).toNat` is a grading of the lattice of
flats, with the bottom flat of rank `0`. Bases of two flats span their join, so the ranks of two
flats add up to the rank of their join exactly when finite bases of the two flats are disjoint
with independent union. A finite matroid has finitely many flats, its lattice is locally finite,
and its restriction to each flat is finite. A matroid with finitely many flats has finite rank.

These are the hypotheses on a lattice under which the Möbius function of the lattice alternates
in sign with the rank (Rota's sign theorem `IncidenceAlgebra.neg_one_pow_mul_mu_nonneg`), and
on which the characteristic polynomial of a matroid is expanded through the Möbius function of
its lattice of flats.

## Main definitions

* `Matroid.Flat M`: the flats of `M`, as a `SetLike` type ordered by inclusion.
* `Matroid.Flat.closure M X`: the closure of the set `X`, as a flat.
* `Matroid.Flat.gi M`: the Galois insertion of the flats into the subsets of the ground set, whose
  left adjoint is the closure.
* `Matroid.Flat.orderIsoOfEq`: equal matroids have the same lattice of flats.
* `Matroid.Flat.orderIsoCloseds M`: the flats of `M` are the closed elements of
  `M.subtypeClosure`.

## Main results

* `Matroid.IsFlat.isFlat_restrict_inter`: if `F` is a flat and `R ⊆ M.E`, then `F ∩ R` is a flat of
  `M ↾ R`.
* `Matroid.isFlat_restrict_iff_exists`: every flat of `M ↾ R` arises in this way.
* `Matroid.IsFlat.nonempty_of_ne_loops`: a flat other than the set of loops is nonempty.
* `Matroid.Flat.instCompleteLattice`: the complete lattice of flats, with `Matroid.Flat.coe_inf`,
  `Matroid.Flat.coe_sup`, `Matroid.Flat.coe_bot`, `Matroid.Flat.coe_top`,
  `Matroid.Flat.coe_sInf`, `Matroid.Flat.coe_sSup`, `Matroid.Flat.coe_iInf` and
  `Matroid.Flat.coe_iSup` describing its operations.
* `Matroid.Flat.mem_Ioo_bot_top_iff`: the flats strictly between the least and the greatest one are
  those other than `M.loops` and `M.E`.
* `Matroid.Flat.covBy_iff`: `F ⋖ G` if and only if `G` is the closure of `insert e F` for some
  `e ∈ M.E \ F`.
* `Matroid.Flat.instIsUpperModularLattice`: the lattice of flats is upper semimodular.
* `Matroid.Flat.eRk_eq_add_one_of_covBy`, `Matroid.Flat.eRk_lt_eRk_of_lt`: covers raise the rank
  by one, and strict inclusion of flats of finite rank strictly raises the rank.
* `Matroid.Flat.instGradeMinOrder`: for a matroid of finite rank, the rank grades the lattice of
  flats.
* `Matroid.Flat.instFinite`, `Matroid.Flat.instLocallyFiniteOrder`: a finite matroid has finitely
  many flats.
* `Matroid.Flat.natCard_eq_card_filter`: the flats of a matroid on a finite type can be counted
  among the finite sets.
* `Matroid.Flat.instFiniteRestrict`: the restriction of a finite matroid to a flat is finite.
* `Matroid.Flat.instRankFinite`: a matroid with finitely many flats has finite rank.
* `Matroid.Flat.closure_union_eq_sup_of_isBasis'`: bases of two flats span their join.
* `Matroid.Flat.eRk_add_eRk_eq_eRk_sup_iff`: the ranks of two flats add up to the rank of their
  join exactly when finite bases of the two are disjoint with independent union.
* `Matroid.Flat.eRk_eq_zero_iff`, `Matroid.Flat.eRk_sup_le_eRk_add_eRk`: the flat of loops is the
  only flat of rank zero, and the rank is subadditive on joins.
* `IsChain.exists_isNonloop_forall_notMem`: a flat `G ≠ ⊥` has a nonloop lying in no flat of a
  given finite chain strictly below `G`.
* `Matroid.Flat.bot_eq_top_iff`: the lattice of flats is trivial exactly in rank zero.
* `Matroid.Flat.toNat_eRk_eq_zero_iff`, `Matroid.Flat.toNat_eRk_sup_of_eRk_add_eq`: for flats
  of finite rank, the rank read as a natural number still vanishes exactly on the flat of loops,
  and the ranks read as natural numbers add up on a join whenever the extended ranks do.
* `Matroid.Flat.eRk_add_eRk_eq_and_eRk_sup_add_eRk_eq_iff`: when the outer two of three flats
  have finite rank, the condition that the ranks of the three flats add up to the rank of their
  join does not depend on the bracketing.

## References

* J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, §1.7 (the lattice of
  flats, Theorem 1.7.5) and Proposition 1.4.11 (the closure exchange property).
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, §3.3 (geometric lattices).
-/

public section

open Set

namespace Matroid

variable {α : Type*} {M : Matroid α} {X F G : Set α} {e : α}

/-- The intersection of two flats is a flat. -/
lemma IsFlat.inter (hF : M.IsFlat F) (hG : M.IsFlat G) : M.IsFlat (F ∩ G) := by
  rw [inter_eq_iInter]
  exact IsFlat.iInter fun b ↦ by cases b <;> assumption

/-- A flat other than the minimal flat, the set of loops, is nonempty. -/
lemma IsFlat.nonempty_of_ne_loops (hF : M.IsFlat F) (h : F ≠ M.loops) : F.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  rintro rfl
  exact h (Set.subset_empty_iff.1 hF.loops_subset).symm

/-- Intersecting a flat with a subset of the ground set gives a flat of the restriction. -/
lemma IsFlat.isFlat_restrict_inter {R : Set α} (hF : M.IsFlat F) (hR : R ⊆ M.E) :
    (M ↾ R).IsFlat (F ∩ R) := by
  rw [isFlat_iff_closure_eq, restrict_closure_eq _ inter_subset_right hR]
  refine (inter_subset_inter_left R ?_).antisymm
    (subset_inter (M.subset_closure _ (inter_subset_right.trans hR)) inter_subset_right)
  exact (M.closure_subset_closure inter_subset_left).trans_eq hF.closure

/-- The flats of the restriction of `M` to a subset `R` of the ground set are the intersections
of `R` with the flats of `M`. -/
lemma isFlat_restrict_iff_exists {R : Set α} (hR : R ⊆ M.E := by aesop_mat) :
    (M ↾ R).IsFlat X ↔ ∃ F, M.IsFlat F ∧ X = F ∩ R := by
  refine ⟨fun h ↦ ⟨M.closure X, M.isFlat_closure X, ?_⟩, ?_⟩
  · have hXR : X ⊆ R := h.subset_ground
    rw [← restrict_closure_eq M hXR hR, h.closure]
  · rintro ⟨F, hF, rfl⟩
    exact hF.isFlat_restrict_inter hR

/-- The flats of a matroid `M`. Ordered by inclusion, they form the lattice of flats of `M`. -/
structure Flat (M : Matroid α) where
  /-- The underlying set of a flat. -/
  carrier : Set α
  isFlat' : M.IsFlat carrier

namespace Flat

instance : SetLike M.Flat α where
  coe := carrier
  coe_injective F G h := by cases F; cases G; congr

instance instPartialOrder : PartialOrder M.Flat := .ofSetLike M.Flat

@[simp] lemma mem_carrier {F : M.Flat} : e ∈ F.carrier ↔ e ∈ (F : Set α) := (Iff.rfl)

@[simp] lemma coe_mk (X : Set α) (hX : M.IsFlat X) : ((⟨X, hX⟩ : M.Flat) : Set α) = X := rfl

@[simp] lemma mem_mk {X : Set α} (hX : M.IsFlat X) : e ∈ (⟨X, hX⟩ : M.Flat) ↔ e ∈ X := (Iff.rfl)

@[ext] lemma ext {F G : M.Flat} (h : ∀ e, e ∈ F ↔ e ∈ G) : F = G := SetLike.ext h

/-- The underlying set of a flat is a flat. -/
protected lemma isFlat (F : M.Flat) : M.IsFlat F := F.isFlat'

lemma coe_subset_ground (F : M.Flat) : (F : Set α) ⊆ M.E := F.isFlat.subset_ground

/-- Equal matroids have the same flats. -/
def orderIsoOfEq {M' : Matroid α} (h : M = M') : M.Flat ≃o M'.Flat where
  toFun F := ⟨F, h ▸ F.isFlat⟩
  invFun F := ⟨F, h ▸ F.isFlat⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := SetLike.coe_subset_coe

@[simp] lemma coe_orderIsoOfEq_apply {M' : Matroid α} (h : M = M') (F : M.Flat) :
    (orderIsoOfEq h F : Set α) = F := (rfl)

@[simp] lemma mem_orderIsoOfEq_apply {M' : Matroid α} (h : M = M') {F : M.Flat} :
    e ∈ orderIsoOfEq h F ↔ e ∈ F := (Iff.rfl)

@[simp] lemma orderIsoOfEq_symm {M' : Matroid α} (h : M = M') :
    (orderIsoOfEq h).symm = orderIsoOfEq h.symm := (rfl)

/-- The flats of `M` are the closed elements of the closure operator `M.subtypeClosure` on the
subsets of the ground set. -/
def orderIsoCloseds (M : Matroid α) : M.Flat ≃o M.subtypeClosure.Closeds where
  toFun F := ⟨⟨F, F.coe_subset_ground⟩, isClosed_iff_isFlat.2 F.isFlat⟩
  invFun F := ⟨F.val, isClosed_iff_isFlat.1 F.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := SetLike.coe_subset_coe

@[simp] lemma coe_orderIsoCloseds_apply (F : M.Flat) :
    ((orderIsoCloseds M F : Iic M.E) : Set α) = F := (rfl)

@[simp] lemma coe_orderIsoCloseds_symm_apply (F : M.subtypeClosure.Closeds) :
    ((orderIsoCloseds M).symm F : Set α) = (F : Iic M.E) := (rfl)

/-! ### The closure of a set as a flat -/

/-- The closure `M.closure X` of a set `X`, as a flat of `M`. -/
@[expose] protected def closure (M : Matroid α) (X : Set α) : M.Flat :=
  ⟨M.closure X, M.isFlat_closure X⟩

@[simp] lemma coe_closure (X : Set α) : (Flat.closure M X : Set α) = M.closure X := (rfl)

@[simp] lemma mem_closure : e ∈ Flat.closure M X ↔ e ∈ M.closure X := (Iff.rfl)

@[simp] lemma closure_coe (F : M.Flat) : Flat.closure M F = F :=
  SetLike.coe_injective F.isFlat.closure

lemma closure_mono : Monotone (Flat.closure M) := fun _ _ h ↦ M.closure_subset_closure h

lemma closure_le_of_subset {F : M.Flat} (h : X ⊆ F) : Flat.closure M X ≤ F :=
  (M.closure_subset_closure h).trans_eq F.isFlat.closure

lemma le_closure_of_subset {F : M.Flat} (h : (F : Set α) ⊆ X) : F ≤ Flat.closure M X :=
  M.subset_closure_of_subset' h F.coe_subset_ground

lemma closure_le_iff {F : M.Flat} (hX : X ⊆ M.E := by aesop_mat) :
    Flat.closure M X ≤ F ↔ X ⊆ F :=
  ⟨(M.subset_closure X).trans, closure_le_of_subset⟩

/-- The flats above the closure of a ground element are exactly the flats containing it. -/
lemma Ici_closure_singleton (he : e ∈ M.E) :
    Ici (Flat.closure M {e}) = {F : M.Flat | e ∈ F} :=
  Set.ext fun _ ↦ (Flat.closure_le_iff (singleton_subset_iff.2 he)).trans singleton_subset_iff

/-- The closure of a set is the least flat containing its part in the ground set; this is the
Galois insertion of the lattice of flats into the subsets of the ground set. -/
@[expose] def gi (M : Matroid α) :
    GaloisInsertion (fun X : Iic M.E ↦ Flat.closure M X) (fun F ↦ ⟨F, F.coe_subset_ground⟩) :=
  GaloisConnection.toGaloisInsertion (fun X _ ↦ closure_le_iff X.property)
    fun F ↦ (closure_coe F).ge

/-! ### The lattice of flats -/

/-- The meet of two flats is their intersection. -/
instance : Min M.Flat := ⟨fun F G ↦ ⟨F ∩ G, F.isFlat.inter G.isFlat⟩⟩

/-- The join of two flats is the closure of their union. -/
instance : Max M.Flat := ⟨fun F G ↦ Flat.closure M (F ∪ G)⟩

/-- The infimum of a set of flats is the intersection of the ground set with its members. -/
instance : InfSet M.Flat := ⟨fun S ↦ ⟨M.E ∩ ⋂ F ∈ S, (F : Set α), by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · simp
  have := hS.coe_sort
  rw [inter_eq_right.2 ((biInter_subset_of_mem hS.some_mem).trans hS.some.coe_subset_ground),
    biInter_eq_iInter]
  exact IsFlat.iInter fun F ↦ F.val.isFlat⟩⟩

/-- The supremum of a set of flats is the closure of the union of its members. -/
instance : SupSet M.Flat := ⟨fun S ↦ Flat.closure M (⋃ F ∈ S, (F : Set α))⟩

/-- The top flat is the ground set. -/
instance : Top M.Flat := ⟨⟨M.E, M.ground_isFlat⟩⟩

/-- The bottom flat is the closure of the empty set, that is, the set of loops. -/
instance : Bot M.Flat := ⟨Flat.closure M ∅⟩

@[simp] lemma coe_inf (F G : M.Flat) : ((F ⊓ G : M.Flat) : Set α) = (F : Set α) ∩ G := (rfl)

@[simp] lemma coe_sup (F G : M.Flat) : ((F ⊔ G : M.Flat) : Set α) = M.closure (F ∪ G) := (rfl)

@[simp] lemma coe_sInf (S : Set M.Flat) :
    ((sInf S : M.Flat) : Set α) = M.E ∩ ⋂ F ∈ S, (F : Set α) := (rfl)

@[simp] lemma coe_sSup (S : Set M.Flat) :
    ((sSup S : M.Flat) : Set α) = M.closure (⋃ F ∈ S, (F : Set α)) := (rfl)

@[simp] lemma coe_top : ((⊤ : M.Flat) : Set α) = M.E := (rfl)

@[simp] lemma coe_bot : ((⊥ : M.Flat) : Set α) = M.loops := (rfl)

lemma bot_eq_closure_empty : (⊥ : M.Flat) = Flat.closure M ∅ := (rfl)

@[simp] lemma mem_inf {F G : M.Flat} : e ∈ F ⊓ G ↔ e ∈ F ∧ e ∈ G := (Iff.rfl)

@[simp] lemma mem_sup {F G : M.Flat} : e ∈ F ⊔ G ↔ e ∈ M.closure (F ∪ G) := (Iff.rfl)

@[simp] lemma mem_sInf {S : Set M.Flat} : e ∈ sInf S ↔ e ∈ M.E ∧ ∀ F ∈ S, e ∈ F := by
  simp [← SetLike.mem_coe]

@[simp] lemma mem_sSup {S : Set M.Flat} : e ∈ sSup S ↔ e ∈ M.closure (⋃ F ∈ S, (F : Set α)) :=
  (Iff.rfl)

@[simp] lemma mem_top : e ∈ (⊤ : M.Flat) ↔ e ∈ M.E := (Iff.rfl)

@[simp] lemma mem_bot : e ∈ (⊥ : M.Flat) ↔ e ∈ M.loops := (Iff.rfl)

/-- A sum over the flats containing an element `i` of the ground set splits off the top flat. -/
lemma finsum_mem_eq_add_finsum_mem_ne_top [Finite M.Flat] {N : Type*}
    [AddCommMonoid N] {i : α} (hi : i ∈ M.E) (f : M.Flat → N) :
    ∑ᶠ F ∈ {F : M.Flat | i ∈ F}, f F = f ⊤ + ∑ᶠ F ∈ {F : M.Flat | i ∈ F ∧ F ≠ ⊤}, f F := by
  have h : (⊤ : M.Flat) ∈ {F : M.Flat | i ∈ F} := mem_top.2 hi
  rw [← finsum_mem_add_sdiff (singleton_subset_iff.2 h) (toFinite _), finsum_mem_singleton]
  simp only [mem_sdiff, mem_ofPred_eq, mem_singleton_iff]

/-- The flats of a matroid form a complete lattice under inclusion. It is lifted along the Galois
insertion `Matroid.Flat.gi`, and copied so that its operations are the ones described above. -/
instance instCompleteLattice : CompleteLattice M.Flat :=
  (gi M).liftCompleteLattice.copy (· ≤ ·) rfl ⊤
    (SetLike.coe_injective M.closure_ground.symm) ⊥ rfl (· ⊔ ·) rfl
    (· ⊓ ·) (funext₂ fun F G ↦ SetLike.coe_injective (F.isFlat.inter G.isFlat).closure.symm)
    sSup (funext fun S ↦ IsLUB.unique
      ⟨fun _ hF ↦ le_closure_of_subset (subset_biUnion_of_mem hF),
        fun _ hG ↦ closure_le_of_subset (iUnion₂_subset hG)⟩
      (@isLUB_sSup _ (gi M).liftCompleteLattice.toCompleteSemilatticeSup S))
    sInf (funext fun S ↦ IsGLB.unique
      ⟨fun _ hF ↦ inter_subset_right.trans (biInter_subset_of_mem hF),
        fun G hG ↦ subset_inter G.coe_subset_ground (subset_iInter₂ hG)⟩
      (@isGLB_sInf _ (gi M).liftCompleteLattice.toCompleteSemilatticeInf S))

@[simp] lemma coe_iSup {ι : Sort*} (F : ι → M.Flat) :
    ((⨆ i, F i : M.Flat) : Set α) = M.closure (⋃ i, (F i : Set α)) := by
  rw [iSup, coe_sSup, biUnion_range]

@[simp] lemma coe_iInf {ι : Sort*} (F : ι → M.Flat) :
    ((⨅ i, F i : M.Flat) : Set α) = M.E ∩ ⋂ i, (F i : Set α) := by
  rw [iInf, coe_sInf, biInter_range]

@[simp] lemma mem_iSup {ι : Sort*} {F : ι → M.Flat} :
    e ∈ ⨆ i, F i ↔ e ∈ M.closure (⋃ i, (F i : Set α)) := by
  rw [← SetLike.mem_coe, coe_iSup]

@[simp] lemma mem_iInf {ι : Sort*} {F : ι → M.Flat} : e ∈ ⨅ i, F i ↔ e ∈ M.E ∧ ∀ i, e ∈ F i := by
  simp [← SetLike.mem_coe]

/-! ### Covers -/

/-- For `e ∈ M.E \ F`, the closure of `insert e F` covers the flat `F`. -/
lemma covBy_closure_insert (F : M.Flat) (he : e ∈ M.E \ F) :
    F ⋖ Flat.closure M (insert e F) := by
  have heF : e ∈ Flat.closure M (insert e F) := M.mem_closure_of_mem' (mem_insert e _) he.1
  refine ⟨lt_iff_le_and_exists_mem_notMem.2
    ⟨le_closure_of_subset (subset_insert e _), e, heF, he.2⟩, fun G hFG hG ↦ ?_⟩
  obtain ⟨f, hfG, hfF⟩ := exists_mem_notMem_of_lt hFG
  -- `f` lies in the closure of `insert e F` but not in that of `F`, so `e` lies in the
  -- closure of `insert f F`, which is contained in `G`.
  have hf : f ∈ M.closure (insert e F) \ M.closure F := by
    rw [F.isFlat.closure]
    exact ⟨hG.le hfG, hfF⟩
  have heG : e ∈ G := closure_le_of_subset (insert_subset hfG hFG.le) (closure_exchange hf).1
  exact hG.not_ge (closure_le_of_subset (insert_subset heG hFG.le))

/-- A flat `G` covers a flat `F` exactly when `G` is the closure of `F` together with one element
of the ground set outside `F`. -/
lemma covBy_iff {F G : M.Flat} : F ⋖ G ↔ ∃ e ∈ M.E \ F, Flat.closure M (insert e F) = G := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨e, heG, heF⟩ := exists_mem_notMem_of_lt h.lt
    have he : e ∈ M.E \ F := ⟨G.coe_subset_ground heG, heF⟩
    refine ⟨e, he, ?_⟩
    exact (h.eq_or_eq (covBy_closure_insert F he).le
      (closure_le_of_subset (insert_subset heG h.le))).resolve_left
        (covBy_closure_insert F he).lt.ne'
  · rintro ⟨e, he, rfl⟩
    exact covBy_closure_insert F he

/-- The lattice of flats of a matroid is upper semimodular: if `F ⊓ G ⋖ F`, then `G ⋖ F ⊔ G`. -/
instance instIsUpperModularLattice : IsUpperModularLattice M.Flat where
  covBy_sup_of_inf_covBy {F G} h := by
    obtain ⟨e, he, hFG⟩ := covBy_iff.1 h
    have heF : e ∈ F := hFG ▸ M.mem_closure_of_mem' (mem_insert e _) he.1
    have heG : e ∉ G := fun heG ↦ he.2 ⟨heF, heG⟩
    -- Both `F ⊔ G` and the closure of `insert e G` are the least flat containing `G` and `e`.
    convert covBy_closure_insert G ⟨he.1, heG⟩ using 1
    refine le_antisymm (sup_le ?_ (le_closure_of_subset (subset_insert e _)))
      (closure_le_of_subset (insert_subset (le_sup_left (a := F) heF)
        (SetLike.coe_subset_coe.2 le_sup_right)))
    rw [← hFG]
    exact closure_mono (insert_subset_insert inter_subset_right)

/-! ### Rank -/

/-- If `G` covers `F` in the lattice of flats, then the rank of `G` is one more than that
of `F`. -/
lemma eRk_eq_add_one_of_covBy {F G : M.Flat} (h : F ⋖ G) : M.eRk G = M.eRk F + 1 := by
  obtain ⟨e, he, rfl⟩ := covBy_iff.1 h
  rw [coe_closure, eRk_closure_eq, eRk_insert_eq_add_one]
  rwa [F.isFlat.closure]

/-- A flat of finite rank has strictly smaller rank than any flat strictly containing it. -/
lemma eRk_lt_eRk_of_lt {F G : M.Flat} (h : F < G) (hF : M.IsRkFinite F) :
    M.eRk F < M.eRk G := by
  refine (M.eRk_mono (SetLike.coe_subset_coe.2 h.le)).lt_of_not_ge fun hle ↦ h.ne ?_
  have := hF.closure_eq_closure_of_subset_of_eRk_ge_eRk (SetLike.coe_subset_coe.2 h.le) hle
  rwa [F.isFlat.closure, G.isFlat.closure, SetLike.coe_set_eq] at this

/-- A flat of finite rank is covered by another flat exactly when it is contained in it and the
rank goes up by one. -/
lemma covBy_iff_le_and_eRk_eq {F G : M.Flat} (hF : M.IsRkFinite F) :
    F ⋖ G ↔ F ≤ G ∧ M.eRk G = M.eRk F + 1 := by
  refine ⟨fun h ↦ ⟨h.le, eRk_eq_add_one_of_covBy h⟩, fun ⟨hle, h⟩ ↦ ⟨hle.lt_of_ne ?_, ?_⟩⟩
  · rintro rfl
    exact lt_irrefl _ ((ENat.add_one_le_iff hF.eRk_lt_top.ne).mp h.symm.le)
  · intro H hFH hHG
    have hG : M.IsRkFinite G := by
      rw [← eRk_lt_top_iff, h]
      exact ENat.add_lt_top.mpr ⟨hF.eRk_lt_top, ENat.one_lt_top⟩
    exact (Order.add_one_le_of_lt (eRk_lt_eRk_of_lt hFH hF)).not_gt
      (h ▸ eRk_lt_eRk_of_lt hHG (hG.subset (SetLike.coe_subset_coe.2 hHG.le)))

/-- The bottom flat, the flat of loops, is the only flat of rank zero. -/
@[simp]
lemma eRk_eq_zero_iff {F : M.Flat} : M.eRk F = 0 ↔ F = ⊥ := by
  rw [M.eRk_eq_zero_iff F.coe_subset_ground, ← coe_bot, SetLike.coe_subset_coe, le_bot_iff]

/-- The flat of loops is the whole ground set exactly when the matroid has rank zero. -/
lemma bot_eq_top_iff : (⊥ : M.Flat) = ⊤ ↔ M.eRank = 0 := by
  rw [eq_comm, ← eRk_eq_zero_iff, coe_top, eRk_ground]

/-- The rank of the join of two flats is at most the sum of their ranks. -/
lemma eRk_sup_le_eRk_add_eRk (F G : M.Flat) : M.eRk (F ⊔ G : M.Flat) ≤ M.eRk F + M.eRk G := by
  rw [coe_sup, eRk_closure_eq]
  exact M.eRk_union_le_eRk_add_eRk _ _

/-- A flat of finite rank has rank zero, read as a natural number, exactly when it is the flat of
loops. -/
lemma toNat_eRk_eq_zero_iff {F : M.Flat} (hF : M.IsRkFinite F) :
    (M.eRk F).toNat = 0 ↔ F = ⊥ := by
  rw [ENat.toNat_eq_zero, eRk_eq_zero_iff, or_iff_left (eRk_ne_top_iff.2 hF)]

/-- When the ranks of two flats of finite rank add up to the rank of their join, so do their ranks
read as natural numbers. -/
lemma toNat_eRk_sup_of_eRk_add_eq {F G : M.Flat} (hF : M.IsRkFinite F) (hG : M.IsRkFinite G)
    (h : M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat)) :
    (M.eRk (F ⊔ G : M.Flat)).toNat = (M.eRk F).toNat + (M.eRk G).toNat := by
  rw [← h, ENat.toNat_add (eRk_ne_top_iff.2 hF) (eRk_ne_top_iff.2 hG)]

/-- If `F` and `K` have finite rank, the ranks of `F`, `G` and `K` add up to the rank of their
join, first joining `F` and `G` and then `K`, exactly when they do so first joining `G` and `K`
and then `F`. If `G` has finite rank too, both conditions say that the three ranks add up to the
rank of `F ⊔ G ⊔ K`; otherwise both hold, every rank involving `G` being infinite. -/
lemma eRk_add_eRk_eq_and_eRk_sup_add_eRk_eq_iff {F G K : M.Flat} (hF : M.IsRkFinite F)
    (hK : M.IsRkFinite K) :
    (M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat) ∧
      M.eRk (F ⊔ G : M.Flat) + M.eRk K = M.eRk (F ⊔ G ⊔ K : M.Flat)) ↔
    (M.eRk G + M.eRk K = M.eRk (G ⊔ K : M.Flat) ∧
      M.eRk F + M.eRk (G ⊔ K : M.Flat) = M.eRk (F ⊔ (G ⊔ K) : M.Flat)) := by
  have h₁ := eRk_sup_le_eRk_add_eRk F G
  have h₂ := eRk_sup_le_eRk_add_eRk (F ⊔ G) K
  have h₃ := eRk_sup_le_eRk_add_eRk G K
  have h₄ := eRk_sup_le_eRk_add_eRk F (G ⊔ K)
  rw [sup_assoc] at h₂ ⊢
  -- Both conditions say that the three ranks add up to at most the rank of the join: the
  -- reverse inequalities are subadditivity, and the finite outer ranks cancel.
  have tF := eRk_ne_top_iff.2 hF
  have tK := eRk_ne_top_iff.2 hK
  refine (?_ : _ ↔ M.eRk F + M.eRk G + M.eRk K ≤ M.eRk (F ⊔ (G ⊔ K) : M.Flat)).trans
    (Iff.symm ?_)
  · refine ⟨fun ⟨h, h'⟩ ↦ by rw [h, h'], fun h ↦ ?_⟩
    have hd := le_antisymm h₁ ((ENat.add_le_add_iff_right tK).1 (h.trans h₂))
    exact ⟨hd.symm, le_antisymm (by rwa [hd]) h₂⟩
  · refine ⟨fun ⟨h, h'⟩ ↦ by rw [add_assoc, h, h'], fun h ↦ ?_⟩
    rw [add_assoc] at h
    have he := le_antisymm h₃ ((ENat.add_le_add_iff_left tF).1 (h.trans h₄))
    exact ⟨he.symm, le_antisymm (by rwa [he]) h₄⟩

/-- Bases of two flats together span the join of the flats. -/
lemma closure_union_eq_sup_of_isBasis' {F G : M.Flat} {I J : Set α} (hI : M.IsBasis' I F)
    (hJ : M.IsBasis' J G) : M.closure (I ∪ J) = (F ⊔ G : M.Flat) := by
  rw [coe_sup, ← closure_union_congr_left hI.closure_eq_closure,
    ← closure_union_congr_right hJ.closure_eq_closure]

/-- For finite bases `I` and `J` of flats `F` and `G`, the ranks of `F` and `G` add up to the
rank of `F ⊔ G` exactly when `I` and `J` are disjoint with independent union. -/
lemma eRk_add_eRk_eq_eRk_sup_iff [DecidableEq α] {F G : M.Flat} {I J : Finset α}
    (hI : M.IsBasis' ↑I ↑F) (hJ : M.IsBasis' ↑J ↑G) :
    M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat) ↔ Disjoint I J ∧ M.Indep ↑(I ∪ J) := by
  rw [← hI.encard_eq_eRk, ← hJ.encard_eq_eRk, ← closure_union_eq_sup_of_isBasis' hI hJ,
    eRk_closure_eq, ← Finset.coe_union, indep_iff_eRk_eq_encard_of_finite (Finset.finite_toSet _),
    Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  have hle := M.eRk_le_encard ↑(I ∪ J)
  simp only [encard_coe_eq_coe_finsetCard] at hle ⊢
  generalize M.eRk ↑(I ∪ J) = r at hle ⊢
  lift r to ℕ using ne_top_of_le_ne_top (by simp) hle
  have := Finset.card_union_add_card_inter I J
  norm_cast at hle ⊢
  omega

/-- For a matroid of finite rank, the rank `(M.eRk F).toNat` grades the lattice of flats, and the
bottom flat has rank `0`. -/
noncomputable instance instGradeMinOrder [M.RankFinite] : GradeMinOrder ℕ M.Flat where
  grade F := (M.eRk F).toNat
  grade_strictMono F G h := by
    have hlt := eRk_lt_eRk_of_lt h (M.isRkFinite_set _)
    rwa [← ENat.natCast_toNat (eRk_ne_top_iff.2 (M.isRkFinite_set (F : Set α))),
      ← ENat.natCast_toNat (eRk_ne_top_iff.2 (M.isRkFinite_set (G : Set α))), Nat.cast_lt] at hlt
  covBy_grade F G h := by
    rw [eRk_eq_add_one_of_covBy h, ENat.toNat_add (M.isRkFinite_set _).eRk_lt_top.ne
      ENat.one_ne_top, ENat.toNat_one]
    exact Order.covBy_add_one _
  isMin_grade F hF := by
    rw [hF.eq_bot]
    simp [isMin_iff_eq_bot]

@[simp] lemma grade_eq_toNat_eRk [M.RankFinite] (F : M.Flat) : grade ℕ F = (M.eRk F).toNat :=
  (rfl)

/-- For a matroid of finite rank, the grade of a flat, cast to `ℕ∞`, is its rank. -/
lemma natCast_grade [M.RankFinite] (F : M.Flat) : (grade ℕ F : ℕ∞) = M.eRk F := by
  rw [grade_eq_toNat_eRk, ENat.natCast_toNat (M.isRkFinite_set _).eRk_lt_top.ne]

/-- For a matroid of finite rank, the rank of the matroid is the grade of the top flat. -/
lemma eRank_eq_grade_top [M.RankFinite] : M.eRank = grade ℕ (⊤ : M.Flat) := by
  rw [natCast_grade, coe_top, eRk_ground]

/-- In a finite-rank matroid, distinct flats in a chain have distinct ranks. -/
lemma _root_.IsChain.injOn_toNat_eRk [M.RankFinite] {C : Set (Set α)}
    (hC : IsChain (· ⊆ ·) C) (hflat : ∀ F ∈ C, M.IsFlat F) :
    InjOn (fun F ↦ (M.eRk F).toNat) C := by
  refine hC.injOn_of_strictMonoOn ?_
  intro F hF G hG hFG
  have hlt : (⟨F, hflat F hF⟩ : M.Flat) < ⟨G, hflat G hG⟩ :=
    SetLike.coe_ssubset_coe.mp hFG
  simpa only [grade_eq_toNat_eRk, coe_mk] using grade_strictMono (𝕆 := ℕ) hlt

/-- In a finite-rank matroid, let `B` be a flat below every member of a chain of flats.
Each rank from the rank of `B` up to but excluding the full rank occurs on a proper flat
containing `B` and comparable with every member of the chain.
In infinite rank, no `k` satisfies the interval condition since `M.eRank.toNat = 0`. -/
lemma _root_.IsChain.exists_isFlat_toNat_eRk_eq {C : Set (Set α)}
    (hC : IsChain (· ⊆ ·) C) (hflat : ∀ F ∈ C, M.IsFlat F) (B : M.Flat)
    (hB : ∀ F ∈ C, (B : Set α) ⊆ F) {k : ℕ} (hk : k ∈ Ico (M.eRk B).toNat M.eRank.toNat) :
    ∃ F : Set α, M.IsFlat F ∧ F ⊂ M.E ∧ (B : Set α) ⊆ F ∧ (M.eRk F).toNat = k ∧
      ∀ G ∈ C, F ⊆ G ∨ G ⊆ F := by
  have : M.RankFinite := M.eRank_ne_top_iff.mp fun he ↦ by
    simpa [he] using hk.2
  let D := (SetLike.coe : M.Flat → Set α) ⁻¹' C
  have hD : IsChain (· ≤ ·) D :=
    hC.preimage _ _ _ SetLike.coe_injective fun _ _ ↦ SetLike.coe_subset_coe.mp
  have hchain : IsChain (· ≤ ·) (insert B D) :=
    hD.insert fun F hF _ ↦ .inl (SetLike.coe_subset_coe.mp (hB F hF))
  obtain ⟨L, hL⟩ := hchain.exists_subset_flag
  have hBL : B ∈ L := hL (mem_insert ..)
  have hlo : grade ℕ B ≤ k := by simpa only [grade_eq_toNat_eRk] using hk.1
  have hhi : k < grade ℕ (⊤ : M.Flat) := by
    simpa only [grade_eq_toNat_eRk, coe_top, eRk_ground] using hk.2
  obtain ⟨F, hF, hr⟩ := L.exists_mem_grade_eq hBL L.top_mem hlo hhi.le
  have hBF := L.chain_le.le_of_not_gt hF hBL fun hlt ↦
    (hlo.trans_eq hr.symm).not_gt (grade_strictMono hlt)
  have hFE : F < ⊤ := lt_top_iff_ne_top.mpr fun he ↦ hhi.ne (hr.symm.trans (congrArg _ he))
  refine ⟨F, F.isFlat, ?_, SetLike.coe_subset_coe.mpr hBF, (grade_eq_toNat_eRk F).symm.trans hr, ?_⟩
  · simpa only [coe_top] using SetLike.coe_ssubset_coe.mpr hFE
  intro G hG
  have hGL : (⟨G, hflat G hG⟩ : M.Flat) ∈ L := hL (mem_insert_of_mem _ hG)
  exact (L.le_or_le hF hGL).imp SetLike.coe_subset_coe.mpr SetLike.coe_subset_coe.mpr

/-! ### Finiteness -/

/-- Restricting a finite matroid to a flat gives a finite matroid on the same ambient type. -/
instance instFiniteRestrict [M.Finite] (F : M.Flat) : (M ↾ (F : Set α)).Finite :=
  (M.restrict_isRestriction F F.coe_subset_ground).finite

/-- A finite matroid has finitely many flats. -/
instance instFinite [M.Finite] : Finite M.Flat :=
  have : Finite {X : Set α | X ⊆ M.E} := M.ground_finite.finite_subsets.to_subtype
  Finite.of_injective (fun F : M.Flat ↦ (⟨F, F.coe_subset_ground⟩ : {X : Set α | X ⊆ M.E}))
    fun _ _ h ↦ SetLike.coe_injective (congrArg Subtype.val h)

/-- If the flats of a matroid on a finite type are the sets satisfying a decidable condition, then
they can be counted among the finite sets. -/
lemma natCard_eq_card_filter [Fintype α] (q : Finset α → Prop) [DecidablePred q]
    (h : ∀ F : Finset α, M.IsFlat F ↔ q F) : Nat.card M.Flat = (Finset.univ.filter q).card := by
  classical
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun F := ⟨(F : Set α).toFinset, (h _).1 (by simpa using F.isFlat)⟩
      invFun F := ⟨F.val, (h _).2 F.property⟩
      left_inv F := SetLike.coe_injective (by simp)
      right_inv F := Subtype.ext (by simp) }

/-- A matroid with finitely many flats has finite rank: distinct finite subsets of a base have
distinct closures. -/
instance instRankFinite [Finite M.Flat] : M.RankFinite := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  refine hB.rankFinite_of_finite (Set.not_infinite.1 fun hinf ↦ ?_)
  have := hinf.to_subtype
  -- A subset of the independent set `B` is the trace on `B` of its closure.
  have := Finite.of_injective (fun s : Finset B ↦ Flat.closure M (Subtype.val '' (s : Set B)))
    fun s t hst ↦ Finset.coe_injective <| Subtype.val_injective.image_injective <| by
      have hcl := congrArg SetLike.coe hst
      simp only [coe_closure] at hcl
      rw [← hB.indep.closure_inter_eq_self_of_subset (Subtype.coe_image_subset B ↑s), hcl,
        hB.indep.closure_inter_eq_self_of_subset (Subtype.coe_image_subset B ↑t)]
  exact not_finite (Finset B)

/-- The lattice of flats of a finite matroid is locally finite. -/
noncomputable instance instLocallyFiniteOrder [M.Finite] : LocallyFiniteOrder M.Flat :=
  .ofFiniteIcc fun _ _ ↦ Set.toFinite _

/-- For a finite chain `C` of flats and a flat `G ≠ ⊥`, some nonloop of `G` lies in no flat of `C`
strictly below `G`. -/
theorem _root_.IsChain.exists_isNonloop_forall_notMem {C : Finset M.Flat}
    (hC : IsChain (· ≤ ·) (C : Set M.Flat)) {G : M.Flat} (hG : G ≠ ⊥) :
    ∃ i ∈ G, M.IsNonloop i ∧ ∀ F ∈ C, F < G → i ∉ F := by
  -- Take an element of `G` outside the supremum of the flats of `C` below `G`, which contains the
  -- loops and is either `⊥` or the largest of these flats.
  have hgG : sSup {F ∈ (C : Set M.Flat) | F < G} < G := by
    rcases (hC.mono (Set.sep_subset _ _)).sSup_eq_bot_or_mem (C.finite_toSet.sep (· < G)) with
      h | h
    · rw [h]
      exact bot_lt_iff_ne_bot.2 hG
    · exact h.2
  obtain ⟨i, hiG, hig⟩ := exists_mem_notMem_of_lt hgG
  refine ⟨i, hiG, isNonloop_of_not_isLoop (G.coe_subset_ground hiG) fun hi ↦
    hig ((bot_le : ⊥ ≤ sSup {F ∈ (C : Set M.Flat) | F < G}) (mem_bot.2 hi)),
    fun F hF hFG hiF ↦ hig (le_sSup (show F ∈ {F ∈ (C : Set M.Flat) | F < G} from ⟨hF, hFG⟩) hiF)⟩

/-- A flat lies strictly between the least and the greatest flat exactly when its underlying set is
neither the set of loops nor the ground set. -/
lemma mem_Ioo_bot_top_iff [LocallyFiniteOrder M.Flat] {F : M.Flat} :
    F ∈ Finset.Ioo (⊥ : M.Flat) ⊤ ↔ (F : Set α) ≠ M.loops ∧ (F : Set α) ≠ M.E := by
  simp only [Finset.mem_Ioo, bot_lt_iff_ne_bot, lt_top_iff_ne_top, ← coe_bot, ← coe_top, ne_eq,
    SetLike.coe_set_eq]

end Flat

end Matroid
