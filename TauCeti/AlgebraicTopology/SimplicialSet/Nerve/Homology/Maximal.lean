/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Additivity
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Vanishing
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Homotopy

/-!
# Attaching maximal elements to a partially ordered set

Let `M` be a set of maximal elements of a partially ordered set `P`. A chain of `P` that meets `M`
does so in exactly one element `m`, its greatest one, and is then a chain of `P≤m`. Hence the
order complex of `P` is obtained from that of `P ∖ M` by attaching, for every `m ∈ M`, the cone
`P≤m` along its base `P<m`, and

`Hₙ(P, P ∖ M) ≅ ⨁_(m ∈ M) Hₙ(P≤m, P<m)`.

The cones `P≤m` have the homology of a point. So if `P ∖ M` has the homology of a point in degree
`n`, then `P` does as soon as every `P<m` has it in degrees `n` and `n - 1`.

## Main declarations

* `CategoryTheory.nerve.embeddingPair`: the pair of nerves of an order embedding.
* `CategoryTheory.nerve.isColimitHomologyCofanOfIsMax`: the displayed decomposition.
* `CategoryTheory.nerve.isIso_homologyMap_terminal_of_isMax`: the criterion for `P` to have the
  homology of a point.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math.
  28 (1978), Section 7 and Theorem 9.1, where posets are filtered by attaching such cones.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial

universe u v' u'

namespace CategoryTheory.nerve

/-- The pair of simplicial sets given by the nerve of an order embedding. -/
abbrev embeddingPair {P Q : Type u} [Preorder P] [Preorder Q] (f : P ↪o Q) : SSetPair.{u} :=
  .of (nerveMap f.monotone.functor)

variable {P : Type u} [PartialOrder P] {M : Set P} (hM : ∀ m ∈ M, IsMax m)

/-- The pair of nerves of the elements below `m` and strictly below `m`. -/
abbrev iicPair (m : P) : SSetPair.{u} :=
  embeddingPair (Subtype.orderEmbedding fun _ h ↦ h.le : Set.Iio m ↪o Set.Iic m)

/-- The pair of nerves of a partially ordered set `P` and of the complement of a subset `M`. -/
abbrev complPair (M : Set P) : SSetPair.{u} :=
  embeddingPair (OrderEmbedding.subtype fun x ↦ x ∉ M)

/-- The inclusion of the elements below a maximal element `m ∈ M`, as a map of pairs from
`(P≤m, P<m)` to `(P, P ∖ M)`. -/
def iicPairMap (m : M) : iicPair m.val ⟶ complPair M :=
  SSetPair.homMk
    (nerveMap (Subtype.orderEmbedding fun _ h hx ↦ (hM _ hx).not_lt h :
      Set.Iio m.val ↪o {x // x ∉ M}).monotone.functor)
    (nerveMap (OrderEmbedding.subtype fun x ↦ x ≤ m.val).monotone.functor) rfl

@[simp]
lemma iicPairMap_left (m : M) : (iicPairMap hM m).left =
    nerveMap (Subtype.orderEmbedding fun _ h hx ↦ (hM _ hx).not_lt h :
      Set.Iio m.val ↪o {x // x ∉ M}).monotone.functor := (rfl)

@[simp]
lemma iicPairMap_right (m : M) : (iicPairMap hM m).right =
    nerveMap (OrderEmbedding.subtype fun x ↦ x ≤ m.val).monotone.functor := (rfl)

/-- The inclusion of `P≤m` into `P` leaves the elements of a chain unchanged. -/
private lemma iicPairMap_right_app_obj (m : M) {n : ℕ} (s : (nerve (Set.Iic m.val)) _⦋n⦌)
    (i : Fin (n + 1)) : ((iicPairMap hM m).right.app (op ⦋n⦌) s).obj i = (s.obj i).val :=
  nerveMap_app_obj (OrderEmbedding.subtype fun x ↦ x ≤ m.val).monotone.functor s i

/-- A chain of `P≤m` is not a chain of `P<m` exactly when it contains `m`. -/
private lemma notMem_range_iicPair_iff (m : P) {n : ℕ} (s : (nerve (Set.Iic m)) _⦋n⦌) :
    s ∉ Set.range ((iicPair m).hom.app (op ⦋n⦌)) ↔ ∃ i : Fin (n + 1), (s.obj i).val = m := by
  refine (mem_range_nerveMap_app_iff _ s).not.trans ?_
  rw [not_forall]
  refine exists_congr fun i ↦ ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    exact h ⟨⟨(s.obj i).val, lt_of_le_of_ne (s.obj i).property hne⟩, rfl⟩
  · rintro h ⟨x, hx⟩
    exact x.property.ne ((congrArg Subtype.val hx).trans h)

/-- A chain of `P` is not a chain of `P ∖ M` exactly when it meets `M`. -/
private lemma notMem_range_complPair_iff {n : ℕ} (s : (nerve P) _⦋n⦌) :
    s ∉ Set.range ((complPair M).hom.app (op ⦋n⦌)) ↔ ∃ i : Fin (n + 1), s.obj i ∈ M := by
  refine (mem_range_nerveMap_app_iff _ s).not.trans ?_
  simp

/-- The chains of `P` that meet `M` are the chains of the `P≤m` that contain `m`, for `m ∈ M`. -/
private def relativeSimplexEquiv (n : ℕ) :
    (Σ m : M, (iicPair m.val).RelativeSimplex n) ≃ (complPair M).RelativeSimplex n :=
  .ofBijective (fun p ↦ ⟨(iicPairMap hM p.1).right.app (op ⦋n⦌) p.2.val, by
      obtain ⟨i, hi⟩ := (notMem_range_iicPair_iff _ _).1 p.2.property
      exact (notMem_range_complPair_iff _).2 ⟨i, Set.mem_of_eq_of_mem hi p.1.property⟩⟩) <| by
    constructor
    · rintro ⟨m, s, hs⟩ ⟨m', s', hs'⟩ h
      obtain ⟨i, hi⟩ := (notMem_range_iicPair_iff _ _).1 hs
      obtain ⟨i', hi'⟩ := (notMem_range_iicPair_iff _ _).1 hs'
      have h (j : Fin (n + 1)) : (s.obj j).val = (s'.obj j).val :=
        (iicPairMap_right_app_obj hM m s j).symm.trans <|
          (Functor.congr_obj (congrArg Subtype.val h) j).trans (iicPairMap_right_app_obj hM m' s' j)
      obtain rfl : m = m' := Subtype.ext <| le_antisymm
        ((hi.symm.trans (h i)).trans_le (s'.obj i).property)
        ((hi'.symm.trans (h i').symm).trans_le (s.obj i').property)
      obtain rfl : s = s' := nerve.ext_of_isThin (funext fun j ↦ Subtype.ext (h j))
      rfl
    · rintro ⟨s, hs⟩
      obtain ⟨i, hi⟩ := (notMem_range_complPair_iff _).1 hs
      obtain ⟨t, ht⟩ := (mem_range_nerveMap_app_iff (OrderEmbedding.subtype (· ≤ s.obj i)) s).2
        fun j ↦ ⟨⟨s.obj j, obj_le_of_isMax s (hM _ hi) j⟩, rfl⟩
      exact ⟨⟨⟨s.obj i, hi⟩, t, (notMem_range_iicPair_iff _ _).2
        ⟨i, (iicPairMap_right_app_obj hM ⟨_, hi⟩ t i).symm.trans (Functor.congr_obj ht i)⟩⟩,
        Subtype.ext ht⟩

private lemma coe_relativeSimplexEquiv (n : ℕ) (p : Σ m : M, (iicPair m.val).RelativeSimplex n) :
    (relativeSimplexEquiv hM n p).val = (iicPairMap hM p.1).right.app (op ⦋n⦌) p.2.val := rfl

variable {A : Type u'} [Category.{v'} A] [HasCoproducts.{u} A] [Abelian A] [AB4OfSize.{u} A] (R : A)

/-- **The homology of a partially ordered set relative to the complement of a set of maximal
elements.** If `M` consists of maximal elements of `P`, then `Hₙ(P, P ∖ M)` is the coproduct over
`m ∈ M` of the groups `Hₙ(P≤m, P<m)`. -/
def isColimitHomologyCofanOfIsMax (n : ℕ) :
    IsColimit (Cofan.mk ((complPair M).homology R n)
      fun m : M ↦ SSetPair.homologyMap (iicPairMap hM m) R n) :=
  SSetPair.isColimitHomologyCofan (iicPairMap hM) R (relativeSimplexEquiv hM)
    (coe_relativeSimplexEquiv hM) n

include hM in
/-- Let `M` be a set of maximal elements of a partially ordered set `P` such that `P ∖ M` has the
homology of a point in degree `n`. If for every `m ∈ M` the map from `P<m` to a point is an
epimorphism on homology in degree `n` and a monomorphism in degree `n - 1`, then `P` has the
homology of a point in degree `n`. -/
theorem isIso_homologyMap_terminal_of_isMax {n : ℕ}
    (hcompl : IsIso (SSet.homologyMap (terminal.from (nerve {x // x ∉ M})) R n))
    (hepi : ∀ m ∈ M, Epi (SSet.homologyMap (terminal.from (nerve (Set.Iio m))) R n))
    (hmono : ∀ m ∈ M, ∀ k, k + 1 = n →
      Mono (SSet.homologyMap (terminal.from (nerve (Set.Iio m))) R k)) :
    IsIso (SSet.homologyMap (terminal.from (nerve P)) R n) :=
  (complPair M).isIso_homologyMap_terminal_right R hcompl <|
    SSetPair.isZero_homology_of_relativeSimplex_equiv (iicPairMap hM) R (relativeSimplexEquiv hM)
      (coe_relativeSimplexEquiv hM) fun m ↦ (iicPair m.val).isZero_homology_of_terminal R
        ((isTerminalTop (α := Set.Iic m.val)).isIso_homologyMap_terminal_nerve R n)
        (hepi m m.property) (hmono m m.property)

end CategoryTheory.nerve
