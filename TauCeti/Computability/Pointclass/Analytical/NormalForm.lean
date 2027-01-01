/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Pointclass.Analytical.Basic
public import TauCeti.Computability.Pointclass.Arithmetical.Basic
public import TauCeti.Computability.TreeCode
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import TauCeti.Computability.Pointclass.Analytical.Closure
import TauCeti.Computability.Pointclass.Analytical.Discrete
import TauCeti.Computability.Pointclass.Arithmetical.Tree
import TauCeti.Computability.SingleOracle.HaltingTree.Code

/-!
# Kleene normal form for `Σ¹₁` and `Π¹₁`

This file represents the lightface analytical pointclasses by computable trees.

A predicate on a primitive-codable type is `Σ¹₁` exactly when it says that the tree with code `t a`
is ill-founded, for a computable `t`, and `Π¹₁` exactly when it says that this tree is well-founded.
The codes are those of `Nat.treeOf`, and in the forward direction they may be taken to be tree codes
for every `a`: they are codes of halting trees.

A pointset on `α × (ℕ → ℕ)` is `Σ¹₁` exactly when it is the projection along Baire space of the
bodies of a computable family of trees, where a tree on `ℕ × ℕ` is a tree on `ℕ` through `Nat.pair`
on letters. It is `Π¹₁` exactly when it says that a tree, computable uniformly in the parameter and
the real, is well-founded.

For boldface analytic sets in Cantor space, without computability of the tree, the corresponding
representation is `MeasureTheory.exists_tree_of_analyticSet_cantor`.

## Main results

* `TauCeti.isSigma11_iff_exists_computable_treeOf`,
  `TauCeti.isPi11_iff_exists_computable_treeOf`: the normal forms on discrete types.
* `TauCeti.AnalyticalPointset.isSigma11_iff_exists_isPi_one`: a pointset is `Σ¹₁` exactly when it
  is a projection along Baire space of a `Π⁰₁` pointset.
* `TauCeti.AnalyticalPointset.isSigma11_iff_exists_computable_tree`,
  `TauCeti.AnalyticalPointset.isPi11_iff_exists_computable_isWellFounded`: the normal forms for
  pointsets.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd edition, AMS, 2009, Chapter 4A.
* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  IV.5–IV.6.
-/

public section

open Encodable TauCeti.Oracle.Single TauCeti.TypeTwo Descriptive Descriptive.Tree

namespace TauCeti

/-! ### Normal forms on discrete types -/

variable {α : Type*} [Primcodable α] {p : α → Prop} {t : α → ℕ}

/-- Every `Σ¹₁` predicate says that a computably coded tree is ill-founded. The codes can be chosen
to be tree codes everywhere. -/
theorem IsSigma11.exists_computable_isTreeCode (hp : IsSigma11 p) :
    ∃ t : α → ℕ, Computable t ∧ (∀ a, (t a).IsTreeCode) ∧
      ∀ a, p a ↔ ¬ IsWellFounded (t a).treeOf := by
  obtain ⟨c, hc⟩ := isSigma11_iff.1 hp
  refine ⟨fun a => Code.haltingTreeCode c (encode a),
    Code.primrec₂_haltingTreeCode.to_comp.comp (Computable.const c) Computable.encode,
    fun a => Code.isTreeCode_haltingTreeCode c (encode a), fun a => (hc a).trans ?_⟩
  simp [isWellFounded_iff_body_eq_empty, ← ne_eq, Set.ne_empty_iff_nonempty, Set.Nonempty]

/-- Every `Π¹₁` predicate says that a computably coded tree is well-founded. The codes can be chosen
to be tree codes everywhere. -/
theorem IsPi11.exists_computable_isTreeCode (hp : IsPi11 p) :
    ∃ t : α → ℕ, Computable t ∧ (∀ a, (t a).IsTreeCode) ∧
      ∀ a, p a ↔ IsWellFounded (t a).treeOf :=
  let ⟨t, ht, hcode, h⟩ := (isSigma11_not_iff.2 hp).exists_computable_isTreeCode
  ⟨t, ht, hcode, fun a => not_iff_not.1 (h a)⟩

/-- Ill-foundedness of a computably coded tree is `Σ¹₁`. The codes need not be tree codes. -/
theorem _root_.Computable.isSigma11_not_isWellFounded_treeOf (ht : Computable t) :
    IsSigma11 fun a => ¬ IsWellFounded (t a).treeOf := by
  have hcode : IsSigma11 fun a => (t a).IsTreeCode :=
    (isDelta11_iff.1 Nat.isPi_two_isTreeCode.isDelta11).1.preimage ht
  have hmem : AnalyticalPointset.IsSigma11 fun q : (α × ℕ) × (ℕ → ℕ) =>
      initialSegment q.2 q.1.2 ∈ (t q.1.1).treeSet := by
    have hset : IsSigma11 fun r : ℕ × List ℕ => r.2 ∈ r.1.treeSet :=
      (isDelta11_iff.1 Nat.isSigma_one_mem_treeSet.isDelta11).1
    have hf : TypeTwo.UniformComputable fun q : (α × ℕ) × (ℕ → ℕ) =>
        (t q.1.1, (List.range q.1.2).map q.2) :=
      ((ht.comp Computable.fst).uniformComputable).pair
        (TypeTwo.UniformComputable.range_map Computable.snd.uniformComputable)
    refine ((AnalyticalPointset.isSigma11_comp_fst_iff.2 hset).preimage
      (F := fun _ _ => 0) (uniformComputable_iff.1 hf)
      ⟨Code.zero, fun _ _ _ => Code.eval_zero _⟩).of_eq fun q => ?_
    rw [initialSegment_eq_range_map]
  have hpath : IsSigma11 fun a => ∃ x : ℕ → ℕ, ∀ k, initialSegment x k ∈ (t a).treeSet :=
    hmem.forall_primcodable.exists_baire_snd
  refine (hcode.and hpath).of_eq fun a => ?_
  simp only [isWellFounded_iff_body_eq_empty, ← ne_eq, Set.ne_empty_iff_nonempty, Set.Nonempty,
    mem_body, Nat.mem_treeOf_iff, forall_and, forall_const, exists_and_left]

/-- Well-foundedness of a computably coded tree is `Π¹₁`. The codes need not be tree codes. -/
theorem _root_.Computable.isPi11_isWellFounded_treeOf (ht : Computable t) :
    IsPi11 fun a => IsWellFounded (t a).treeOf :=
  isSigma11_not_iff.1 ht.isSigma11_not_isWellFounded_treeOf

/-- **Kleene normal form** for `Σ¹₁` predicates: ill-foundedness of a computably coded tree. -/
theorem isSigma11_iff_exists_computable_treeOf :
    IsSigma11 p ↔ ∃ t : α → ℕ, Computable t ∧ ∀ a, p a ↔ ¬ IsWellFounded (t a).treeOf := by
  refine ⟨fun hp => ?_,
    fun ⟨_, ht, h⟩ => ht.isSigma11_not_isWellFounded_treeOf.of_eq fun a => (h a).symm⟩
  obtain ⟨t, ht, -, h⟩ := hp.exists_computable_isTreeCode
  exact ⟨t, ht, h⟩

/-- **Kleene normal form** for `Π¹₁` predicates: well-foundedness of a computably coded tree. -/
theorem isPi11_iff_exists_computable_treeOf :
    IsPi11 p ↔ ∃ t : α → ℕ, Computable t ∧ ∀ a, p a ↔ IsWellFounded (t a).treeOf := by
  refine ⟨fun hp => ?_,
    fun ⟨_, ht, h⟩ => ht.isPi11_isWellFounded_treeOf.of_eq fun a => (h a).symm⟩
  obtain ⟨t, ht, -, h⟩ := hp.exists_computable_isTreeCode
  exact ⟨t, ht, h⟩

/-! ### Normal forms for pointsets -/

namespace AnalyticalPointset

variable {P : α × (ℕ → ℕ) → Prop}

/-- A pointset is `Σ¹₁` exactly when it is the projection along Baire space of a `Π⁰₁` pointset,
the parameter and the witness being joined. -/
theorem isSigma11_iff_exists_isPi_one :
    IsSigma11 P ↔ ∃ R : α × (ℕ → ℕ) → Prop, ArithmeticalPointset.IsPi 1 R ∧
      ∀ a y, P (a, y) ↔ ∃ x : ℕ → ℕ, R (a, join y x) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := isSigma11_iff.1 h
    exact ⟨fun q => ¬ (Code.eval (q.2 : ℕ →. ℕ) c (encode q.1)).Dom,
      ArithmeticalPointset.isPi_one_iff_exists_code.2 ⟨c, fun _ _ => Iff.rfl⟩, hc⟩
  · rintro ⟨R, hR, h⟩
    obtain ⟨c, hc⟩ := ArithmeticalPointset.isPi_one_iff_exists_code.1 hR
    exact isSigma11_iff.2 ⟨c, fun a y => (h a y).trans (exists_congr fun x => hc a _)⟩

/-- **Kleene normal form** for `Σ¹₁` pointsets: the projection of the bodies of a computable family
of trees on `ℕ × ℕ`, regarded as trees on `ℕ` through `Nat.pair` on letters. -/
theorem isSigma11_iff_exists_computable_tree :
    IsSigma11 P ↔ ∃ T : α → tree ℕ,
      ComputablePred (fun r : α × List ℕ => r.2 ∈ T r.1) ∧
      ∀ a x, P (a, x) ↔ ∃ y : ℕ → ℕ, (fun i => Nat.pair (x i) (y i)) ∈ body (T a) := by
  constructor
  · intro h
    obtain ⟨R, hR, h⟩ := isSigma11_iff_exists_isPi_one.1 h
    have hR' : ArithmeticalPointset.IsPi 1 fun q : α × (ℕ → ℕ) =>
        R (q.1, join (fun i => q.2 (2 * i)) fun i => q.2 (2 * i + 1)) :=
      hR.of_eq fun q => by simp
    obtain ⟨T, hT, hbody⟩ := (ArithmeticalPointset.isPi_one_prod_iff_exists_computable_tree
      (R := fun q => R (q.1, join q.2.1 q.2.2))).1 hR'
    exact ⟨T, hT, fun a x => (h a x).trans (exists_congr fun y => hbody a x y)⟩
  · rintro ⟨T, hT, h⟩
    have hR := (ArithmeticalPointset.isPi_one_prod_iff_exists_computable_tree
      (R := fun q => (fun i => Nat.pair (q.2.1 i) (q.2.2 i)) ∈ body (T q.1))).2
      ⟨T, hT, fun _ _ _ => Iff.rfl⟩
    exact isSigma11_iff_exists_isPi_one.2 ⟨_, hR, fun a x => by simpa using h a x⟩

/-- The section along `x` of a tree on paired letters: the sequences `l` which, paired letter by
letter with `x`, lie in `T`. -/
private def pairSection (T : tree ℕ) (x : ℕ → ℕ) : tree ℕ :=
  ⟨{l | l.mapIdx (fun i m => Nat.pair (x i) m) ∈ T}, fun l m h => by
    rw [Set.mem_ofPred_eq, List.mapIdx_concat] at h
    exact T.property h⟩

private theorem mem_body_pairSection {T : tree ℕ} {x y : ℕ → ℕ} :
    y ∈ body (pairSection T x) ↔ (fun i => Nat.pair (x i) (y i)) ∈ body T := by
  have h : ∀ k, (initialSegment y k).mapIdx (fun i m => Nat.pair (x i) m) =
      initialSegment (fun i => Nat.pair (x i) (y i)) k := fun k =>
    List.ext_getElem (by simp) fun i _ _ => by simp
  simp only [mem_body, ← h]
  rfl

private theorem isSigma_zero_mem_pairSection {T : α → tree ℕ}
    (hT : ComputablePred fun r : α × List ℕ => r.2 ∈ T r.1) :
    ArithmeticalPointset.IsSigma 0 fun q : (α × List ℕ) × (ℕ → ℕ) =>
      q.1.2 ∈ pairSection (T q.1.1) q.2 := by
  obtain ⟨b, hb, hbeq⟩ := ComputablePred.computable_iff.1 hT
  have hzip : Primrec fun s : List ℕ × List ℕ =>
      (List.range s.2.length).map fun i => Nat.pair (s.1.getD i 0) (s.2.getD i 0) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec₂.natPair.comp
        ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
  have hpref : TypeTwo.UniformComputable fun q : (α × List ℕ) × (ℕ → ℕ) =>
      (List.range q.1.2.length).map q.2 :=
    TypeTwo.UniformComputable.range_map
      (Computable.list_length.comp Computable.snd).uniformComputable
  have hmap : TypeTwo.UniformComputable fun q : (α × List ℕ) × (ℕ → ℕ) =>
      (q.1.1, q.1.2.mapIdx fun i m => Nat.pair (q.2 i) m) := by
    refine ((Computable.fst.uniformComputable).pair
      (hzip.to_comp.comp_uniformComputable
        (hpref.pair Computable.snd.uniformComputable))).of_eq fun q => Prod.ext rfl ?_
    refine List.ext_getElem (by simp) fun i h _ => ?_
    have hi : i < q.1.2.length := by simpa using h
    simp [hi]
  exact ArithmeticalHierarchy.Uniform.isSigma_zero_iff.2
    ⟨fun q => b (q.1.1, q.1.2.mapIdx fun i m => Nat.pair (q.2 i) m),
      hb.comp_uniformComputable hmap, fun q => (Iff.of_eq (congrFun hbeq _)).symm⟩

/-- **Kleene normal form** for `Π¹₁` pointsets: well-foundedness of a tree which is computable
uniformly in the parameter and the real. -/
theorem isPi11_iff_exists_computable_isWellFounded :
    IsPi11 P ↔ ∃ T : α → (ℕ → ℕ) → tree ℕ,
      ArithmeticalPointset.IsSigma 0 (fun q : (α × List ℕ) × (ℕ → ℕ) => q.1.2 ∈ T q.1.1 q.2) ∧
      ∀ a x, P (a, x) ↔ IsWellFounded (T a x) := by
  constructor
  · intro h
    obtain ⟨T, hT, h⟩ := isSigma11_iff_exists_computable_tree.1 (isSigma11_not_iff.2 h)
    refine ⟨fun a x => pairSection (T a) x, isSigma_zero_mem_pairSection hT, fun a x => ?_⟩
    rw [← not_iff_not, h a x]
    simp only [isWellFounded_iff_body_eq_empty, ← ne_eq, Set.ne_empty_iff_nonempty, Set.Nonempty,
      mem_body_pairSection]
  · rintro ⟨T, hT, h⟩
    have hR : ArithmeticalPointset.IsPi 1 fun q : α × (ℕ → ℕ) =>
        ∀ k, initialSegment (fun i => q.2 (2 * i + 1)) k ∈ T q.1 fun i => q.2 (2 * i) := by
      have hodd : TypeTwo.UniformComputable fun q : (α × ℕ) × (ℕ → ℕ) =>
          (List.range (2 * q.1.2)).map q.2 :=
        TypeTwo.UniformComputable.range_map
          (Primrec.nat_double.to_comp.comp Computable.snd).uniformComputable
      have hentries : Primrec fun s : List ℕ × ℕ =>
          (List.range s.2).map fun i => s.1.getD (2 * i + 1) 0 :=
        Primrec.list_map (Primrec.list_range.comp Primrec.snd)
          ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
            (Primrec.succ.comp (Primrec.nat_double.comp Primrec.snd))).to₂
      have hf : TypeTwo.UniformComputable fun q : (α × ℕ) × (ℕ → ℕ) =>
          (q.1.1, initialSegment (fun i => q.2 (2 * i + 1)) q.1.2) := by
        refine ((Computable.fst.uniformComputable).pair
          (hentries.to_comp.comp_uniformComputable
            (hodd.pair Computable.snd.uniformComputable))).of_eq
          fun q => Prod.ext rfl ?_
        refine List.ext_getElem (by simp) fun i h _ => ?_
        have hi : i < q.1.2 := by simpa using h
        have hlt : 2 * i + 1 < 2 * q.1.2 := by lia
        simp [hlt]
      have hF : TypeTwo.UniformComputable fun r : ((α × ℕ) × ℕ) × (ℕ → ℕ) => r.2 (2 * r.1.2) :=
        TypeTwo.UniformComputable.apply_real
          (Primrec.nat_double.to_comp.comp Computable.snd).uniformComputable
      exact ArithmeticalHierarchy.Uniform.isPi_succ_iff.2
        ⟨_, hT.preimage (F := fun r i => r.2 (2 * i)) hf hF, fun _ => Iff.rfl⟩
    refine isSigma11_not_iff.1 (isSigma11_iff_exists_isPi_one.2 ⟨_, hR, fun a x => ?_⟩)
    simp only [h a x, isWellFounded_iff_body_eq_empty, ← ne_eq, Set.ne_empty_iff_nonempty,
      Set.Nonempty, mem_body, join_two_mul, join_two_mul_add_one]

end AnalyticalPointset

end TauCeti
