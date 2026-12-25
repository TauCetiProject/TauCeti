/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Idempotents.Walking
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Retracts in quasicategories are homotopy coherent

A retract in a quasicategory `X` consists of edges `s : y ⟶ x` and `r : x ⟶ y` and a `2`-simplex
that exhibits the identity of `y` as a composite of `s` and `r`. We show that this `2`-simplex
extends to the nerve of the walking split idempotent, the Karoubi envelope of the walking idempotent
(`SSet.Edge.CompStruct.exists_nerve_karoubi_app_eq`). So `r ≫ s` underlies a homotopy-coherent
idempotent, and this idempotent splits.

The reason is that the walking split idempotent is obtained from the walking retract by attaching
inner horns. A nondegenerate simplex of its nerve is a word in two letters, `true` for the object of
the walking idempotent and `false` for the image of the idempotent, in which `false` never occurs
twice in a row. The simplices of the walking retract are the words with at most one letter `true`.
In every other word the first two letters `true` are adjacent or have one `false` between them, and
removing or inserting this `false` pairs these words.

## Main declarations

* `SSet.Edge.CompStruct.exists_nerve_karoubi_app_eq`: a retract in a quasicategory extends to the
  nerve of the walking split idempotent.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.4.5.6 and Corollary 4.4.5.7.
-/

universe u

open CategoryTheory Idempotents Limits Opposite Simplicial

namespace CategoryTheory.WalkingIdempotent

/-- The two objects of the walking split idempotent: `true` is the object of the walking idempotent
and `false` is the image of `idem`. -/
def splitObj (b : Bool) : Karoubi WalkingIdempotent.{u} :=
  ⟨.pt, if b then 𝟙 _ else idem, by cases b <;> simp⟩

/-- The morphism between two objects of the walking split idempotent that is given by `idem`. -/
def idemHom : ∀ x y : Karoubi WalkingIdempotent.{u}, x ⟶ y
  | ⟨.pt, p, _⟩, ⟨.pt, q, _⟩ => ⟨idem, by
      obtain rfl | rfl := eq_id_or_eq_idem p <;> obtain rfl | rfl := eq_id_or_eq_idem q <;> simp⟩

lemma idemHom_comp {x y z : Karoubi WalkingIdempotent.{u}} (f : y ⟶ z) :
    idemHom x y ≫ f = idemHom x z := by
  obtain ⟨⟨⟩, p, hp⟩ := x
  obtain ⟨⟨⟩, q, hq⟩ := y
  obtain ⟨⟨⟩, r, hr⟩ := z
  obtain ⟨f, hf⟩ := f
  ext
  obtain rfl | rfl := eq_id_or_eq_idem f <;> simp [idemHom]

lemma comp_idemHom {x y z : Karoubi WalkingIdempotent.{u}} (f : x ⟶ y) :
    f ≫ idemHom y z = idemHom x z := by
  obtain ⟨⟨⟩, p, hp⟩ := x
  obtain ⟨⟨⟩, q, hq⟩ := y
  obtain ⟨⟨⟩, r, hr⟩ := z
  obtain ⟨f, hf⟩ := f
  ext
  obtain rfl | rfl := eq_id_or_eq_idem f <;> simp [idemHom]

lemma splitObj_injective : Function.Injective splitObj.{u} := by
  intro a b h
  have h' : ∀ {x y : Karoubi WalkingIdempotent.{u}}, x = y → (x.p ≍ y.p) := by rintro _ _ rfl; rfl
  have : (if a then 𝟙 pt else idem) = if b then 𝟙 pt else idem :=
    eq_of_heq (h' (x := splitObj a) (y := splitObj b) h)
  cases a <;> cases b <;> simp_all [idem_ne_id.symm]

lemma exists_splitObj_eq (x : Karoubi WalkingIdempotent.{u}) : ∃ b, splitObj b = x := by
  obtain ⟨⟨⟩, p, hp⟩ := x
  obtain rfl | rfl := eq_id_or_eq_idem p
  · exact ⟨true, by simp [splitObj]⟩
  · exact ⟨false, by simp [splitObj]⟩

lemma eq_idemHom_or_eq_eqToHom {x y : Karoubi WalkingIdempotent.{u}} (f : x ⟶ y) :
    f = idemHom x y ∨ ∃ h : x = y, f = eqToHom h := by
  obtain ⟨⟨⟩, p, hp⟩ := x
  obtain ⟨⟨⟩, q, hq⟩ := y
  obtain ⟨f, hf⟩ := f
  obtain rfl | rfl := eq_id_or_eq_idem f
  · right
    have h₀ := idem_ne_id.{u}.symm
    obtain rfl | rfl := eq_id_or_eq_idem p <;> obtain rfl | rfl := eq_id_or_eq_idem q
    · refine ⟨rfl, ?_⟩
      ext
      simp
    all_goals exact absurd (hf.symm.trans (by simp)) h₀
  · left
    ext
    simp [idemHom]

lemma id_splitObj_false : 𝟙 (splitObj.{u} false) = idemHom _ _ := by
  ext
  simp [splitObj, idemHom]

lemma id_splitObj_true_ne : 𝟙 (splitObj.{u} true) ≠ idemHom _ _ := by
  intro h
  have := congrArg Karoubi.Hom.f h
  simp [splitObj, idemHom, idem_ne_id.symm] at this

lemma eq_idemHom_of_left {x y : Karoubi WalkingIdempotent.{u}} (hx : x = splitObj false)
    (f : x ⟶ y) : f = idemHom x y := by
  subst hx
  rw [← Category.id_comp f, id_splitObj_false, idemHom_comp]

lemma eq_idemHom_of_right {x y : Karoubi WalkingIdempotent.{u}} (hy : y = splitObj false)
    (f : x ⟶ y) : f = idemHom x y := by
  subst hy
  rw [← Category.comp_id f, id_splitObj_false, comp_idemHom]

lemma eqToHom_ne_idemHom {x y : Karoubi WalkingIdempotent.{u}} (h : x = y)
    (hx : x = splitObj true) : eqToHom h ≠ idemHom x y := by
  subst h hx
  exact id_splitObj_true_ne

end CategoryTheory.WalkingIdempotent

namespace SSet.WalkingSplitIdempotent

open WalkingIdempotent

/-- The walking split idempotent. -/
abbrev Split : Type u := Karoubi WalkingIdempotent.{u}

/-- The simplex of the nerve of the walking split idempotent with the vertices `v 0, …, v n`
in which every edge between different vertices is given by `idem`. -/
def word (n : ℕ) (v : ℕ → Bool) : ComposableArrows Split.{u} n where
  obj i := splitObj (v i)
  map {i j} _ := if h : i = j then eqToHom (by rw [h]) else idemHom _ _
  map_id i := by simp
  map_comp {i j k} f g := by
    by_cases hij : i = j
    · subst hij
      simp
    · by_cases hjk : j = k
      · subst hjk
        simp [hij]
      · have hik : i ≠ k := fun h ↦ hij (le_antisymm (leOfHom f) (h ▸ leOfHom g))
        simp [hij, hjk, hik, idemHom_comp]

lemma word_map_of_lt {n : ℕ} {v : ℕ → Bool} {i j : Fin (n + 1)} (h : i < j) (f : i ⟶ j) :
    (word.{u} n v).map f = idemHom ((word n v).obj i) ((word n v).obj j) := by
  have := h.ne
  dsimp only [word]
  split_ifs <;> first | contradiction | rfl

lemma eq_word {n : ℕ} {s : ComposableArrows Split.{u} n} {v : ℕ → Bool}
    (h₀ : ∀ i : Fin (n + 1), s.obj i = splitObj (v i))
    (h₁ : ∀ (i j : Fin (n + 1)) (h : i < j), s.map (homOfLE h.le) = idemHom _ _) :
    s = word n v := by
  refine CategoryTheory.Functor.ext h₀ fun i j f ↦ ?_
  obtain rfl | h := eq_or_lt_of_le (leOfHom f)
  · obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
    simp only [CategoryTheory.Functor.map_id, Category.id_comp]
    exact ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm
  · obtain rfl : f = homOfLE h.le := Subsingleton.elim _ _
    rw [h₁ i j h, word_map_of_lt h, idemHom_comp, comp_idemHom]

lemma map_eq_eqToHom {n : ℕ} (s : ComposableArrows Split.{u} n) {a b : Fin (n + 1)} (h : a = b)
    (f : a ⟶ b) : ∃ h' : s.obj a = s.obj b, s.map f = eqToHom h' := by
  subst h
  exact ⟨rfl, (congrArg s.map (Subsingleton.elim f (𝟙 a))).trans (s.map_id a)⟩

/-- A simplex of a nerve with an identity edge between two consecutive vertices is degenerate. -/
lemma mem_degenerate_of_map_eq_eqToHom {n : ℕ} (s : ComposableArrows Split.{u} (n + 1))
    (i : Fin (n + 1))
    (h : s.obj i.castSucc = s.obj i.succ)
    (h' : s.map (homOfLE i.castSucc_lt_succ.le) = eqToHom h) :
    s ∈ (nerve Split.{u}).degenerate (n + 1) := by
  rw [degenerate_eq_iUnion_range_σ]
  refine Set.mem_iUnion.2 ⟨i, Set.mem_range.2 ⟨(nerve Split.{u}).δ i.succ s, ?_⟩⟩
  let φ (j : Fin (n + 2)) : Fin (n + 2) := i.succ.succAbove (i.predAbove j)
  have hφ (j) : φ j = j ∨ (φ j = i.castSucc ∧ j = i.succ) := by
    obtain h | rfl | h := lt_trichotomy j i.succ
    · left
      have h' : j ≤ i.castSucc := Fin.le_castSucc_iff.2 h
      simp only [φ, Fin.predAbove_of_le_castSucc _ _ h']
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa using h), Fin.castSucc_castPred]
    · right
      simp [φ]
    · left
      have h' : i.castSucc < j := i.castSucc_lt_succ.trans h
      simp only [φ, Fin.predAbove_of_castSucc_lt _ _ h']
      rw [Fin.succAbove_of_le_castSucc _ _ (by
        rw [Fin.le_castSucc_iff, Fin.succ_pred]
        exact h), Fin.succ_pred]
  have hle (j) : φ j ≤ j := by
    obtain h | ⟨h, h'⟩ := hφ j
    · exact h.le
    · rw [h, h']
      exact i.castSucc_lt_succ.le
  have key (j) : ∃ e : s.obj (φ j) = s.obj j, s.map (homOfLE (hle j)) = eqToHom e := by
    have (a b : Fin (n + 2)) (hab : a ≤ b) (H : a = b ∨ (a = i.castSucc ∧ b = i.succ)) :
        ∃ e : s.obj a = s.obj b, s.map (homOfLE hab) = eqToHom e := by
      obtain H | ⟨rfl, rfl⟩ := H
      · exact map_eq_eqToHom s H _
      · exact ⟨h, h'⟩
    exact this _ _ _ (hφ j)
  choose e he using key
  refine CategoryTheory.Functor.ext e fun a b f ↦ ?_
  have hab : φ a ≤ φ b :=
    i.succ.strictMono_succAbove.monotone (i.predAbove_right_monotone (leOfHom f))
  have H : s.map (homOfLE hab) ≫ eqToHom (e b) = eqToHom (e a) ≫ s.map f := by
    rw [← he a, ← he b, ← s.map_comp, ← s.map_comp]
    exact congrArg s.map (Subsingleton.elim _ _)
  have H' : s.map (homOfLE hab) = eqToHom (e a) ≫ s.map f ≫ eqToHom (e b).symm := by
    rw [← Category.assoc, ← H, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact H'

lemma notMem_nonDegenerate {n : ℕ} {s : (nerve Split.{u}) _⦋n⦌}
    (h : s ∈ (nerve Split.{u}).degenerate n) : s ∉ (nerve Split.{u}).nonDegenerate n := by
  rwa [← mem_degenerate_iff_notMem_nonDegenerate]

lemma word_mem_nonDegenerate {n : ℕ} {v : ℕ → Bool}
    (h : ∀ i < n, v i = true ∨ v (i + 1) = true) :
    word.{u} n v ∈ (nerve Split.{u}).nonDegenerate n := by
  by_contra hd
  replace hd := (mem_degenerate_iff_notMem_nonDegenerate (X := nerve Split.{u}) _).2 hd
  obtain _ | n := n
  · rw [degenerate_zero] at hd
    exact Set.notMem_empty _ hd
  rw [degenerate_eq_iUnion_range_σ] at hd
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hd
  obtain ⟨y, hy⟩ := Set.mem_range.1 hi
  obtain ⟨e, he⟩ : ∃ e : (word.{u} (n + 1) v).obj i.castSucc = (word (n + 1) v).obj i.succ,
      (word.{u} (n + 1) v).map (homOfLE i.castSucc_lt_succ.le) = eqToHom e := by
    rw [← hy]
    exact map_eq_eqToHom (n := n) y
      (show i.predAbove i.castSucc = i.predAbove i.succ by simp) _
  have hv : v i = v (i + 1) := splitObj_injective e
  have hi : v i = true := (h i i.isLt).elim id hv.trans
  exact eqToHom_ne_idemHom e (congrArg splitObj hi)
    (he.symm.trans (word_map_of_lt i.castSucc_lt_succ _))

lemma exists_eq_word {n : ℕ} {s : ComposableArrows Split.{u} n}
    (hs : s ∈ (nerve Split.{u}).nonDegenerate n) :
    ∃ v : ℕ → Bool, s = word n v ∧ (∀ i < n, v i = true ∨ v (i + 1) = true) ∧
      ∀ j > n, v j = true := by
  have hb' (i : Fin (n + 1)) : ∃ b, splitObj b = s.obj i := exists_splitObj_eq _
  choose b hb using hb'
  let v (j : ℕ) : Bool := if h : j < n + 1 then b ⟨j, h⟩ else true
  have hv (i : Fin (n + 1)) : s.obj i = splitObj (v i) :=
    (hb i).symm.trans (congrArg splitObj (by
      simp [v, Nat.not_lt.2 (Nat.le_of_lt_succ i.isLt)]))
  have succ (i : ℕ) (hi : i < n) :
      s.map (homOfLE (show (⟨i, by lia⟩ : Fin (n + 1)) ≤ ⟨i + 1, by lia⟩ from by simp)) =
        idemHom _ _ := by
    obtain _ | n := n
    · lia
    refine (eq_idemHom_or_eq_eqToHom _).resolve_right fun ⟨h, h'⟩ ↦ ?_
    refine notMem_nonDegenerate ?_ hs
    exact mem_degenerate_of_map_eq_eqToHom s ⟨i, hi⟩ h h'
  refine ⟨v, eq_word hv fun i j h ↦ ?_, fun i hi ↦ ?_, fun j hj ↦
    dite_eq_right (show ¬ j < n + 1 by lia)⟩
  · have h₂ : (⟨i + 1, by lia⟩ : Fin (n + 1)) ≤ j := h
    have h₁ : i ≤ ⟨i + 1, by lia⟩ := Nat.le_succ i
    have e : s.map (homOfLE h₁) = idemHom _ _ := succ i (by lia)
    rw [show homOfLE h.le = homOfLE h₁ ≫ homOfLE h₂ from Subsingleton.elim _ _, s.map_comp, e,
      idemHom_comp]
  · by_contra H
    simp only [not_or, Bool.not_eq_true] at H
    obtain _ | n := n
    · lia
    have h₁ : s.obj (⟨i, hi⟩ : Fin (n + 1)).castSucc = splitObj false :=
      (hv _).trans (congrArg splitObj H.1)
    have h₂ : s.obj (⟨i, hi⟩ : Fin (n + 1)).succ = splitObj false :=
      (hv _).trans (congrArg splitObj H.2)
    refine notMem_nonDegenerate
      (mem_degenerate_of_map_eq_eqToHom s ⟨i, hi⟩ (h₁.trans h₂.symm) ?_) hs
    refine (succ i hi).trans ?_
    exact (eq_idemHom_of_left h₁ _).symm

lemma mk_word_eq {n m : ℕ} {v w : ℕ → Bool}
    (h : S.mk (X := nerve Split.{u}) (word.{u} n v) =
      S.mk (X := nerve Split.{u}) (word.{u} m w)) :
    n = m ∧ ∀ j ≤ n, v j = w j := by
  obtain rfl := S.dim_eq_of_mk_eq h
  replace h := (S.ext_iff _ _).1 h
  refine ⟨rfl, fun j hj ↦ splitObj_injective ?_⟩
  exact Functor.congr_obj h (⟨j, by lia⟩ : Fin (n + 1))

lemma δ_word {n : ℕ} {v w : ℕ → Bool} (a : Fin (n + 2))
    (h : ∀ j : Fin (n + 1), w (a.succAbove j) = v j) :
    (nerve Split.{u}).δ a (word (n + 1) w) = word n v :=
  eq_word (fun j ↦ congrArg splitObj (h j)) fun _ _ hij ↦
    word_map_of_lt (a.strictMono_succAbove hij) (homOfLE (a.strictMono_succAbove hij).le)

/-- A simplex of the walking split idempotent lies in the walking retract when none of its edges is
the endomorphism `idem` of the object `splitObj true`. -/
def IsRetractSimplex {n : ℕ} (s : ComposableArrows Split.{u} n) : Prop :=
  ∀ (i j : Fin (n + 1)) (h : i ≤ j), s.obj i = splitObj true → s.obj j = splitObj true →
    s.map (homOfLE h) ≠ idemHom _ _

/-- The nerve of the walking retract, as a subcomplex of the nerve of the walking split
idempotent. -/
def retract : (nerve Split.{u}).Subcomplex where
  obj n := {s | IsRetractSimplex (n := n.unop.len) s}
  map {a b} f := by
    intro s hs
    have hs' : IsRetractSimplex (n := a.unop.len) s := hs
    exact (show IsRetractSimplex (n := b.unop.len) ((nerve Split.{u}).map f s) from
      fun i j h ↦ hs' _ _ (f.unop.toOrderHom.monotone h))

lemma mem_retract_iff {n : ℕ} {s : ComposableArrows Split.{u} n} :
    s ∈ retract.obj (op ⦋n⦌) ↔ IsRetractSimplex s :=
  Iff.rfl

lemma word_notMem_retract {n i j : ℕ} {v : ℕ → Bool} (hij : i < j) (hj : j ≤ n)
    (hi' : v i = true) (hj' : v j = true) : word.{u} n v ∉ retract.obj (op ⦋n⦌) := fun h ↦
  mem_retract_iff.1 h ⟨i, by lia⟩ ⟨j, by lia⟩ hij.le (congrArg splitObj hi') (congrArg splitObj hj')
    (word_map_of_lt hij _)

lemma exists_of_word_notMem_retract {n : ℕ} {v : ℕ → Bool}
    (h : word.{u} n v ∉ retract.obj (op ⦋n⦌)) :
    ∃ i j : ℕ, i < j ∧ j ≤ n ∧ v i = true ∧ v j = true := by
  by_contra H
  refine h (mem_retract_iff.2 fun i j hij hi hj ↦ ?_)
  obtain rfl | hlt := hij.eq_or_lt
  · obtain ⟨e, he⟩ := map_eq_eqToHom (word.{u} n v) rfl (homOfLE hij)
    rw [he]
    exact eqToHom_ne_idemHom e hi
  · exact absurd ⟨i, j, hlt, by lia, splitObj_injective hi, splitObj_injective hj⟩ H

/-- The words in which the first two letters `true` are adjacent, at `k` and `k + 1`. The letters
after the end of the word are `true`. -/
@[ext]
structure Index where
  /-- The dimension of the simplex. -/
  d : ℕ
  /-- The place of the first letter `true`. -/
  k : ℕ
  /-- The letters. -/
  v : ℕ → Bool
  lt : k < d
  v_k : v k = true
  v_succ : v (k + 1) = true
  v_lt : ∀ j < k, v j = false
  adj : ∀ j < d, v j = true ∨ v (j + 1) = true
  top : ∀ j > d, v j = true

namespace Index

/-- The word with a letter `false` inserted between the first two letters `true`. -/
def ins (t : Index) (j : ℕ) : Bool :=
  if j ≤ t.k then t.v j else if j = t.k + 1 then false else t.v (j - 1)

lemma ins_le (t : Index) {j : ℕ} (h : j ≤ t.k) : t.ins j = t.v j := by
  simp [ins, h]

lemma ins_succ (t : Index) : t.ins (t.k + 1) = false := by simp [ins]

lemma ins_gt (t : Index) {j : ℕ} (h : t.k < j) : t.ins (j + 1) = t.v j := by
  simp [ins, show ¬ j + 1 ≤ t.k by lia, show j ≠ t.k by lia]

lemma adj_ins (t : Index) (i : ℕ) (hi : i < t.d + 1) : t.ins i = true ∨ t.ins (i + 1) = true := by
  obtain h | rfl | h := lt_trichotomy i t.k
  · rw [t.ins_le h.le, t.ins_le h]
    exact t.adj i (h.trans t.lt)
  · exact .inl ((t.ins_le le_rfl).trans t.v_k)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by lia⟩
    obtain rfl | h' := eq_or_lt_of_le (Nat.le_of_lt_succ h)
    · exact .inr ((t.ins_gt (Nat.lt_succ_self _)).trans t.v_succ)
    · rw [t.ins_gt h', t.ins_gt (h'.trans (Nat.lt_succ_self _))]
      exact t.adj j (by lia)

lemma k_eq_of_eqOn {s t : Index} {v w : ℕ → Bool} (hv : ∀ j ≤ s.k, v j = s.v j)
    (hw : ∀ j ≤ t.k, w j = t.v j) (h : ∀ j, j ≤ s.k ∨ j ≤ t.k → v j = w j) : s.k = t.k := by
  obtain H | H | H := lt_trichotomy s.k t.k
  · have := (hv _ le_rfl).symm.trans ((h _ (.inl le_rfl)).trans (hw _ H.le))
    rw [s.v_k, t.v_lt _ H] at this
    cases this
  · exact H
  · have := (hw _ le_rfl).symm.trans ((h _ (.inr le_rfl)).symm.trans (hv _ H.le))
    rw [t.v_k, s.v_lt _ H] at this
    cases this

lemma ext_of_eqOn {s t : Index} (hd : s.d = t.d) (h : ∀ j ≤ s.d, s.v j = t.v j) : s = t := by
  have hs := s.lt
  have ht := t.lt
  refine Index.ext hd (k_eq_of_eqOn (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun j hj ↦ h j (by lia)) ?_
  funext j
  by_cases hj : j ≤ s.d
  · exact h j hj
  · rw [s.top j (by lia), t.top j (by lia)]

/-- The place of the inserted letter. -/
def idx (t : Index) : Fin (t.d + 2) := ⟨t.k + 1, by have := t.lt; lia⟩

lemma ins_succAbove_idx (t : Index) (j : Fin (t.d + 1)) : t.ins (t.idx.succAbove j) = t.v j := by
  obtain h | h := le_or_gt (j : ℕ) t.k
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by
      change (j : ℕ) < t.k + 1
      lia)]
    exact t.ins_le h
  · rw [Fin.succAbove_of_le_castSucc _ _ (by
      change t.k + 1 ≤ (j : ℕ)
      lia)]
    exact t.ins_gt h

lemma eq_ins_of_lt {t : Index} {a : Fin (t.d + 2)} {v : ℕ → Bool}
    (h : ∀ j : Fin (t.d + 1), t.ins (a.succAbove j) = v j) {j : ℕ} (hj : j ≤ t.d) (ha : j < a) :
    v j = t.ins j := by
  have := h ⟨j, by lia⟩
  rw [Fin.succAbove_of_castSucc_lt _ _ (by exact ha)] at this
  exact this.symm

lemma eq_ins_of_le {t : Index} {a : Fin (t.d + 2)} {v : ℕ → Bool}
    (h : ∀ j : Fin (t.d + 1), t.ins (a.succAbove j) = v j) {j : ℕ} (hj : j ≤ t.d) (ha : a ≤ j) :
    v j = t.ins (j + 1) := by
  have := h ⟨j, by lia⟩
  rw [Fin.succAbove_of_le_castSucc _ _ (by exact ha)] at this
  exact this.symm

/-- Removing another letter than the inserted one does not give two adjacent letters `true` at the
places `k` and `k + 1`. -/
lemma eq_idx_of_ins_succAbove {t : Index} {a : Fin (t.d + 2)} {v : ℕ → Bool}
    (h : ∀ j : Fin (t.d + 1), t.ins (a.succAbove j) = v j) (h₀ : v t.k = true)
    (h₁ : v (t.k + 1) = true) : a = t.idx := by
  have hk := t.lt
  obtain H | H | H := lt_trichotomy (a : ℕ) (t.k + 1)
  · rw [eq_ins_of_le (j := t.k) h hk.le (by lia), t.ins_succ] at h₀
    cases h₀
  · exact Fin.ext H
  · rw [eq_ins_of_lt (j := t.k + 1) h hk H, t.ins_succ] at h₁
    cases h₁

/-- If the word of `s` is another face of the word with the inserted letter of `t`, of the same
length as the word of `t`, then it begins with `false`, and the word of `t` begins with `true`. -/
lemma v_zero_of_ins_succAbove {s t : Index} (hd : s.d = t.d) (hne : s ≠ t) {a : Fin (t.d + 2)}
    (h : ∀ j : Fin (t.d + 1), t.ins (a.succAbove j) = s.v j) :
    s.v 0 = false ∧ t.v 0 = true := by
  have ht := t.lt
  have ha : (a : ℕ) ≠ t.k + 1 := fun ha ↦ hne (ext_of_eqOn hd fun j hj ↦ by
    obtain rfl : a = t.idx := Fin.ext ha
    exact (h ⟨j, by lia⟩).symm.trans (t.ins_succAbove_idx _))
  obtain H | H := ha.lt_or_gt
  · obtain hk | hk | hk : t.k = 0 ∨ t.k = 1 ∨ 1 < t.k := by lia
    · refine ⟨?_, by rw [← hk]; exact t.v_k⟩
      have := t.ins_succ
      rw [hk] at this
      rw [eq_ins_of_le (j := 0) h (by lia) (by lia), this]
    · exfalso
      have h2 := t.ins_succ
      rw [hk] at h2
      have hs1 : s.v 1 = false := (eq_ins_of_le (j := 1) h (by lia) (by lia)).trans h2
      obtain h0 | h0 := s.adj 0 (by lia)
      · obtain hsk | hsk := Nat.eq_zero_or_pos s.k
        · have := s.v_succ
          rw [hsk] at this
          exact absurd (hs1.symm.trans this) (by simp)
        · exact absurd ((s.v_lt 0 hsk).symm.trans h0) (by simp)
      · exact absurd (hs1.symm.trans h0) (by simp)
    · have h0 := t.v_lt 0 (by lia)
      have h1 := t.v_lt 1 hk
      have := t.adj 0 (by lia)
      simp [h0, h1] at this
  · exfalso
    have hlt (j) (hj : j < t.k) : s.v j = false := by
      rw [eq_ins_of_lt (j := j) h (by lia) (by lia), t.ins_le hj.le, t.v_lt j hj]
    have hk : s.v t.k = true := by
      rw [eq_ins_of_lt (j := t.k) h (by lia) (by lia), t.ins_le le_rfl, t.v_k]
    have hsk : s.k = t.k := by
      obtain H | H | H := lt_trichotomy s.k t.k
      · exact absurd ((hlt _ H).symm.trans s.v_k) (by simp)
      · exact H
      · exact absurd ((s.v_lt _ H).symm.trans hk) (by simp)
    have := s.v_succ
    rw [hsk, eq_ins_of_lt (j := t.k + 1) h (by lia) (by lia), t.ins_succ] at this
    cases this

lemma δ_word_ins (t : Index) :
    (nerve Split.{u}).δ t.idx (word (t.d + 1) t.ins) = word.{u} t.d t.v :=
  δ_word _ t.ins_succAbove_idx

end Index

lemma exists_index {n : ℕ} {s : ComposableArrows Split.{u} n}
    (hs : s ∈ (nerve Split.{u}).nonDegenerate n)
    (hs' : s ∉ retract.obj (op ⦋n⦌)) :
    ∃ t : Index,
      S.mk (X := nerve Split.{u}) s =
        S.mk (X := nerve Split.{u}) (word.{u} (t.d + 1) t.ins) ∨
      S.mk (X := nerve Split.{u}) s = S.mk (X := nerve Split.{u}) (word.{u} t.d t.v) := by
  obtain ⟨v, rfl, adj, top⟩ := exists_eq_word hs
  obtain ⟨i, j, hij, hj, hvi, hvj⟩ := exists_of_word_notMem_retract hs'
  have hex : ∃ k, v k = true := ⟨i, hvi⟩
  obtain ⟨k, hk, hk'⟩ : ∃ k, v k = true ∧ ∀ l < k, v l = false :=
    ⟨Nat.find hex, Nat.find_spec hex, fun l hl ↦ by simpa using Nat.find_min hex hl⟩
  have hki : k ≤ i := by
    by_contra! H
    simp [hk' i H] at hvi
  cases hk₁ : v (k + 1) with
  | true => exact ⟨⟨n, k, v, by lia, hk, hk₁, hk', adj, top⟩, .inr rfl⟩
  | false =>
    have hkj : k + 1 < j := by
      refine lt_of_le_of_ne (by lia) fun H ↦ ?_
      rw [H, hvj] at hk₁
      cases hk₁
    obtain _ | n := n
    · lia
    refine ⟨⟨n, k, fun j ↦ if j ≤ k then v j else v (j + 1), by lia, by simp [hk], ?_, ?_, ?_, ?_⟩,
      .inl (congrArg (fun w ↦ S.mk (X := nerve Split.{u}) (word.{u} (n + 1) w))
        (funext fun l ↦ ?_))⟩
    · simpa using (adj (k + 1) (by lia)).resolve_left (by simp [hk₁])
    · intro l hl
      simp [hl.le, hk' l hl]
    · intro l hl
      obtain H | rfl | H := lt_trichotomy l k
      · simpa [H, H.le, Nat.succ_le_of_lt H] using adj l (by lia)
      · simp [hk]
      · simpa [H.not_ge, show ¬ l + 1 ≤ k by lia] using adj (l + 1) (by lia)
    · intro l hl
      simpa [show ¬ l ≤ k by lia] using top (l + 1) (by lia)
    · obtain H | rfl | H := lt_trichotomy l (k + 1)
      · simp [Index.ins, Nat.le_of_lt_succ H]
      · simp [Index.ins, hk₁]
      · obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by lia⟩
        simp [Index.ins, show ¬ l + 1 ≤ k by lia, show l ≠ k by lia, show ¬ l ≤ k by lia]

/-- The pairing of the nondegenerate simplices of the walking split idempotent that do not lie in
the walking retract: remove or insert a letter `false` between the first two letters `true`. -/
noncomputable def pairingCore : Subcomplex.PairingCore.{0} retract.{u} where
  ι := Index
  dim t := t.d
  simplex t := word (t.d + 1) t.ins
  index t := t.idx
  nonDegenerate₁ t := word_mem_nonDegenerate t.adj_ins
  nonDegenerate₂ t := by
    rw [t.δ_word_ins]
    exact word_mem_nonDegenerate t.adj
  notMem₁ t := word_notMem_retract (i := t.k) (j := t.k + 2) (by lia) (by have := t.lt; lia)
    ((t.ins_le le_rfl).trans t.v_k) ((t.ins_gt (Nat.lt_succ_self _)).trans t.v_succ)
  notMem₂ t := by
    rw [t.δ_word_ins]
    exact word_notMem_retract (Nat.lt_succ_self _) t.lt t.v_k t.v_succ
  injective_type₁' {s t} h := by
    obtain ⟨hd, h⟩ := mk_word_eq h
    have hs := s.lt
    have ht := t.lt
    have hk := Index.k_eq_of_eqOn (fun _ ↦ s.ins_le) (fun _ ↦ t.ins_le) fun j hj ↦ h j (by lia)
    refine Index.ext_of_eqOn (by lia) fun j hj ↦ ?_
    obtain H | H := le_or_gt j s.k
    · rw [← s.ins_le H, ← t.ins_le (hk ▸ H), h j (by lia)]
    · rw [← s.ins_gt H, ← t.ins_gt (hk ▸ H), h (j + 1) (by lia)]
  injective_type₂' {s t} h := by
    rw [s.δ_word_ins, t.δ_word_ins] at h
    obtain ⟨hd, h⟩ := mk_word_eq h
    exact Index.ext_of_eqOn hd h
  type₁_ne_type₂' s t h := by
    rw [t.δ_word_ins] at h
    obtain ⟨hd, h⟩ := mk_word_eq h
    have hs := s.lt
    have ht := t.lt
    have hk := Index.k_eq_of_eqOn (fun _ ↦ s.ins_le) (fun _ _ ↦ rfl) fun j hj ↦ h j (by lia)
    have := h (s.k + 1) (by lia)
    rw [s.ins_succ, hk, t.v_succ] at this
    cases this
  surjective' x := by
    obtain ⟨t, h | h⟩ := exists_index x.nonDegenerate x.notMem
    · exact ⟨t, .inl h⟩
    · refine ⟨t, .inr ?_⟩
      rw [t.δ_word_ins]
      exact h

instance : pairingCore.{u}.IsInner where
  ne_zero t := by
    change Index.idx t ≠ 0
    simp [Index.idx, Fin.ext_iff]
  ne_last t := by
    have := Index.lt t
    change Index.idx t ≠ Fin.last _
    simp only [Index.idx, ne_eq, Fin.ext_iff, Fin.val_last]
    lia

instance : pairingCore.{u}.IsProper where
  isUniquelyCodimOneFace t := by
    refine (S.IsUniquelyCodimOneFace.iff _ _).2 ⟨Index.idx t, rfl, fun a ha ↦ ?_⟩
    have ha' := ha.trans (Index.δ_word_ins t)
    exact Index.eq_idx_of_ins_succAbove (fun j ↦ splitObj_injective (Functor.congr_obj ha' j))
      (Index.v_k t) (Index.v_succ t)

lemma exists_succAbove_of_map_word_eq {m n : ℕ} {v w : ℕ → Bool} (f : ⦋m⦌ ⟶ ⦋n + 1⦌)
    (hf' : Mono f) (hm : m = n) (hf : (nerve Split.{u}).map f.op (word (n + 1) w) = word m v) :
    ∃ a : Fin (n + 2), ∀ j : Fin (n + 1), w (a.succAbove j) = v j := by
  subst hm
  obtain ⟨a, rfl⟩ := SimplexCategory.eq_δ_of_mono f
  exact ⟨a, fun j ↦ splitObj_injective (Functor.congr_obj hf j)⟩

/-- Among the words of one length, those that begin with `false` are attached first. -/
noncomputable def rank : pairingCore.{u}.WeakRankFunction ℕ where
  rank t := (Index.v t 0).toNat
  lt {x y} h hd := by
    obtain ⟨hne, hlt⟩ := h
    obtain ⟨f, hf', hf⟩ := SSet.N.le_iff_exists_mono.1 (Subcomplex.N.lt_iff.1 hlt).le
    obtain ⟨a, ha⟩ := exists_succAbove_of_map_word_eq (m := Index.d x) (n := Index.d y) f hf' hd
      (hf.trans (Index.δ_word_ins x))
    obtain ⟨h₀, h₁⟩ := Index.v_zero_of_ins_succAbove hd hne ha
    simp [h₀, h₁]

/-- The inclusion of the walking retract into the walking split idempotent is inner anodyne. -/
theorem innerAnodyneExtensions_retract_ι : innerAnodyneExtensions (retract.{u}).ι := by
  have := rank.{u}.isRegular
  exact pairingCore.pairing.innerAnodyneExtensions

section Extension

variable {n : ℕ} {s : ComposableArrows Split.{u} n}

lemma obj_eq_of_mem_retract (hs : s ∈ retract.obj (op ⦋n⦌)) {i j k : Fin (n + 1)} (hij : i ≤ j)
    (hjk : j ≤ k) (hi : s.obj i = splitObj true) (hk : s.obj k = splitObj true) :
    s.obj j = splitObj true := by
  obtain ⟨_ | _, hb⟩ := exists_splitObj_eq (s.obj j)
  · refine absurd ?_ (mem_retract_iff.1 hs i k (hij.trans hjk) hi hk)
    have := s.map_comp (homOfLE hij) (homOfLE hjk)
    rw [eq_idemHom_of_right hb.symm (s.map (homOfLE hij)), idemHom_comp] at this
    exact this
  · exact hb.symm

open scoped Classical in
/-- The place of a vertex of a simplex of the walking retract in the `2`-simplex of the retract:
`1` for a letter `true`, `0` before and `2` after the letters `true`. -/
noncomputable def loc (s : ComposableArrows Split.{u} n) (i : Fin (n + 1)) : Fin 3 :=
  if s.obj i = splitObj true then 1
  else if ∃ j, i ≤ j ∧ s.obj j = splitObj true then 0
  else if ∃ j, s.obj j = splitObj true then 2 else 0

lemma loc_eq_one {i : Fin (n + 1)} (h : s.obj i = splitObj true) : loc s i = 1 := by
  rw [loc, ite_eq_left h]

lemma loc_eq_zero {i : Fin (n + 1)} (h : s.obj i ≠ splitObj true)
    (h' : ∃ j, i ≤ j ∧ s.obj j = splitObj true) : loc s i = 0 := by
  rw [loc, ite_eq_right h, ite_eq_left h']

lemma loc_eq_two {i : Fin (n + 1)} (h : ¬ ∃ j, i ≤ j ∧ s.obj j = splitObj true)
    (h' : ∃ j, s.obj j = splitObj true) : loc s i = 2 := by
  have : s.obj i ≠ splitObj true := fun H ↦ h ⟨i, le_rfl, H⟩
  rw [loc, ite_eq_right this, ite_eq_right h, ite_eq_left h']

lemma loc_eq_zero_of_not_exists {i : Fin (n + 1)} (h : ¬ ∃ j, s.obj j = splitObj true) :
    loc s i = 0 := by
  have h₁ : s.obj i ≠ splitObj true := fun H ↦ h ⟨i, H⟩
  have h₂ : ¬ ∃ j, i ≤ j ∧ s.obj j = splitObj true := fun ⟨j, _, H⟩ ↦ h ⟨j, H⟩
  rw [loc, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h]

lemma loc_ne_one {i : Fin (n + 1)} (h : s.obj i ≠ splitObj true) : loc s i ≠ 1 := by
  rw [loc, ite_eq_right h]
  split_ifs <;> decide

lemma monotone_loc (hs : s ∈ retract.obj (op ⦋n⦌)) : Monotone (loc s) := by
  intro i j hij
  by_cases hi : s.obj i = splitObj true
  · rw [loc_eq_one hi]
    by_cases hj : s.obj j = splitObj true
    · rw [loc_eq_one hj]
    · rw [loc_eq_two (fun ⟨l, hl, hl'⟩ ↦ hj (obj_eq_of_mem_retract hs hij hl hi hl')) ⟨i, hi⟩]
      decide
  by_cases hi' : ∃ l, i ≤ l ∧ s.obj l = splitObj true
  · rw [loc_eq_zero hi hi']
    exact Fin.zero_le _
  by_cases hi'' : ∃ l, s.obj l = splitObj true
  · rw [loc_eq_two hi' hi'', loc_eq_two (fun ⟨l, hl, hl'⟩ ↦ hi' ⟨l, hij.trans hl, hl'⟩) hi'']
  · rw [loc_eq_zero_of_not_exists hi'']
    exact Fin.zero_le _

/-- The map to the `2`-simplex that belongs to a simplex of the walking retract. -/
noncomputable def locHom (s : ComposableArrows Split.{u} n) (hs : s ∈ retract.obj (op ⦋n⦌)) :
    ⦋n⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.mkHom ⟨loc s, monotone_loc hs⟩

variable {X : SSet.{u}} {σ : X _⦋2⦌} {y : X _⦋0⦌}

/-- If the edge from `0` to `2` of a `2`-simplex is degenerate, a simplex that factors through this
edge is constant. -/
lemma map_eq_of_ne_one (hσ : X.δ 1 σ = X.σ 0 y) {m : ℕ} (g : ⦋m⦌ ⟶ ⦋2⦌)
    (hg : ∀ i, g.toOrderHom i ≠ 1) :
    X.map g.op σ = X.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op y := by
  let ψ : ⦋m⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom ⟨fun i ↦ if g.toOrderHom i = 0 then 0 else 1, by
    intro i j hij
    have := g.toOrderHom.monotone hij
    dsimp only
    split_ifs with h h' h'
    · rfl
    · exact Fin.zero_le _
    · exact absurd (Fin.le_zero_iff.1 (h' ▸ this)) h
    · rfl⟩
  have key : ∀ a : Fin 3, a ≠ 1 → a = (1 : Fin 3).succAbove (if a = 0 then (0 : Fin 2) else 1) := by
    decide
  have hψ : g = ψ ≫ SimplexCategory.δ 1 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ key _ (hg i)))
  have h₀ : ψ ≫ SimplexCategory.σ 0 = SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _))
  rw [hψ, op_comp, CategoryTheory.Functor.map_comp_apply, ← h₀, op_comp,
    CategoryTheory.Functor.map_comp_apply]
  exact congrArg (fun z ↦ X.map ψ.op z) hσ

lemma map_locHom (hσ : X.δ 1 σ = X.σ 0 y) {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (hs : s ∈ retract.obj (op ⦋n⦌)) (hs' : (nerve Split.{u}).map f.op s ∈ retract.obj (op ⦋m⦌)) :
    X.map (locHom ((nerve Split.{u}).map f.op s) hs').op σ =
      X.map f.op (X.map (locHom s hs).op σ) := by
  rw [← CategoryTheory.Functor.map_comp_apply, ← op_comp]
  let s' : ComposableArrows Split.{u} m := (nerve Split.{u}).map f.op s
  have hobj (i : Fin (m + 1)) : s'.obj i = s.obj (f.toOrderHom i) := rfl
  by_cases h : ∃ j, s'.obj j = splitObj true
  · obtain ⟨j, hj⟩ := h
    suffices H : locHom ((nerve Split.{u}).map f.op s) hs' = f ≫ locHom s hs by rw [H]
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
    change loc s' i = loc s (f.toOrderHom i)
    by_cases hi : s'.obj i = splitObj true
    · rw [loc_eq_one hi, loc_eq_one (s := s) (i := f.toOrderHom i) ((hobj i).symm.trans hi)]
    obtain hij | hij := le_total i j
    · rw [loc_eq_zero hi ⟨j, hij, hj⟩,
        loc_eq_zero (s := s) (i := f.toOrderHom i) hi ⟨_, f.toOrderHom.monotone hij, hj⟩]
    · have H : ¬ ∃ l, f.toOrderHom i ≤ l ∧ s.obj l = splitObj true := fun ⟨l, hl, hl'⟩ ↦
        hi (obj_eq_of_mem_retract hs (f.toOrderHom.monotone hij) hl hj hl')
      rw [loc_eq_two (fun ⟨l, hl, hl'⟩ ↦ H ⟨_, f.toOrderHom.monotone hl, hl'⟩) ⟨j, hj⟩,
        loc_eq_two H ⟨_, hj⟩]
  · exact (map_eq_of_ne_one hσ (locHom _ hs') fun i ↦
        loc_ne_one (s := s') (i := i) fun hi ↦ h ⟨i, hi⟩).trans
      (map_eq_of_ne_one hσ (f ≫ locHom s hs) fun i ↦
        loc_ne_one (s := s) (i := f.toOrderHom i) fun hi ↦ h ⟨i, hi⟩).symm

/-- The map from the walking retract given by a `2`-simplex whose edge from `0` to `2` is
degenerate. -/
noncomputable def fromRetract (hσ : X.δ 1 σ = X.σ 0 y) : (retract.{u} : SSet.{u}) ⟶ X where
  app n := ↾fun s ↦ X.map (locHom (n := n.unop.len) s.val s.property).op σ
  naturality a b f := by
    induction a using Opposite.rec with | op a
    induction b using Opposite.rec with | op b
    ext ⟨s, hs⟩
    exact map_locHom hσ f.unop hs (retract.map f hs)

end Extension

end SSet.WalkingSplitIdempotent

namespace SSet

open WalkingIdempotent WalkingSplitIdempotent

/-- **A retract in a quasicategory is homotopy coherent.** If `h` exhibits the identity of `y` as a
composite of `s : y ⟶ x` and `r : x ⟶ y`, the `2`-simplex of `h` extends to the nerve of the
walking split idempotent. The object of the walking idempotent goes to `x` and the image of the
idempotent goes to `y`. -/
public theorem Edge.CompStruct.exists_nerve_karoubi_app_eq {X : SSet.{u}} [Quasicategory X]
    {x y : X _⦋0⦌} {s : Edge y x} {r : Edge x y} (h : CompStruct s r (Edge.id y)) :
    ∃ G : nerve (Karoubi WalkingIdempotent.{u}) ⟶ X,
      G.app (Opposite.op ⦋2⦌) (ComposableArrows.mk₂
        (Karoubi.decompId_i (⟨.pt, idem, idem_comp_idem⟩ : Karoubi WalkingIdempotent.{u}))
        (Karoubi.decompId_p _)) = h.simplex := by
  have hσ : X.δ 1 h.simplex = X.σ 0 y := h.d₁
  have : InnerFibration (terminal.from X) := (quasicategory_iff_innerFibration X).1 inferInstance
  have hl : HasLiftingProperty (retract.{u}).ι (terminal.from X) :=
    innerAnodyneExtensions_retract_ι _ (mem_innerFibrations _)
  have sq : CommSq (fromRetract hσ) (retract.{u}).ι (terminal.from X) (terminal.from _) :=
    ⟨Subsingleton.elim _ _⟩
  refine ⟨sq.lift, ?_⟩
  let t : ComposableArrows (Karoubi WalkingIdempotent.{u}) 2 := ComposableArrows.mk₂
    (Karoubi.decompId_i ⟨.pt, idem, idem_comp_idem⟩) (Karoubi.decompId_p _)
  have t₀ : t.obj 0 = splitObj false := rfl
  have t₁ : t.obj 1 = splitObj true := rfl
  have t₂ : t.obj 2 = splitObj false := rfl
  have hf : splitObj.{u} false ≠ splitObj true := fun h ↦ by cases splitObj_injective h
  have ht : t ∈ retract.obj (Opposite.op ⦋2⦌) := by
    rw [mem_retract_iff]
    intro i j hij hi hj
    have key : ∀ i : Fin 3, t.obj i = splitObj true → i = 1 := by
      intro i hi
      fin_cases i
      · exact absurd (t₀.symm.trans hi) hf
      · rfl
      · exact absurd (t₂.symm.trans hi) hf
    obtain rfl := key i hi
    obtain rfl := key j hj
    obtain ⟨e, he⟩ := map_eq_eqToHom t rfl (homOfLE hij)
    rw [he]
    exact eqToHom_ne_idemHom e hi
  have hloc : locHom t ht = 𝟙 _ := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
    change loc t i = i
    fin_cases i
    · exact loc_eq_zero (fun h ↦ hf (t₀.symm.trans h)) ⟨1, by decide, t₁⟩
    · exact loc_eq_one t₁
    · refine loc_eq_two ?_ ⟨1, t₁⟩
      rintro ⟨l, hl, hl'⟩
      obtain rfl : l = 2 := le_antisymm (Fin.le_last _) hl
      exact hf (t₂.symm.trans hl')
  have := congrArg (fun F : (retract.{u} : SSet.{u}) ⟶ X ↦ F.app (Opposite.op ⦋2⦌) ⟨t, ht⟩)
    sq.fac_left
  refine this.trans ?_
  change X.map (locHom t ht).op h.simplex = _
  rw [hloc]
  simp

end SSet
