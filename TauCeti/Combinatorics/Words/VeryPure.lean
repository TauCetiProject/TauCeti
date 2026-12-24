/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Language
public import Mathlib.Data.List.Rotate
public import Mathlib.InformationTheory.Coding.UniquelyDecodable

/-!
# Very pure sets of words

Let `B` be a set of words over an alphabet, and `B∗` the set of concatenations of finite lists of
words of `B` (the Kleene star of the language `B`). The set `B` freely generates `B∗` when every
word of `B∗` has only one factorization into words of `B`; this is Mathlib's
`InformationTheory.IsUniquelyDecodable`. It is *very pure* (`Language.IsVeryPure`) when moreover
the factorization is unique for words written on a circle: if `w = b₁ ⋯ b_k` with `b_i ∈ B` and
the rotation of `w` by `i < |w|` is again in `B∗`, then the cut at `i` falls between two factors.

Very purity is what makes it possible to count the words of `B∗` up to rotation, since a rotation
of a word of `B∗` that stays in `B∗` only permutes its factors cyclically.

## Main statements

* `Language.isVeryPure_iff`: a uniquely decodable set `B` is very pure exactly when `uv ∈ B∗` and
  `vu ∈ B∗` imply `u ∈ B∗` and `v ∈ B∗`.
* `Language.IsVeryPure.comap`: the preimage of a very pure set under a map of alphabets
  (`Language.comap`) is very pure. The map need not be injective.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd edition, Cambridge University Press
  (2012), §4.7, Proposition 4.7.12, pp. 582–583.
-/

public section

open scoped Computability

namespace Language

variable {α β : Type*} {B : Language α}

/-! ### Change of alphabet -/

/-- The preimage of a language under a map `f` of alphabets: the words whose letterwise image under
`f` lies in the language. -/
def comap (f : α → β) (C : Language β) : Language α :=
  {w | w.map f ∈ C}

@[simp] theorem mem_comap {f : α → β} {C : Language β} {w : List α} :
    w ∈ C.comap f ↔ w.map f ∈ C :=
  Iff.rfl

/-- Taking preimages under a map of alphabets commutes with the Kleene star: a factorization of the
image of a word cuts the word itself. -/
@[simp] theorem comap_kstar (f : α → β) (C : Language β) : C∗.comap f = (C.comap f)∗ := by
  ext w
  rw [mem_comap]
  constructor
  · rintro ⟨L, hw, hL⟩
    induction L generalizing w with
    | nil =>
      obtain rfl : w = [] := by simpa using hw
      exact nil_mem_kstar _
    | cons b L ih =>
      rw [List.flatten_cons, List.map_eq_append_iff] at hw
      obtain ⟨u, v, rfl, rfl, hv⟩ := hw
      have hu : u ∈ (C.comap f)∗ := (le_kstar : C.comap f ≤ _) (hL _ List.mem_cons_self)
      rw [← kstar_mul_kstar]
      exact append_mem_mul hu (ih v hv fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))
  · rintro ⟨L, rfl, hL⟩
    rw [List.map_flatten]
    exact join_mem_kstar (by simpa using hL)

/-- The preimage of a uniquely decodable language under a map of alphabets is uniquely decodable.
The map need not be injective. -/
theorem isUniquelyDecodable_comap {C : Language β}
    (hC : InformationTheory.IsUniquelyDecodable C) (f : α → β) :
    InformationTheory.IsUniquelyDecodable (C.comap f) := by
  intro L₁ L₂ h₁ h₂ h
  have hmap : L₁.map (List.map f) = L₂.map (List.map f) :=
    hC _ _ (List.forall_mem_map.2 h₁) (List.forall_mem_map.2 h₂) (by
      simp only [← List.map_flatten, h])
  refine List.eq_iff_flatten_eq.2 ⟨h, ?_⟩
  simpa [Function.comp_def] using congrArg (List.map List.length) hmap

/-! ### Very pure languages -/

/-- A set `B` of words is *very pure* if it freely generates the set `B∗` of concatenations of
words of `B`, and `B∗` has unique circular factorization: whenever the rotation of
`w = b₁ ⋯ b_k`, `b_i ∈ B`, by some `i < |w|` is in `B∗`, the cut at `i` falls between two factors,
that is `i = |b₁ ⋯ b_j|` for some `j ≤ k`. -/
def IsVeryPure (B : Language α) : Prop :=
  InformationTheory.IsUniquelyDecodable B ∧
    ∀ L : List (List α), (∀ b ∈ L, b ∈ B) → ∀ i < L.flatten.length,
      L.flatten.rotate i ∈ B∗ → ∃ j ≤ L.length, (L.take j).flatten.length = i

theorem isVeryPure_def :
    B.IsVeryPure ↔ InformationTheory.IsUniquelyDecodable B ∧
      ∀ L : List (List α), (∀ b ∈ L, b ∈ B) → ∀ i < L.flatten.length,
        L.flatten.rotate i ∈ B∗ → ∃ j ≤ L.length, (L.take j).flatten.length = i := by
  rw [IsVeryPure]

/-- A very pure set freely generates its Kleene star. -/
theorem IsVeryPure.isUniquelyDecodable (hB : B.IsVeryPure) :
    InformationTheory.IsUniquelyDecodable B :=
  (isVeryPure_def.1 hB).1

/-- Unique circular factorization in a very pure set: a rotation of a product of words of `B` that
is again such a product starts at the beginning of a factor. -/
theorem IsVeryPure.exists_length_flatten_take_eq (hB : B.IsVeryPure) {L : List (List α)}
    (hL : ∀ b ∈ L, b ∈ B) {i : ℕ} (hi : i < L.flatten.length) (h : L.flatten.rotate i ∈ B∗) :
    ∃ j ≤ L.length, (L.take j).flatten.length = i :=
  (isVeryPure_def.1 hB).2 L hL i hi h

/-- If `B` is very pure and both concatenations `uv` and `vu` are in `B∗`, then so are `u` and
`v`. -/
theorem IsVeryPure.mem_kstar_of_append_mem (hB : B.IsVeryPure) {u v : List α} (huv : u ++ v ∈ B∗)
    (hvu : v ++ u ∈ B∗) : u ∈ B∗ ∧ v ∈ B∗ := by
  rcases eq_or_ne v [] with rfl | hv
  · exact ⟨by simpa using huv, nil_mem_kstar _⟩
  obtain ⟨L, hw, hL⟩ := mem_kstar.1 huv
  obtain ⟨j, -, hj⟩ := hB.exists_length_flatten_take_eq hL (i := u.length)
    (by simpa [← hw] using List.length_pos_iff.2 hv)
    (by rwa [← hw, List.rotate_append_length_eq])
  rw [← L.take_append_drop j, List.flatten_append] at hw
  obtain ⟨rfl, rfl⟩ := List.append_inj hw hj.symm
  exact ⟨join_mem_kstar fun b hb ↦ hL b (List.mem_of_mem_take hb),
    join_mem_kstar fun b hb ↦ hL b (List.mem_of_mem_drop hb)⟩

/-- A uniquely decodable set `B` is very pure exactly when `uv ∈ B∗` and `vu ∈ B∗` imply `u ∈ B∗`
and `v ∈ B∗`. -/
theorem isVeryPure_iff :
    B.IsVeryPure ↔ InformationTheory.IsUniquelyDecodable B ∧
      ∀ u v : List α, u ++ v ∈ B∗ → v ++ u ∈ B∗ → u ∈ B∗ ∧ v ∈ B∗ := by
  refine ⟨fun hB ↦ ⟨hB.isUniquelyDecodable, fun _ _ ↦ hB.mem_kstar_of_append_mem⟩, ?_⟩
  rintro ⟨hdec, hcut⟩
  refine isVeryPure_def.2 ⟨hdec, fun L hL i hi hrot ↦ ?_⟩
  rw [List.rotate_eq_drop_append_take hi.le] at hrot
  obtain ⟨⟨L₁, h₁, hL₁⟩, ⟨L₂, h₂, hL₂⟩⟩ := hcut (L.flatten.take i) (L.flatten.drop i)
    (by simpa using join_mem_kstar hL) hrot
  obtain rfl : L = L₁ ++ L₂ := hdec _ _ hL
    (fun b hb ↦ (List.mem_append.1 hb).elim (hL₁ b) (hL₂ b))
    (by rw [List.flatten_append, ← h₁, ← h₂, List.take_append_drop])
  refine ⟨L₁.length, by simp, ?_⟩
  rw [List.take_left, ← h₁, List.length_take_of_le hi.le]

/-- The preimage of a very pure language under a map of alphabets is very pure. The map need not be
injective. -/
theorem IsVeryPure.comap {C : Language β} (hC : C.IsVeryPure) (f : α → β) :
    (C.comap f).IsVeryPure := by
  refine isVeryPure_iff.2 ⟨isUniquelyDecodable_comap hC.isUniquelyDecodable f,
    fun u v huv hvu ↦ ?_⟩
  simp only [← comap_kstar, mem_comap, List.map_append] at huv hvu ⊢
  exact hC.mem_kstar_of_append_mem huv hvu

end Language
