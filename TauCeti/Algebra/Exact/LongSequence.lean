/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Long exact sequences of additive groups, rotation, and the four and five lemmas

A `ℕ`-indexed long exact sequence of additive groups
`0 → A⁰ → B⁰ → C⁰ → A¹ → B¹ → C¹ → ⋯` is packaged as `TauCeti.LongExactSeq`, together with
morphisms `TauCeti.LongExactSeq.Hom` commuting with all maps. Commutativity of addition is not
needed anywhere: all diagram chases hold for arbitrary `AddGroup`s.

Prepending a trivial group `PUnit` shifts the three columns cyclically (`LongExactSeq.rotate`),
turning `(Aⁿ, Bⁿ, Cⁿ)` into `(Cⁿ⁻¹, Aⁿ, Bⁿ)`. This rotation reduces all positions of the four
and five lemmas to a single chase.

## Main definitions

* `TauCeti.LongExactSeq`: a `ℕ`-indexed long exact sequence of additive groups.
* `TauCeti.LongExactSeq.Hom`: a morphism `(a, b, c)` between two long exact sequences.
* `TauCeti.LongExactSeq.rotate`, `TauCeti.LongExactSeq.rotateMap`,
  `TauCeti.LongExactSeq.Hom.rotate`: one-step rotation prepending `0` in degree `0`.
* `TauCeti.BijectiveUpTo`: for a graded family of maps `f n : A n → B n`, the first `r`
  conditions in the sequence `f 0` injective, `f 0` surjective, `f 1` injective, ….

## Main results

* `TauCeti.forall_bijective_iff_forall_bijectiveUpTo`: `∀ n, Bijective (f n)` is equivalent to
  `∀ r, BijectiveUpTo f r`.
* `TauCeti.LongExactSeq.Hom.four_lemma`: if `b` satisfies `BijectiveUpTo · r` and `c` satisfies
  `BijectiveUpTo · (r - 1)`, then `a` satisfies `BijectiveUpTo · r`.
* `TauCeti.LongExactSeq.Hom.five_lemma`: if every `c n` is bijective, then every `b n` is
  bijective if and only if every `a n` is bijective.
* `TauCeti.LongExactSeq.Hom.bijective_succ_family`: for a family of morphisms into sequences
  `L' i`, if the connecting maps `δ n` are surjective and the product maps in `B n` and `C n` are
  bijective, then the product map in `A (n + 1)` is bijective.

## Provenance

Adapted from `New.Variety.LongExactSeq`, `New.Variety.LongExactSeq.Hom`,
`New.Variety.LongExactSeq.rotate`, `New.Variety.LongExactSeq.rotateMap`,
`New.Variety.LongExactSeq.Hom.rotate`, `New.Variety.BijectiveUpTo`,
`New.Variety.allBijective_iff_forall_bijectiveUpTo`, `New.Variety.LongExactSeq.Hom.four_lemma`,
`New.Variety.LongExactSeq.Hom.five_lemma`, and `New.Variety.LongExactSeq.Hom.bijective_succ_family`
in `grh/src/Lib/General/Algebra/LongExactSequences.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from bundled `AddCommGrpCat` objects to
arbitrary unbundled `AddGroup`s with zero category-theory dependencies.
-/

public section

open Function

namespace TauCeti

/-- A `ℕ`-indexed long exact sequence of additive groups
`0 → A⁰ → B⁰ → C⁰ → A¹ → B¹ → C¹ → ⋯`. -/
structure LongExactSeq.{u} where
  /-- The first column of additive groups. -/
  A : ℕ → Type u
  /-- The middle column of additive groups. -/
  B : ℕ → Type u
  /-- The third column of additive groups. -/
  C : ℕ → Type u
  /-- The `AddGroup` structure on `A n`. -/
  [instA : ∀ n, AddGroup (A n)]
  /-- The `AddGroup` structure on `B n`. -/
  [instB : ∀ n, AddGroup (B n)]
  /-- The `AddGroup` structure on `C n`. -/
  [instC : ∀ n, AddGroup (C n)]
  /-- The maps `A n →+ B n`. -/
  f (n : ℕ) : A n →+ B n
  /-- The maps `B n →+ C n`. -/
  g (n : ℕ) : B n →+ C n
  /-- The connecting maps `C n →+ A (n + 1)`. -/
  δ (n : ℕ) : C n →+ A (n + 1)
  /-- Exactness at `A 0`: `f 0` is injective. -/
  injective_f : Injective (f 0)
  /-- Exactness at `B n`. -/
  exact_f_g (n : ℕ) : Exact (f n) (g n)
  /-- Exactness at `C n`. -/
  exact_g_delta (n : ℕ) : Exact (g n) (δ n)
  /-- Exactness at `A (n + 1)`. -/
  exact_delta_f (n : ℕ) : Exact (δ n) (f (n + 1))

attribute [instance] LongExactSeq.instA LongExactSeq.instB LongExactSeq.instC

/-- For a graded family of maps `f n : A n → B n`, the first `r` of the conditions:
`f 0` injective, `f 0` surjective, `f 1` injective, `f 1` surjective, and so on. -/
@[expose]
def BijectiveUpTo {A B : ℕ → Type*} (f : ∀ n : ℕ, A n → B n) (r : ℕ) : Prop :=
  ∀ n : ℕ, (2 * n < r → Injective (f n)) ∧ (2 * n + 1 < r → Surjective (f n))

/-- `BijectiveUpTo f 0` holds vacuously for every graded family `f`. -/
@[simp]
theorem bijectiveUpTo_zero {A B : ℕ → Type*} (f : ∀ n : ℕ, A n → B n) : BijectiveUpTo f 0 :=
  fun _ ↦ ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- If `BijectiveUpTo f r` holds and `2 * n < r`, then `f n` is injective. -/
theorem BijectiveUpTo.injective {A B : ℕ → Type*} {f : ∀ n : ℕ, A n → B n} {r n : ℕ}
    (h : BijectiveUpTo f r) (hn : 2 * n < r) : Injective (f n) :=
  (h n).1 hn

/-- If `BijectiveUpTo f r` holds and `2 * n + 1 < r`, then `f n` is surjective. -/
theorem BijectiveUpTo.surjective {A B : ℕ → Type*} {f : ∀ n : ℕ, A n → B n} {r n : ℕ}
    (h : BijectiveUpTo f r) (hn : 2 * n + 1 < r) : Surjective (f n) :=
  (h n).2 hn

/-- If `BijectiveUpTo f r` holds and `2 * n + 1 < r`, then `f n` is bijective. -/
theorem BijectiveUpTo.bijective {A B : ℕ → Type*} {f : ∀ n : ℕ, A n → B n} {r n : ℕ}
    (h : BijectiveUpTo f r) (hn : 2 * n + 1 < r) : Bijective (f n) :=
  ⟨h.injective (Nat.lt_of_succ_lt hn), h.surjective hn⟩

/-- `BijectiveUpTo f` is antitone in the bound `r`. -/
theorem BijectiveUpTo.mono {A B : ℕ → Type*} {f : ∀ n : ℕ, A n → B n} {r s : ℕ}
    (h : BijectiveUpTo f r) (hsr : s ≤ r) : BijectiveUpTo f s :=
  fun _ ↦ ⟨fun hn ↦ h.injective (hn.trans_le hsr), fun hn ↦ h.surjective (hn.trans_le hsr)⟩

/-- Every map `f n` is bijective if and only if `BijectiveUpTo f r` holds for all `r : ℕ`. -/
theorem forall_bijective_iff_forall_bijectiveUpTo {A B : ℕ → Type*} {f : ∀ n : ℕ, A n → B n} :
    (∀ n, Bijective (f n)) ↔ ∀ r : ℕ, BijectiveUpTo f r :=
  ⟨fun h _ n ↦ ⟨fun _ ↦ (h n).injective, fun _ ↦ (h n).surjective⟩,
    fun h n ↦ ⟨(h (2 * n + 2)).injective (by omega), (h (2 * n + 2)).surjective (by omega)⟩⟩

namespace LongExactSeq

universe u v

/-- A morphism `(a, b, c)` between two long exact sequences `L` and `L'`. -/
structure Hom (L : LongExactSeq.{u}) (L' : LongExactSeq.{v})
    (a : ∀ n : ℕ, L.A n →+ L'.A n) (b : ∀ n : ℕ, L.B n →+ L'.B n)
    (c : ∀ n : ℕ, L.C n →+ L'.C n) : Prop where
  /-- Commutativity of the `f`-squares. -/
  comm_f (n : ℕ) (x : L.A n) : b n (L.f n x) = L'.f n (a n x)
  /-- Commutativity of the `g`-squares. -/
  comm_g (n : ℕ) (x : L.B n) : c n (L.g n x) = L'.g n (b n x)
  /-- Commutativity of the connecting-map squares. -/
  comm_delta (n : ℕ) (x : L.C n) : a (n + 1) (L.δ n x) = L'.δ n (c n x)

/-- One-step rotation of `L`: prepends `0` in degree `0`, placing `(Cⁿ⁻¹, Aⁿ, Bⁿ)` in degree `n`. -/
@[expose]
def rotate (L : LongExactSeq.{u}) : LongExactSeq.{u} where
  A
    | 0 => PUnit.{u + 1}
    | n + 1 => L.C n
  B := L.A
  C := L.B
  instA
    | 0 => inferInstanceAs (AddGroup PUnit.{u + 1})
    | n + 1 => L.instC n
  instB := L.instA
  instC := L.instB
  f
    | 0 => 0
    | n + 1 => L.δ n
  g := L.f
  δ := L.g
  injective_f := fun _ _ _ ↦ rfl
  exact_f_g
    | 0 => fun x ↦ by
      simp only [AddMonoidHom.zero_apply, Set.mem_range, exists_const, eq_comm (a := (0 : L.A 0))]
      exact ⟨fun h ↦ L.injective_f (h.trans (map_zero (L.f 0)).symm), fun h ↦ h ▸ map_zero _⟩
    | n + 1 => L.exact_delta_f n
  exact_g_delta := L.exact_f_g
  exact_delta_f := L.exact_g_delta

/-- In degree `0`, the first column of `L.rotate` is `PUnit`. -/
@[simp]
theorem rotate_A_zero (L : LongExactSeq.{u}) : L.rotate.A 0 = PUnit.{u + 1} := rfl

/-- In degree `n + 1`, the first column of `L.rotate` is `L.C n`. -/
@[simp]
theorem rotate_A_succ (L : LongExactSeq.{u}) (n : ℕ) : L.rotate.A (n + 1) = L.C n := rfl

/-- The middle column of `L.rotate` is `L.A`. -/
@[simp]
theorem rotate_B (L : LongExactSeq.{u}) (n : ℕ) : L.rotate.B n = L.A n := rfl

/-- The third column of `L.rotate` is `L.B`. -/
@[simp]
theorem rotate_C (L : LongExactSeq.{u}) (n : ℕ) : L.rotate.C n = L.B n := rfl

/-- In degree `0`, the `f`-map of `L.rotate` is `0`. -/
@[simp]
theorem rotate_f_zero (L : LongExactSeq.{u}) : L.rotate.f 0 = 0 := rfl

/-- In degree `n + 1`, the `f`-map of `L.rotate` is `L.δ n`. -/
@[simp]
theorem rotate_f_succ (L : LongExactSeq.{u}) (n : ℕ) : L.rotate.f (n + 1) = L.δ n := rfl

/-- The `g`-map of `L.rotate` is `L.f`. -/
@[simp]
theorem rotate_g (L : LongExactSeq.{u}) (n : ℕ) : L.rotate.g n = L.f n := rfl

/-- The connecting map `δ` of `L.rotate` is `L.g`. -/
@[simp]
theorem rotate_delta (L : LongExactSeq.{u}) (n : ℕ) : L.rotate.δ n = L.g n := rfl

/-- Shifts a third-column map `c` to the first column of the rotated sequences (`0` in degree `0`,
`c n` in degree `n + 1`). -/
@[expose]
def rotateMap {L : LongExactSeq.{u}} {L' : LongExactSeq.{v}}
    (c : ∀ n : ℕ, L.C n →+ L'.C n) : ∀ n : ℕ, L.rotate.A n →+ L'.rotate.A n
  | 0 => 0
  | n + 1 => c n

/-- In degree `0`, `rotateMap c` is the zero homomorphism. -/
@[simp]
theorem rotateMap_zero {L : LongExactSeq.{u}} {L' : LongExactSeq.{v}}
    (c : ∀ n : ℕ, L.C n →+ L'.C n) : rotateMap c 0 = 0 := rfl

/-- In degree `n + 1`, `rotateMap c` is `c n`. -/
@[simp]
theorem rotateMap_succ {L : LongExactSeq.{u}} {L' : LongExactSeq.{v}}
    (c : ∀ n : ℕ, L.C n →+ L'.C n) (n : ℕ) : rotateMap c (n + 1) = c n := rfl

/-- `rotateMap c n` is injective whenever `c m` is injective for `n = m + 1`. -/
theorem rotateMap_injective {L : LongExactSeq.{u}} {L' : LongExactSeq.{v}}
    (c : ∀ m : ℕ, L.C m →+ L'.C m) {n : ℕ}
    (hc : ∀ m : ℕ, n = m + 1 → Injective (c m)) : Injective (rotateMap c n) := by
  cases n with
  | zero => exact fun _ _ _ ↦ rfl
  | succ m => exact hc m rfl

/-- `rotateMap c n` is surjective whenever `c m` is surjective for `n = m + 1`. -/
theorem rotateMap_surjective {L : LongExactSeq.{u}} {L' : LongExactSeq.{v}}
    (c : ∀ m : ℕ, L.C m →+ L'.C m) {n : ℕ}
    (hc : ∀ m : ℕ, n = m + 1 → Surjective (c m)) : Surjective (rotateMap c n) := by
  cases n with
  | zero => exact fun _ ↦ ⟨0, rfl⟩
  | succ m => exact hc m rfl

namespace Hom

variable {L : LongExactSeq.{u}} {L' : LongExactSeq.{v}}
  {a : ∀ n : ℕ, L.A n →+ L'.A n} {b : ∀ n : ℕ, L.B n →+ L'.B n}
  {c : ∀ n : ℕ, L.C n →+ L'.C n}

/-- Rotation of a morphism `(a, b, c)` of long exact sequences to `(rotateMap c, a, b)`. -/
theorem rotate (h : Hom L L' a b c) : Hom L.rotate L'.rotate (rotateMap c) a b where
  comm_f
    | 0, _ => map_zero (a 0)
    | n + 1, x => h.comm_delta n x
  comm_g := h.comm_f
  comm_delta := h.comm_g

/-- Injectivity chase: if `a n` is surjective and `b n` is injective, any `x : L.C n` killed by
both `c n` and `L.δ n` is zero. -/
theorem eq_zero_of_delta_eq_zero (h : Hom L L' a b c) {n : ℕ} (ha : Surjective (a n))
    (hb : Injective (b n)) {x : L.C n} (hc : c n x = 0) (hδ : L.δ n x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := (L.exact_g_delta n x).mp hδ
  have hgbz : L'.g n (b n z) = 0 := by rw [← h.comm_g, hc]
  obtain ⟨w', hw'⟩ := (L'.exact_f_g n (b n z)).mp hgbz
  obtain ⟨w, rfl⟩ := ha w'
  have hzw : L.f n w = z := hb (by rw [h.comm_f, hw'])
  rw [← hzw, (L.exact_f_g n).apply_apply_eq_zero]

/-- Surjectivity chase: if `a n` is surjective, `a (n + 1)` is injective, and `c n x = L'.g n y`,
then some `z : L.B n` satisfies `b n z = y` and `L.g n z = x`. -/
theorem exists_preimage (h : Hom L L' a b c) {n : ℕ} (ha : Surjective (a n))
    (ha_inj : Injective (a (n + 1))) (y : L'.B n) (x : L.C n) (hxy : c n x = L'.g n y) :
    ∃ z : L.B n, b n z = y ∧ L.g n z = x := by
  have hδ : L.δ n x = 0 := (map_eq_zero_iff _ ha_inj).mp <| by
    rw [h.comm_delta, hxy, (L'.exact_g_delta n).apply_apply_eq_zero]
  obtain ⟨z, hz⟩ := (L.exact_g_delta n x).mp hδ
  obtain ⟨w', hw'⟩ :=
    (L'.exact_f_g n (y - b n z)).mp (by rw [map_sub, ← h.comm_g, hz, hxy, sub_self])
  obtain ⟨w, rfl⟩ := ha w'
  refine ⟨L.f n w + z, ?_, ?_⟩
  · rw [map_add, h.comm_f, hw', sub_add_cancel]
  · rw [map_add, (L.exact_f_g n).apply_apply_eq_zero, zero_add, hz]

/-- **Four lemma** for a morphism of long exact sequences: if `b` satisfies `BijectiveUpTo · r`
and `c` satisfies `BijectiveUpTo · (r - 1)`, then `a` satisfies `BijectiveUpTo · r`. -/
theorem four_lemma (h : Hom L L' a b c) {r : ℕ} (hb : BijectiveUpTo (fun n ↦ b n) r)
    (hc : BijectiveUpTo (fun n ↦ c n) (r - 1)) : BijectiveUpTo (fun n ↦ a n) r := by
  refine fun n ↦ ⟨fun hn ↦ ?_, fun hn y ↦ ?_⟩
  · refine (injective_iff_map_eq_zero (a n)).mpr fun x hx ↦ ?_
    have hfx : L.f n x = 0 := hb.injective hn (by rw [h.comm_f, hx, map_zero, map_zero])
    have hb_prev : Surjective (rotateMap (L := L.rotate) (L' := L'.rotate) b n) :=
      rotateMap_surjective _ fun m hm ↦ hb.surjective (by omega)
    have hc_prev : Injective (rotateMap c n) :=
      rotateMap_injective c fun m hm ↦ hc.injective (by omega)
    exact h.rotate.rotate.eq_zero_of_delta_eq_zero hb_prev hc_prev hx hfx
  · obtain ⟨x, hx⟩ := hb.surjective hn (L'.f n y)
    have hc_prev : Surjective (rotateMap c n) :=
      rotateMap_surjective c fun m hm ↦ hc.surjective (by omega)
    obtain ⟨z, hz, -⟩ :=
      h.rotate.exists_preimage (n := n) hc_prev (hc.injective (by omega)) y x hx
    exact ⟨z, hz⟩

/-- **Five lemma** for a morphism of long exact sequences: if every `c n` is bijective, then
every `b n` is bijective if and only if every `a n` is bijective. -/
theorem five_lemma (h : Hom L L' a b c) (hc : ∀ n, Bijective (c n)) :
    (∀ n, Bijective (b n)) ↔ ∀ n, Bijective (a n) := by
  refine ⟨fun hb ↦ ?_, fun ha ↦ ?_⟩
  · rw [forall_bijective_iff_forall_bijectiveUpTo] at hb hc ⊢
    exact fun r ↦ h.four_lemma (hb r) (hc (r - 1))
  · have hc' : ∀ m, Bijective (rotateMap c m) := fun m ↦
      ⟨rotateMap_injective c fun k _ ↦ (hc k).injective,
        rotateMap_surjective c fun k _ ↦ (hc k).surjective⟩
    have hb_upTo (r : ℕ) :
        BijectiveUpTo (fun m ↦ rotateMap (L := L.rotate) (L' := L'.rotate) b m) r :=
      h.rotate.rotate.four_lemma (forall_bijective_iff_forall_bijectiveUpTo.mp hc' r)
        (forall_bijective_iff_forall_bijectiveUpTo.mp ha (r - 1))
    exact fun n ↦ forall_bijective_iff_forall_bijectiveUpTo.mpr hb_upTo (n + 1)

/-- For a family of morphisms `(a i, b i, c i) : L → L' i`, if the connecting maps `δ n` are
surjective in `L` and every `L' i` and the product maps into `Π i, (L' i).B n` and
`Π i, (L' i).C n` are bijective, then the product map into `Π i, (L' i).A (n + 1)` is bijective. -/
theorem bijective_succ_family {ι : Type*} {L' : ι → LongExactSeq.{v}} {n : ℕ}
    {a : ∀ i, ∀ n, L.A n →+ (L' i).A n} {b : ∀ i, ∀ n, L.B n →+ (L' i).B n}
    {c : ∀ i, ∀ n, L.C n →+ (L' i).C n} (hom : ∀ i, Hom L (L' i) (a i) (b i) (c i))
    (hb : Bijective (fun x i ↦ b i n x)) (hc : Bijective (fun x i ↦ c i n x))
    (hδ : Surjective (L.δ n)) (hδ' : ∀ i, Surjective ((L' i).δ n)) :
    Bijective (fun x i ↦ a i (n + 1) x) := by
  refine ⟨(injective_iff_map_eq_zero (AddMonoidHom.pi fun i ↦ a i (n + 1))).mpr fun x hx ↦ ?_,
    fun y ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hδ x
    have hdelta (i : ι) : (L' i).δ n (c i n w) = 0 :=
      ((hom i).comm_delta n w).symm.trans (congrFun hx i)
    choose v hv using fun i ↦ ((L' i).exact_g_delta n _).mp (hdelta i)
    obtain ⟨z, rfl⟩ := hb.surjective v
    have hgz : L.g n z = w := hc.injective (funext fun i ↦ ((hom i).comm_g n z).trans (hv i))
    exact (L.exact_g_delta n w).mpr ⟨z, hgz⟩
  · choose u hu using fun i ↦ hδ' i (y i)
    obtain ⟨w, rfl⟩ := hc.surjective u
    exact ⟨L.δ n w, funext fun i ↦ ((hom i).comm_delta n w).trans (hu i)⟩

end Hom

end LongExactSeq

end TauCeti
