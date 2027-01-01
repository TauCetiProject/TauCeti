/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Logic.Function.BijectiveUpTo
import Mathlib.Algebra.FiveLemma
import TauCeti.Algebra.Exact.Pi

/-!
# Long exact sequences of additive groups, rotation, and the four and five lemmas

A `ℕ`-indexed long exact sequence of additive groups
`0 → A⁰ → B⁰ → C⁰ → A¹ → B¹ → C¹ → ⋯` is packaged as `TauCeti.LongExactSeq`, together with
morphisms `TauCeti.LongExactSeq.IsHom` commuting with all maps. Commutativity of addition is not
needed anywhere: all diagram chases hold for arbitrary `AddGroup`s.

Prepending a trivial group `PUnit` shifts the three columns cyclically (`LongExactSeq.rotate`),
turning `(Aⁿ, Bⁿ, Cⁿ)` into `(Cⁿ⁻¹, Aⁿ, Bⁿ)`. This rotation reduces all positions of the four
and five lemmas to the four lemmas of `Mathlib.Algebra.FiveLemma`, applied in one column.

## Main definitions

* `TauCeti.LongExactSeq`: a `ℕ`-indexed long exact sequence of additive groups.
* `TauCeti.LongExactSeq.IsHom`: a morphism `(a, b, c)` between two long exact sequences.
* `TauCeti.LongExactSeq.rotate`, `TauCeti.LongExactSeq.rotateMap`,
  `TauCeti.LongExactSeq.IsHom.rotate`: one-step rotation prepending `0` in degree `0`.

## Main results

* `TauCeti.LongExactSeq.IsHom.four_lemma`: if `b` satisfies `BijectiveUpTo · r` and `c` satisfies
  `BijectiveUpTo · (r - 1)`, then `a` satisfies `BijectiveUpTo · r`.
* `TauCeti.LongExactSeq.IsHom.four_lemma_mid`: if `a` satisfies `BijectiveUpTo · (r + 1)` and `c`
  satisfies `BijectiveUpTo · r`, then `b` satisfies `BijectiveUpTo · r`.
* `TauCeti.LongExactSeq.IsHom.five_lemma`: if every `c n` is bijective, then every `b n` is
  bijective if and only if every `a n` is bijective.
* `TauCeti.LongExactSeq.IsHom.bijective_succ_family`: for a family of morphisms into sequences
  `L' i`, if the connecting maps `δ n` are surjective, the product map in `B n` is surjective and
  the product map in `C n` is bijective, then the product map in `A (n + 1)` is bijective.

## Provenance

Adapted from `New.Variety.LongExactSeq`, `New.Variety.LongExactSeq.Hom`,
`New.Variety.LongExactSeq.rotate`, `New.Variety.LongExactSeq.rotateMap`,
`New.Variety.LongExactSeq.Hom.rotate`, `New.Variety.LongExactSeq.Hom.four_lemma`,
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

namespace LongExactSeq

universe u v

/-- A morphism `(a, b, c)` between two long exact sequences `L` and `L'`. -/
structure IsHom (L : LongExactSeq.{u}) (L' : LongExactSeq.{v})
    (a : ∀ n : ℕ, L.A n →+ L'.A n) (b : ∀ n : ℕ, L.B n →+ L'.B n)
    (c : ∀ n : ℕ, L.C n →+ L'.C n) : Prop where
  /-- Commutativity of the `f`-squares. -/
  comm_f_apply (n : ℕ) (x : L.A n) : b n (L.f n x) = L'.f n (a n x)
  /-- Commutativity of the `g`-squares. -/
  comm_g_apply (n : ℕ) (x : L.B n) : c n (L.g n x) = L'.g n (b n x)
  /-- Commutativity of the connecting-map squares. -/
  comm_delta_apply (n : ℕ) (x : L.C n) : a (n + 1) (L.δ n x) = L'.δ n (c n x)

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
      simp only [zero_apply, Set.mem_range, exists_const, eq_comm (a := (0 : L.A 0))]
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
def rotateMap {L : LongExactSeq.{u}} {L' : LongExactSeq.{v}}
    (c : ∀ n : ℕ, L.C n →+ L'.C n) : ∀ n : ℕ, L.rotate.A n →+ L'.rotate.A n
  | 0 => 0
  | n + 1 => c n

/-- In degree `0`, `rotateMap c` is the zero homomorphism. -/
@[simp]
theorem rotateMap_zero {L : LongExactSeq.{u}} {L' : LongExactSeq.{v}}
    (c : ∀ n : ℕ, L.C n →+ L'.C n) : rotateMap c 0 = 0 := by
  rw [rotateMap]

/-- In degree `n + 1`, `rotateMap c` is `c n`. -/
@[simp]
theorem rotateMap_succ {L : LongExactSeq.{u}} {L' : LongExactSeq.{v}}
    (c : ∀ n : ℕ, L.C n →+ L'.C n) (n : ℕ) : rotateMap c (n + 1) = c n := by
  rw [rotateMap]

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

/-- `rotateMap c` satisfies `BijectiveUpTo · (r + 2)` if and only if `c` satisfies
`BijectiveUpTo · r`. -/
theorem bijectiveUpTo_rotateMap_iff {L : LongExactSeq.{u}} {L' : LongExactSeq.{v}}
    (c : ∀ n : ℕ, L.C n →+ L'.C n) {r : ℕ} :
    BijectiveUpTo (fun n ↦ rotateMap c n) (r + 2) ↔ BijectiveUpTo (fun n ↦ c n) r :=
  ⟨fun hc ↦ bijectiveUpTo_def.2 fun n ↦
      ⟨fun hn ↦ rotateMap_succ c n ▸ hc.injective (by omega),
       fun hn ↦ rotateMap_succ c n ▸ hc.surjective (by omega)⟩,
   fun hc ↦ bijectiveUpTo_def.2 fun n ↦
      ⟨fun hn ↦ rotateMap_injective c fun m hm ↦ hc.injective (by omega),
       fun hn ↦ rotateMap_surjective c fun m hm ↦ hc.surjective (by omega)⟩⟩

namespace IsHom

variable {L : LongExactSeq.{u}} {L' : LongExactSeq.{v}}
  {a : ∀ n : ℕ, L.A n →+ L'.A n} {b : ∀ n : ℕ, L.B n →+ L'.B n}
  {c : ∀ n : ℕ, L.C n →+ L'.C n}

/-- Rotation of a morphism `(a, b, c)` of long exact sequences to `(rotateMap c, a, b)`. -/
theorem rotate (h : IsHom L L' a b c) : IsHom L.rotate L'.rotate (rotateMap c) a b where
  comm_f_apply
    | 0, _ => map_zero (a 0)
    | n + 1, x => h.comm_delta_apply n x
  comm_g_apply := h.comm_f_apply
  comm_delta_apply := h.comm_g_apply

/-- The `f`-squares of a morphism, as an equality of composites. -/
theorem comm_f (h : IsHom L L' a b c) (n : ℕ) : (L'.f n).comp (a n) = (b n).comp (L.f n) :=
  AddMonoidHom.ext fun x ↦ (h.comm_f_apply n x).symm

/-- The `g`-squares of a morphism, as an equality of composites. -/
theorem comm_g (h : IsHom L L' a b c) (n : ℕ) : (L'.g n).comp (b n) = (c n).comp (L.g n) :=
  AddMonoidHom.ext fun x ↦ (h.comm_g_apply n x).symm

/-- The connecting-map squares of a morphism, as an equality of composites. -/
theorem comm_delta (h : IsHom L L' a b c) (n : ℕ) :
    (L'.δ n).comp (c n) = (a (n + 1)).comp (L.δ n) :=
  AddMonoidHom.ext fun x ↦ (h.comm_delta_apply n x).symm

/-- **Four lemma** for a morphism of long exact sequences: if `b` satisfies `BijectiveUpTo · r`
and `c` satisfies `BijectiveUpTo · (r - 1)`, then `a` satisfies `BijectiveUpTo · r`. -/
theorem four_lemma (h : IsHom L L' a b c) {r : ℕ} (hb : BijectiveUpTo (fun n ↦ b n) r)
    (hc : BijectiveUpTo (fun n ↦ c n) (r - 1)) : BijectiveUpTo (fun n ↦ a n) r := by
  refine bijectiveUpTo_def.mpr fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have h₂ := h.rotate.rotate
    exact AddMonoidHom.injective_of_surjective_of_injective_of_injective _ _ _ _ _ _ _ _ _
      (rotateMap (L := L.rotate) (L' := L'.rotate) b (n + 1))
      (h₂.comm_f n) (h₂.comm_g n) (h₂.comm_delta n) (L.rotate.rotate.exact_f_g n)
      (L.rotate.rotate.exact_g_delta n) (L'.rotate.rotate.exact_f_g n)
      (rotateMap_surjective _ fun m hm ↦ hb.surjective (by omega))
      (rotateMap_injective c fun m hm ↦ hc.injective (by omega))
      ((rotateMap_succ (L := L.rotate) (L' := L'.rotate) b n).symm ▸ hb.injective hn)
  · have h₁ := h.rotate
    exact AddMonoidHom.surjective_of_surjective_of_surjective_of_injective _ _ _ _ _ _ _ _ _
      (rotateMap c (n + 1)) (h₁.comm_f n) (h₁.comm_g n) (h₁.comm_delta n)
      (L.rotate.exact_g_delta n) (L'.rotate.exact_f_g n) (L'.rotate.exact_g_delta n)
      (rotateMap_surjective c fun m hm ↦ hc.surjective (by omega)) (hb.surjective hn)
      ((rotateMap_succ c n).symm ▸ hc.injective (by omega))

/-- **Four lemma for the middle column** of a morphism of long exact sequences: if `a` satisfies
`BijectiveUpTo · (r + 1)` and `c` satisfies `BijectiveUpTo · r`, then `b` satisfies
`BijectiveUpTo · r`. -/
theorem four_lemma_mid (h : IsHom L L' a b c) {r : ℕ}
    (ha : BijectiveUpTo (fun n ↦ a n) (r + 1)) (hc : BijectiveUpTo (fun n ↦ c n) r) :
    BijectiveUpTo (fun n ↦ b n) r :=
  (bijectiveUpTo_rotateMap_iff (L := L.rotate) (L' := L'.rotate) b).1
    (h.rotate.rotate.four_lemma ((bijectiveUpTo_rotateMap_iff c).2 hc) ha)

/-- **Five lemma** for a morphism of long exact sequences: if every `c n` is bijective, then
every `b n` is bijective if and only if every `a n` is bijective. -/
theorem five_lemma (h : IsHom L L' a b c) (hc : ∀ n, Bijective (c n)) :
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
    exact fun n ↦ rotateMap_succ (L := L.rotate) (L' := L'.rotate) b n ▸
      forall_bijective_iff_forall_bijectiveUpTo.mpr hb_upTo (n + 1)

/-- For a family of morphisms `(a i, b i, c i) : L → L' i`, if the connecting maps `δ n` are
surjective in `L` and every `L' i`, the product map into `Π i, (L' i).B n` is surjective and the
product map into `Π i, (L' i).C n` is bijective, then the product map into
`Π i, (L' i).A (n + 1)` is bijective. -/
theorem bijective_succ_family {ι : Type*} {L' : ι → LongExactSeq.{v}} {n : ℕ}
    {a : ∀ i, ∀ n, L.A n →+ (L' i).A n} {b : ∀ i, ∀ n, L.B n →+ (L' i).B n}
    {c : ∀ i, ∀ n, L.C n →+ (L' i).C n} (hom : ∀ i, IsHom L (L' i) (a i) (b i) (c i))
    (hb : Surjective (fun x i ↦ b i n x)) (hc : Bijective (fun x i ↦ c i n x))
    (hδ : Surjective (L.δ n)) (hδ' : ∀ i, Surjective ((L' i).δ n)) :
    Bijective (fun x i ↦ a i (n + 1) x) :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact (L.g n) (L.δ n)
    (AddMonoidHom.piMap fun i ↦ (L' i).g n) (AddMonoidHom.piMap fun i ↦ (L' i).δ n)
    (AddMonoidHom.pi fun i ↦ b i n) (AddMonoidHom.pi fun i ↦ c i n)
    (AddMonoidHom.pi fun i ↦ a i (n + 1))
    (AddMonoidHom.ext fun x ↦ funext fun i ↦ ((hom i).comm_g_apply n x).symm)
    (AddMonoidHom.ext fun x ↦ funext fun i ↦ ((hom i).comm_delta_apply n x).symm)
    (L.exact_g_delta n) (Exact.piMap fun i ↦ (L' i).exact_g_delta n) hb hc hδ (Surjective.piMap hδ')

end IsHom

end LongExactSeq

end TauCeti
