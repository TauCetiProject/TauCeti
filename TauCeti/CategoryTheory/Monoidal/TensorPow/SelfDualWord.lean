/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.TensorPow.SelfDual

/-!
# Morphisms between tensor powers of a self-dual object as Temperley–Lieb words

Let `V` be a self-dual object of a monoidal category whose closed circle can be moved past `V`. A
*Temperley–Lieb word* is an endomorphism of `tensorPow V N` that is a composite of the generators
`tlGen V N i` and of the closed circle. A morphism `f : tensorPow V n ⟶ tensorPow V m` is *straight*
at `N` if composing it with caps in front and with cups behind, so that it becomes an endomorphism
of `tensorPow V N`, gives a Temperley–Lieb word. Cups and caps are straight, and straight morphisms
are closed under whiskering by `V` and under composition through `tensorPow V m` with `m ≠ 0`.

## Main definitions

* `TauCeti.TLWord`: the composites of generators and closed circles.
* `TauCeti.CupCapTower`: iterated caps `tensorPow V N ⟶ tensorPow V n` and the matching cups.
* `TauCeti.IsStraight`: the morphisms that become words after composing with caps and cups.

## Main results

* `TauCeti.CupCapTower.exists_of_le`, `TauCeti.CupCapTower.unique`: the iterated caps and cups from
  `N` to `n` factors exist for `n ≤ N` of the same parity, and are unique.
* `TauCeti.CupCapTower.exists_retraction`: a word turns the iterated cups and caps on at least one
  strand into the identity.
* `TauCeti.IsStraight.comp`, `TauCeti.IsStraight.whiskerLeft`: the closure properties.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (V : C) [ExactPairing V V]

/-- The composites of the endomorphisms `tlGen V n i` and of the closed circle on
`tensorPow V n`. -/
inductive TLWord (n : ℕ) : (tensorPow V n ⟶ tensorPow V n) → Prop
  | id : TLWord n (𝟙 _)
  | circle : TLWord n (tensorPowCup V n ≫ tensorPowCap V n)
  | gen (i : ℕ) : TLWord n (tlGen V n i)
  | comp {f g : tensorPow V n ⟶ tensorPow V n} : TLWord n f → TLWord n g → TLWord n (f ≫ g)

/-- The iterated caps `tensorPow V N ⟶ tensorPow V n` at the first two factors, together with the
iterated cups `tensorPow V n ⟶ tensorPow V N` in the opposite order. -/
inductive CupCapTower : ∀ N n : ℕ, (tensorPow V N ⟶ tensorPow V n) →
    (tensorPow V n ⟶ tensorPow V N) → Prop
  | refl (n : ℕ) : CupCapTower n n (𝟙 _) (𝟙 _)
  | step {N n : ℕ} {p : tensorPow V N ⟶ tensorPow V n} {q : tensorPow V n ⟶ tensorPow V N} :
      CupCapTower N n p q →
        CupCapTower (N + 2) n (tensorPowCap V N ≫ p) (q ≫ tensorPowCup V N)

/-- A morphism between tensor powers of `V` is straight at `N` if composing with iterated caps in
front and iterated cups behind makes it a word on `N` strands. -/
@[expose] def IsStraight (N : ℕ) {n m : ℕ} (f : tensorPow V n ⟶ tensorPow V m) : Prop :=
  ∃ p q p' q', CupCapTower V N n p q ∧ CupCapTower V N m p' q' ∧ TLWord V N (p ≫ f ≫ q')

variable {V}

/-- Adding a factor on the left of a word gives a word. -/
theorem TLWord.whiskerLeft (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V) {n : ℕ}
    {f : tensorPow V n ⟶ tensorPow V n} (h : TLWord V n f) : TLWord V (n + 1) (V ◁ f) := by
  induction h with
  | id => simpa using TLWord.id
  | circle =>
    have e : V ◁ (tensorPowCup V n ≫ tensorPowCap V n) =
        tensorPowCup V (n + 1) ≫ tensorPowCap V (n + 1) := by
      rw [tensorPowCup_comp_tensorPowCap, tensorPowCup_comp_tensorPowCap]
      rw [circlesCommuteAt_iff] at hc
      calc _ = ((ρ_ V).inv ≫ V ◁ (η_ V V ≫ ε_ V V) ≫ (ρ_ V).hom) ▷ tensorPow V n := by monoidal
        _ = _ := by
          rw [hc]
          monoidal
    exact e ▸ .circle
  | gen i => exact tlGen_succ_succ V n i ▸ .gen (i + 1)
  | comp _ _ hf hg => simpa using hf.comp hg

namespace CupCapTower

variable {N n : ℕ} {p : tensorPow V N ⟶ tensorPow V n} {q : tensorPow V n ⟶ tensorPow V N}

/-- The iterated caps do not increase the number of factors. -/
theorem le (h : CupCapTower V N n p q) : n ≤ N := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => omega

/-- The iterated caps keep the parity of the number of factors. -/
theorem mod_two_eq (h : CupCapTower V N n p q) : N % 2 = n % 2 := by
  induction h with
  | refl => rfl
  | step _ ih => omega

variable (V) in
/-- The iterated caps and cups between two numbers of factors of the same parity exist. -/
theorem exists_of_le (h : n ≤ N) (h2 : N % 2 = n % 2) : ∃ p q, CupCapTower V N n p q := by
  obtain ⟨k, rfl⟩ : ∃ k, N = n + 2 * k := ⟨(N - n) / 2, by omega⟩
  clear h h2
  induction k with
  | zero => exact ⟨_, _, .refl n⟩
  | succ k ih =>
    obtain ⟨p, q, h⟩ := ih
    exact ⟨_, _, h.step⟩

/-- The iterated caps and cups are determined by the numbers of factors. -/
theorem unique (h : CupCapTower V N n p q) {p' : tensorPow V N ⟶ tensorPow V n}
    {q' : tensorPow V n ⟶ tensorPow V N} (h' : CupCapTower V N n p' q') : p = p' ∧ q = q' := by
  induction h with
  | refl n =>
    cases h' with
    | refl => exact ⟨rfl, rfl⟩
    | step h' => exact absurd h'.le (by omega)
  | step h ih =>
    cases h' with
    | refl => exact absurd h.le (by omega)
    | step h' =>
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩

/-- **Iterated cups and caps on at least one strand are split.** Some word, placed between the
iterated cups and the iterated caps, gives the identity. -/
theorem exists_retraction (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V) (hn : n ≠ 0)
    (h : CupCapTower V N n p q) : ∃ a, TLWord V N a ∧ q ≫ a ≫ p = 𝟙 _ := by
  induction h with
  | refl n => exact ⟨𝟙 _, .id, by simp⟩
  | @step N n p q h ih =>
    obtain ⟨a, ha, h1⟩ := ih hn
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := h.le; omega⟩
    refine ⟨V ◁ V ◁ a ≫ tlGen V (N + 3) 1, (ha.whiskerLeft hc |>.whiskerLeft hc).comp (.gen 1), ?_⟩
    have e : tensorPowCup V (N + 1) ≫ tlGen V (N + 3) 1 ≫ tensorPowCap V (N + 1) = 𝟙 _ := by
      rw [show tlGen V (N + 3) 1 = V ◁ (tensorPowCap V N ≫ tensorPowCup V N) from
        (tlGen_succ_succ V (N + 2) 0).trans (congrArg (V ◁ ·) (tlGen_zero V N))]
      simp
    calc _ = q ≫ a ≫ (tensorPowCup V (N + 1) ≫ tlGen V (N + 3) 1 ≫ tensorPowCap V (N + 1)) ≫ p := by
          simp only [Category.assoc, tensorPowCup_naturality_assoc]
      _ = _ := by rw [e, Category.id_comp, h1]

/-- Adding a strand on the left of iterated caps and cups gives iterated caps and cups, up to
words. -/
theorem exists_whiskerLeft (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V)
    (h : CupCapTower V N n p q) : ∃ P Q a b, CupCapTower V (N + 1) (n + 1) P Q ∧
      TLWord V (N + 1) a ∧ TLWord V (N + 1) b ∧ P = a ≫ V ◁ p ∧ Q = V ◁ q ≫ b := by
  induction h with
  | refl n => exact ⟨𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _, .refl _, .id, .id, by simp, by simp⟩
  | @step N n p q _ ih =>
    obtain ⟨P, Q, a, b, hT, ha, hb, rfl, rfl⟩ := ih
    have hg : tlGen V (N + 3) 0 = tensorPowCap V (N + 1) ≫ tensorPowCup V (N + 1) :=
      tlGen_zero V (N + 1)
    refine ⟨_, _, V ◁ V ◁ a ≫ tlGen V (N + 3) 0, tlGen V (N + 3) 0 ≫ V ◁ V ◁ b, hT.step,
      (ha.whiskerLeft hc |>.whiskerLeft hc).comp (.gen 0),
      TLWord.comp (.gen 0) (hb.whiskerLeft hc |>.whiskerLeft hc), ?_, ?_⟩
    · rw [hg]
      simp [tensorPowCap_naturality_assoc]
    · rw [hg, Category.assoc, tensorPowCup_naturality b]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        whiskerLeft_tensorPowCup_comp_tensorPowCap_assoc]

end CupCapTower

namespace IsStraight

variable {N n m l : ℕ}

/-- A morphism that is straight at `N` is straight at `N + 2`. -/
theorem step (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V) {f : tensorPow V n ⟶ tensorPow V m}
    (h : IsStraight V N f) : IsStraight V (N + 2) f := by
  obtain ⟨p, q, p', q', h1, h2, h3⟩ := h
  refine ⟨_, _, _, _, h1.step, h2.step, ?_⟩
  have e : (tensorPowCap V N ≫ p) ≫ f ≫ q' ≫ tensorPowCup V N =
      V ◁ V ◁ (p ≫ f ≫ q') ≫ tlGen V (N + 2) 0 := by
    rw [tlGen_zero, tensorPowCap_naturality_assoc]
    simp only [Category.assoc]
  exact e ▸ (h3.whiskerLeft hc |>.whiskerLeft hc).comp (.gen 0)

/-- Straightness at `N` passes to all larger numbers of the same parity. -/
theorem mono (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V) {f : tensorPow V n ⟶ tensorPow V m}
    (h : IsStraight V N f) {M : ℕ} (hNM : N ≤ M) (h2 : N % 2 = M % 2) : IsStraight V M f := by
  obtain ⟨k, rfl⟩ : ∃ k, M = N + 2 * k := ⟨(M - N) / 2, by omega⟩
  clear hNM h2
  induction k with
  | zero => exact h
  | succ k ih => exact ih.step hc

/-- A word is straight. -/
theorem _root_.TauCeti.TLWord.isStraight {f : tensorPow V n ⟶ tensorPow V n} (h : TLWord V n f) :
    IsStraight V n f :=
  ⟨_, _, _, _, .refl n, .refl n, by simpa using h⟩

variable (V) in
/-- The cap at the first two factors is straight. -/
theorem cap (n : ℕ) : IsStraight V (n + 2) (tensorPowCap V n) :=
  ⟨_, _, _, _, .refl _, .step (.refl n),
    by simpa [tlGen_zero] using TLWord.gen (V := V) (n := n + 2) 0⟩

variable (V) in
/-- The cup at the first two factors is straight. -/
theorem cup (n : ℕ) : IsStraight V (n + 2) (tensorPowCup V n) :=
  ⟨_, _, _, _, .step (.refl n), .refl _,
    by simpa [tlGen_zero] using TLWord.gen (V := V) (n := n + 2) 0⟩

/-- Straight morphisms compose, if there is a strand in the middle. -/
theorem comp (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V) (hm : m ≠ 0) {M : ℕ}
    {f : tensorPow V n ⟶ tensorPow V m} {g : tensorPow V m ⟶ tensorPow V l}
    (hf : IsStraight V N f) (hg : IsStraight V M g) : IsStraight V (max N M) (f ≫ g) := by
  have hNM : N % 2 = M % 2 := by
    obtain ⟨_, _, _, _, -, h, -⟩ := hf
    obtain ⟨_, _, _, _, h', -, -⟩ := hg
    rw [h.mod_two_eq, h'.mod_two_eq]
  obtain ⟨p, q, p', q', h1, h2, h3⟩ := hf.mono hc (le_max_left N M) (by omega)
  obtain ⟨r, s, r', s', h4, h5, h6⟩ := hg.mono hc (le_max_right N M) (by omega)
  obtain ⟨rfl, rfl⟩ := h2.unique h4
  obtain ⟨a, ha, h⟩ := h2.exists_retraction hc hm
  refine ⟨_, _, _, _, h1, h5, ?_⟩
  have e : p ≫ (f ≫ g) ≫ s' = (p ≫ f ≫ q') ≫ a ≫ p' ≫ g ≫ s' := by
    simp only [Category.assoc, reassoc_of% h]
  exact e ▸ h3.comp (ha.comp h6)

/-- Adding a strand on the left of a straight morphism gives a straight morphism. -/
theorem whiskerLeft (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V)
    {f : tensorPow V n ⟶ tensorPow V m} (h : IsStraight V N f) :
    IsStraight V (n := n + 1) (m := m + 1) (N + 1) (V ◁ f) := by
  obtain ⟨p, q, p', q', h1, h2, h3⟩ := h
  obtain ⟨P, Q, a, b, hT, ha, -, rfl, rfl⟩ := h1.exists_whiskerLeft hc
  obtain ⟨P', Q', a', b', hT', -, hb, rfl, rfl⟩ := h2.exists_whiskerLeft hc
  refine ⟨_, _, _, _, hT, hT', ?_⟩
  have e : (a ≫ V ◁ p) ≫ V ◁ f ≫ V ◁ q' ≫ b' = a ≫ V ◁ (p ≫ f ≫ q') ≫ b' := by simp
  exact e ▸ ha.comp ((h3.whiskerLeft hc).comp hb)

end IsStraight

end TauCeti
