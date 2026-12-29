/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Prod

/-!
# Diagram chases along a ladder

## Correcting a lift

Given a commutative diagram of additive homomorphisms

```text
M₁ --f--> M₂ --g--> M₃
|α        |β        |γ
N₁ --f'-> N₂ --g'-> N₃
```

whose top row composes to zero, whose bottom row is exact and whose left map `α` is surjective,
every `y ∈ M₂` with `γ (g y) = 0` has some `w ∈ M₁` such that `y + f w` lies in `ker β` and has
the same image as `y` under `g`
(`Function.Exact.exists_apply_eq_zero_and_apply_eq_of_surjective`). This is the lifting step of
the snake lemma at `ker γ` when `coker α = 0`. The maps `f` and `f'` need not be injective, and
only `N₂` has to be an additive group, not necessarily commutative.

## Kernels and images of one map of a ladder

In the four lemma one deduces that a vertical map is injective or surjective from hypotheses on its
three neighbours. Two versions with fewer hypotheses describe what is left when a neighbour is not
controlled. Given a commutative ladder

```text
M₁ --f--> M₂ --g--> M₃ --h--> M₄
|α        |β        |γ        |δ
N₁ --f'-> N₂ --g'-> N₃ --h'-> N₄
```

with exact rows and `α` surjective, if `β` is injective then `ker γ` meets `ker h` trivially
(`Function.Exact.eq_zero_of_surjective_of_injective`), and if `δ` is injective then `y ∈ N₂` lies in
the range of `β` as soon as `g' y` lies in the range of `γ`
(`Function.Exact.mem_range_of_surjective_of_injective`). When `h` or `g` is multiplication by a
scalar `r` these say that `ker γ` has no `r`-torsion and that `coker β` has none.

## The Mayer–Vietoris sequence of a ladder

Given a commutative ladder of additive groups with exact rows in which every third vertical map is
an identity,

```text
J --i--> D --p₂-> B --d--> J' --i'-> D' --p₂'-> B'
‖        |p₁      |ψ       ‖         |p₁'
J --j--> A --φ--> C --δ--> J' --j'-> A'
```

the sequence `D → A × B → C → D' → A' × B'` with maps `(p₁, p₂)`, `(a, b) ↦ φ a - ψ b`, `i' ∘ δ` and
`(p₁', p₂')` is exact. The three lemmas `Function.Exact.prod_sub`, `Function.Exact.sub_comp` and
`Function.Exact.addMonoidHom_comp_prod` state exactness at `A × B`, at `C` and at `D'`. This is the
Barratt–Whitehead lemma, for a ladder whose comparison isomorphisms are identities.

## References

* M. G. Barratt and J. H. C. Whitehead, *The first nonvanishing group of an `(n+1)`-ad*,
  Proc. London Math. Soc. (3) 6 (1956), 417–439.
-/

public section

/-- **Correcting a lift into a kernel.** Given a commutative diagram of additive homomorphisms

```text
M₁ --f--> M₂ --g--> M₃
|α        |β        |γ
N₁ --f'-> N₂ --g'-> N₃
```

whose top row composes to zero, whose bottom row is exact and whose left map `α` is surjective,
every `y ∈ M₂` with `γ (g y) = 0` has some `w ∈ M₁` with `y + f w ∈ ker β` and
`g (y + f w) = g y`. This is the lifting step of the snake lemma at `ker γ` when `coker α = 0`;
the maps `f` and `f'` need not be injective, and only `N₂` needs negation. -/
theorem Function.Exact.exists_apply_eq_zero_and_apply_eq_of_surjective
    {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddZeroClass M₁] [AddZeroClass M₂] [AddZeroClass M₃]
    [AddZeroClass N₁] [AddGroup N₂] [AddZeroClass N₃] {f : M₁ →+ M₂} {g : M₂ →+ M₃}
    {f' : N₁ →+ N₂} {g' : N₂ →+ N₃} {α : M₁ →+ N₁} {β : M₂ →+ N₂} {γ : M₃ →+ N₃}
    (hfg' : Exact f' g') (hfg : ∀ x, g (f x) = 0) (hα : Surjective α)
    (hαβ : ∀ x, β (f x) = f' (α x)) (hβγ : ∀ y, γ (g y) = g' (β y)) {y : M₂}
    (hy : γ (g y) = 0) : ∃ w, β (y + f w) = 0 ∧ g (y + f w) = g y := by
  -- `g' (-β y) = 0` (`N₃` need not be a group, so this goes through `g' (-β y) + g' (β y) = 0`),
  -- so `-β y = f' (α w) = β (f w)` for some `w ∈ M₁`
  have h : g' (β y) = 0 := (hβγ y).symm.trans hy
  obtain ⟨x, hx⟩ := (hfg' (-β y)).1 <| by simpa [h] using (map_add g' (-β y) (β y)).symm
  obtain ⟨w, rfl⟩ := hα x
  exact ⟨w, by simp [hαβ, hx], by simp [hfg]⟩

/-- **The kernel of a map of a ladder, without its right neighbour.** Given a commutative diagram of
additive homomorphisms

```text
M₁ --f--> M₂ --g--> M₃ --h--> M₄
|α        |β        |γ
N₁ --f'-> N₂ --g'-> N₃
```

whose top row is exact at `M₃` and composes to zero at `M₂`, and whose bottom row is exact, if `α`
is surjective and `β` is injective, then `ker γ` and `ker h` meet trivially. With an injective map
`M₄ → N₄` completing the ladder, `ker γ ≤ ker h` and this is the four lemma. -/
theorem Function.Exact.eq_zero_of_surjective_of_injective
    {M₁ M₂ M₃ M₄ N₁ N₂ N₃ : Type*} [AddZeroClass M₁] [AddZeroClass M₂] [AddZeroClass M₃]
    [AddZeroClass M₄] [AddZeroClass N₁] [AddZeroClass N₂] [AddZeroClass N₃] {f : M₁ →+ M₂}
    {g : M₂ →+ M₃} {h : M₃ →+ M₄} {f' : N₁ →+ N₂} {g' : N₂ →+ N₃} {α : M₁ →+ N₁} {β : M₂ →+ N₂}
    {γ : M₃ →+ N₃} (hgh : Exact g h) (hfg : ∀ x, g (f x) = 0) (hfg' : Exact f' g')
    (hα : Surjective α) (hβ : Injective β) (hαβ : ∀ x, β (f x) = f' (α x))
    (hβγ : ∀ y, γ (g y) = g' (β y)) {x : M₃} (hx : h x = 0) (hγ : γ x = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := (hgh x).1 hx
  obtain ⟨z, hz⟩ := (hfg' (β y)).1 <| by rw [← hβγ, hγ]
  obtain ⟨w, rfl⟩ := hα z
  rw [← hβ ((hαβ w).trans hz), hfg]

/-- **The image of a map of a ladder.** Given a commutative diagram of additive homomorphisms

```text
M₁ --f--> M₂ --g--> M₃ --h--> M₄
|α        |β        |γ        |δ
N₁ --f'-> N₂ --g'-> N₃ --h'-> N₄
```

whose top row is exact at `M₃` and whose bottom row is exact at `N₂` and composes to zero at `N₃`,
if `α` is surjective and `δ` is injective, then `y ∈ N₂` lies in the range of `β` as soon as `g' y`
lies in the range of `γ`. For `γ` surjective this is the four lemma. -/
theorem Function.Exact.mem_range_of_surjective_of_injective
    {M₁ M₂ M₃ M₄ N₁ N₂ N₃ N₄ : Type*} [AddZeroClass M₁] [AddZeroClass M₂] [AddZeroClass M₃]
    [AddZeroClass M₄] [AddZeroClass N₁] [AddGroup N₂] [AddZeroClass N₃] [AddZeroClass N₄]
    {f : M₁ →+ M₂} {g : M₂ →+ M₃} {h : M₃ →+ M₄} {f' : N₁ →+ N₂} {g' : N₂ →+ N₃} {h' : N₃ →+ N₄}
    {α : M₁ →+ N₁} {β : M₂ →+ N₂} {γ : M₃ →+ N₃} {δ : M₄ →+ N₄}
    (hgh : Exact g h) (hfg' : Exact f' g') (hgh' : ∀ y, h' (g' y) = 0)
    (hα : Surjective α) (hδ : Injective δ) (hαβ : ∀ x, β (f x) = f' (α x))
    (hβγ : ∀ y, γ (g y) = g' (β y)) (hγδ : ∀ z, δ (h z) = h' (γ z)) {y : N₂}
    (hy : g' y ∈ Set.range γ) : y ∈ Set.range β := by
  obtain ⟨x, hx⟩ := hy
  obtain ⟨x, rfl⟩ := (hgh x).1 <| hδ <| by rw [hγδ, hx, hgh', map_zero]
  obtain ⟨z, hz⟩ := (hfg' (-β x + y)).1 <| by
    rw [map_add, ← hx, hβγ, ← map_add, neg_add_cancel, map_zero]
  obtain ⟨w, rfl⟩ := hα z
  exact ⟨x + f w, by rw [map_add, hαβ, hz, add_neg_cancel_left]⟩

namespace Function.Exact

variable {J D A B C J' D' : Type*} [AddCommGroup C]

/-- **The Mayer–Vietoris sequence of a ladder at `A × B`.** In a commutative diagram of additive
homomorphisms

```text
J --i--> D --p₂-> B --d--> J'
‖        |p₁      |ψ       ‖
J --j--> A --φ--> C --δ--> J'
```

whose top row is exact at `B`, whose bottom row is exact at `A` and whose rows compose to zero at
`D` and at `C`, a pair `(a, b)` satisfies `φ a = ψ b` exactly when it is `(p₁ x, p₂ x)` for some
`x`. -/
theorem prod_sub [AddGroup A] [AddZeroClass B] [AddZeroClass J] [AddZeroClass D]
    [AddZeroClass J'] {i : J →+ D} {p₂ : D →+ B} {d : B →+ J'} {j : J →+ A} {φ : A →+ C}
    {δ : C →+ J'} {p₁ : D →+ A} {ψ : B →+ C}
    (hd : Exact p₂ d) (hj : Exact j φ) (hi : p₂.comp i = 0) (hδ : δ.comp φ = 0)
    (hij : p₁.comp i = j) (hsq : φ.comp p₁ = ψ.comp p₂) (hψ : δ.comp ψ = d) :
    Exact (p₁.prod p₂)
      (φ.comp (AddMonoidHom.fst A B) - ψ.comp (AddMonoidHom.snd A B)) := by
  subst hij hψ
  rintro ⟨a, b⟩
  simp only [sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_fst,
    AddMonoidHom.coe_snd, sub_eq_zero, Set.mem_range, AddMonoidHom.prod_apply, Prod.mk.injEq]
  refine ⟨fun hab ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (hd b).1 <| by
      rw [AddMonoidHom.comp_apply, ← hab]
      exact DFunLike.congr_fun hδ a
    obtain ⟨y, hy⟩ := (hj (-p₁ x + a)).1 <| by
      rw [map_add, map_neg, hab, neg_add_eq_zero]
      exact DFunLike.congr_fun hsq x
    refine ⟨x + i y, ?_, ?_⟩
    · rw [map_add, ← AddMonoidHom.comp_apply p₁ i, hy, add_neg_cancel_left]
    · rw [map_add, ← AddMonoidHom.comp_apply p₂ i, hi, zero_apply, add_zero]
  · rintro ⟨x, rfl, rfl⟩
    exact DFunLike.congr_fun hsq x

/-- Exchanging the two factors preserves exactness of `D → A × B → C`, `x ↦ (p₁ x, p₂ x)`,
`(a, b) ↦ φ a - ψ b`. The first map may also be composed with a surjection `e : D' → D`, for
instance an isomorphism which comes with the exchange. -/
theorem prod_sub_swap [AddZeroClass A] [AddZeroClass B] [AddZeroClass D] [AddZeroClass D']
    {p₁ : D →+ A} {p₂ : D →+ B} {φ : A →+ C} {ψ : B →+ C} {e : D' →+ D}
    (h : Exact (p₁.prod p₂) (φ.comp (AddMonoidHom.fst A B) - ψ.comp (AddMonoidHom.snd A B)))
    (he : Surjective e) :
    Exact ((p₂.comp e).prod (p₁.comp e))
      (ψ.comp (AddMonoidHom.fst B A) - φ.comp (AddMonoidHom.snd B A)) := by
  rintro ⟨b, a⟩
  have hab := h (a, b)
  simp only [sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd,
    sub_eq_zero, Set.mem_range, AddMonoidHom.prod_apply, Prod.mk.injEq] at hab ⊢
  rw [eq_comm, hab, he.exists]
  simp only [and_comm]

/-- **The Mayer–Vietoris sequence of a ladder at `C`.** In a commutative diagram of additive
homomorphisms

```text
         B --d--> J' --i'-> D'
         |ψ       ‖
A --φ--> C --δ--> J'
```

with exact rows, an element of `C` is killed by `i' ∘ δ` exactly when it is `φ a - ψ b` for some
`a` and `b`. -/
theorem sub_comp [AddZeroClass A] [AddZeroClass B] [AddZeroClass J'] [AddZeroClass D']
    {d : B →+ J'} {i' : J' →+ D'} {φ : A →+ C} {δ : C →+ J'} {ψ : B →+ C}
    (hφ : Exact φ δ) (hd : Exact d i') (hψ : δ.comp ψ = d) :
    Exact (φ.comp (AddMonoidHom.fst A B) - ψ.comp (AddMonoidHom.snd A B)) (i'.comp δ) := by
  subst hψ
  intro c
  simp only [AddMonoidHom.comp_apply, Set.mem_range, sub_apply,
    AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, Prod.exists]
  -- `J'` need not be a group, so negatives are taken in `C`.
  have hneg {x : C} (hx : i' (δ x) = 0) : i' (δ (-x)) = 0 := by
    have h : i' (δ x) + i' (δ (-x)) = 0 := by
      rw [← map_add, ← map_add, add_neg_cancel, map_zero, map_zero]
    rwa [hx, zero_add] at h
  refine ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨b, hb⟩ := (hd (δ (-c))).1 (hneg hc)
    obtain ⟨a, ha⟩ := (hφ (c + ψ b)).1 <| by
      rw [map_add, ← AddMonoidHom.comp_apply δ ψ, hb, ← map_add, add_neg_cancel, map_zero]
    exact ⟨a, b, by rw [ha, add_sub_cancel_right]⟩
  · rintro ⟨a, b, rfl⟩
    rw [sub_eq_add_neg, map_add, hφ.apply_apply_eq_zero, zero_add]
    exact hneg (hd.apply_apply_eq_zero b)

end Function.Exact

/-- **The Mayer–Vietoris sequence of a ladder at `D'`.** In a commutative diagram of additive
homomorphisms

```text
         J' --i'-> D' --p₂'-> B'
         ‖         |p₁'
C --δ--> J' --j'-> A'
```

with exact rows, an element of `D'` is killed by `p₁'` and `p₂'` exactly when it is `i' (δ c)` for
some `c`. The version for linear maps is `Function.Exact.comp_prod`. -/
theorem Function.Exact.addMonoidHom_comp_prod {C J' D' A' B' : Type*} [AddZeroClass C]
    [AddZeroClass J'] [AddZeroClass D'] [AddZeroClass A'] [AddZeroClass B'] {δ : C →+ J'}
    {i' : J' →+ D'} {j' : J' →+ A'} {p₁' : D' →+ A'} {p₂' : D' →+ B'} (hδ : Exact δ j')
    (hi : Exact i' p₂') (hij : p₁'.comp i' = j') : Exact (i'.comp δ) (p₁'.prod p₂') := by
  subst hij
  intro x
  simp only [AddMonoidHom.prod_apply, Prod.mk_eq_zero, Set.mem_range, AddMonoidHom.comp_apply]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := (hi x).1 h₂
    obtain ⟨c, rfl⟩ := (hδ y).1 h₁
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨hδ.apply_apply_eq_zero c, hi.apply_apply_eq_zero _⟩
