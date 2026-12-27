/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Order structure of binary products

For the componentwise order on `α × β`, `Prod.exists_le_le_iff` says that two pairs have a common
lower bound exactly when their first components do and their second components do.

For the lexicographic order on `α ×ₗ β`, `TauCeti.monotone_toLex_mk_iff` says that a map
`x ↦ (f x, u x)` is monotone exactly when `f` is monotone and `u` is weakly increasing on every
level set of `f`. `Monotone.toLex_mk_comp` applies this to `x ↦ (f x, g (w x))` for monotone
`f` and `g` and a map `w` that is weakly increasing on every level set of `f`.
`Prod.Lex.Ioo_toLex_toLex` describes the open interval between two pairs with the same first
component.
-/

public section

/-- Two pairs have a common lower bound exactly when their first components do and their second
components do. -/
theorem Prod.exists_le_le_iff {α β : Type*} [LE α] [LE β] {x y : α × β} :
    (∃ r, r ≤ x ∧ r ≤ y) ↔ (∃ p, p ≤ x.1 ∧ p ≤ y.1) ∧ ∃ q, q ≤ x.2 ∧ q ≤ y.2 :=
  ⟨fun ⟨r, hrx, hry⟩ ↦ ⟨⟨r.1, hrx.1, hry.1⟩, r.2, hrx.2, hry.2⟩,
    fun ⟨⟨p, hpx, hpy⟩, q, hqx, hqy⟩ ↦ ⟨(p, q), ⟨hpx, hqx⟩, ⟨hpy, hqy⟩⟩⟩

/-- A map `x ↦ (f x, u x)` into a lexicographic product is monotone exactly when `f` is monotone
and `u` is weakly increasing on every level set of `f`. -/
theorem TauCeti.monotone_toLex_mk_iff {ι α β : Type*} [Preorder ι] [PartialOrder α] [Preorder β]
    {f : ι → α} {u : ι → β} :
    Monotone (fun x ↦ toLex (f x, u x)) ↔
      Monotone f ∧ ∀ ⦃a b⦄, a ≤ b → f a = f b → u a ≤ u b := by
  simp only [Monotone, Prod.Lex.toLex_le_toLex', forall_and]

/-- If `f` and `g` are monotone and `w` is weakly increasing on every level set of `f`, then
`x ↦ (f x, g (w x))` is monotone in the lexicographic order. -/
theorem Monotone.toLex_mk_comp {ι α β γ : Type*} [PartialOrder ι] [PartialOrder α]
    [Preorder β] [Preorder γ] {f : ι → α} {g : β → γ} {w : ι → β} (hf : Monotone f)
    (hg : Monotone g) (hw : ∀ ⦃a b⦄, a < b → f a = f b → w a ≤ w b) :
    Monotone (fun x ↦ toLex (f x, g (w x))) :=
  TauCeti.monotone_toLex_mk_iff.2 ⟨hf, fun _ _ hab heq ↦
    hg (hab.eq_or_lt.elim (fun h ↦ (congrArg w h).le) fun hlt ↦ hw hlt heq)⟩

/-- The interval of a lexicographic product between two pairs with the same first coordinate `x`
consists of the pairs `(x, e)` with `e` between the second coordinates. -/
theorem Prod.Lex.Ioo_toLex_toLex {α β : Type*} [PartialOrder α] [Preorder β] (x : α) (a b : β) :
    Set.Ioo (toLex (x, a)) (toLex (x, b)) = (fun e ↦ toLex (x, e)) '' Set.Ioo a b := by
  ext p
  obtain ⟨⟨y, e⟩, rfl⟩ := toLex.surjective p
  simp only [Set.mem_Ioo, Prod.Lex.toLex_lt_toLex', Set.mem_image, toLex_inj, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hxy, hae⟩, hyx, heb⟩
    obtain rfl := hxy.antisymm hyx
    exact ⟨e, ⟨hae rfl, heb rfl⟩, rfl, rfl⟩
  · rintro ⟨e, ⟨hae, heb⟩, rfl, rfl⟩
    exact ⟨⟨le_rfl, fun _ ↦ hae⟩, le_rfl, fun _ ↦ heb⟩
