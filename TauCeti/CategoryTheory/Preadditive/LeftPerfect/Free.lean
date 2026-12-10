/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.OrderIsoNat
public import TauCeti.CategoryTheory.Functor.OfSequence
public import TauCeti.CategoryTheory.Preadditive.LeftPerfect
public import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.TNilpotent
public import TauCeti.CategoryTheory.Preadditive.Radical.Free
public import TauCeti.CategoryTheory.Preadditive.Semiperfect.Free

/-!
# Perfectness of the linearization of a preorder

For a field `k` and a preorder `α`, the `k`-linear category `Free k α` has a one-dimensional
morphism space `X ⟶ Y` when `X ≤ Y` and a zero morphism space otherwise. Its endomorphism rings
are `k`, so it is semiperfect (`TauCeti.isSemiperfectCategory_free`), and a morphism `X ⟶ Y` is
radical exactly when it vanishes or `Y ≤ X` fails (`TauCeti.mem_jacobsonRadical_free_iff`). A
sequence of nonzero radical morphisms therefore runs through a strictly increasing sequence in
`α`, and the composites of nonzero morphisms never vanish. Hence:

* `Free k α` is left perfect exactly when `α` has no infinite strictly increasing sequence
  (`TauCeti.isLeftPerfectCategory_free_iff`);
* `Free k α` is right perfect, that is `(Free k α)ᵒᵖ` is left perfect, exactly when `α` has no
  infinite strictly decreasing sequence (`TauCeti.isLeftPerfectCategory_op_free_iff`).

In particular the linear `A_∞` category `Free k ℕ`, with a morphism `i ⟶ j` for each `i ≤ j`, is
semilocal and right perfect but not left perfect (`TauCeti.not_isLeftPerfectCategory_free_nat`):
the Bass module `B` of the arrows `i ⟶ i + 1`, like that of any strictly increasing sequence,
satisfies `J · B = B` while `B ≠ 0` (`TauCeti.smul_bassModule_free_eq_top`,
`TauCeti.not_isZero_bassModule_free`, stated over any commutative ring, nontrivial for the second).
Linear `A_∞` is the categorical counterpart of Lam's ring `k · 1 + J` of finite strictly upper
triangular matrices, which is right but not left perfect. A finite preorder, such as `Fin 2`, whose
linearization is the `k`-linear category of the arrow `0 ⟶ 1`, gives a category that is perfect
on both sides.

## Main results

* `TauCeti.isLeftPerfectCategory_free_iff`, `TauCeti.isLeftPerfectCategory_op_free_iff`: left and
  right perfectness of `Free k α`.
* `TauCeti.smul_bassModule_free_eq_top`, `TauCeti.not_isZero_bassModule_free`: Bass modules of
  strictly increasing sequences witness the failure of left perfectness.
* `TauCeti.not_isLeftPerfectCategory_free_nat`: linear `A_∞` is not left perfect.

## References

* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), 91–116, Theorem 5.4 (7), p. 108, for left perfect categories.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, 2001, Definition (23.18) and Example (23.22), pp. 353–356, for the ring counterpart.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti

section BassModule

variable (R : Type*) [CommRing R] {α : Type u} [Preorder α]

/-- The Bass module of the arrows `c n ⟶ c (n + 1)` of a strictly increasing sequence in a preorder
is fixed by the radical of the linearization: `J · B = B`. -/
theorem smul_bassModule_free_eq_top {c : ℕ → α} (hc : StrictMono c) :
    (jacobsonRadicalIdeal (Free R α) : LeftMorphismIdeal (Free R α)).smul
      (ModCat.bassModule (fun n ↦ (Free.embedding R α).obj (c n))
        fun n ↦ (Free.embedding R α).map (homOfLE (hc.monotone n.le_succ))) = ⊤ :=
  LeftMorphismIdeal.smul_bassModule_eq_top _ _ fun n ↦ by
    simpa using embedding_map_mem_jacobsonRadical_free R (hc n.lt_succ_self)

/-- The Bass module of the arrows `c n ⟶ c (n + 1)` of a monotone sequence in a preorder is
nonzero, as none of the composites of these arrows vanishes in the linearization. -/
theorem not_isZero_bassModule_free [Nontrivial R] {c : ℕ → α} (hc : Monotone c) :
    ¬ IsZero (ModCat.bassModule (fun n ↦ (Free.embedding R α).obj (c n))
      fun n ↦ (Free.embedding R α).map (homOfLE (hc n.le_succ))) := by
  rw [ModCat.isZero_bassModule_iff]
  push Not
  exact ⟨0, fun j hj h ↦ Free.embedding_map_ne_zero R _
    (((Free.embedding R α).map_ofSequence_map (fun n ↦ homOfLE (hc n.le_succ)) _).trans h)⟩

end BassModule

variable (k : Type*) [Field k] {α : Type u} [Preorder α]

/-- **The linearization of a preorder is left perfect exactly when the preorder has no infinite
strictly increasing sequence.** -/
theorem isLeftPerfectCategory_free_iff : IsLeftPerfectCategory (Free k α) ↔ WellFoundedGT α := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ⟨LeftMorphismIdeal.isTNilpotent_iff.2 fun c f hf ↦ ?_⟩⟩
  · by_contra hα
    rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty,
      not_isEmpty_iff] at hα
    obtain ⟨e⟩ := hα
    have hc (n : ℕ) : e n < e (n + 1) := e.map_rel_iff.2 n.lt_succ_self
    obtain ⟨n, hn⟩ := LeftMorphismIdeal.isTNilpotent_iff.1 h.isTNilpotent
      (fun n ↦ (Free.embedding k α).obj (e n))
      (fun n ↦ (Free.embedding k α).map (homOfLE (hc n).le)) fun n ↦ by
        simpa using embedding_map_mem_jacobsonRadical_free k (hc n)
    exact Free.embedding_map_ne_zero k _
      (((Free.embedding k α).map_ofSequence_map (fun n ↦ homOfLE (hc n).le) _).trans hn)
  · by_contra hne
    push Not at hne
    have hJ (n : ℕ) : f n ∈ jacobsonRadical (c n) (c (n + 1)) := by simpa using hf n
    -- Every arrow is nonzero, since the composites through it are.
    have hf0 (n : ℕ) : f n ≠ 0 := fun h0 ↦ hne (n + 1) <| by
      rw [Functor.ofSequence_map_homOfLE_le_succ f (Nat.zero_le n), h0, comp_zero]
    exact not_strictMono_of_wellFoundedGT (α := α) c <| strictMono_nat_of_lt_succ fun n ↦
      lt_of_mem_jacobsonRadical_free k (α := α) (X := c n) (Y := c (n + 1)) (hJ n) (hf0 n)

/-- **The linearization of a preorder is right perfect exactly when the preorder has no infinite
strictly decreasing sequence**: `(Free k α)ᵒᵖ` is left perfect iff `α` is well-founded. -/
theorem isLeftPerfectCategory_op_free_iff :
    IsLeftPerfectCategory (Free k α)ᵒᵖ ↔ WellFoundedLT α := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ⟨LeftMorphismIdeal.isTNilpotent_iff.2 fun c f hf ↦ ?_⟩⟩
  · by_contra hα
    rw [WellFoundedLT, RelEmbedding.wellFounded_iff_isEmpty,
      not_isEmpty_iff] at hα
    obtain ⟨e⟩ := hα
    have hc (n : ℕ) : e (n + 1) < e n := e.map_rel_iff.2 n.lt_succ_self
    obtain ⟨n, hn⟩ := LeftMorphismIdeal.isTNilpotent_iff.1 h.isTNilpotent
      (fun n ↦ Opposite.op ((Free.embedding k α).obj (e n)))
      (fun n ↦ ((Free.embedding k α).map (homOfLE (hc n).le)).op) fun n ↦ by
        rw [MorphismIdeal.toLeftMorphismIdeal_hom, jacobsonRadicalIdeal_op,
          MorphismIdeal.mem_op_hom, jacobsonRadicalIdeal_hom, Quiver.Hom.unop_op]
        exact embedding_map_mem_jacobsonRadical_free k (hc n)
    -- The arrows are the images of the arrows `e n ⟶ e (n + 1)` of `αᵒᵖ`.
    have := ((Free.embedding k α).op.map_ofSequence_map (fun n ↦ (homOfLE (hc n).le).op) _).trans hn
    exact Free.embedding_map_ne_zero k _ (Quiver.Hom.op_inj (this.trans (op_zero _ _).symm))
  · by_contra hne
    push Not at hne
    have hJ (n : ℕ) : (f n).unop ∈ jacobsonRadical (c (n + 1)).unop (c n).unop := by
      simpa using hf n
    have hf0 (n : ℕ) : (f n).unop ≠ 0 := fun h0 ↦ hne (n + 1) <| by
      rw [Functor.ofSequence_map_homOfLE_le_succ f (Nat.zero_le n),
        ← Quiver.Hom.op_unop (f n), h0, op_zero, comp_zero]
    refine not_strictAnti_of_wellFoundedLT (α := α) (fun n ↦ (c n).unop) <|
      strictAnti_nat_of_succ_lt fun n ↦ lt_of_mem_jacobsonRadical_free k (α := α)
        (X := (c (n + 1)).unop) (Y := (c n).unop) (hJ n) (hf0 n)

/-- The linearization of a preorder without infinite strictly increasing sequences, for instance a
finite one, is left perfect. -/
instance isLeftPerfectCategory_free [WellFoundedGT α] : IsLeftPerfectCategory (Free k α) :=
  (isLeftPerfectCategory_free_iff k).2 ‹_›

/-- The linearization of a well-founded preorder, for instance `ℕ` or a finite one, is right
perfect. -/
instance isLeftPerfectCategory_op_free [WellFoundedLT α] : IsLeftPerfectCategory (Free k α)ᵒᵖ :=
  (isLeftPerfectCategory_op_free_iff k).2 ‹_›

/-! ### Linear `A_∞` -/

/-- **Linear `A_∞` is not left perfect**: the arrows `0 ⟶ 1 ⟶ 2 ⟶ ⋯` of `Free k ℕ` are radical
and none of their composites vanishes. It is right perfect (`TauCeti.isLeftPerfectCategory_op_free`)
and in particular semilocal. Its Bass module `B` of the arrows `i ⟶ i + 1` is nonzero and satisfies
`J · B = B` (`TauCeti.not_isZero_bassModule_free`, `TauCeti.smul_bassModule_free_eq_top`). -/
theorem not_isLeftPerfectCategory_free_nat : ¬ IsLeftPerfectCategory (Free k ℕ) := by
  rw [isLeftPerfectCategory_free_iff]
  exact fun _ ↦ not_strictMono_of_wellFoundedGT (id : ℕ → ℕ) strictMono_id

end TauCeti
