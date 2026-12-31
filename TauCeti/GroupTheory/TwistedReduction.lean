/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Straight
public import TauCeti.GroupTheory.TwistedConjClasses

/-!
# Reduction by twisted conjugations that do not increase a length

Let `τ` be an endomorphism of a group `G`, let `ℓ : G → ℕ` be a function, thought of as a length,
and let `s k`, `k ∈ κ`, be elements of `G`, for instance the simple reflections of a Coxeter group.
An element `f` **reduces** to `g` when `g` is obtained from `f` by a sequence of `τ`-conjugations

`x ↦ s k * x * (τ (s k))⁻¹`,

none of which increases the length. He and Nie write `f → g` for this relation. They use it to
reach the elements of minimal length in a `τ`-conjugacy class.

An element is **terminal** when none of its reductions is shorter. Every element reduces to a
terminal one. An element of minimal length in its `τ`-conjugacy class is terminal. The converse
holds for an element that reduces to one of minimal length in its class. He and Nie prove that all
elements of an extended affine Weyl group have this property. It fails for general `G`, `ℓ` and
`s`.

A **reduction path** also allows a conjugation that lowers the length by two to stop halfway, at
`s k * f` instead of `s k * f * (τ (s k))⁻¹`. These are the paths in the reduction trees of He, Nie
and Yu, which record the reduction method of Deligne and Lusztig. The number `n` of the steps
`f ↦ s k * f` is part of the notion: in the cocenter of an Iwahori–Hecke algebra a path from `f` to
`g` contributes `zⁿ T_g` to the class of `T_f`.

## Main definitions

* `MonoidHom.TwistedReductionStep`: one such conjugation.
* `MonoidHom.TwistedReduces`: the reflexive transitive closure.
* `MonoidHom.IsTwistedTerminal`: no reduction of the element is shorter.
* `MonoidHom.HasReductionPath`: there is a reduction path with a given number of steps
  `f ↦ s k * f`.

## Main results

* `MonoidHom.TwistedReduces.length_le` and `MonoidHom.TwistedReduces.mk_eq_mk`: a reduction does not
  increase the length and stays in the `τ`-conjugacy class.
* `MonoidHom.TwistedReduces.symm_of_length_le` and
  `MonoidHom.IsTwistedTerminal.twistedReduces_symm`: a reduction which preserves the length, such as
  a reduction of a terminal element, can be reversed if the `s k` are closed under inverses.
* `MonoidHom.twistedReduces_map_iff`: reductions correspond under an injective homomorphism.
* `MonoidHom.IsStraight.length_eq_of_twistedReduces` and
  `MonoidHom.IsStraight.of_twistedReduces`: **a reduction of a straight element preserves the
  length, and its result is straight.**
* `MonoidHom.exists_twistedReduces_isTwistedTerminal`: every element reduces to a terminal one.
* `MonoidHom.exists_twistedReduces_length_lt_of_not_isTwistedTerminal`: an element that is not
  terminal has a reduction of the same length that a single conjugation makes shorter.
* `MonoidHom.IsTwistedTerminal.length_le_of_twistedReduces`: a terminal element that reduces to an
  element of minimal length in its class has minimal length.
* `MonoidHom.HasReductionPath.exists_length_add_eq`: along a reduction path the length drops by the
  number of steps `f ↦ s k * f` plus an even number.
* `MonoidHom.HasReductionPath.twistedReduces`: a reduction path without steps `f ↦ s k * f` is a
  reduction.
* `MonoidHom.TwistedReduces.hasReductionPath`: a reduction that preserves the length is a reduction
  path without steps `f ↦ s k * f`.
* `MonoidHom.exists_hasReductionPath_of_not_isTwistedTerminal`: if the length changes by one under
  multiplication by `s k` on the left and by `(τ (s k))⁻¹` on the right, then an element `f` that is
  not terminal has reduction paths to elements that are shorter by one and by two.
* `MonoidHom.HasReductionPath.exists_of_mul_right`: reduction paths descend along
  `x ↦ ι x * c`, for a homomorphism `ι` and an element `c` with `ι (τ' x) = c * τ (ι x) * c⁻¹`.

## References

* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), §2.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §2.
* X. He, S. Nie and Q. Yu, *Affine Deligne–Lusztig varieties with finite Coxeter parts*, Algebra
  Number Theory 18 (2024) (reduction trees and reduction paths).
-/

public section

namespace MonoidHom

variable {G κ : Type*} [Group G]

/-- The element `g` is the `τ`-conjugate of `f` by some `s k`, and is not longer than `f`. -/
def TwistedReductionStep (τ : G →* G) (ℓ : G → ℕ) (s : κ → G) (f g : G) : Prop :=
  ∃ k, s k * f * (τ (s k))⁻¹ = g ∧ ℓ g ≤ ℓ f

/-- The element `f` **reduces** to `g`: there is a sequence of `τ`-conjugations by the elements
`s k`, none of which increases the length, that carries `f` to `g`. -/
def TwistedReduces (τ : G →* G) (ℓ : G → ℕ) (s : κ → G) : G → G → Prop :=
  Relation.ReflTransGen (τ.TwistedReductionStep ℓ s)

variable {τ : G →* G} {ℓ : G → ℕ} {s : κ → G} {f g h : G}

/-- A single conjugation by `s k` that does not increase the length is a step. -/
theorem twistedReductionStep_iff :
    τ.TwistedReductionStep ℓ s f g ↔ ∃ k, s k * f * (τ (s k))⁻¹ = g ∧ ℓ g ≤ ℓ f :=
  Iff.rfl

/-- Reduction is the reflexive transitive closure of the steps. -/
theorem twistedReduces_iff_reflTransGen :
    τ.TwistedReduces ℓ s f g ↔ Relation.ReflTransGen (τ.TwistedReductionStep ℓ s) f g :=
  Iff.rfl

namespace TwistedReduces

/-- Every element reduces to itself. -/
@[refl]
protected theorem refl (f : G) : τ.TwistedReduces ℓ s f f :=
  Relation.ReflTransGen.refl

/-- Reductions compose. -/
@[trans]
protected theorem trans (hfg : τ.TwistedReduces ℓ s f g) (hgh : τ.TwistedReduces ℓ s g h) :
    τ.TwistedReduces ℓ s f h :=
  Relation.ReflTransGen.trans hfg hgh

/-- A reduction can be prolonged by a conjugation that does not increase the length. -/
theorem conj (hfg : τ.TwistedReduces ℓ s f g) (k : κ)
    (hk : ℓ (s k * g * (τ (s k))⁻¹) ≤ ℓ g) :
    τ.TwistedReduces ℓ s f (s k * g * (τ (s k))⁻¹) :=
  Relation.ReflTransGen.tail hfg ⟨k, rfl, hk⟩

/-- A reduction can be prolonged by a conjugation that does not increase the length. If `s k` has
square `1`, then the conjugate can be written as `s k * g * τ (s k)`. -/
theorem conj_of_mul_self_eq_one (hfg : τ.TwistedReduces ℓ s f g) {k : κ} (hs : s k * s k = 1)
    (hk : ℓ (s k * g * τ (s k)) ≤ ℓ g) : τ.TwistedReduces ℓ s f (s k * g * τ (s k)) := by
  have hinv : (τ (s k))⁻¹ = τ (s k) := by rw [← map_inv, inv_eq_of_mul_eq_one_left hs]
  simpa only [hinv] using hfg.conj k (by rwa [hinv])

/-- A reduction does not increase the length. -/
theorem length_le (hfg : τ.TwistedReduces ℓ s f g) : ℓ g ≤ ℓ f := by
  induction hfg with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨_, _, hle⟩ := hstep
    exact hle.trans ih

/-- A reduction of `f` is a `τ`-conjugate of `f` by an element of the subgroup generated by the
elements `s k`. -/
theorem exists_mem_closure (hfg : τ.TwistedReduces ℓ s f g) :
    ∃ x ∈ Subgroup.closure (Set.range s), x * f * (τ x)⁻¹ = g := by
  induction hfg with
  | refl => exact ⟨1, one_mem _, by simp⟩
  | tail _ hstep ih =>
    obtain ⟨k, rfl, _⟩ := hstep
    obtain ⟨x, hx, rfl⟩ := ih
    exact ⟨s k * x, mul_mem (Subgroup.subset_closure ⟨k, rfl⟩) hx, by simp [mul_assoc]⟩

/-- A reduction stays in the `τ`-conjugacy class. -/
theorem mk_eq_mk (hfg : τ.TwistedReduces ℓ s f g) :
    TwistedConjClasses.mk τ g = TwistedConjClasses.mk τ f :=
  have ⟨x, _, hx⟩ := hfg.exists_mem_closure
  TwistedConjClasses.mk_eq_mk_iff.mpr ⟨x, hx⟩

/-- **A reduction which preserves the length can be reversed**, if the inverse of every `s k` is
some `s k'`, for instance if the `s k` are involutions. -/
theorem symm_of_length_le (hs : ∀ k, ∃ k', s k' = (s k)⁻¹) (hfg : τ.TwistedReduces ℓ s f g)
    (hle : ℓ f ≤ ℓ g) : τ.TwistedReduces ℓ s g f := by
  induction hfg using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head f h hstep hhg ih =>
    obtain ⟨k, rfl, hk⟩ := hstep
    obtain ⟨k', hk'⟩ := hs k
    have hhg : ℓ g ≤ ℓ (s k * f * (τ (s k))⁻¹) := length_le hhg
    have hf : s k' * (s k * f * (τ (s k))⁻¹) * (τ (s k'))⁻¹ = f := by simp [hk', mul_assoc]
    simpa only [hf] using (ih (hk.trans hle)).conj k' (by rw [hf]; exact hle.trans hhg)

end TwistedReduces

/-- **Reductions correspond under an injective homomorphism** `ι : H →* G` that intertwines `τ'` and
`τ` and carries the elements `t k` to the elements `s k`, for the length function `ℓ ∘ ι` on `H`.
The two families may have different index types. -/
theorem twistedReduces_map_iff {H κ' : Type*} [Group H] {τ' : H →* H} {t : κ' → H} {ι : H →* G}
    (hι : Function.Injective ι) (hτ : ∀ x, ι (τ' x) = τ (ι x))
    (ht : Set.range (fun k ↦ ι (t k)) = Set.range s) {x y : H} :
    τ.TwistedReduces ℓ s (ι x) (ι y) ↔ τ'.TwistedReduces (fun x ↦ ℓ (ι x)) t x y := by
  have hconj (g x : H) : ι g * ι x * (τ (ι g))⁻¹ = ι (g * x * (τ' g)⁻¹) := by
    rw [map_mul, map_mul, map_inv, hτ]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- Every element on the way is in the image of `ι`.
    suffices ∀ g, τ.TwistedReduces ℓ s (ι x) g →
        ∃ z, ι z = g ∧ τ'.TwistedReduces (fun x ↦ ℓ (ι x)) t x z by
      obtain ⟨z, hz, hxz⟩ := this _ h
      rwa [← hι hz]
    intro g h
    induction h with
    | refl => exact ⟨x, rfl, .refl x⟩
    | tail _ hstep ih =>
      obtain ⟨z, rfl, hxz⟩ := ih
      obtain ⟨k, rfl, hk⟩ := hstep
      obtain ⟨k', hk' : ι (t k') = s k⟩ := ht.ge ⟨k, rfl⟩
      rw [← hk', hconj] at hk ⊢
      exact ⟨_, rfl, hxz.conj k' hk⟩
  · rw [twistedReduces_iff_reflTransGen] at h ⊢
    refine h.lift ι (fun x y hxy ↦ ?_)
    obtain ⟨k', rfl, hk⟩ := twistedReductionStep_iff.1 hxy
    obtain ⟨k, hk' : s k = ι (t k')⟩ := ht.le ⟨k', rfl⟩
    exact twistedReductionStep_iff.2 ⟨k, by rw [hk', hconj], hk⟩

/-! ### Terminal elements -/

/-- The element `f` is **terminal** when no reduction of `f` is shorter than `f`. -/
def IsTwistedTerminal (τ : G →* G) (ℓ : G → ℕ) (s : κ → G) (f : G) : Prop :=
  ∀ g, τ.TwistedReduces ℓ s f g → ℓ f ≤ ℓ g

/-- An element is terminal when no reduction of it is shorter. -/
theorem isTwistedTerminal_iff :
    τ.IsTwistedTerminal ℓ s f ↔ ∀ g, τ.TwistedReduces ℓ s f g → ℓ f ≤ ℓ g :=
  Iff.rfl

/-- An element whose length is minimal in its `τ`-conjugacy class is terminal. -/
theorem isTwistedTerminal_of_forall_length_le (h : ∀ x, ℓ f ≤ ℓ (x * f * (τ x)⁻¹)) :
    τ.IsTwistedTerminal ℓ s f := fun g hfg ↦ by
  obtain ⟨x, -, rfl⟩ := hfg.exists_mem_closure
  exact h x

namespace IsTwistedTerminal

/-- A reduction of a terminal element has the same length. -/
theorem length_eq (hf : τ.IsTwistedTerminal ℓ s f) (hfg : τ.TwistedReduces ℓ s f g) : ℓ g = ℓ f :=
  hfg.length_le.antisymm (hf g hfg)

/-- A reduction of a terminal element is terminal. -/
theorem of_twistedReduces (hf : τ.IsTwistedTerminal ℓ s f) (hfg : τ.TwistedReduces ℓ s f g) :
    τ.IsTwistedTerminal ℓ s g :=
  fun h hgh ↦ hfg.length_le.trans (hf h (hfg.trans hgh))

/-- A reduction of a terminal element can be reversed, if the inverse of every `s k` is some
`s k'`. -/
theorem twistedReduces_symm (hf : τ.IsTwistedTerminal ℓ s f) (hs : ∀ k, ∃ k', s k' = (s k)⁻¹)
    (hfg : τ.TwistedReduces ℓ s f g) : τ.TwistedReduces ℓ s g f :=
  hfg.symm_of_length_le hs (hf g hfg)

/-- A terminal element that reduces to an element of minimal length in its `τ`-conjugacy class has
minimal length itself. -/
theorem length_le_of_twistedReduces (hf : τ.IsTwistedTerminal ℓ s f)
    (hfg : τ.TwistedReduces ℓ s f g) (hg : ∀ x, ℓ g ≤ ℓ (x * g * (τ x)⁻¹)) (x : G) :
    ℓ f ≤ ℓ (x * f * (τ x)⁻¹) := by
  obtain ⟨y, -, rfl⟩ := hfg.exists_mem_closure
  refine (hf _ hfg).trans ((hg (x * y⁻¹)).trans_eq ?_)
  simp [mul_assoc]

end IsTwistedTerminal

/-- **Every element reduces to a terminal one.** -/
theorem exists_twistedReduces_isTwistedTerminal (τ : G →* G) (ℓ : G → ℕ) (s : κ → G) (f : G) :
    ∃ g, τ.TwistedReduces ℓ s f g ∧ τ.IsTwistedTerminal ℓ s g := by
  obtain ⟨g, hfg, hg⟩ :=
    exists_minimalFor_of_wellFoundedLT (τ.TwistedReduces ℓ s f) ℓ ⟨f, .refl f⟩
  exact ⟨g, hfg, fun h hgh ↦ (le_total (ℓ h) (ℓ g)).elim (hg (hfg.trans hgh)) fun hle ↦ hle⟩

/-- An element that is not terminal has a reduction of the same length that becomes shorter under a
single conjugation. -/
theorem exists_twistedReduces_length_lt_of_not_isTwistedTerminal
    (hf : ¬τ.IsTwistedTerminal ℓ s f) :
    ∃ g, τ.TwistedReduces ℓ s f g ∧ ℓ g = ℓ f ∧ ∃ k, ℓ (s k * g * (τ (s k))⁻¹) < ℓ g := by
  simp only [isTwistedTerminal_iff, not_forall, not_le] at hf
  obtain ⟨h, hfh, hlt⟩ := hf
  induction hfh with
  | refl => exact absurd hlt (lt_irrefl _)
  | @tail g h hfg hstep ih =>
    by_cases hg : ℓ g < ℓ f
    · exact ih hg
    · obtain ⟨k, rfl, -⟩ := hstep
      have hgf : ℓ g = ℓ f := (TwistedReduces.length_le hfg).antisymm (not_lt.mp hg)
      exact ⟨g, hfg, hgf, k, hgf ▸ hlt⟩

namespace IsStraight

/-- **A reduction of a straight element preserves the length**, so that every step of it does. -/
theorem length_eq_of_twistedReduces (hf : τ.IsStraight ℓ f) (hmul : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hτ : ∀ x, ℓ (τ x) ≤ ℓ x) (hfg : τ.TwistedReduces ℓ s f g) :
    ℓ g = ℓ f := by
  obtain ⟨x, _, rfl⟩ := hfg.exists_mem_closure
  exact hfg.length_le.antisymm (hf.length_le hmul hτ x)

/-- **A straight element reduces only to straight elements.** -/
theorem of_twistedReduces (hf : τ.IsStraight ℓ f) (hmul : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hτ : ∀ x, ℓ (τ x) ≤ ℓ x) (hfg : τ.TwistedReduces ℓ s f g) :
    τ.IsStraight ℓ g := by
  obtain ⟨x, _, rfl⟩ := hfg.exists_mem_closure
  exact hf.of_length_le hmul hτ hfg.length_le

/-- A straight element is terminal. -/
theorem isTwistedTerminal (hf : τ.IsStraight ℓ f) (hmul : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hτ : ∀ x, ℓ (τ x) ≤ ℓ x) : τ.IsTwistedTerminal ℓ s f :=
  isTwistedTerminal_iff.mpr fun _ hfg ↦ (hf.length_eq_of_twistedReduces hmul hτ hfg).ge

end IsStraight

/-! ### Reduction paths -/

/-- There is a **reduction path** from `f` to `g` with `n` steps of the form `x ↦ s k * x`. The
steps of a reduction path are

* `x ↦ s k * x * (τ (s k))⁻¹`, if this preserves the length, and
* both `x ↦ s k * x` and `x ↦ s k * x * (τ (s k))⁻¹`, if multiplication by `s k` and then by
  `(τ (s k))⁻¹` lowers the length by one each time. -/
inductive HasReductionPath (τ : G →* G) (ℓ : G → ℕ) (s : κ → G) : ℕ → G → G → Prop
  /-- The path without steps. -/
  | refl (f : G) : HasReductionPath τ ℓ s 0 f f
  /-- A conjugation that preserves the length. -/
  | conj {n : ℕ} {f g : G} (k : κ) (h : ℓ (s k * f * (τ (s k))⁻¹) = ℓ f)
      (hg : HasReductionPath τ ℓ s n (s k * f * (τ (s k))⁻¹) g) : HasReductionPath τ ℓ s n f g
  /-- The first half of a conjugation that lowers the length by two. -/
  | mul {n : ℕ} {f g : G} (k : κ) (h : ℓ (s k * f) + 1 = ℓ f)
      (h' : ℓ (s k * f * (τ (s k))⁻¹) + 1 = ℓ (s k * f))
      (hg : HasReductionPath τ ℓ s n (s k * f) g) : HasReductionPath τ ℓ s (n + 1) f g
  /-- A conjugation that lowers the length by two. -/
  | conj_of_lt {n : ℕ} {f g : G} (k : κ) (h : ℓ (s k * f) + 1 = ℓ f)
      (h' : ℓ (s k * f * (τ (s k))⁻¹) + 1 = ℓ (s k * f))
      (hg : HasReductionPath τ ℓ s n (s k * f * (τ (s k))⁻¹) g) : HasReductionPath τ ℓ s n f g

namespace HasReductionPath

variable {m n : ℕ}

/-- Reduction paths compose, and the numbers of steps `x ↦ s k * x` add up. -/
protected theorem trans (hfg : τ.HasReductionPath ℓ s m f g) (hgh : τ.HasReductionPath ℓ s n g h) :
    τ.HasReductionPath ℓ s (m + n) f h := by
  induction hfg with
  | refl => rwa [zero_add]
  | conj k hk _ ih => exact .conj k hk (ih hgh)
  | mul k hk hk' _ ih => rw [Nat.add_right_comm]; exact .mul k hk hk' (ih hgh)
  | conj_of_lt k hk hk' _ ih => exact .conj_of_lt k hk hk' (ih hgh)

/-- A reduction path for the family `s` is a reduction path for every family `t` that contains the
elements of `s`. -/
theorem of_forall_exists_eq {κ' : Type*} {t : κ' → G} (ht : ∀ k, ∃ k', t k' = s k)
    (hfg : τ.HasReductionPath ℓ s n f g) : τ.HasReductionPath ℓ t n f g := by
  choose r hr using ht
  induction hfg with
  | refl => exact .refl _
  | conj k hk _ ih => rw [← hr] at hk ih; exact .conj _ hk ih
  | mul k hk hk' _ ih => rw [← hr] at hk hk' ih; exact .mul _ hk hk' ih
  | conj_of_lt k hk hk' _ ih => rw [← hr] at hk hk' ih; exact .conj_of_lt _ hk hk' ih

/-- Along a reduction path with `n` steps `x ↦ s k * x` the length drops by `n` plus an even
number. -/
theorem exists_length_add_eq (hfg : τ.HasReductionPath ℓ s n f g) :
    ∃ k, ℓ g + n + 2 * k = ℓ f := by
  induction hfg with
  | refl => exact ⟨0, rfl⟩
  | conj k hk _ ih => exact hk ▸ ih
  | mul k hk hk' _ ih => exact ih.imp fun _ _ ↦ by omega
  | conj_of_lt k hk hk' _ ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨j + 1, by omega⟩

/-- A reduction path without steps `x ↦ s k * x` is a reduction. -/
theorem twistedReduces (hfg : τ.HasReductionPath ℓ s 0 f g) : τ.TwistedReduces ℓ s f g := by
  generalize hn : 0 = n at hfg
  induction hfg with
  | refl => rfl
  | conj k hk _ ih => exact ((TwistedReduces.refl _).conj k hk.le).trans (ih hn)
  | mul => simp at hn
  | conj_of_lt k hk hk' _ ih => exact ((TwistedReduces.refl _).conj k (by omega)).trans (ih hn)

/-- A reduction that preserves the length is a reduction path without steps `x ↦ s k * x`. -/
theorem _root_.MonoidHom.TwistedReduces.hasReductionPath (hfg : τ.TwistedReduces ℓ s f g)
    (hle : ℓ f ≤ ℓ g) : τ.HasReductionPath ℓ s 0 f g := by
  induction hfg with
  | refl => exact .refl f
  | tail hfg hstep ih =>
    have hgf := TwistedReduces.length_le hfg
    obtain ⟨k, rfl, hk⟩ := hstep
    exact (ih (hle.trans hk)).trans (.conj k (hk.antisymm (hgf.trans hle)) (.refl _))

/-- **Reduction paths descend along `x ↦ ι x * c`.** Let `ι : H →* G` be a homomorphism and `c` an
element of `G` such that `ι (τ' x) = c * τ (ι x) * c⁻¹`. If `ι` carries the elements `t k` to `s k`,
and `ℓ' x` is the length of `ι x * c`, then every reduction path that starts at `ι x * c` comes from
a reduction path in `H`.

For an extended affine Weyl group `G = H ⋊ Ω` this expresses the reduction paths for `τ` in the
coset `H c` of `c ∈ Ω` by those in the affine Weyl group `H` for `Ad(c) ∘ τ`. -/
theorem exists_of_mul_right {H : Type*} [Group H] {τ' : H →* H} {ℓ' : H → ℕ} {t : κ → H}
    {ι : H →* G} {c : G} (hτ : ∀ x, ι (τ' x) = c * τ (ι x) * c⁻¹) (hℓ : ∀ x, ℓ (ι x * c) = ℓ' x)
    (ht : ∀ k, ι (t k) = s k) {x : H} (hfg : τ.HasReductionPath ℓ s n (ι x * c) g) :
    ∃ y, ι y * c = g ∧ τ'.HasReductionPath ℓ' t n x y := by
  have hmul k x : s k * (ι x * c) = ι (t k * x) * c := by rw [map_mul, ht, mul_assoc]
  have hconj k x : s k * (ι x * c) * (τ (s k))⁻¹ = ι (t k * x * (τ' (t k))⁻¹) * c := by
    rw [hmul, map_mul ι (t k * x), map_inv, hτ, ht]
    group
  generalize hf : ι x * c = f at hfg
  induction hfg generalizing x with
  | refl => exact ⟨x, hf, .refl x⟩
  | conj k hk _ ih =>
    subst hf
    rw [hconj, hℓ, hℓ] at hk
    exact (ih (hconj k x).symm).imp fun _ hy ↦ hy.imp_right (.conj k hk)
  | mul k hk hk' _ ih =>
    subst hf
    rw [hmul, hℓ, hℓ] at hk
    rw [hconj, hmul, hℓ, hℓ] at hk'
    exact (ih (hmul k x).symm).imp fun _ hy ↦ hy.imp_right (.mul k hk hk')
  | conj_of_lt k hk hk' _ ih =>
    subst hf
    rw [hmul, hℓ, hℓ] at hk
    rw [hconj, hmul, hℓ, hℓ] at hk'
    exact (ih (hconj k x).symm).imp fun _ hy ↦ hy.imp_right (.conj_of_lt k hk hk')

end HasReductionPath

/-- **The branching step of the reduction method.** Suppose that multiplication by `s k` on the left
and by `(τ (s k))⁻¹` on the right changes the length by one. If some reduction of `f` is shorter
than `f`, then `f` reduces to an element `g` of the same length such that, for some `k`, there are
reduction paths from `f` to `s k * g` and to `s k * g * (τ (s k))⁻¹`, which are shorter by one and
by two. -/
theorem exists_hasReductionPath_of_not_isTwistedTerminal
    (hl : ∀ k x, ℓ (s k * x) = ℓ x + 1 ∨ ℓ (s k * x) + 1 = ℓ x)
    (hr : ∀ k x, ℓ (x * (τ (s k))⁻¹) = ℓ x + 1 ∨ ℓ (x * (τ (s k))⁻¹) + 1 = ℓ x)
    (hf : ¬τ.IsTwistedTerminal ℓ s f) :
    ∃ g k, τ.TwistedReduces ℓ s f g ∧ ℓ g = ℓ f ∧ ℓ (s k * g) + 1 = ℓ f ∧
      ℓ (s k * g * (τ (s k))⁻¹) + 2 = ℓ f ∧ τ.HasReductionPath ℓ s 1 f (s k * g) ∧
      τ.HasReductionPath ℓ s 0 f (s k * g * (τ (s k))⁻¹) := by
  obtain ⟨g, hfg, hg, k, hk⟩ := exists_twistedReduces_length_lt_of_not_isTwistedTerminal hf
  have hl := hl k g
  have hr := hr k (s k * g)
  have h₁ : ℓ (s k * g) + 1 = ℓ g := by omega
  have h₂ : ℓ (s k * g * (τ (s k))⁻¹) + 1 = ℓ (s k * g) := by omega
  have hpath := hfg.hasReductionPath hg.ge
  exact ⟨g, k, hfg, hg, by omega, by omega, hpath.trans (.mul k h₁ h₂ (.refl _)),
    hpath.trans (.conj_of_lt k h₁ h₂ (.refl _))⟩

end MonoidHom
