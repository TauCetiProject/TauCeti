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

## Main definitions

* `MonoidHom.TwistedReductionStep`: one such conjugation.
* `MonoidHom.TwistedReduces`: the reflexive transitive closure.
* `MonoidHom.IsTwistedTerminal`: no reduction of the element is shorter.

## Main results

* `MonoidHom.TwistedReduces.length_le` and `MonoidHom.TwistedReduces.mk_eq_mk`: a reduction does not
  increase the length and stays in the `τ`-conjugacy class.
* `MonoidHom.IsStraight.length_eq_of_twistedReduces` and
  `MonoidHom.IsStraight.of_twistedReduces`: **a reduction of a straight element preserves the
  length, and its result is straight.**
* `MonoidHom.exists_twistedReduces_isTwistedTerminal`: every element reduces to a terminal one.
* `MonoidHom.exists_twistedReduces_length_lt_of_not_isTwistedTerminal`: an element that is not
  terminal has a reduction of the same length that a single conjugation makes shorter.
* `MonoidHom.IsTwistedTerminal.length_le_of_twistedReduces`: a terminal element that reduces to an
  element of minimal length in its class has minimal length.

## References

* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), §2.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §2.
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

end TwistedReduces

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

end MonoidHom
