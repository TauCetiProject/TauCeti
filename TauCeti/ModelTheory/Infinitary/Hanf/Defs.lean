/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.Semantics

/-!
# Hanf bounds and the Hanf number of a sentence

Fix a carrier universe `w`. An `L_{ω₁ω}` sentence `φ` **has arbitrarily large models** when for
each cardinal `κ` it has a model in `Type w` of cardinality at least `κ`. A cardinal `κ` is a
**Hanf bound** for `φ` when a nonempty model of `φ` of cardinality at least `κ` forces arbitrarily
large models, and the **Hanf number** of `φ` is the least Hanf bound.

The Hanf predicates count nonempty models only. So `∀x ⊥`, which has no nonempty model, has Hanf
number `0`: every cardinal is a Hanf bound. Over the empty language its empty model would count
under the other convention, giving Hanf number `1`.

Every sentence has a Hanf bound: if `φ` lacks arbitrarily large models, some cardinal exceeds the
cardinality of all its models, and that cardinal is a Hanf bound vacuously. Hanf bounds are
upward closed, so `κ` is a Hanf bound exactly when the Hanf number is at most `κ`. A sentence
whose nonempty models have cardinality at most `κ`, attained, has Hanf number `succ κ`. All three
notions depend only on the cardinalities of the nonempty models, so sentences in possibly different
languages with the same nonempty model sizes have the same Hanf bounds and Hanf number.

## Main definitions

* `FirstOrder.Language.HasArbLargeModels φ`: for each cardinal `κ`, `φ` has a model of cardinality
  at least `κ`.
* `FirstOrder.Language.IsHanfBound φ κ`: a nonempty model of cardinality at least `κ` forces
  arbitrarily large models.
* `FirstOrder.Language.hanfNumber φ`: the least Hanf bound.

## Main results

* `FirstOrder.Language.IsHanfBound.mono`: Hanf bounds are upward closed.
* `FirstOrder.Language.exists_isHanfBound`: every sentence has a Hanf bound.
* `FirstOrder.Language.isHanfBound_hanfNumber`: the Hanf number is a Hanf bound.
* `FirstOrder.Language.hanfNumber_le_iff`: `κ` is a Hanf bound exactly when the Hanf number is at
  most `κ`.
* `FirstOrder.Language.lt_hanfNumber_iff`: the cardinals below the Hanf number are exactly the
  cardinals that are not Hanf bounds.
* `FirstOrder.Language.isHanfBound_of_forall_lt` and `FirstOrder.Language.hanfNumber_eq_succ`: a
  cardinal above every nonempty model is a Hanf bound, and a largest nonempty model size `κ` gives
  Hanf number `succ κ`.
* `FirstOrder.Language.hasArbLargeModels_iff_nonempty`: arbitrarily large models may be taken
  nonempty.
* `FirstOrder.Language.hasArbLargeModels_congr_of_spectrum`,
  `FirstOrder.Language.isHanfBound_congr_of_spectrum` and
  `FirstOrder.Language.hanfNumber_congr_of_spectrum`: invariance under agreement of the nonempty
  model sizes, across languages; `hasArbLargeModels_congr`, `isHanfBound_congr` and
  `hanfNumber_congr` are the case of sentences with the same nonempty models.

## References

* H. J. Keisler and J. F. Knight, *Barwise: infinitary logic and admissible sets*, Bulletin of
  Symbolic Logic 10 (2004), §1.6.
* Ported from `cameronfreer/infinitary-logic` at commit
  `518a366cba97b1ae8c4dc64a297a396939bc3e0b`, `InfinitaryLogic/ModelTheory/Hanf.lean`.
* Divergences from that source: models live in an arbitrary carrier universe `w` rather than in
  `Type`; a Hanf bound counts only nonempty models; the successor computation and invariance under
  agreement of nonempty model sizes are added.
-/

public section

universe u v u' v' w

namespace FirstOrder.Language

open Cardinal

variable {L : Language.{u, v}}

/-- A sentence **has arbitrarily large models** when for each cardinal `κ` it has a model in
`Type w` of cardinality at least `κ`. -/
def HasArbLargeModels (φ : L.Sentenceω) : Prop :=
  ∀ κ : Cardinal.{w}, ∃ (M : Type w) (_ : L.Structure M), SentenceInf.Realize φ M ∧ κ ≤ #M

/-- A cardinal `κ` is a **Hanf bound** for a sentence when a nonempty model of cardinality at least
`κ` forces arbitrarily large models. -/
def IsHanfBound (φ : L.Sentenceω) (κ : Cardinal.{w}) : Prop :=
  (∃ (M : Type w) (_ : L.Structure M), Nonempty M ∧ SentenceInf.Realize φ M ∧ κ ≤ #M) →
    HasArbLargeModels.{u, v, w} φ

/-- The **Hanf number** of a sentence: its least Hanf bound. -/
noncomputable def hanfNumber (φ : L.Sentenceω) : Cardinal.{w} :=
  sInf {κ | IsHanfBound φ κ}

/-- Unfolding lemma for `HasArbLargeModels`. -/
theorem hasArbLargeModels_iff {φ : L.Sentenceω} :
    HasArbLargeModels.{u, v, w} φ ↔
      ∀ κ : Cardinal.{w}, ∃ (M : Type w) (_ : L.Structure M), SentenceInf.Realize φ M ∧ κ ≤ #M :=
  Iff.rfl

/-- Unfolding lemma for `IsHanfBound`. -/
theorem isHanfBound_iff {φ : L.Sentenceω} {κ : Cardinal.{w}} :
    IsHanfBound φ κ ↔
      ((∃ (M : Type w) (_ : L.Structure M), Nonempty M ∧ SentenceInf.Realize φ M ∧ κ ≤ #M) →
        HasArbLargeModels.{u, v, w} φ) :=
  Iff.rfl

/-- Unfolding lemma for `hanfNumber`. -/
theorem hanfNumber_def (φ : L.Sentenceω) :
    hanfNumber.{u, v, w} φ = sInf {κ : Cardinal.{w} | IsHanfBound φ κ} :=
  (rfl)

/-- **Monotonicity.** A cardinal at least a Hanf bound is a Hanf bound. -/
theorem IsHanfBound.mono {φ : L.Sentenceω} {κ μ : Cardinal.{w}} (hκ : IsHanfBound φ κ)
    (hκμ : κ ≤ μ) : IsHanfBound φ μ :=
  fun ⟨M, _, hM, hφ, hμ⟩ => hκ ⟨M, _, hM, hφ, hκμ.trans hμ⟩

/-- A sentence with arbitrarily large models has every cardinal as a Hanf bound. -/
theorem HasArbLargeModels.isHanfBound {φ : L.Sentenceω} (h : HasArbLargeModels.{u, v, w} φ)
    (κ : Cardinal.{w}) : IsHanfBound φ κ :=
  fun _ => h

/-- A cardinal exceeding every nonempty model of a sentence is a Hanf bound, vacuously. -/
theorem isHanfBound_of_forall_lt {φ : L.Sentenceω} {κ : Cardinal.{w}}
    (h : ∀ (M : Type w) [L.Structure M] [Nonempty M], SentenceInf.Realize φ M → #M < κ) :
    IsHanfBound φ κ :=
  fun ⟨M, _, _, hφ, hM⟩ => ((h M hφ).not_ge hM).elim

/-- **Existence.** Every sentence has a Hanf bound: without arbitrarily large models, some cardinal
exceeds the cardinality of every model, and it is a Hanf bound vacuously. -/
theorem exists_isHanfBound (φ : L.Sentenceω) : ∃ κ : Cardinal.{w}, IsHanfBound φ κ := by
  by_cases h : HasArbLargeModels.{u, v, w} φ
  · exact ⟨0, h.isHanfBound 0⟩
  · obtain ⟨κ, hκ⟩ := not_forall.1 h
    exact ⟨κ, isHanfBound_of_forall_lt fun M _ _ hφ => not_le.1 fun hM => hκ ⟨M, _, hφ, hM⟩⟩

/-- The Hanf number is a Hanf bound: the infimum of the nonempty set of Hanf bounds is attained. -/
@[simp]
theorem isHanfBound_hanfNumber (φ : L.Sentenceω) : IsHanfBound φ (hanfNumber.{u, v, w} φ) :=
  csInf_mem (s := {κ : Cardinal.{w} | IsHanfBound φ κ}) (exists_isHanfBound φ)

/-- **Leastness.** A cardinal is a Hanf bound exactly when the Hanf number is at most it. -/
theorem hanfNumber_le_iff {φ : L.Sentenceω} {κ : Cardinal.{w}} :
    hanfNumber φ ≤ κ ↔ IsHanfBound φ κ :=
  ⟨(isHanfBound_hanfNumber φ).mono,
    fun h => csInf_le' (s := {κ : Cardinal.{w} | IsHanfBound φ κ}) h⟩

/-- The cardinals below the Hanf number are exactly the cardinals that are not Hanf bounds. -/
theorem lt_hanfNumber_iff {φ : L.Sentenceω} {κ : Cardinal.{w}} :
    κ < hanfNumber φ ↔ ¬IsHanfBound φ κ := by
  rw [← not_le, hanfNumber_le_iff]

/-- A sentence has arbitrarily large models exactly when it has arbitrarily large nonempty models:
a model of cardinality at least `max κ 1` is nonempty. -/
theorem hasArbLargeModels_iff_nonempty {φ : L.Sentenceω} :
    HasArbLargeModels.{u, v, w} φ ↔ ∀ κ : Cardinal.{w},
      ∃ (M : Type w) (_ : L.Structure M), Nonempty M ∧ SentenceInf.Realize φ M ∧ κ ≤ #M := by
  refine ⟨fun h κ => ?_, fun h κ => ?_⟩
  · obtain ⟨M, S, hφ, hM⟩ := h (max κ 1)
    exact ⟨M, S, mk_ne_zero_iff.1 (Cardinal.one_le_iff_ne_zero.1 (le_of_max_le_right hM)), hφ,
      le_of_max_le_left hM⟩
  · obtain ⟨M, S, -, hφ, hM⟩ := h κ
    exact ⟨M, S, hφ, hM⟩

/-- **The successor computation.** If a sentence has a nonempty model of cardinality at least `κ`
and every nonempty model has cardinality at most `κ`, its Hanf number is `succ κ`. -/
theorem hanfNumber_eq_succ {φ : L.Sentenceω} {κ : Cardinal.{w}}
    (hex : ∃ (M : Type w) (_ : L.Structure M), Nonempty M ∧ SentenceInf.Realize φ M ∧ κ ≤ #M)
    (hmax : ∀ (M : Type w) [L.Structure M] [Nonempty M], SentenceInf.Realize φ M → #M ≤ κ) :
    hanfNumber φ = Order.succ κ := by
  refine le_antisymm (hanfNumber_le_iff.2 (isHanfBound_of_forall_lt fun M _ _ hφ =>
    (hmax M hφ).trans_lt (Order.lt_succ κ))) (Order.succ_le_of_lt (lt_hanfNumber_iff.2 ?_))
  intro hb
  obtain ⟨M, _, _, hφ, hM⟩ := hasArbLargeModels_iff_nonempty.1 (hb hex) (Order.succ κ)
  exact (Order.lt_succ κ).not_ge (hM.trans (hmax M hφ))

section Congr

variable {L' : Language.{u', v'}} {φ : L.Sentenceω} {ψ : L'.Sentenceω}
  (h : ∀ κ : Cardinal.{w},
    (∃ (M : Type w) (_ : L.Structure M), Nonempty M ∧ SentenceInf.Realize φ M ∧ κ ≤ #M) ↔
      ∃ (N : Type w) (_ : L'.Structure N), Nonempty N ∧ SentenceInf.Realize ψ N ∧ κ ≤ #N)
include h

/-- Sentences, possibly in different languages, with nonempty models of the same sizes both have
or both lack arbitrarily large models. -/
theorem hasArbLargeModels_congr_of_spectrum :
    HasArbLargeModels.{u, v, w} φ ↔ HasArbLargeModels.{u', v', w} ψ := by
  simp only [hasArbLargeModels_iff_nonempty, h]

/-- Sentences, possibly in different languages, with nonempty models of the same sizes have the
same Hanf bounds. -/
theorem isHanfBound_congr_of_spectrum {κ : Cardinal.{w}} :
    IsHanfBound φ κ ↔ IsHanfBound ψ κ := by
  simp only [isHanfBound_iff, h, hasArbLargeModels_congr_of_spectrum h]

/-- Sentences, possibly in different languages, with nonempty models of the same sizes have the
same Hanf number. -/
theorem hanfNumber_congr_of_spectrum : hanfNumber.{u, v, w} φ = hanfNumber.{u', v', w} ψ :=
  congrArg sInf (Set.ext fun _ => isHanfBound_congr_of_spectrum h)

end Congr

section SameModels

variable {φ ψ : L.Sentenceω}

/-- Sentences with the same nonempty models have nonempty models of the same sizes. -/
private theorem spectrum_iff_of_forall (h : ∀ (M : Type w) [L.Structure M] [Nonempty M],
    SentenceInf.Realize φ M ↔ SentenceInf.Realize ψ M) (κ : Cardinal.{w}) :
    (∃ (M : Type w) (_ : L.Structure M), Nonempty M ∧ SentenceInf.Realize φ M ∧ κ ≤ #M) ↔
      ∃ (M : Type w) (_ : L.Structure M), Nonempty M ∧ SentenceInf.Realize ψ M ∧ κ ≤ #M :=
  exists_congr fun M => exists_congr fun _ =>
    ⟨fun ⟨hM, hφ, hκ⟩ => ⟨hM, (h M).1 hφ, hκ⟩, fun ⟨hM, hψ, hκ⟩ => ⟨hM, (h M).2 hψ, hκ⟩⟩

variable (h : ∀ (M : Type w) [L.Structure M] [Nonempty M],
  SentenceInf.Realize φ M ↔ SentenceInf.Realize ψ M)
include h

/-- Sentences with the same nonempty models in `Type w` both have or both lack arbitrarily large
models. -/
theorem hasArbLargeModels_congr :
    HasArbLargeModels.{u, v, w} φ ↔ HasArbLargeModels.{u, v, w} ψ :=
  hasArbLargeModels_congr_of_spectrum (spectrum_iff_of_forall h)

/-- Sentences with the same nonempty models in `Type w` have the same Hanf bounds. -/
theorem isHanfBound_congr {κ : Cardinal.{w}} : IsHanfBound φ κ ↔ IsHanfBound ψ κ :=
  isHanfBound_congr_of_spectrum (spectrum_iff_of_forall h)

/-- Sentences with the same nonempty models in `Type w` have the same Hanf number. -/
theorem hanfNumber_congr : hanfNumber.{u, v, w} φ = hanfNumber.{u, v, w} ψ :=
  hanfNumber_congr_of_spectrum (spectrum_iff_of_forall h)

end SameModels

end FirstOrder.Language
