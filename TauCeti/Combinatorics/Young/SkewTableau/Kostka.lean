/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Basic

/-!
# Skew Kostka numbers

The **skew Kostka number** `K_(λ/μ, w)` of a skew shape `λ/μ` and a weight function `w : ℕ → ℕ`
counts the semistandard tableaux of shape `λ/μ` whose content is `w`, that is, which use each
letter `k` exactly `w k` times. These are the coefficients of the monomial expansion of the skew
Schur functions, as the Kostka numbers `TauCeti.diagramKostkaNumber` of straight shapes are those
of the Schur functions.

## Main definitions

* `TauCeti.skewKostkaNumber`: the number of semistandard tableaux of a skew shape with a given
  content.

## Main results

* `TauCeti.skewKostkaNumber_ne_zero_iff`: it is nonzero exactly when such a tableau exists.
* `TauCeti.skewKostkaNumber_bot`: on a straight shape `λ/∅` it is the Kostka number of `λ`.
* `TauCeti.skewKostkaNumber_eq_zero_of_not_le`: it vanishes unless `μ ≤ λ`.
* `TauCeti.skewKostkaNumber_eq_zero_of_infinite_support`: it vanishes when the weight function has
  infinite support.
* `TauCeti.SkewSemistandardYoungTableau.card_eq_of_content_eq`: a semistandard tableau of shape
  `λ/μ` whose content is the diagram `ν` forces `|λ| = |μ| + |ν|`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.10.
-/

public section

namespace TauCeti

open SkewSemistandardYoungTableau

/-- The **skew Kostka number** `K_(λ/μ, w)` of the skew shape `outer / inner` and a weight
function `w`: the number of semistandard tableaux of shape `outer / inner` whose content is `w`. -/
noncomputable def skewKostkaNumber (inner outer : YoungDiagram) (w : ℕ → ℕ) : ℕ :=
  Nat.card {T : SkewSemistandardYoungTableau inner outer // ⇑T.content = w}

/-- The skew Kostka number counts the skew tableaux of the given shape and content. -/
theorem skewKostkaNumber_def (inner outer : YoungDiagram) (w : ℕ → ℕ) :
    skewKostkaNumber inner outer w =
      Nat.card {T : SkewSemistandardYoungTableau inner outer // ⇑T.content = w} :=
  (rfl)

/-- The semistandard tableaux of a fixed skew shape and content are finite: their entries on the
skew cells are letters that the content uses. -/
instance SkewSemistandardYoungTableau.finite_content_eq (inner outer : YoungDiagram)
    (w : ℕ → ℕ) : Finite {T : SkewSemistandardYoungTableau inner outer // ⇑T.content = w} := by
  by_cases hne : Nonempty {T : SkewSemistandardYoungTableau inner outer // ⇑T.content = w}
  swap
  · rw [not_nonempty_iff] at hne
    infer_instance
  obtain ⟨T₀, rfl⟩ := hne.some
  -- Every tableau of the content of `T₀` has its skew entries below `N`, a bound on the letters
  -- of `T₀`.
  have hlt (T : SkewSemistandardYoungTableau inner outer) (hT : ⇑T.content = ⇑T₀.content)
      (i j : ℕ) (h : (i, j) ∈ outer.cells \ inner.cells) :
      T i j < T₀.content.support.sup id + 1 := by
    have hpos := T.content_apply_pos h
    rw [hT] at hpos
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hpos.ne'))
  exact Finite.of_injective
    (fun T => (⟨T.val, hlt T.val T.property⟩ :
      BoundedSkewSSYT (T₀.content.support.sup id + 1) inner outer))
    fun T T' hTT' => Subtype.ext (Subtype.mk.inj hTT')

/-- **The sizes add up for a skew tableau whose content is a diagram**: a semistandard tableau of
shape `outer / inner` containing each letter `k` exactly `μ.rowLen k` times forces
`|outer| = |inner| + |μ|`, as its content counts its cells. -/
theorem SkewSemistandardYoungTableau.card_eq_of_content_eq {inner outer μ : YoungDiagram}
    (T : SkewSemistandardYoungTableau inner outer) (h : ⇑T.content = μ.rowLen) :
    outer.card = inner.card + μ.card := by
  have hle : inner.card ≤ outer.card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr T.le)
  have hsum : (T.content.sum fun _ m => m) = μ.card := by
    have hs : T.content.support ⊆ Finset.range (μ.colLen 0) := by
      intro k hk
      rw [Finsupp.mem_support_iff, h] at hk
      exact Finset.mem_range.mpr (YoungDiagram.rowLen_pos_iff.mp (Nat.pos_of_ne_zero hk))
    rw [Finsupp.sum_of_support_subset _ hs _ fun _ _ => rfl, h]
    exact (YoungDiagram.card_eq_sum_range_rowLen μ le_rfl).symm
  have := T.sum_content
  omega

/-- A skew Kostka number is nonzero exactly when a tableau of the prescribed skew shape and content
exists. -/
theorem skewKostkaNumber_ne_zero_iff {inner outer : YoungDiagram} {w : ℕ → ℕ} :
    skewKostkaNumber inner outer w ≠ 0 ↔
      ∃ T : SkewSemistandardYoungTableau inner outer, ⇑T.content = w := by
  rw [skewKostkaNumber_def, Nat.card_ne_zero]
  exact ⟨fun h => h.1.elim fun T => ⟨T.val, T.property⟩, fun ⟨T, hT⟩ => ⟨⟨⟨T, hT⟩⟩, inferInstance⟩⟩

/-- **On a straight shape the skew Kostka number is the Kostka number**: the skew tableaux of shape
`λ/∅` are the semistandard tableaux of shape `λ`, with the same content. -/
@[simp]
theorem skewKostkaNumber_bot (outer : YoungDiagram) (w : ℕ → ℕ) :
    skewKostkaNumber ⊥ outer w = diagramKostkaNumber outer w := by
  rw [skewKostkaNumber_def, diagramKostkaNumber_def]
  exact Nat.card_congr <| (botEquiv outer).subtypeEquiv fun T => by rw [content_botEquiv]

/-- **A skew Kostka number vanishes unless the inner diagram is contained in the outer one**: there
are no skew tableaux of shape `λ/μ` otherwise. -/
theorem skewKostkaNumber_eq_zero_of_not_le {inner outer : YoungDiagram} (h : ¬inner ≤ outer)
    (w : ℕ → ℕ) : skewKostkaNumber inner outer w = 0 :=
  haveI : IsEmpty {T : SkewSemistandardYoungTableau inner outer // ⇑T.content = w} :=
    ⟨fun T => h T.val.le⟩
  Nat.card_of_isEmpty

/-- **A skew Kostka number vanishes when the weight function has infinite support**: a tableau uses
only finitely many letters. -/
theorem skewKostkaNumber_eq_zero_of_infinite_support (inner outer : YoungDiagram) {w : ℕ → ℕ}
    (hw : (Function.support w).Infinite) : skewKostkaNumber inner outer w = 0 := by
  by_contra h
  obtain ⟨T, rfl⟩ := skewKostkaNumber_ne_zero_iff.mp h
  exact hw T.content.hasFiniteSupport

end TauCeti
