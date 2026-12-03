/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.FieldEmbedding

/-!
# Algebraicity from bounded complex embeddings

Let `E` be a field of characteristic zero of cardinality at most the continuum. An element of `E`
whose images under all field embeddings `E → ℂ` are bounded in absolute value is algebraic over
`ℚ`. When `E` is algebraically closed of cardinality exactly the continuum, it is enough to bound
the images under the field isomorphisms `E ≃ ℂ`; for `E = ℂ` these are the abstract field
automorphisms of `ℂ`. A transcendental element can be sent to any transcendental complex number,
in particular to one of arbitrarily large absolute value. This gives an archimedean test for
algebraicity without choosing a nonarchimedean absolute value, and it is how the complex
embeddings of a coefficient field such as `AlgebraicClosure ℚ_[ℓ]` detect algebraic numbers.

## Main results

* `TauCeti.Complex.isAlgebraic_of_forall_norm_apply_le`: for `#E ≤ 𝔠`, bounded images under all
  field embeddings `E → ℂ` force algebraicity over `ℚ`.
* `TauCeti.Complex.isAlgebraic_of_forall_norm_ringEquiv_le`: for `E` algebraically closed with
  `#E = 𝔠`, bounded images under all field isomorphisms `E ≃ ℂ` force algebraicity over `ℚ`.

## References

* Pierre Deligne, *La conjecture de Weil. II*, Publications Mathématiques de l'IHÉS 52 (1980),
  Remarque (1.2.11).
-/

public section

open Cardinal

namespace TauCeti.Complex

variable {E : Type*} [Field E] [Algebra ℚ E] {α : E} {B : ℝ}

/-- A transcendental complex number has transcendental translates of arbitrarily large absolute
value. -/
private theorem exists_transcendental_lt_norm {z : ℂ} (hz : Transcendental ℚ z) (B : ℝ) :
    ∃ w : ℂ, Transcendental ℚ w ∧ B < ‖w‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (B + ‖z‖)
  refine ⟨z + m, fun h ↦ hz (by simpa using h.sub (isAlgebraic_natCast (R := ℚ) m)), ?_⟩
  have h := norm_sub_norm_le (m : ℂ) (-z)
  rw [norm_neg, _root_.Complex.norm_natCast, sub_neg_eq_add, add_comm (m : ℂ) z] at h
  linarith

/-- Let `E` be a field of characteristic zero with `#E ≤ 𝔠`. An element of `E` whose images under
all field embeddings `E → ℂ` are bounded in absolute value is algebraic over `ℚ`. -/
theorem isAlgebraic_of_forall_norm_apply_le (hE : #E ≤ 𝔠) (h : ∀ ι : E →+* ℂ, ‖ι α‖ ≤ B) :
    IsAlgebraic ℚ α := by
  by_contra hα
  obtain ⟨ι₀, hι₀⟩ := exists_algHom_injective (k := ℚ) hE
  obtain ⟨w, hw, hBw⟩ := exists_transcendental_lt_norm
    (fun h ↦ hα ((isAlgebraic_algHom_iff ι₀ hι₀).mp h)) B
  obtain ⟨ι, -, hι⟩ := exists_algHom_apply_eq (k := ℚ) hE hα hw
  have := h ι
  rw [RingHom.coe_coe, hι] at this
  linarith

/-- Let `E` be an algebraically closed field of characteristic zero with `#E = 𝔠`, such as `ℂ`
or `AlgebraicClosure ℚ_[ℓ]`. An element of `E` whose images under all field isomorphisms
`E ≃ ℂ` are bounded in absolute value is algebraic over `ℚ`. -/
theorem isAlgebraic_of_forall_norm_ringEquiv_le [IsAlgClosed E] (hE : #E = 𝔠)
    (h : ∀ ι : E ≃+* ℂ, ‖ι α‖ ≤ B) : IsAlgebraic ℚ α := by
  by_contra hα
  obtain ⟨ι₀⟩ := nonempty_algEquiv (k := ℚ) hE
  obtain ⟨w, hw, hBw⟩ := exists_transcendental_lt_norm
    (fun h ↦ hα ((isAlgebraic_algHom_iff ι₀.toAlgHom ι₀.injective).mp h)) B
  obtain ⟨ι, hι⟩ := exists_algEquiv_apply_eq (k := ℚ) hE hα hw
  have := h ι.toRingEquiv
  rw [AlgEquiv.coe_toRingEquiv, hι] at this
  linarith

end TauCeti.Complex
