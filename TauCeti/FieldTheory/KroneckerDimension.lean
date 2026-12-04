/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Kronecker dimension of a field

The Kronecker dimension of a field is its transcendence degree over its prime field,
plus one in characteristic zero. It is zero for finite fields and one for both
the rational field and a rational function field in one variable over a finite field.

This invariant is used in Dittmann and Pop’s first-order characterization of finitely
generated fields. This file defines `TauCeti.kroneckerDimension`, gives its general formula
`TauCeti.kroneckerDimension_def` and its characteristic-zero and positive-characteristic
specializations, and proves invariance under field isomorphisms in
`TauCeti.kroneckerDimension_congr` using monotonicity of transcendence degree over prime
subfields (`RingHom.trdeg_bot_le`).

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Ann. of Math. (2) **198** (2023), no. 3, 1203–1227,
  [arXiv:2012.01307](https://arxiv.org/abs/2012.01307).
* B. Poonen, *Uniform first-order definitions in finitely generated fields*,
  Duke Math. J. **138** (2007), no. 1, 1–21.
-/

public section

/-- A field homomorphism cannot decrease transcendence degree over the prime subfields. -/
theorem RingHom.trdeg_bot_le {K L : Type u} [Field K] [Field L] (f : K →+* L) :
    Algebra.trdeg ↥(⊥ : Subfield K) K ≤ Algebra.trdeg ↥(⊥ : Subfield L) L := by
  let g := f.comp (⊥ : Subfield K).subtype
  have hrange : g.fieldRange = (⊥ : Subfield L) := by
    rw [← RingHom.map_fieldRange, Subfield.fieldRange_subtype, Subfield.map_bot]
  let φ := g.rangeRestrictFieldEquiv.trans (RingEquiv.subfieldCongr hrange)
  have hcomp : (algebraMap ↥(⊥ : Subfield L) L).comp φ.toRingHom =
      f.comp (algebraMap ↥(⊥ : Subfield K) K) := by
    ext x
    rfl
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (↥(⊥ : Subfield K)) K
  rw [← hs.cardinalMk_eq_trdeg]
  exact (hs.1.ringHom_of_comp_eq φ.toRingHom f φ.surjective f.injective
    hcomp).cardinalMk_le_trdeg

namespace TauCeti

/-- The Kronecker dimension of a field `K` is its transcendence degree over its prime
subfield, plus one in characteristic zero (Dittmann–Pop, §1; Poonen, Definition 2.1
for finitely generated fields). -/
noncomputable def kroneckerDimension (K : Type*) [Field K] : Cardinal :=
  Algebra.trdeg ↥(⊥ : Subfield K) K + (if ringChar K = 0 then 1 else 0)

/-- The Kronecker dimension of `K` adds the characteristic-zero term to the
transcendence degree of `K` over its prime subfield. -/
theorem kroneckerDimension_def (K : Type*) [Field K] :
    kroneckerDimension K =
      Algebra.trdeg ↥(⊥ : Subfield K) K + (if ringChar K = 0 then 1 else 0) := by rfl

/-- In characteristic zero, `kroneckerDimension` is one more than the transcendence degree
over the prime subfield. -/
@[simp] theorem kroneckerDimension_of_ringChar_eq_zero {K : Type*} [Field K]
    (h : ringChar K = 0) :
    kroneckerDimension K = Algebra.trdeg ↥(⊥ : Subfield K) K + 1 := by
  rw [kroneckerDimension_def, ite_eq_left h]

/-- In positive characteristic, `kroneckerDimension` is the transcendence degree over the
prime subfield. -/
@[simp] theorem kroneckerDimension_of_ringChar_ne_zero {K : Type*} [Field K]
    (h : ringChar K ≠ 0) :
    kroneckerDimension K = Algebra.trdeg ↥(⊥ : Subfield K) K := by
  simp only [kroneckerDimension_def, ite_eq_right h, add_zero]

/-- Isomorphic fields have the same Kronecker dimension. -/
theorem kroneckerDimension_congr {K L : Type u} [Field K] [Field L] (e : K ≃+* L) :
    kroneckerDimension K = kroneckerDimension L := by
  have htrdeg : Algebra.trdeg ↥(⊥ : Subfield K) K = Algebra.trdeg ↥(⊥ : Subfield L) L :=
    e.toRingHom.trdeg_bot_le.antisymm e.symm.toRingHom.trdeg_bot_le
  have hchar : ringChar L = ringChar K :=
    ringChar.eq_iff.mpr (charP_of_injective_ringHom (f := e.toRingHom) e.injective (ringChar K))
  rw [kroneckerDimension_def, kroneckerDimension_def, htrdeg, hchar]

end TauCeti
