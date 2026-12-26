/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Pivotal.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.Trace
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
import TauCeti.Algebra.TemperleyLieb.Category.Presentation

/-!
# The Temperley–Lieb category is spherical

The pivotal structure of the linear Temperley–Lieb category `TauCeti.TLCat R δ` given by the
identities is spherical, over every commutative ring `R` and for every loop value `δ`. On one strand
every endomorphism is a scalar, and both dimensions are the closed circle `δ`. Every object is a
tensor power of one strand, and the equality of the left and right traces passes to tensor products
(`TauCeti.isSpherical_tensorObj`).

The categorical trace of an endomorphism of `of n` is the diagrammatic Markov trace
`TauCeti.TLAlg.trace`, and the quantum dimension of `of n` is `δ ^ n`.

## Main results

* `TauCeti.TLCat.instSphericalCategory`: the category is spherical.
* `TauCeti.TLCat.trace_asHom`: the categorical trace is the Markov trace.
* `TauCeti.TLCat.quantumDim_eq`: the quantum dimensions.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §5.1.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R}

/-- Every endomorphism of one strand is a scalar. -/
theorem exists_eq_smul_id_of_one (f : (of 1 : TLCat R δ) ⟶ of 1) : ∃ r : R, f = r • 𝟙 (of 1) := by
  obtain ⟨a, ha⟩ := TemperleyLieb.toTLAlg_surjective R δ 1 (End.of f)
  refine ⟨TemperleyLieb.aug a, ?_⟩
  rw [TemperleyLieb.eq_algebraMap_aug_of_le_one le_rfl a, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one] at ha
  exact (congrArg End.asHom ha).symm

/-- The left dimension of one strand is the closed circle `δ`. -/
private theorem leftDim_of_one : leftDim (of 1 : TLCat R δ) = δ • 𝟙 (𝟙_ (TLCat R δ)) := by
  rw [← leftTrace_id, leftTrace_def, pivotalExactPairing_coevaluation_eq,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  -- The dual of `of 1` is `of 1` by definition.
  exact coevaluation_comp_evaluation_one

/-- The right dimension of one strand is the closed circle `δ`. -/
private theorem rightDim_of_one : rightDim (of 1 : TLCat R δ) = δ • 𝟙 (𝟙_ (TLCat R δ)) := by
  rw [← rightTrace_id, rightTrace_def, pivotalExactPairing_evaluation_eq,
    MonoidalCategory.id_whiskerRight, Category.id_comp]
  -- The dual of `of 1` is `of 1` by definition.
  exact coevaluation_comp_evaluation_one

private theorem isSpherical_of : ∀ n : ℕ, isSpherical (TLCat R δ) (of n)
  -- `of 0` is the unit object and `of (n + 1)` is `of n ⊗ of 1`, by definition.
  | 0 => isSpherical_tensorUnit
  | n + 1 => isSpherical_tensorObj (isSpherical_of n) <| isSpherical_iff.mpr fun f => by
      obtain ⟨r, rfl⟩ := exists_eq_smul_id_of_one f
      rw [leftTrace_smul, rightTrace_smul, leftTrace_id, rightTrace_id, leftDim_of_one,
        rightDim_of_one]

/-- **The Temperley–Lieb category is spherical**, for the pivotal structure given by the
identities. -/
instance instSphericalCategory : SphericalCategory (TLCat R δ) :=
  sphericalCategory_iff_forall_isSpherical.mpr fun X => isSpherical_of X.as

/-- **The categorical trace is the diagrammatic Markov trace.** -/
theorem trace_asHom : ∀ {n : ℕ} (x : TLAlg R δ n),
    trace x.asHom = TLAlg.trace R δ n x • 𝟙 (𝟙_ (TLCat R δ))
  | 0, x => by
    have h := (endZeroAlgEquiv (R := R) (δ := δ)).symm_apply_apply x
    rw [endZeroAlgEquiv_symm_apply, Algebra.algebraMap_eq_smul_one] at h
    -- `of 0` is the unit object by definition.
    rw [TLAlg.trace_zero_strands]
    exact (trace_unit (C := TLCat R δ) x.asHom).trans (congrArg End.asHom h).symm
  | n + 1, x => by
    rw [← TLAlg.trace_condExp, ← trace_asHom, trace_eq_rightTrace, trace_eq_rightTrace,
      TLAlg.asHom_condExp]
    refine (rightTrace_tensorObj (X := of n) (Y := of 1) x.asHom).trans ?_
    rw [pivotalExactPairing_evaluation_eq]
    -- The dual of `of 1` is `of 1` by definition.
    rfl

/-- **The quantum dimension of `of n` is `δ ^ n`.** -/
@[simp]
theorem quantumDim_eq (X : TLCat R δ) : quantumDim X = δ ^ X.as • 𝟙 (𝟙_ (TLCat R δ)) := by
  rw [← trace_id]
  exact (trace_asHom (1 : TLAlg R δ X.as)).trans (by rw [TLAlg.trace_one])

end TauCeti.TLCat
