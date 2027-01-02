/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Pivotal.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.Trace
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical.Basic

/-!
# The Temperley–Lieb category is spherical

The pivotal structure of the linear Temperley–Lieb category `TauCeti.TLCat R δ` given by the
identities is spherical, over every commutative ring `R` and for every loop value `δ`. On one strand
every endomorphism is a scalar, and the left and right dimensions agree because the object is its
own dual. Every object is a tensor power of one strand, and the equality of the left and right
traces passes to tensor products (`TauCeti.isSpherical_tensorObj`).

The categorical trace of an endomorphism of `of n` is the diagrammatic Markov trace
`TauCeti.TLAlg.trace`, and the quantum dimension of `of n` is `δ ^ n`.

## Main results

* `TauCeti.TLCat.instSphericalCategory`: the category is spherical.
* `TauCeti.TLCat.trace_asHom`, `TauCeti.TLCat.trace_eq_smul`: the categorical trace is the Markov
  trace.
* `TauCeti.TLCat.quantumDim_eq_smul`: the quantum dimensions.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §5.1.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R}

private theorem isSpherical_of : ∀ n : ℕ, isSpherical (TLCat R δ) (of n)
  -- `of 0` is the unit object and `of (n + 1)` is `of n ⊗ of 1`, by definition.
  | 0 => isSpherical_tensorUnit
  | n + 1 => isSpherical_tensorObj (isSpherical_of n) <| isSpherical_iff.mpr fun f => by
      rw [end_one_eq_smul_id f, leftTrace_smul, rightTrace_smul, leftTrace_id, rightTrace_id]
      -- `leftDim_rightDual` applies because the right dual of `of 1` is `of 1`, by definition.
      exact congrArg (_ • ·) (leftDim_rightDual (of 1))

/-- **The Temperley–Lieb category is spherical**, for the pivotal structure given by the
identities. -/
instance instSphericalCategory : SphericalCategory (TLCat R δ) :=
  sphericalCategory_iff_forall_isSpherical.mpr fun X => of_as X ▸ isSpherical_of X.as

/-- **The categorical trace is the diagrammatic Markov trace.** -/
@[simp]
theorem trace_asHom : ∀ {n : ℕ} (x : TLAlg R δ n),
    trace x.asHom = TLAlg.trace R δ n x • 𝟙 (𝟙_ (TLCat R δ))
  | 0, x => by
    rw [TLAlg.trace_zero_strands, endZeroAlgEquiv_apply]
    -- `trace_unit` applies because `of 0` is the unit object, by definition (`tensorUnit_as`).
    exact (trace_unit (C := TLCat R δ) x.asHom).trans (end_zero_eq_smul_id x.asHom)
  | n + 1, x => by
    rw [← TLAlg.trace_condExp, ← trace_asHom, trace_eq_rightTrace, trace_eq_rightTrace,
      TLAlg.asHom_condExp]
    -- `rightTrace_tensorObj` applies because `of (n + 1)` is `of n ⊗ of 1`, by definition
    -- (`tensorObj_of`).
    refine (rightTrace_tensorObj (X := of n) (Y := of 1) x.asHom).trans ?_
    rw [rightPartialTrace_def, pivotalExactPairing_evaluation_eq]
    -- The dual of `of 1` is `of 1` by definition.
    rfl

/-- The categorical trace of an endomorphism of `X` is its Markov trace on `X.as` strands. This is
`trace_asHom` for a morphism of the category. -/
theorem trace_eq_smul {X : TLCat R δ} (f : X ⟶ X) :
    trace f = TLAlg.trace R δ X.as (End.of f) • 𝟙 (𝟙_ (TLCat R δ)) :=
  -- `X` is `of X.as` (`of_as`) and `(End.of f).asHom` is `f`, both by definition.
  trace_asHom (n := X.as) (End.of f)

/-- **The quantum dimension of `of n` is `δ ^ n`.** -/
@[simp]
theorem quantumDim_eq_smul (X : TLCat R δ) :
    quantumDim X = δ ^ X.as • 𝟙 (𝟙_ (TLCat R δ)) := by
  rw [← trace_id, trace_eq_smul, End.of_id]
  -- `TLAlg.trace_one` applies because `TLAlg R δ X.as` is `End X`, by definition.
  exact congrArg (· • 𝟙 (𝟙_ (TLCat R δ))) (TLAlg.trace_one X.as)

end TauCeti.TLCat
