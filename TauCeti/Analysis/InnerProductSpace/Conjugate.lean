/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Normed.Module.Conjugate

/-!
# Hermitian structure on a conjugate complex space

The conjugate inner product has the existing norm and topology of the conjugate space.
This is the fibrewise Hermitian structure used in complex bundle realification.
-/

public section

noncomputable section

open ComplexConjugate

namespace TauCeti.Conjugate

section Inner

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Conjugating the inner product preserves the given norm on the conjugate space. -/
instance instInnerProductSpace : InnerProductSpace ℂ (Conjugate V) where
  inner v w := conj (inner ℂ (ofConj v) (ofConj w))
  norm_sq_eq_re_inner v := by
    simpa using norm_sq_eq_re_inner (𝕜 := ℂ) (ofConj v)
  conj_inner_symm v w := by simp [inner_conj_symm]
  add_left v w u := by simp [inner_add_left]
  smul_left v w c := by simp [ofConj_smul, inner_smul_left]

/-- The Hermitian form on the conjugate is the conjugate of the original Hermitian form. -/
@[simp] theorem inner_toConj (v w : V) :
    inner ℂ (toConj v) (toConj w) = conj (inner ℂ v w) := rfl

/-- Reading the conjugate Hermitian form in the original space. -/
theorem inner_eq_conj (v w : Conjugate V) :
    inner ℂ v w = conj (inner ℂ (ofConj v) (ofConj w)) := rfl

end Inner

variable {V : Type*} [SeminormedAddCommGroup V] [Module ℂ V]

/-- The identity to the conjugate is a conjugate-linear isometry for the preserved norm. -/
@[expose] def toConjLI : V ≃ₗᵢ⋆[ℂ] Conjugate V where
  __ := toConjL.toLinearEquiv
  norm_map' v := by
    simpa only [ContinuousLinearEquiv.coe_toLinearEquiv, coe_toConjL] using norm_toConj v

@[simp] theorem toConjLI_apply (v : V) : toConjLI (V := V) v = toConj v := by
  simp [toConjLI, coe_toConjL]

end TauCeti.Conjugate
