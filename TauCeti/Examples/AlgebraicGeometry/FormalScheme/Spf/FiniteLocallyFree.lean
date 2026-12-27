/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedTilde.FiniteLocallyFree
public import TauCeti.RingTheory.AdicRing.Padic

/-!
# Modules on `Spf ℤ_p` which are not locally free

On the formal scheme `Spf ℤ_p`, which has one point, we test the criteria of
`TauCeti.FormalScheme.Spf.isFiniteLocallyFree_pullbackTilde_obj_iff` and
`TauCeti.FormalScheme.Spf.isFiniteType_pullbackTilde_obj_iff`:

* the coherent module associated with `ℤ_p ⧸ (p)` is not locally free, although its support is the
  whole space;
* the module associated with the flat `ℤ_p`-module `ℚ_p` is not of finite type. So flatness of `M`
  does not suffice for `i^* M~` to be finite locally free.
-/

public section

open CategoryTheory
open TauCeti.FormalScheme TauCeti.FormalScheme.Spf

namespace TauCeti.Examples.FormalScheme.Spf

variable (p : ℕ) [Fact p.Prime]

/-- The coherent module on `Spf ℤ_p` associated with `ℤ_p ⧸ (p)` is not locally free. -/
theorem not_isFiniteLocallyFree_quotient_span_p :
    ¬ SheafOfModules.isFiniteLocallyFree (ofSpf ℤ_[p]).ringCatSheaf
      ((completedTilde ℤ_[p]).obj (.of ℤ_[p] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}))).obj := by
  rw [isFiniteLocallyFree_completedTilde_obj_iff]
  intro (h : Module.Projective ℤ_[p] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}))
  -- a projective module over the domain `ℤ_p` is torsion-free, but `p` kills `1 ≠ 0`
  have h1 : (p : ℤ_[p]) • (1 : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) = 0 := by
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have : Nontrivial (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) :=
    Ideal.Quotient.nontrivial_iff.mpr <| by
      rw [← PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.IsPrime.ne_top'
  exact (smul_eq_zero.mp h1).elim (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) one_ne_zero

/-- The module on `Spf ℤ_p` associated with `ℚ_p` is not of finite type. -/
theorem not_isFiniteType_padic :
    ¬ ((pullbackTilde ℤ_[p]).obj (.of ℤ_[p] ℚ_[p])).IsFiniteType := by
  rw [isFiniteType_pullbackTilde_obj_iff]
  intro (_ : Module.Finite ℤ_[p] ℚ_[p])
  exact IsDiscreteValuationRing.not_isField ℤ_[p] <|
    isField_of_isIntegral_of_isField (IsFractionRing.injective ℤ_[p] ℚ_[p]) (Field.toIsField ℚ_[p])

end TauCeti.Examples.FormalScheme.Spf
