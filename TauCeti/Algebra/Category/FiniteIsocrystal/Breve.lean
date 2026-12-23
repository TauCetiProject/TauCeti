/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.RankOne
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius

/-!
# Finite isocrystals over the completed maximal unramified extension

Let `E` be a nonarchimedean local field, and let `Breve E` be the completion of its maximal
unramified extension, with its arithmetic Frobenius. A finite isocrystal of rank one over `Breve E`
is isomorphic to the standard block `D(m, 1)` for exactly one integer `m`.

## Main results

* `TauCeti.FiniteIsocrystal.existsUnique_nonempty_standardBlock_one_iso_breve`: the classification
  of finite isocrystals of rank one over `Breve E`.

## References

* J. Lurie, *Lecture 26: Isocrystals*, Math 205 notes.
-/

public section

open CategoryTheory Module ValuativeRel TauCeti.MaxUnramifiedCompletion

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **Finite isocrystals of rank one over `Breve E`.** Let `ϖ` be a uniformizer of `Breve E`. A
finite isocrystal of rank one over `Breve E`, with the arithmetic Frobenius, is isomorphic to the
standard block `D(m, 1)` for exactly one integer `m`. -/
theorem existsUnique_nonempty_standardBlock_one_iso_breve
    {D : FiniteIsocrystal.{u} (MaxUnramifiedCompletion.frobenius E)}
    (hD : finrank (Breve E) D = 1) {ϖ : Breve E}
    (hϖ : (valuation (Breve E)).IsUniformizer ϖ) :
    ∃! m : ℤ, Nonempty
      (standardBlock (MaxUnramifiedCompletion.frobenius E) hϖ.ne_zero m 1 ≅ D) :=
  existsUnique_nonempty_standardBlock_one_iso hD frobenius_valuation_eq
    (fun _ ↦ exists_ne_zero_frobenius_eq_mul) hϖ

end TauCeti.FiniteIsocrystal
