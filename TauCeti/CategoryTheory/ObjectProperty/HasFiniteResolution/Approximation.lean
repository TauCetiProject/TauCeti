/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Exact.Resolution.Approximation
import TauCeti.CategoryTheory.Exact.Resolution.HasFiniteResolution

/-!
# Approximation sequences in an abelian category

Suppose each object of an extension-closed property `P` embeds in an object of `W` with
cokernel in `P`. A length-`n` resolution by `P` gives a short exact sequence starting at the
given object, with middle term of `W`-resolution length `n` and last term in `P`. For
positive `n`, a second sequence ends at the given object, with middle term in `P` and
first term of `W`-resolution length `n - 1`.

These are the abelian forms of the constructions in
`TauCeti.CategoryTheory.Exact.Resolution.Approximation`. The dual results apply the same
construction in the opposite category, with the generating condition stated in terms of
epimorphisms and their kernels in the original category.

## References

* M. Auslander and R.-O. Buchweitz, *The homological theory of maximal Cohen-Macaulay
  approximations*, Mémoires de la Société Mathématique de France 38 (1989), Theorem 1.1.
-/

public section

namespace CategoryTheory.ObjectProperty.hasFiniteResolutionOfLength

open Limits Opposite TauCeti ExactStructure

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {P W : ObjectProperty C}
  {M : C} {n : ℕ}

section Resolution

private theorem exists_conflation_of_mono
    (hstep : ∀ ⦃Y⦄, P Y → ∃ (B : C) (i : Y ⟶ B), W B ∧ Mono i ∧ P (cokernel i))
    (Y : C) (hY : P Y) :
    ∃ (B Z : C) (i : Y ⟶ B) (p : B ⟶ Z) (w : i ≫ p = 0),
      (abelian C).Conflation (ShortComplex.mk i p w) ∧ W B ∧ P Z := by
  obtain ⟨B, i, hB, _, hZ⟩ := hstep hY
  exact ⟨B, cokernel i, i, cokernel.π i, cokernel.condition i,
    (abelian_conflation _).2 (cokernelSequence_shortExact i), hB, hZ⟩

variable [P.IsClosedUnderExtensions]

/-- Embed an object with a length-`n` resolution by `P` in one with a length-`n` resolution
by `W`, with cokernel in `P`. -/
theorem exists_shortExact_of_mono (h : P.hasFiniteResolutionOfLength n M)
    (hstep : ∀ ⦃Y⦄, P Y → ∃ (B : C) (i : Y ⟶ B), W B ∧ Mono i ∧ P (cokernel i)) :
    ∃ (X Y : C) (i : M ⟶ X) (p : X ⟶ Y) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ W.hasFiniteResolutionOfLength n X ∧ P Y := by
  obtain ⟨r, hr⟩ := exists_finiteResolution_length_eq_iff.2 h
  obtain ⟨X, Y, i, p, w, hS, ⟨s, hs⟩, hY⟩ := r.exists_conflation_inflation
    ((isExtensionClosed_abelian_iff P).2 inferInstance) (exists_conflation_of_mono hstep)
  exact ⟨X, Y, i, p, w, (abelian_conflation _).1 hS,
    exists_finiteResolution_length_eq_iff.1 ⟨s, hs.trans hr⟩, hY⟩

/-- Present an object with a length-`n + 1` resolution by `P` as a quotient of an object of
`P` by one with a length-`n` resolution by `W`. -/
theorem exists_shortExact_of_mono_succ (h : P.hasFiniteResolutionOfLength (n + 1) M)
    (hstep : ∀ ⦃Y⦄, P Y → ∃ (B : C) (i : Y ⟶ B), W B ∧ Mono i ∧ P (cokernel i)) :
    ∃ (X Y : C) (i : X ⟶ Y) (p : Y ⟶ M) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ W.hasFiniteResolutionOfLength n X ∧ P Y := by
  obtain ⟨r, hr⟩ := exists_finiteResolution_length_eq_iff.2 h
  obtain ⟨X, Y, i, p, w, hS, hs, hY⟩ := r.exists_conflation_deflation
    ((isExtensionClosed_abelian_iff P).2 inferInstance) (exists_conflation_of_mono hstep) hr
  exact ⟨X, Y, i, p, w, (abelian_conflation _).1 hS, exists_finiteResolution_length_eq_iff.1 hs, hY⟩

end Resolution

section Coresolution

private theorem exists_conflation_op_of_epi
    (hstep : ∀ ⦃Y⦄, P Y → ∃ (B : C) (p : B ⟶ Y), W B ∧ Epi p ∧ P (kernel p))
    (Y : Cᵒᵖ) (hY : P.op Y) :
    ∃ (B Z : Cᵒᵖ) (i : Y ⟶ B) (p : B ⟶ Z) (w : i ≫ p = 0),
      (abelian Cᵒᵖ).Conflation (ShortComplex.mk i p w) ∧ W.op B ∧ P.op Z := by
  obtain ⟨B, p, hB, _, hZ⟩ := hstep hY
  exact ⟨op B, op (kernel p), p.op, (kernel.ι p).op, (ShortComplex.kernelSequence p).op.zero,
    (abelian_conflation _).2 (kernelSequence_shortExact p).op, hB, hZ⟩

variable [P.IsClosedUnderExtensions]

/-- Present an object with a length-`n` coresolution by `P` as a quotient of one with a
length-`n` coresolution by `W`, with kernel in `P`. -/
theorem exists_shortExact_of_epi (h : P.op.hasFiniteResolutionOfLength n (op M))
    (hstep : ∀ ⦃Y⦄, P Y → ∃ (B : C) (p : B ⟶ Y), W B ∧ Epi p ∧ P (kernel p)) :
    ∃ (X Y : C) (i : Y ⟶ X) (p : X ⟶ M) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ W.op.hasFiniteResolutionOfLength n (op X) ∧ P Y := by
  obtain ⟨r, hr⟩ := exists_finiteResolution_length_eq_iff.2 h
  obtain ⟨X, Y, i, p, w, hS, ⟨s, hs⟩, hY⟩ := r.exists_conflation_inflation
    ((isExtensionClosed_abelian_iff P.op).2 inferInstance) (exists_conflation_op_of_epi hstep)
  have hT := ((abelian_conflation _).1 hS).unop
  exact ⟨X.unop, Y.unop, p.unop, i.unop, (ShortComplex.mk i p w).unop.zero, hT,
    exists_finiteResolution_length_eq_iff.1 ⟨s, hs.trans hr⟩, hY⟩

/-- Embed an object with a length-`n + 1` coresolution by `P` in an object of `P` whose
cokernel has a length-`n` coresolution by `W`. -/
theorem exists_shortExact_of_epi_succ (h : P.op.hasFiniteResolutionOfLength (n + 1) (op M))
    (hstep : ∀ ⦃Y⦄, P Y → ∃ (B : C) (p : B ⟶ Y), W B ∧ Epi p ∧ P (kernel p)) :
    ∃ (X Y : C) (i : M ⟶ Y) (p : Y ⟶ X) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ W.op.hasFiniteResolutionOfLength n (op X) ∧ P Y := by
  obtain ⟨r, hr⟩ := exists_finiteResolution_length_eq_iff.2 h
  obtain ⟨X, Y, i, p, w, hS, hs, hY⟩ := r.exists_conflation_deflation
    ((isExtensionClosed_abelian_iff P.op).2 inferInstance) (exists_conflation_op_of_epi hstep) hr
  have hT := ((abelian_conflation _).1 hS).unop
  exact ⟨X.unop, Y.unop, p.unop, i.unop, (ShortComplex.mk i p w).unop.zero, hT,
    exists_finiteResolution_length_eq_iff.1 hs, hY⟩

end Coresolution

end CategoryTheory.ObjectProperty.hasFiniteResolutionOfLength
