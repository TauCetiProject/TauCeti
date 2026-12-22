/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.Data.Int.Interval

/-!
# Local freeness of bounded complexes of projective modules

All terms of a bounded complex of finite projective modules become finite free after
localizing at a single element outside a given prime.
-/

public section

open CategoryTheory Limits TensorProduct

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- At a prime, a bounded complex of finite projective modules is termwise free after
localizing at a single element outside the prime. -/
theorem exists_free_tensor_away (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (hP : ∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i))
    (p : PrimeSpectrum R) :
    ∃ s ∉ p.asIdeal, ∀ i, Module.Free (Localization.Away s)
      (Localization.Away s ⊗[R] P.X i) := by
  classical
  obtain ⟨s, hs, hfree⟩ := Module.exists_free_tensor_away (Finset.Icc a b) (fun i ↦ P.X i) p
    fun i _ ↦ by
      have : Module.Finite R (P.X i) := (hP i).1
      have : Module.Projective R (P.X i) := (hP i).2
      exact ⟨Module.finitePresentation_of_projective _ _, by
        rw [Module.freeLocus_eq_univ]; exact Set.mem_univ p⟩
  refine ⟨s, hs, fun i ↦ ?_⟩
  by_cases hi : i ∈ Finset.Icc a b
  · exact hfree i hi
  · have hzero : IsZero (P.X i) := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hi
      exact hi.elim (fun h ↦ P.isZero_of_isStrictlyGE a i h)
        (fun h ↦ P.isZero_of_isStrictlyLE b i h)
    have : Subsingleton (P.X i) := ModuleCat.subsingleton_of_isZero hzero
    infer_instance

end CochainComplex
