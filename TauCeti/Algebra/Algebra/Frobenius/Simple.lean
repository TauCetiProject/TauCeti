/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.Symmetric
import Mathlib.RingTheory.SimpleRing.Field
import TauCeti.Algebra.CentralSimple.TraceForm
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.LinearAlgebra.BilinearForm.Transfer

/-!
# Symmetric Frobenius functionals on simple algebras

A finite-dimensional simple algebra over a field admits a symmetric Frobenius
functional. Its center can be inseparable over the field, in which case the
field trace vanishes. Composing the reduced trace over the center with any
nonzero linear functional on the center gives the required pairing.

For division algebras this is the construction in J. Lemay, *Valued Graphs and the
Representation Theory of Lie Algebras*, Lemma 3.5 (arXiv:1109.2107v1, Lemma 2.5).
It combines the reduced trace pairing of `TauCeti.Algebra.CentralSimple.TraceForm`
with transfer along a functional in `TauCeti.LinearAlgebra.BilinearForm.Transfer`.
-/

public section

namespace TauCeti

/-- Every finite-dimensional simple algebra over a field is symmetric Frobenius,
including division algebras with inseparable center. -/
theorem isSymmetricFrobenius_of_isSimpleRing (k A : Type*) [Field k] [Ring A]
    [Algebra k A] [IsSimpleRing A] [FiniteDimensional k A] : IsSymmetricFrobenius k A := by
  let Z := ↥(Subalgebra.center k A)
  have hc : IsField Z := IsSimpleRing.isField_center A
  let _ := hc.toField
  let _ : FiniteDimensional Z A := Subalgebra.finite_centerAlgebra_of_finite (R := k) (A := A)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k (one_ne_zero : (1 : Z) ≠ 0)
  have h : f ≠ 0 := fun he ↦ hf (by simp [he])
  rw [isSymmetricFrobenius_iff]
  refine ⟨f.comp ((Algebra.reducedTrace Z A).restrictScalars k), ?_, fun x y ↦ ?_⟩
  · have hB := (LinearMap.nondegenerate_compBilinForm_iff h).mpr
      (Algebra.nondegenerate_reducedTraceForm (K := Z) (A := A))
    exact LinearMap.IsFrobeniusFunctional.of_left fun x hx ↦ hB.1 x fun y ↦ by
      simpa only [LinearMap.compBilinForm_apply_apply, Algebra.reducedTraceForm_apply,
        LinearMap.comp_apply, LinearMap.restrictScalars_apply] using hx y
  · simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Algebra.reducedTrace_mul_comm x y]

end TauCeti
