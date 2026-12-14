/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.BilinearForm.CentralBaseChange
public import TauCeti.LinearAlgebra.BilinearForm.Transfer
public import TauCeti.RingTheory.Etale.Discriminant
public import TauCeti.RingTheory.Trace.BaseChange

/-!
# Orthogonality under trace transfer

Let `B` be an `E`-valued bilinear form over a commutative `R`-algebra `E`. If the trace
pairing is nondegenerate, then the orthogonal of an `E`-submodule for the transfer
`Tr ∘ B` is the same as for `B`. Indeed, vanishing of `Tr(B(x, y))` on all `x` in
the submodule gives vanishing of `Tr(e * B(x, y))` for every `e` in `E`.

For an étale algebra over a field this comparison persists after extension to any
commutative algebra, including those with nilpotents. Thus on stable submodules the
isotropy equations for the trace transfer lose no information about the extended form.
-/

public section

open TensorProduct

attribute [local instance low] TauCeti.CentralBaseChange.module

namespace LinearMap.BilinForm

section Transfer

variable {R E M : Type*} [CommRing R] [CommRing E] [Algebra R E]
  [AddCommMonoid M] [Module R M] [Module E M] [IsScalarTower R E M]

/-- Trace transfer preserves orthogonals of submodules over the larger algebra. -/
theorem orthogonal_trace_compBilinForm (h : (Algebra.traceForm R E).Nondegenerate)
    (B : LinearMap.BilinForm E M) (W : Submodule E M) :
    ((Algebra.trace R E).compBilinForm B).orthogonal (W.restrictScalars R) =
      (B.orthogonal W).restrictScalars R := by
  ext y
  rw [mem_orthogonal_iff, Submodule.restrictScalars_mem, mem_orthogonal_iff]
  refine ⟨fun hy x hx ↦ h.2 _ fun e ↦ ?_, fun hy x hx ↦ by simp [hy x hx]⟩
  simpa [Algebra.traceForm_apply] using hy (e • x) (W.smul_mem e hx)

/-- Nondegeneracy is unchanged by trace transfer when the trace form is nondegenerate. -/
theorem nondegenerate_trace_compBilinForm_iff_of_traceForm
    (h : (Algebra.traceForm R E).Nondegenerate) (B : LinearMap.BilinForm E M) :
    ((Algebra.trace R E).compBilinForm B).Nondegenerate ↔ B.Nondegenerate := by
  constructor
  · intro hB
    exact ⟨fun x hx ↦ hB.1 x fun y ↦ by simp [hx y],
      fun y hy ↦ hB.2 y fun x ↦ by simp [hy x]⟩
  · intro hB
    constructor
    · intro x hx
      refine hB.1 x fun y ↦ h.2 _ fun e ↦ ?_
      simpa [Algebra.traceForm_apply] using hx (e • y)
    · intro y hy
      refine hB.2 y fun x ↦ h.2 _ fun e ↦ ?_
      simpa [Algebra.traceForm_apply] using hy (e • x)

variable (R) (A : Type*) [CommRing A] [Algebra R A] in
/-- Central base change followed by trace transfer agrees with base change of the transfer. -/
theorem trace_compBilinForm_centralBaseChange [Module.Free R E] (B : LinearMap.BilinForm E M) :
    (Algebra.trace A (A ⊗[R] E)).compBilinForm (B.centralBaseChange R A) =
      ((Algebra.trace R E).compBilinForm B).baseChange A := by
  ext x y
  simp [Algebra.smul_def, mul_comm]

end Transfer

variable (K A : Type*) {E M : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing E] [Algebra K E] [Algebra.Etale K E]
  [AddCommMonoid M] [Module K M] [Module E M] [IsScalarTower K E M]

/-- After arbitrary scalar extension, the orthogonal of a submodule over the extended
étale algebra can be computed using the base change of the original trace transfer. -/
theorem orthogonal_baseChange_trace_compBilinForm (B : LinearMap.BilinForm E M)
    (W : Submodule (A ⊗[K] E) (A ⊗[K] M)) :
    (((Algebra.trace K E).compBilinForm B).baseChange A).orthogonal (W.restrictScalars A) =
      ((B.centralBaseChange K A).orthogonal W).restrictScalars A := by
  rw [← trace_compBilinForm_centralBaseChange]
  apply orthogonal_trace_compBilinForm
  rw [TauCeti.Algebra.traceForm_baseChange]
  exact ((TauCeti.Algebra.etale_iff_traceForm_nondegenerate K E).mp inferInstance).baseChange A

end LinearMap.BilinForm
