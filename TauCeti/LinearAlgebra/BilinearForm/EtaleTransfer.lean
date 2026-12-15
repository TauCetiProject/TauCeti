/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.CentralBaseChange
public import TauCeti.LinearAlgebra.BilinearForm.Transfer
public import TauCeti.RingTheory.Etale.Discriminant
public import TauCeti.RingTheory.Trace.BaseChange
public import TauCeti.RingTheory.Trace.Projective

/-!
# Orthogonality under trace transfer

Let `B` be an `E`-valued bilinear form over a commutative `R`-algebra `E`. If the trace
pairing is nondegenerate, then the orthogonal of an `E`-submodule for the transfer
`Tr ∘ B` is the same as for `B`. Indeed, vanishing of `Tr(B(x, y))` on all `x` in
the submodule gives vanishing of `Tr(e * B(x, y))` for every `e` in `E`.

For a finite projective étale algebra this comparison persists after extension to any
commutative algebra, including those with nilpotents. We use the projective trace, which
requires no global basis. Thus on stable submodules the trace-isotropy equations lose no
information about the extended form.
-/

public section

open TensorProduct

attribute [local instance low] TauCeti.CentralBaseChange.module

namespace LinearMap.BilinForm

section Semiring

variable (R A : Type*) {E M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring E] [Algebra R E] [Module.Finite R E] [Module.Projective R E]
  [AddCommMonoid M] [Module R M] [Module E M] [IsScalarTower R E M]

/-- The projective trace transfer commutes with central base change even when the
coefficient algebra has no global basis. -/
theorem projectiveTrace_compBilinForm_centralBaseChange (B : LinearMap.BilinForm E M) :
    (Algebra.projectiveTrace A (A ⊗[R] E)).compBilinForm (B.centralBaseChange R A) =
      ((Algebra.projectiveTrace R E).compBilinForm B).baseChange A := by
  ext x y
  simp [Algebra.smul_def, mul_comm]

end Semiring

section Transfer

variable {R E M : Type*} [CommRing R] [CommRing E] [Algebra R E]
  [AddCommMonoid M] [Module R M] [Module E M] [IsScalarTower R E M]

variable (R) (A : Type*) [CommRing A] [Algebra R A] in
/-- Central base change followed by trace transfer agrees with base change of the transfer. -/
theorem trace_compBilinForm_centralBaseChange [Module.Free R E] (B : LinearMap.BilinForm E M) :
    (Algebra.trace A (A ⊗[R] E)).compBilinForm (B.centralBaseChange R A) =
      ((Algebra.trace R E).compBilinForm B).baseChange A := by
  ext x y
  simp [Algebra.smul_def, mul_comm]

variable (R) (A : Type*) [CommRing A] [Algebra R A] [Module.Finite R E] [Module.Projective R E]

/-- Over a finite projective étale algebra, the projective trace pairing detects
orthogonality of stable submodules after arbitrary scalar extension. -/
theorem orthogonal_baseChange_projectiveTrace_compBilinForm [Algebra.Etale R E]
    (B : LinearMap.BilinForm E M) (W : Submodule (A ⊗[R] E) (A ⊗[R] M)) :
    (((Algebra.projectiveTrace R E).compBilinForm B).baseChange A).orthogonal
        (W.restrictScalars A) =
      ((B.centralBaseChange R A).orthogonal W).restrictScalars A := by
  rw [← projectiveTrace_compBilinForm_centralBaseChange]
  have h := (Algebra.etale_iff_projectiveTraceForm_bijective
    (R := A) (S := A ⊗[R] E)).mp inferInstance
  have hnd : (Algebra.projectiveTraceForm A (A ⊗[R] E)).Nondegenerate :=
    (isSymm_iff.mp Algebra.projectiveTraceForm_isSymm).isRefl.nondegenerate_iff_separatingLeft.mpr
      (separatingLeft_iff_ker_eq_bot.mpr (ker_eq_bot.mpr h.injective))
  have hf : (Algebra.projectiveTrace A (A ⊗[R] E)).IsFrobeniusFunctional := by
    simpa only [isFrobeniusFunctional_iff, BilinForm.Nondegenerate, LinearMap.Nondegenerate,
      SeparatingLeft, SeparatingRight, Algebra.projectiveTraceForm_apply] using hnd
  exact hf.orthogonal_compBilinForm _ W

end Transfer

variable (R A : Type*) {E M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing E] [Algebra R E] [Module.Free R E] [Algebra.Etale R E]
  [AddCommMonoid M] [Module R M] [Module E M] [IsScalarTower R E M]

/-- For a free étale coefficient algebra, the ordinary trace pairing detects
orthogonality of stable submodules after arbitrary scalar extension. -/
theorem orthogonal_baseChange_trace_compBilinForm (B : LinearMap.BilinForm E M)
    (W : Submodule (A ⊗[R] E) (A ⊗[R] M)) :
    (((Algebra.trace R E).compBilinForm B).baseChange A).orthogonal (W.restrictScalars A) =
      ((B.centralBaseChange R A).orthogonal W).restrictScalars A := by
  have := Algebra.FormallyUnramified.finite_of_free R E
  simpa only [Algebra.projectiveTrace_eq_trace] using
    orthogonal_baseChange_projectiveTrace_compBilinForm R A B W

end LinearMap.BilinForm
