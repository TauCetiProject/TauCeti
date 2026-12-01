/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Normed.Field.NormalizedTrace
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.NormalizedTrace

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The normalized trace on the completed cyclotomic tower

The normalized trace on `ℚ_p(μ_{p^∞})` extends uniquely to a continuous `ℚ_p`-linear
retraction from its uniform completion to `ℚ_p`. Its norm is at most `p`, including at
`p = 2`, and it is invariant under the completed cyclotomic Galois automorphisms.
The retraction splits the completed tower as `ℚ_p × ker R₀`.

The trace-zero projection is the second coordinate of
`cyclotomicCompletionNormalizedTraceEquiv`, with formula
`cyclotomicCompletionNormalizedTraceEquiv_snd`. The algebraic trace-zero elements are dense in
the completed trace kernel (`denseRange_cyclotomicCompletionNormalizedTrace_ker`), with inclusion
bundled as `cyclotomicCompletionNormalizedTraceKer`. This permits extending bounded operators
from the algebraic trace-zero tower to the completed kernel.

The carrier is Mathlib's uniform completion of the full cyclotomic tower, retaining its
finite torsion Galois action. Its identification with the closure in `ℂ_p` is an instance of
`IntermediateField.completionEmbedding`, in `TauCeti.Analysis.Normed.Field.IntermediateField`.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.1.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §14.1,
  the discussion following Lemma 14.1.4 for completion and splitting, and the proof of
  Proposition 14.1.7 for kernel density.

The algebraic trace bound is `PadicAlgCl.norm_normalizedTrace_le`.
-/

public section

open UniformSpace Completion Algebra

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

local notation "F" => cyclotomicTower p ℚ_[p] (PadicAlgCl p)
local notation "Fhat" => Completion F

private theorem norm_cyclotomicNormalizedTrace_apply_le (x : F) :
    ‖normalizedTrace ℚ_[p] F x‖ ≤ p * ‖x‖ := by
  simpa [← normalizedTrace_intermediateField ℚ_[p] (PadicAlgCl p) x] using
    PadicAlgCl.norm_normalizedTrace_le x.property

/-- Tate's normalized trace `R₀ : completion of ℚ_p(μ_{p^∞}) → ℚ_p`. -/
noncomputable def cyclotomicCompletionNormalizedTrace : Fhat →L[ℚ_[p]] ℚ_[p] :=
  normalizedTraceCompletion ℚ_[p] F p (norm_cyclotomicNormalizedTrace_apply_le p)

/-- On the algebraic tower, the completed trace is the field-theoretic normalized trace. -/
@[simp]
theorem cyclotomicCompletionNormalizedTrace_coe (x : F) :
    cyclotomicCompletionNormalizedTrace p (x : Fhat) = normalizedTrace ℚ_[p] F x := by
  simp [cyclotomicCompletionNormalizedTrace]

/-- On any finite extension mapped into the tower, `R₀` divides by the actual degree. -/
theorem cyclotomicCompletionNormalizedTrace_coe_algHom
    {E : Type*} [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    (f : E →ₐ[ℚ_[p]] F) (x : E) :
    cyclotomicCompletionNormalizedTrace p (f x : Fhat) =
      (Module.finrank ℚ_[p] E : ℚ_[p])⁻¹ • Algebra.trace ℚ_[p] E x :=
  normalizedTraceCompletion_coe_algHom ℚ_[p] F p
    (norm_cyclotomicNormalizedTrace_apply_le p) f x

/-- The operator norm of `R₀` is at most `p`. -/
theorem norm_cyclotomicCompletionNormalizedTrace_le :
    ‖cyclotomicCompletionNormalizedTrace p‖ ≤ p :=
  norm_normalizedTraceCompletion_le ℚ_[p] F p
    (norm_cyclotomicNormalizedTrace_apply_le p)

/-- The bound on the algebraic normalized trace persists on the completion. -/
theorem norm_cyclotomicCompletionNormalizedTrace_apply_le (x : Fhat) :
    ‖cyclotomicCompletionNormalizedTrace p x‖ ≤ p * ‖x‖ :=
  (cyclotomicCompletionNormalizedTrace p).le_of_opNorm_le
    (norm_cyclotomicCompletionNormalizedTrace_le p) x

/-- The completed trace fixes the scalar field. -/
@[simp]
theorem cyclotomicCompletionNormalizedTrace_algebraMap (a : ℚ_[p]) :
    cyclotomicCompletionNormalizedTrace p (algebraMap ℚ_[p] Fhat a) = a :=
  normalizedTraceCompletion_algebraMap ℚ_[p] F p (norm_cyclotomicNormalizedTrace_apply_le p) a

/-- The completed trace is invariant under every cyclotomic Galois automorphism. -/
@[simp]
theorem cyclotomicCompletionNormalizedTrace_completion_eq_self
    (σ : F ≃ₐ[ℚ_[p]] F) (x : Fhat) :
    cyclotomicCompletionNormalizedTrace p (σ.completion x) =
      cyclotomicCompletionNormalizedTrace p x :=
  normalizedTraceCompletion_completion_eq_self ℚ_[p] F p
    (norm_cyclotomicNormalizedTrace_apply_le p) σ x

/-- The continuous splitting of the completed tower into constants and trace-zero elements. -/
noncomputable def cyclotomicCompletionNormalizedTraceEquiv :
    Fhat ≃L[ℚ_[p]] ℚ_[p] × (cyclotomicCompletionNormalizedTrace p).ker :=
  normalizedTraceCompletionEquiv ℚ_[p] F p (norm_cyclotomicNormalizedTrace_apply_le p)

/-- The scalar coordinate of the splitting is the completed normalized trace. -/
@[simp]
theorem cyclotomicCompletionNormalizedTraceEquiv_fst (x : Fhat) :
    (cyclotomicCompletionNormalizedTraceEquiv p x).1 = cyclotomicCompletionNormalizedTrace p x :=
  normalizedTraceCompletionEquiv_fst ℚ_[p] F p (norm_cyclotomicNormalizedTrace_apply_le p) x

/-- The kernel coordinate subtracts the scalar inclusion of the completed normalized trace. -/
@[simp]
theorem cyclotomicCompletionNormalizedTraceEquiv_snd (x : Fhat) :
    ((cyclotomicCompletionNormalizedTraceEquiv p x).2 : Fhat) =
      x - algebraMap ℚ_[p] Fhat (cyclotomicCompletionNormalizedTrace p x) :=
  normalizedTraceCompletionEquiv_snd ℚ_[p] F p (norm_cyclotomicNormalizedTrace_apply_le p) x

/-- The inverse splitting adds the scalar and trace-zero components. -/
@[simp]
theorem cyclotomicCompletionNormalizedTraceEquiv_symm_apply
    (x : ℚ_[p] × (cyclotomicCompletionNormalizedTrace p).ker) :
    (cyclotomicCompletionNormalizedTraceEquiv p).symm x = algebraMap ℚ_[p] Fhat x.1 + x.2 :=
  normalizedTraceCompletionEquiv_symm_apply ℚ_[p] F p (norm_cyclotomicNormalizedTrace_apply_le p) x

/-- The isometric inclusion of the algebraic trace-zero tower in the completed kernel. -/
noncomputable def cyclotomicCompletionNormalizedTraceKer :
    (normalizedTrace ℚ_[p] F).ker →ₗᵢ[ℚ_[p]] (cyclotomicCompletionNormalizedTrace p).ker :=
  normalizedTraceCompletionKer ℚ_[p] F p (norm_cyclotomicNormalizedTrace_apply_le p)

/-- On underlying vectors the trace-kernel inclusion is the completion coercion. -/
@[simp]
theorem coe_cyclotomicCompletionNormalizedTraceKer (x : (normalizedTrace ℚ_[p] F).ker) :
    (cyclotomicCompletionNormalizedTraceKer p x : Fhat) = (x : F) :=
  coe_normalizedTraceCompletionKer ℚ_[p] F p (norm_cyclotomicNormalizedTrace_apply_le p) x

/-- Algebraic trace-zero elements are dense in the completed trace-zero summand. -/
theorem denseRange_cyclotomicCompletionNormalizedTrace_ker :
    DenseRange (cyclotomicCompletionNormalizedTraceKer p) :=
  denseRange_normalizedTraceCompletionKer ℚ_[p] F p (norm_cyclotomicNormalizedTrace_apply_le p)

end TauCeti
