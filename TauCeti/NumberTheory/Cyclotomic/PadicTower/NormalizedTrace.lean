/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Completion
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.NormalizedTrace

import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic

/-!
# The normalized trace on the completed cyclotomic tower

The normalized trace on `ℚ_p(μ_{p^∞})` extends uniquely to a continuous `ℚ_p`-linear
retraction from its uniform completion to `ℚ_p`. Its norm is at most `p`, including at
`p = 2`, and it is invariant under the completed cyclotomic Galois automorphisms.
The retraction splits the completed tower as `ℚ_p × ker R₀`.

The algebraic trace-zero elements are dense in `ker R₀`: apply `1 - R₀` to algebraic
approximations. This density is needed when extending inverses of Galois difference
operators from the algebraic tower to its completion.

The carrier is Mathlib's uniform completion of the full cyclotomic tower, retaining its
finite torsion Galois action. The final embedding identifies it with the closure of that
tower in `ℂ_p`.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.1.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §14.1,
  Lemmas 14.1.3–14.1.4 and Proposition 14.1.7.

The algebraic trace bound is `PadicAlgCl.norm_normalizedTrace_le`; extension and splitting
use Mathlib's `ContinuousLinearMap.fromCompletion` and
`ContinuousLinearEquiv.equivOfRightInverse`.
-/

public section

open UniformSpace Completion Algebra

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

local notation "F" => cyclotomicTower p ℚ_[p] (PadicAlgCl p)
local notation "Fhat" => Completion F

/-- Tate's normalized trace `R₀ : completion of ℚ_p(μ_{p^∞}) → ℚ_p`. -/
noncomputable def cyclotomicCompletionTrace : Fhat →L[ℚ_[p]] ℚ_[p] :=
  ((normalizedTrace ℚ_[p] F).mkContinuous p fun x ↦ by
    simpa [← normalizedTrace_intermediateField ℚ_[p] (PadicAlgCl p) x] using
      PadicAlgCl.norm_normalizedTrace_le x.property).fromCompletion

/-- On the algebraic tower, the completed trace is the field-theoretic normalized trace. -/
@[simp]
theorem cyclotomicCompletionTrace_coe (x : F) :
    cyclotomicCompletionTrace p (x : Fhat) = normalizedTrace ℚ_[p] F x := by
  simp [cyclotomicCompletionTrace]

/-- On any finite subextension of the tower, `R₀` divides the trace by the actual degree. -/
theorem cyclotomicCompletionTrace_coe_inclusion
    (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E]
    (hE : E ≤ F) (x : E) :
    cyclotomicCompletionTrace p (IntermediateField.inclusion hE x : Fhat) =
      (Module.finrank ℚ_[p] E : ℚ_[p])⁻¹ • Algebra.trace ℚ_[p] E x := by
  rw [cyclotomicCompletionTrace_coe,
    normalizedTrace_map ℚ_[p] F (IntermediateField.inclusion hE),
    normalizedTrace_eq_of_finiteDimensional_apply]

/-- The bound on the algebraic normalized trace persists on the completion. -/
theorem norm_cyclotomicCompletionTrace_apply_le (x : Fhat) :
    ‖cyclotomicCompletionTrace p x‖ ≤ p * ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    simpa [cyclotomicCompletionTrace_coe, Completion.norm_coe,
      ← normalizedTrace_intermediateField ℚ_[p] (PadicAlgCl p) x] using
      PadicAlgCl.norm_normalizedTrace_le x.property

/-- The operator norm of `R₀` is at most `p`. -/
theorem norm_cyclotomicCompletionTrace_le : ‖cyclotomicCompletionTrace p‖ ≤ p :=
  (cyclotomicCompletionTrace p).opNorm_le_bound (by positivity)
    (norm_cyclotomicCompletionTrace_apply_le p)

/-- The completed trace fixes the scalar field. -/
@[simp]
theorem cyclotomicCompletionTrace_algebraMap (a : ℚ_[p]) :
    cyclotomicCompletionTrace p (algebraMap ℚ_[p] Fhat a) = a := by
  rw [Completion.algebraMap_def, cyclotomicCompletionTrace_coe]
  exact normalizedTrace_algebraMap_apply_eq_self ℚ_[p] F a

/-- The extension is characterized by continuity and its values on the algebraic tower. -/
theorem cyclotomicCompletionTrace_unique {f : Fhat → ℚ_[p]} (hf : Continuous f)
    (h : ∀ x : F, f x = normalizedTrace ℚ_[p] F x) :
    f = ⇑(cyclotomicCompletionTrace p) :=
  Completion.ext hf (cyclotomicCompletionTrace p).continuous fun x ↦ by simp [h]

/-- The completed trace is invariant under every cyclotomic Galois automorphism. -/
@[simp]
theorem cyclotomicCompletionTrace_completion (σ : F ≃ₐ[ℚ_[p]] F) (x : Fhat) :
    cyclotomicCompletionTrace p (σ.completion x) = cyclotomicCompletionTrace p x := by
  have h : (fun y : Fhat ↦ cyclotomicCompletionTrace p (σ.completion y)) =
      ⇑(cyclotomicCompletionTrace p) := by
    apply cyclotomicCompletionTrace_unique p
      ((cyclotomicCompletionTrace p).continuous.comp σ.completion.continuous)
    intro y
    rw [Function.comp_apply, AlgEquiv.completion_coe, cyclotomicCompletionTrace_coe]
    exact normalizedTrace_map ℚ_[p] F σ.toAlgHom y
  exact congrFun h x

/-- The continuous splitting of the completed tower into constants and trace-zero elements. -/
noncomputable def cyclotomicCompletionTraceEquiv :
    Fhat ≃L[ℚ_[p]] ℚ_[p] × (cyclotomicCompletionTrace p).ker :=
  ContinuousLinearEquiv.equivOfRightInverse (cyclotomicCompletionTrace p)
    (algebraMapCLM ℚ_[p] Fhat)
    (cyclotomicCompletionTrace_algebraMap p)

/-- The first coordinate of the splitting is the normalized trace. -/
@[simp]
theorem cyclotomicCompletionTraceEquiv_fst (x : Fhat) :
    (cyclotomicCompletionTraceEquiv p x).1 = cyclotomicCompletionTrace p x := (rfl)

/-- The trace-zero coordinate subtracts the constant normalized trace. -/
@[simp]
theorem cyclotomicCompletionTraceEquiv_snd (x : Fhat) :
    ((cyclotomicCompletionTraceEquiv p x).2 : Fhat) =
      x - algebraMap ℚ_[p] Fhat (cyclotomicCompletionTrace p x) := (rfl)

/-- The inverse splitting adds the scalar and trace-zero components. -/
@[simp]
theorem cyclotomicCompletionTraceEquiv_symm_apply
    (x : ℚ_[p] × (cyclotomicCompletionTrace p).ker) :
    (cyclotomicCompletionTraceEquiv p).symm x = algebraMap ℚ_[p] Fhat x.1 + x.2 := (rfl)

/-- Algebraic trace-zero elements are dense in the completed trace-zero summand. -/
theorem denseRange_cyclotomicCompletionTrace_ker :
    DenseRange (fun x : (normalizedTrace ℚ_[p] F).ker ↦
      (⟨(x : F), (cyclotomicCompletionTrace_coe p (x : F)).trans x.property⟩ :
        (cyclotomicCompletionTrace p).ker)) := by
  let π : Fhat →L[ℚ_[p]] (cyclotomicCompletionTrace p).ker :=
    (ContinuousLinearMap.snd ℚ_[p] ℚ_[p] (cyclotomicCompletionTrace p).ker).comp
      (cyclotomicCompletionTraceEquiv p).toContinuousLinearMap
  have hπ : Function.Surjective π := fun y ↦
    ⟨(cyclotomicCompletionTraceEquiv p).symm (0, y), by
      simp only [π, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_snd']⟩
  have hd := hπ.denseRange.comp (denseRange_coe (α := F)) π.continuous
  refine hd.mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨x - algebraMap ℚ_[p] F (normalizedTrace ℚ_[p] F x), by simp⟩, ?_⟩
  apply Subtype.ext
  simp [π, ← Completion.coe_sub, Completion.algebraMap_def]

/-- The canonical algebra embedding of the completed cyclotomic tower into `ℂ_p`. -/
noncomputable def cyclotomicCompletionEmbedding : Fhat →ₐ[ℚ_[p]] ℂ_[p] :=
  let ι := (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp
    (cyclotomicTower p ℚ_[p] (PadicAlgCl p)).val
  { toRingHom := Completion.extensionHom ι.toRingHom ι.isometry.continuous
    commutes' a :=
      (Completion.extensionHom_coe ι.toRingHom ι.isometry.continuous
        (algebraMap ℚ_[p] F a)).trans (ι.commutes a) }

/-- The inclusion of completions extends the algebraic inclusion into `ℂ_p`. -/
@[simp]
theorem cyclotomicCompletionEmbedding_coe (x : F) :
    cyclotomicCompletionEmbedding p (x : Fhat) = ((x : PadicAlgCl p) : ℂ_[p]) := by
  let ι := (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp
    (cyclotomicTower p ℚ_[p] (PadicAlgCl p)).val
  exact Completion.extensionHom_coe ι.toRingHom ι.isometry.continuous x

/-- The inclusion of the completed tower preserves distances. -/
theorem isometry_cyclotomicCompletionEmbedding : Isometry (cyclotomicCompletionEmbedding p) :=
  ((IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp
    (cyclotomicTower p ℚ_[p] (PadicAlgCl p)).val).isometry.completion_extension

/-- The embedding intertwines completed automorphisms and their restrictions to the tower. -/
theorem cyclotomicCompletionEmbedding_completion
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : Fhat) :
    cyclotomicCompletionEmbedding p
        ((σ.restrictNormal (cyclotomicTower p ℚ_[p] (PadicAlgCl p))).completion x) =
      σ.completion (cyclotomicCompletionEmbedding p x) := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((isometry_cyclotomicCompletionEmbedding p).continuous.comp
        (σ.restrictNormal (cyclotomicTower p ℚ_[p] (PadicAlgCl p))).completion.continuous)
      (σ.completion.continuous.comp (isometry_cyclotomicCompletionEmbedding p).continuous)
  | ih x =>
    simp only [AlgEquiv.completion_coe, cyclotomicCompletionEmbedding_coe]
    exact congrArg ((↑) : PadicAlgCl p → ℂ_[p]) (AlgEquiv.restrictNormal_apply _ σ x)

/-- The completed tower identifies with the closure of its algebraic image in `ℂ_p`. -/
theorem range_cyclotomicCompletionEmbedding :
    Set.range (cyclotomicCompletionEmbedding p) =
      closure (Set.range fun x : F ↦ ((x : PadicAlgCl p) : ℂ_[p])) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using Completion.induction_on with
    | hp => exact isClosed_closure.preimage (isometry_cyclotomicCompletionEmbedding p).continuous
    | ih x => exact subset_closure ⟨x, (cyclotomicCompletionEmbedding_coe p x).symm⟩
  · refine closure_minimal ?_
      (isometry_cyclotomicCompletionEmbedding p).isClosedEmbedding.isClosed_range
    rintro _ ⟨x, rfl⟩
    exact ⟨(x : Fhat), cyclotomicCompletionEmbedding_coe p x⟩

end TauCeti
