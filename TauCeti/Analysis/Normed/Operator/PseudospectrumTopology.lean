/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Pseudospectrum
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Finite
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional
import TauCeti.Topology.ConnectedComponents

/-!
# The shape of pseudospectra

For a bounded operator `T` on a normed space and a real `ε`, the `ε`-pseudospectrum
`T.pseudospectrum ε` is open, and it lies in the open ball of radius `‖T‖ + ε` about `0`, so it is
bounded. In finite dimension it contains the open `ε`-disc about every eigenvalue. For a complex
finite-dimensional space that is nonzero and for `ε > 0` it is nonempty.

On a finite-dimensional complex space, every connected component of the `ε`-pseudospectrum
contains an eigenvalue, so the pseudospectrum has at most `dim E` components. The proof applies
the maximum modulus principle to the resolvent `z ↦ (z - T)⁻¹` on a component free of
eigenvalues: the component is bounded and open, its closure misses the spectrum, and on its
frontier, which lies outside the pseudospectrum, the resolvent has norm at most `ε⁻¹`.

## Main results

* `ContinuousLinearMap.isOpen_pseudospectrum`: pseudospectra are open.
* `ContinuousLinearMap.pseudospectrum_subset_ball`, `ContinuousLinearMap.isBounded_pseudospectrum`:
  the `ε`-pseudospectrum lies in the open ball of radius `‖T‖ + ε` about `0`.
* `ContinuousLinearMap.iUnion_ball_subset_pseudospectrum`: in finite dimension, the open
  `ε`-discs about the eigenvalues lie in the `ε`-pseudospectrum.
* `ContinuousLinearMap.pseudospectrum_nonempty_isOpen_isBounded`: on a nonzero finite-dimensional
  complex space and for `ε > 0`, the pseudospectrum is nonempty, open and bounded.
* `ContinuousLinearMap.connectedComponentIn_pseudospectrum_inter_spectrum_nonempty`,
  `ContinuousLinearMap.connectedComponentIn_pseudospectrum`: on a finite-dimensional complex space
  every connected component of the pseudospectrum meets the spectrum, and there are at most
  `dim E` components.

## References

* L. N. Trefethen and M. Embree, *Spectra and Pseudospectra: The Behavior of Nonnormal Matrices
  and Operators*, Princeton University Press, 2005, §2, Theorem 2.2, (2.16), p. 19, and
  Theorem 2.4(i), p. 20.
-/

public section

open Set Metric Topology

namespace ContinuousLinearMap

/-- Every pseudospectrum is open: it is the union over unit vectors `v` of the open sets
`{z | ‖z • v - T v‖ < ε}`. -/
theorem isOpen_pseudospectrum {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (T : E →L[𝕜] E) (ε : ℝ) : IsOpen (T.pseudospectrum ε) := by
  have h : T.pseudospectrum ε = ⋃ v : E, {z : 𝕜 | ‖v‖ = 1 ∧ ‖z • v - T v‖ < ε} := by
    ext z
    simp only [mem_pseudospectrum_iff, mem_iUnion, mem_ofPred_eq]
  rw [h]
  refine isOpen_iUnion fun v ↦ ?_
  by_cases hv : ‖v‖ = 1
  · simp only [hv, true_and]
    exact isOpen_lt (by fun_prop) continuous_const
  · simp only [hv, false_and, ofPred_false, isOpen_empty]

section Bounded

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The `ε`-pseudospectrum of `T` lies in the open ball of radius `‖T‖ + ε` about `0`. -/
theorem pseudospectrum_subset_ball (T : E →L[𝕜] E) (ε : ℝ) :
    T.pseudospectrum ε ⊆ ball 0 (‖T‖ + ε) := by
  intro z hz
  obtain ⟨v, hv, hlt⟩ := mem_pseudospectrum_iff.1 hz
  have hTv : ‖T v‖ ≤ ‖T‖ := by simpa only [hv, mul_one] using T.le_opNorm v
  rw [mem_ball_zero_iff]
  calc ‖z‖ = ‖z • v - T v + T v‖ := by rw [sub_add_cancel, norm_smul, hv, mul_one]
    _ ≤ ‖z • v - T v‖ + ‖T v‖ := norm_add_le _ _
    _ < ‖T‖ + ε := by linarith

/-- Every pseudospectrum is bounded. -/
theorem isBounded_pseudospectrum (T : E →L[𝕜] E) (ε : ℝ) :
    Bornology.IsBounded (T.pseudospectrum ε) :=
  isBounded_ball.subset (T.pseudospectrum_subset_ball ε)

end Bounded

/-- **The `ε`-neighbourhood of the spectrum lies in the `ε`-pseudospectrum.** In finite dimension,
the open `ε`-disc about every eigenvalue `μ` of `T` lies in the `ε`-pseudospectrum, whatever the
norm: an eigenvector for `μ` has residual `‖(z - μ) • v‖` at `z`. -/
theorem iUnion_ball_subset_pseudospectrum {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E) (ε : ℝ) :
    (⋃ μ ∈ spectrum 𝕜 T, ball μ ε) ⊆ T.pseudospectrum ε := by
  simp only [iUnion_subset_iff]
  intro μ hμ z hz
  rw [spectrum_eq_of_finiteDimensional, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  refine mem_pseudospectrum_iff_exists_ne_zero.mpr ⟨v, hv.2, ?_⟩
  have hTv : T v = μ • v := hv.apply_eq_smul
  rw [hTv, ← sub_smul, norm_smul, ← dist_eq_norm]
  exact mul_lt_mul_of_pos_right (mem_ball.mp hz) (norm_pos_iff.mpr hv.2)

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- On a nonzero finite-dimensional complex space, every pseudospectrum of positive radius is
nonempty: it contains the spectrum, and an eigenvalue exists. -/
theorem pseudospectrum_nonempty [Nontrivial E] (T : E →L[ℂ] E) {ε : ℝ} (hε : 0 < ε) :
    (T.pseudospectrum ε).Nonempty := by
  obtain ⟨μ, hμ⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (T : Module.End ℂ E)
  rw [← spectrum_eq_of_finiteDimensional] at hμ
  exact ⟨μ, T.spectrum_subset_pseudospectrum hε hμ⟩

/-- **Shape of the pseudospectrum.** On a nonzero finite-dimensional complex space and for
`ε > 0`, the `ε`-pseudospectrum is nonempty, open and bounded. -/
theorem pseudospectrum_nonempty_isOpen_isBounded [Nontrivial E] (T : E →L[ℂ] E) {ε : ℝ}
    (hε : 0 < ε) :
    (T.pseudospectrum ε).Nonempty ∧ IsOpen (T.pseudospectrum ε) ∧
      Bornology.IsBounded (T.pseudospectrum ε) :=
  ⟨T.pseudospectrum_nonempty hε, T.isOpen_pseudospectrum ε, T.isBounded_pseudospectrum ε⟩

/-- A connected component of the `ε`-pseudospectrum, with `ε > 0`, that contains no eigenvalue
has a closure free of eigenvalues, and the resolvent has norm at most `ε⁻¹` on its frontier. -/
private theorem resolvent_bounds_of_connectedComponentIn (T : E →L[ℂ] E) {ε : ℝ} (hε : 0 < ε)
    (z : ℂ) (hU : connectedComponentIn (T.pseudospectrum ε) z ∩ spectrum ℂ T = ∅) :
    closure (connectedComponentIn (T.pseudospectrum ε) z) ⊆ (spectrum ℂ T)ᶜ ∧
      ∀ w ∈ frontier (connectedComponentIn (T.pseudospectrum ε) z),
        ‖Ring.inverse (w • (1 : E →L[ℂ] E) - T)‖ ≤ ε⁻¹ := by
  set S := T.pseudospectrum ε
  set U := connectedComponentIn S z
  have hfr : frontier U ⊆ Sᶜ :=
    TauCeti.frontier_connectedComponentIn_subset_compl (T.isOpen_pseudospectrum ε) z
  have hσ : ∀ w ∈ frontier U, w ∉ spectrum ℂ T := fun w hw hσ ↦
    hfr hw (T.spectrum_subset_pseudospectrum hε hσ)
  refine ⟨fun w hw hσw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [closure_eq_self_union_frontier] at hw
    rcases hw with hw | hw
    · exact (eq_empty_iff_forall_notMem.mp hU) w ⟨hw, hσw⟩
    · exact hσ w hw hσw
  · have h := (T.mem_pseudospectrum_iff_inv_lt_norm_inverse hε (hσ w hw)).not.mp (hfr hw)
    exact not_lt.mp h

/-- **Every component of the pseudospectrum contains an eigenvalue.** On a finite-dimensional
complex space, the connected component in the `ε`-pseudospectrum of `T` of any of its points meets
the spectrum of `T`. -/
theorem connectedComponentIn_pseudospectrum_inter_spectrum_nonempty (T : E →L[ℂ] E) {ε : ℝ}
    {z : ℂ} (hz : z ∈ T.pseudospectrum ε) :
    (connectedComponentIn (T.pseudospectrum ε) z ∩ spectrum ℂ T).Nonempty := by
  have hε : 0 < ε := by
    by_contra hε
    rw [T.pseudospectrum_eq_empty_of_nonpos (not_lt.mp hε)] at hz
    exact hz
  by_contra hne
  have hU := not_nonempty_iff_eq_empty.1 hne
  obtain ⟨hcl, hfr⟩ := resolvent_bounds_of_connectedComponentIn T hε z hU
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  -- The resolvent is holomorphic off the spectrum, hence on the closure of the component.
  have hd : DiffContOnCl ℂ (fun w : ℂ ↦ Ring.inverse (w • (1 : E →L[ℂ] E) - T))
      (connectedComponentIn (T.pseudospectrum ε) z) := by
    refine DifferentiableOn.diffContOnCl fun w hw ↦ ?_
    have h := (spectrum.hasDerivAt_resolvent_const_left (𝕜 := ℂ) (A := E →L[ℂ] E) (a := T)
      (spectrum.mem_resolventSet_iff.2 (spectrum.notMem_iff.1 (hcl hw)))).differentiableAt
    have he : resolvent T = fun w : ℂ ↦ Ring.inverse (w • (1 : E →L[ℂ] E) - T) :=
      funext fun w ↦ by rw [resolvent, Algebra.algebraMap_eq_smul_one]
    rw [he] at h
    exact h.differentiableWithinAt
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le
    ((T.isBounded_pseudospectrum ε).subset (connectedComponentIn_subset _ _)) hd hfr
    (subset_closure (mem_connectedComponentIn hz))
  have hzσ : z ∉ spectrum ℂ T := fun h ↦ hcl (subset_closure (mem_connectedComponentIn hz)) h
  exact hle.not_gt ((T.mem_pseudospectrum_iff_inv_lt_norm_inverse hε hzσ).mp hz)

/-- **At most `dim E` components.** On a finite-dimensional complex space, every connected
component of the `ε`-pseudospectrum of `T` meets the spectrum of `T`, so the pseudospectrum has at
most `dim E` connected components. For `ε ≤ 0` the pseudospectrum is empty and both statements are
vacuous. -/
theorem connectedComponentIn_pseudospectrum (T : E →L[ℂ] E) (ε : ℝ) :
    (∀ z ∈ T.pseudospectrum ε,
      (connectedComponentIn (T.pseudospectrum ε) z ∩ spectrum ℂ T).Nonempty) ∧
    (range fun z : T.pseudospectrum ε ↦
      connectedComponentIn (T.pseudospectrum ε) z).encard ≤ Module.finrank ℂ E := by
  have hmeet : ∀ z ∈ T.pseudospectrum ε,
      (connectedComponentIn (T.pseudospectrum ε) z ∩ spectrum ℂ T).Nonempty := fun _ hz ↦
    T.connectedComponentIn_pseudospectrum_inter_spectrum_nonempty hz
  refine ⟨hmeet, ?_⟩
  -- Choosing an eigenvalue in each component is injective, since components are disjoint.
  classical
  set f : Set ℂ → ℂ := fun C ↦ if h : (C ∩ spectrum ℂ T).Nonempty then h.choose else 0
  have hf : ∀ z ∈ T.pseudospectrum ε,
      f (connectedComponentIn (T.pseudospectrum ε) z) ∈
        connectedComponentIn (T.pseudospectrum ε) z ∩ spectrum ℂ T := fun z hz ↦ by
    simpa only [f, hmeet z hz, dite_true] using (hmeet z hz).choose_spec
  have hinj : InjOn f (range fun z : T.pseudospectrum ε ↦
      connectedComponentIn (T.pseudospectrum ε) z) := by
    rintro _ ⟨⟨z₁, hz₁⟩, rfl⟩ _ ⟨⟨z₂, hz₂⟩, rfl⟩ heq
    simp only at heq ⊢
    rw [connectedComponentIn_eq (hf z₁ hz₁).1, connectedComponentIn_eq (hf z₂ hz₂).1, heq]
  have hsub : f '' (range fun z : T.pseudospectrum ε ↦
      connectedComponentIn (T.pseudospectrum ε) z) ⊆ spectrum ℂ T := by
    rintro _ ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
    exact (hf z hz).2
  have hfin : (spectrum ℂ T).encard ≤ Module.finrank ℂ E := by
    rw [spectrum_eq_of_finiteDimensional]
    have hfin : (spectrum ℂ (T : Module.End ℂ E)).Finite :=
      Module.End.finite_spectrum (T : Module.End ℂ E)
    rw [← hfin.cast_ncard_eq]
    exact_mod_cast Module.End.ncard_spectrum_le_finrank (T : Module.End ℂ E)
  rw [← hinj.encard_image]
  exact (encard_le_encard hsub).trans hfin

end Complex

end ContinuousLinearMap
