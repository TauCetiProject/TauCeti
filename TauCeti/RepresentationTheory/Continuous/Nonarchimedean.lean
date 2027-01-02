/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandMazur
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Continuous.Hom

/-!
# Continuous representations of nonarchimedean groups on normed spaces

A representation of a nonarchimedean group on a real or complex normed space is continuous for the
operator norm if and only if its kernel is open (`ContRepresentation.continuous_iff_isOpen_ker`). In
finite dimensions the operator norm topology is the topology of pointwise convergence, and it
follows that a representation is strongly continuous if and only if it is smooth, that is, every
vector has an open stabilizer.

## Main results

* `ContRepresentation.isSmooth_toRepresentation_iff`: a finite-dimensional representation of a
  nonarchimedean group is smooth if and only if it is strongly continuous.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §2.1.
-/

public section

namespace ContRepresentation

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [Group G]
  [TopologicalSpace G] [NonarchimedeanGroup G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- **Smooth and strongly continuous finite-dimensional representations agree** for a
nonarchimedean group, over `ℝ` or `ℂ`. -/
theorem isSmooth_toRepresentation_iff [FiniteDimensional 𝕜 V]
    (π : ContRepresentation 𝕜 G V) :
    π.toRepresentation.IsSmooth ↔ ∀ v, Continuous fun g ↦ π g v := by
  -- By the Gelfand–Mazur theorem `𝕜` is `ℝ` or `ℂ`, so it is complete.
  have : FiniteDimensional ℝ 𝕜 := by
    obtain ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ := NormedAlgebra.Real.nonempty_algEquiv_or 𝕜
    · exact e.symm.toLinearEquiv.finiteDimensional
    · exact e.symm.toLinearEquiv.finiteDimensional
  have := FiniteDimensional.completeSpace ℝ 𝕜
  have hker : π.toMonoidHom.ker = π.toRepresentation.ker := by
    ext g
    simp [MonoidHom.mem_ker, LinearMap.ext_iff, ContinuousLinearMap.ext_iff]
  rw [← continuous_clm_apply, continuous_iff_isOpen_ker, hker]
  exact ⟨fun _ ↦ Representation.IsSmooth.isOpen_ker, fun h ↦
    Representation.isSmooth_of_isOpen_of_forall_apply_eq h fun g hg v ↦ by
      rw [MonoidHom.mem_ker.1 hg, one_apply_eq_self]⟩

end ContRepresentation
