/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Alternating
public import TauCeti.Geometry.Manifold.VectorBundle.Section.DoubleDual
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Multivector fields

A smooth multivector field of degree `k`, or `k`-vector field, on a real manifold `M` is a smooth
section of the bundle of continuous alternating `k`-forms on the cotangent spaces,
`fun x ↦ (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin k]→L[ℝ] ℝ` (`TauCeti.MultivectorField I M k`). This is
the carrier of differential forms with the cotangent bundle in place of the tangent bundle as
source, so the operations on smooth alternating-bundle sections apply to multivector fields as they
stand:

* evaluation `ContMDiffSection.evalAlternating` on smooth covector fields, a
  `C^∞(M)`-multilinear alternating map, and pointwise evaluation `P x ![α₁, …, α_k]` on covectors;
* the fibrewise wedge product `ContMDiffSection.wedge`, graded commutative
  (`ContMDiffSection.wedge_comm`) and associative (`ContMDiffSection.wedge_assoc`), together with
  the contraction `ContMDiffSection.interior` with a smooth covector field.

In degree one, a multivector field is a smooth vector field: a vector `v` at `x` defines the
alternating map `α ↦ α v` of one covector, and in finite dimension every such map arises from a
unique `v` (`TauCeti.MultivectorField.degreeOneEquiv`). The wedge of two vector fields `X`, `Y`
takes two covectors `α`, `β` to the determinant `α(X) β(Y) - β(X) α(Y)`, by
`ContMDiffSection.wedge_apply_one_one` and `TauCeti.MultivectorField.degreeOneEquiv_symm_apply`.

A multivector field whose degree exceeds the dimension of the model space vanishes
(`TauCeti.MultivectorField.eq_zero_of_finrank_lt`), as do the alternating forms of that degree on
each cotangent space.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), §2.1, equation (2.1).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- Smooth multivector fields of degree `k` on `M`: smooth sections of the bundle of continuous
alternating `k`-forms on the cotangent spaces `TangentSpace I x →L[ℝ] ℝ`. -/
abbrev MultivectorField (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (k : ℕ) : Type _ :=
  Cₛ^∞⟮I; (E →L[ℝ] ℝ) [⋀^Fin k]→L[ℝ] ℝ,
    fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin k]→L[ℝ] ℝ⟯

namespace MultivectorField

variable [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- Degree-one multivector fields are smooth vector fields: the vector field `X` corresponds to the
multivector field `α ↦ α (X x)`. -/
def degreeOneEquiv :
    MultivectorField I M 1 ≃ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ((ContMDiffSection.doubleDualEquiv I E ∞ (TangentSpace I : M → Type _)).trans
    (ContMDiffSection.ofSubsingletonEquiv I (E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (Fin 1) 0)).symm

variable {I M}

/-- The degree-one multivector field of a vector field `X` evaluates a covector on `X`. -/
@[simp]
theorem degreeOneEquiv_symm_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (v : Fin 1 → (TangentSpace I x →L[ℝ] ℝ)) :
    (degreeOneEquiv I M).symm X x v = v 0 (X x) := by
  simp [degreeOneEquiv]

/-- A covector takes the vector field of a degree-one multivector field `P` to its value
under `P`. -/
@[simp]
theorem apply_degreeOneEquiv_apply (P : MultivectorField I M 1) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    α (degreeOneEquiv I M P x) = P x ![α] := by
  simp [degreeOneEquiv, Matrix.vec_single_eq_const]

/-- A multivector field whose degree exceeds the dimension of the model space vanishes. -/
theorem eq_zero_of_finrank_lt {k : ℕ} (h : Module.finrank ℝ E < k) (P : MultivectorField I M k) :
    P = 0 := by
  ext x v
  have hdual : Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ) = Module.finrank ℝ E :=
    ContinuousLinearMap.dual_finrank_eq (𝕜 := ℝ) (E := E)
  rw [(P x).eq_zero_of_finrank_lt (by rwa [hdual, Fintype.card_fin])]
  simp

end MultivectorField

end TauCeti
