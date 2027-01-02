/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Alternating
public import TauCeti.Geometry.Manifold.VectorBundle.Section.DoubleDual
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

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

In degree zero, a multivector field is a smooth function
(`TauCeti.MultivectorField.degreeZeroEquiv`).
In degree one, a multivector field is a smooth vector field: a vector `v` at `x` defines the
alternating map `α ↦ α v` of one covector, and in finite dimension every such map arises from a
unique `v` (`TauCeti.MultivectorField.degreeOneEquiv`). The wedge of two vector fields `X`, `Y`
takes two covectors `α`, `β` to the determinant `α(X) β(Y) - β(X) α(Y)`, by
`ContMDiffSection.wedge_apply_one_one` and `TauCeti.MultivectorField.degreeOneEquiv_symm_apply`.

On a finite-dimensional Hausdorff manifold, a multivector field is determined by its values on
differentials of smooth functions
(`TauCeti.MultivectorField.eq_of_evalAlternating_mvfderivDerivation_eq`), and a multivector field of
degree above the dimension vanishes (`TauCeti.MultivectorField.eq_zero_of_finrank_lt`).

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

section DegreeZero

variable (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Degree-zero multivector fields are smooth functions: the multivector field `P` corresponds to
the function `x ↦ P x ![]`. -/
def degreeZeroEquiv : MultivectorField I M 0 ≃ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
  (ContMDiffSection.constOfIsEmptyEquiv I (E →L[ℝ] ℝ) ∞
    (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (Fin 0)).symm

variable {I M}

/-- The function of a degree-zero multivector field `P` is `x ↦ P x ![]`. -/
@[simp]
theorem degreeZeroEquiv_apply (P : MultivectorField I M 0) (x : M) :
    degreeZeroEquiv I M P x = P x ![] := by
  simp [degreeZeroEquiv, Subsingleton.elim (isEmptyElim : Fin 0 → TangentSpace I x →L[ℝ] ℝ) ![]]

/-- The degree-zero multivector field of a function `f` takes the empty tuple at `x` to `f x`. -/
@[simp]
theorem degreeZeroEquiv_symm_apply (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (v : Fin 0 → TangentSpace I x →L[ℝ] ℝ) :
    (degreeZeroEquiv I M).symm f x v = f x := by
  simp [degreeZeroEquiv]

end DegreeZero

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

/-- On a manifold of dimension less than `k`, every multivector field of degree `k` vanishes: any
`k` covectors at a point are linearly dependent. -/
theorem eq_zero_of_finrank_lt {k : ℕ} (P : MultivectorField I M k)
    (hk : Module.finrank ℝ E < k) : P = 0 := by
  ext x : 1
  exact (P x).eq_zero_of_finrank_lt (by
    rwa [Fintype.card_fin, LinearMap.toContinuousLinearMap.symm.finrank_eq,
      Subspace.dual_finrank_eq])

end MultivectorField

namespace MultivectorField

variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- On a Hausdorff manifold, a multivector field is determined by its values on differentials of
smooth functions: any covectors at a point are the differentials there of smooth functions. -/
theorem eq_of_evalAlternating_mvfderivDerivation_eq {k : ℕ} {P Q : MultivectorField I M k}
    (h : ∀ f : Fin k → C^∞⟮I, M; ℝ⟯, P.evalAlternating (fun i ↦ mvfderivDerivation I M (f i)) =
      Q.evalAlternating (fun i ↦ mvfderivDerivation I M (f i))) : P = Q := by
  ext x v
  choose f _ hf using fun i ↦ exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) (v i)
  have hv : v = fun i ↦ mvfderivDerivation I M (f i) x := funext fun i ↦ by simp [hf]
  rw [hv, ← ContMDiffSection.evalAlternating_apply, ← ContMDiffSection.evalAlternating_apply, h]

end MultivectorField

end TauCeti
