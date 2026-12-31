/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Interior
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Basic
public import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation
public import TauCeti.LinearAlgebra.BilinearForm.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
public import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Lie.Tangent.LieEquiv

/-!
# The left-invariant Laplacian of a definite form on the Lie algebra

Let `Q` be a bilinear form on the Lie algebra of a real Lie group `G` with `Q(X, X) ≠ 0` for
`X ≠ 0`, let `X` be a basis and `Y` its dual basis under `Q`. The operator `Δ = ∑ᵢ Xᵢ Yᵢ` on smooth
functions is a left-invariant differential operator of order at most two, and its principal symbol
at a covector `ξ ≠ 0` is `Q(v, v) ≠ 0`, where `ξ` is `Z ↦ Q(v, Z)` for `Z` in the Lie algebra. So
`Δ` is elliptic. If `Q` is an inner product, `Δ` is the sum of the squares of an orthonormal basis.

## Main results

* `TauCeti.exists_elliptic_leftInvariant_complexifyLinearMap_eq_sum`: the operator `Δ`, with its
  ellipticity, its left invariance and its action on complex-valued functions.

## References

* S. Helgason, *Groups and Geometric Analysis*, Academic Press, 1984, Chapter II, §4.
-/

public section

open Function Module

open scoped ContDiff LieGroup Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Q : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
  (b : Basis ι ℝ (LeftInvariantDerivation I G))

/-- **An anisotropic form on the Lie algebra defines a left-invariant elliptic operator.** For
a basis `b` of the Lie algebra and its dual basis `b'` under the form `Q`, the operator
`Δ = ∑ᵢ bᵢ b'ᵢ` has order at most two, its principal symbol vanishes at no nonzero covector, and it
commutes with left translations. -/
theorem exists_elliptic_leftInvariant_complexifyLinearMap_eq_sum
    (hani : Q.toQuadraticMap.Anisotropic) :
    ∃ Δ : differentialOperators ℝ C^∞⟮I, G; ℝ⟯ C^∞⟮I, G; ℝ⟯ C^∞⟮I, G; ℝ⟯ 2,
      (∀ (x : G) (ξ : TangentSpace I x →L[ℝ] ℝ), ξ ≠ 0 →
        smoothPrincipalSymbol I BoundarylessManifold.isInteriorPoint Δ ξ ≠ 0) ∧
      (∀ g : G, ∀ u : C^∞⟮I, G; ℝ⟯, Δ.val (u.comp (𝑳 I g)) = (Δ.val u).comp (𝑳 I g)) ∧
      ∀ u : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯, ContMDiffMap.complexifyLinearMap Δ.val u =
        ∑ i, Derivation.complexify (b i).toDerivation
          (Derivation.complexify
            (Q.dualBasis (Q.nondegenerate_of_anisotropic hani) b i).toDerivation u) := by
  have hQ := Q.nondegenerate_of_anisotropic hani
  let P (i : ι) : differentialOperators ℝ C^∞⟮I, G; ℝ⟯ C^∞⟮I, G; ℝ⟯ C^∞⟮I, G; ℝ⟯ 2 :=
    ⟨(b i).toDerivation.toLinearMap ∘ₗ (Q.dualBasis hQ b i).toDerivation.toLinearMap,
      comp_mem_differentialOperators (Derivation.mem_differentialOperators_one _)
        (Derivation.mem_differentialOperators_one _)⟩
  have hP (u : C^∞⟮I, G; ℝ⟯) : (∑ i, P i).val u = ∑ i, b i (Q.dualBasis hQ b i u) := by
    simp [P, LinearMap.sum_apply, LeftInvariantDerivation.coe_derivation]
  refine ⟨∑ i, P i, fun x ξ hξ ↦ ?_, fun g u ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, G; ℝ⟯, mvfderiv I f x = ξ :=
      ⟨_, mvfderiv_covectorLift BoundarylessManifold.isInteriorPoint ξ⟩
    -- The covector `X ↦ (X f)(x)` of the Lie algebra is `Q v` for some `v ≠ 0`.
    let l : LeftInvariantDerivation I G →ₗ[ℝ] ℝ :=
      { toFun X := X f x, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    have hl : l ≠ 0 := fun h ↦ hξ <| ContinuousLinearMap.ext fun w ↦ by
      obtain ⟨a, rfl⟩ := exists_mulInvariantVectorField_eq w
      simpa [l] using congr($h (tangentToLeftInvariantDerivation a))
    have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := b.finiteDimensional_of_finite
    obtain ⟨v, hv⟩ := (Q.toDual hQ).surjective l
    have hv0 : v ≠ 0 := fun h ↦ hl (by rw [← hv, h, map_zero])
    have hsym (i : ι) : smoothPrincipalSymbol I BoundarylessManifold.isInteriorPoint (P i)
        (mvfderiv I f x) = Q v (b i) • l (Q.dualBasis hQ b i) := by
      have hv' : Q v (b i) = l (b i) := by rw [← hv, LinearMap.BilinForm.toDual_def]
      rw [smoothPrincipalSymbol_comp BoundarylessManifold.isInteriorPoint
        ⟨_, Derivation.mem_differentialOperators_one _⟩
        ⟨_, Derivation.mem_differentialOperators_one _⟩, smoothPrincipalSymbol_derivation_mvfderiv,
        smoothPrincipalSymbol_derivation_mvfderiv, hv', smul_eq_mul]
      simp only [l, LinearMap.coe_mk, AddHom.coe_mk, LeftInvariantDerivation.coe_derivation]
    rw [smoothPrincipalSymbol_sum]
    simp only [hsym, ← map_smul, ← map_sum]
    rw [LinearMap.BilinForm.sum_apply_smul_dualBasis, ← hv, LinearMap.BilinForm.toDual_def]
    exact fun h ↦ hv0 (hani v (by rwa [LinearMap.BilinMap.toQuadraticMap_apply]))
  · simp only [hP, ← LeftInvariantDerivation.comp_L]
    ext y
    simp
  · simp only [map_sum, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, P]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContMDiffMap.complexifyLinearMap_comp, LinearMap.comp_apply,
      Derivation.coe_complexify, Derivation.coe_complexify]

end TauCeti
