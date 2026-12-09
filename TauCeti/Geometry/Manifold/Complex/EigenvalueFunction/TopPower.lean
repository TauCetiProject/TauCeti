/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree

/-!
# The top power and relative spectrum of a real (1,1)-form

At a point of a Hermitian manifold, the top power of a (1,1)-form is the product of its
relative eigenvalues times the metric's top power. Evaluate both powers on the real frame
of a relative eigenbasis. Semipositivity of the form gives nonnegative relative eigenvalues.
In particular, for a `C²` function `φ`, the top power of `χ + i ∂∂bar φ` is the product of the
relative eigenvalues `λ_κ[χ + i ∂∂bar φ]` times the metric's top power.
-/

public section

open Complex Module ContinuousAlternatingMap
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {α : RoughForm 𝓘(ℝ, E) X ℝ 2} {x : X}

/-- The top wedge power of a (1,1)-form is its relative eigenvalue product times the corresponding
power of the Hermitian reference form. -/
theorem Compatible.wedgePow_eq_prod_relEigenvalueFunction_smul
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v]) :
    (α x).wedgePow (finrank ℂ E) =
      (∏ i, relEigenvalueFunction E κ α 0 x i) •
        (κ.val x).wedgePow (finrank ℂ E) := by
  let n := finrank ℂ E
  let μ := relEigenvalueFunction E κ α 0 x
  obtain ⟨b, hb⟩ := (isRelEigenvalueVector_def _ _ _).mp
    (hκ.isRelEigenvalueVector_relEigenvalueFunction (φ := (0 : X → ℝ)) hα contMDiffAt_const)
  let pairs (ij : Fin n × Fin 2) : TangentSpace 𝓘(ℝ, E) x := ![b ij.1, I • b ij.1] ij.2
  let v (r : Fin (2 * n)) : TangentSpace 𝓘(ℝ, E) x :=
    pairs (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r))
  have hval (β : RoughForm 𝓘(ℝ, E) X ℝ 2) (d : Fin n → ℝ)
      (hβ : ∀ i j, twoFormHermitianForm E β x (b i) (b j) =
        if i = j then (d i : ℂ) else 0) :
      (β x).wedgePow n v = n.factorial * ∏ i, d i := by
    refine wedgePow_apply_finProdFinEquiv_eq_mul_prod _ pairs d (fun i j ↦ ?_) (fun i j ↦ ?_)
    · -- The first member of each real pair is the complex eigenvector.
      change β x ![b i, b j] = 0
      have h := congrArg Complex.im (hβ i j)
      simpa only [twoFormHermitianForm_def, apply_ite,
        Complex.ofReal_im, Complex.zero_im, ite_self] using h
    · -- The second member of each pair is its complex rotation.
      change β x ![b i, I • b j] = if i = j then d i else 0
      have h := congrArg Complex.re (hβ i j)
      simpa only [twoFormHermitianForm_def,
        apply_ite, Complex.ofReal_re, Complex.zero_re] using h
  have hvol : (κ.val x).wedgePow n v = n.factorial := by
    simpa only [Finset.prod_const_one, mul_one] using hval κ.val (fun _ ↦ 1) (fun i j ↦ by
      simpa only [Complex.ofReal_one] using (hb i j).1)
  have hli : LinearIndependent ℝ v := by
    by_contra h
    have hz := ((κ.val x).wedgePow n).toAlternatingMap.map_linearDependent v h
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (hvol.symm.trans hz)
  have hcard : Fintype.card (Fin (2 * n)) = finrank ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    (Fintype.card_fin _).trans (finrank_real_of_complex E).symm
  let B := basisOfLinearIndependentOfCardEqFinrank' v hli hcard
  have hB : ⇑B = v := coe_basisOfLinearIndependentOfCardEqFinrank' v hli hcard
  apply B.topFormEquiv.injective
  rw [Module.Basis.topFormEquiv_apply, Module.Basis.topFormEquiv_apply, hB,
    _root_.smul_apply, smul_eq_mul, hvol]
  have hαdiag (i j : Fin n) :
      twoFormHermitianForm E α x (b i) (b j) = if i = j then (μ i : ℂ) else 0 := by
    have h := (hb i j).2
    rw [ddbarHermitianForm_zero] at h
    exact h
  rw [hval α μ hαdiag, mul_comm]

variable {χ : RoughForm 𝓘(ℝ, E) X ℝ 2} {φ : X → ℝ}

/-- **The top power of `χ + i ∂∂bar φ`.** On a Hermitian manifold, where `χ` has type (1,1) and
`φ` is `C²`, the top power of `χ_φ = χ + i ∂∂bar φ` is `(∏ᵢ λᵢ[χ_φ])·κ^n`, for the eigenvalues
`λ[χ_φ] = λ_κ[χ + i ∂∂bar φ](x)`. -/
theorem Compatible.wedgePow_add_ddbarForm_eq_prod_smul
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
    ((χ + ddbarForm E φ) x).wedgePow (finrank ℂ E) =
      (∏ i, relEigenvalueFunction E κ χ φ x i) • (κ.val x).wedgePow (finrank ℂ E) := by
  rw [← relEigenvalueFunction_add_ddbarForm κ χ hφ]
  exact hκ.wedgePow_eq_prod_relEigenvalueFunction_smul fun u v ↦ by simp [hχ]

end TauCeti.SmoothTwoForm
