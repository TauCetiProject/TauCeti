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
-/

public section

open Complex Module ContinuousAlternatingMap
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {α : RoughForm 𝓘(ℝ, E) X ℝ 2} {x : X}

omit [FiniteDimensional ℂ E] in
/-- A (1,1)-form with nonnegative values on complex lines has nonnegative relative eigenvalues. -/
theorem Compatible.relEigenvalueFunction_zero_nonneg
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])
    (hpos : ∀ v : E, 0 ≤ α x ![v, I • v]) (i : Fin (finrank ℂ E)) :
    0 ≤ relEigenvalueFunction E κ α 0 x i := by
  obtain ⟨b, hb⟩ := (isRelEigenvalueVector_def _ _ _).mp
    (hκ.isRelEigenvalueVector_relEigenvalueFunction (φ := (0 : X → ℝ)) hα contMDiffAt_const)
  have hdiag := congrArg Complex.re (hb i i).2
  simp only [ddbarHermitianForm_zero, twoFormHermitianForm_def, ite_true] at hdiag
  -- The real part of the scalar embedded in `ℂ` is that scalar.
  change α x ![b i, I • b i] = relEigenvalueFunction E κ α 0 x i at hdiag
  exact hdiag ▸ hpos (b i)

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
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, hvol]
  have hαdiag (i j : Fin n) :
      twoFormHermitianForm E α x (b i) (b j) = if i = j then (μ i : ℂ) else 0 := by
    have h := (hb i j).2
    rw [ddbarHermitianForm_zero] at h
    exact h
  rw [hval α μ hαdiag, mul_comm]

end TauCeti.SmoothTwoForm
