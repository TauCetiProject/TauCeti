/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Analyticity of determinants and adjugates of endomorphism families

Given an analytic family `S : 𝕜 → W →L[𝕜] W` of continuous endomorphisms on a finite-dimensional
normed space `W` over a complete nontrivially normed field `𝕜`, the matrix entries and adjugate
matrix entries in any finite basis are analytic, the determinant `z ↦ LinearMap.det (S z)` is
analytic, and `S` admits an analytic adjugate family `J : 𝕜 → W →L[𝕜] W` satisfying the two-sided
Cramer identities `S z ∘ J z = det (S z) • 1` and `J z ∘ S z = det (S z) • 1`.

## Main results

* `AnalyticAt.toMatrix_entry_clm`: matrix entries of an analytic endomorphism family in a finite
  basis are analytic.
* `AnalyticAt.adjugate_entry_clm`: adjugate matrix entries of an analytic endomorphism family in a
  finite basis are analytic.
* `AnalyticAt.det_clm`: the determinant of an analytic endomorphism family on a finite-dimensional
  normed space is analytic.
* `AnalyticAt.exists_adjugate_clm`: an analytic endomorphism family on a finite-dimensional normed
  space admits an analytic adjugate endomorphism family.
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

section BasisEntries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix entries of an analytic family of continuous endomorphisms in any finite basis are
analytic. -/
theorem AnalyticAt.toMatrix_entry_clm {S : 𝕜 → W →L[𝕜] W} {z₀ : 𝕜} (hS : AnalyticAt 𝕜 S z₀)
    (b : Module.Basis ι 𝕜 W) (i j : ι) :
    AnalyticAt 𝕜 (fun z ↦ (LinearMap.toMatrix b b (S z : W →ₗ[𝕜] W)) i j) z₀ := by
  have : FiniteDimensional 𝕜 W := Module.Finite.of_basis b
  let L : (W →L[𝕜] W) →L[𝕜] 𝕜 :=
    (b.coord i).toContinuousLinearMap.comp (ContinuousLinearMap.apply 𝕜 W (b j))
  have hL : ∀ z, L (S z) = (LinearMap.toMatrix b b (S z : W →ₗ[𝕜] W)) i j := fun z ↦ by
    simp [L, LinearMap.toMatrix_apply]
  simpa only [Function.comp_def, hL] using (L.analyticAt _).comp hS

/-- Adjugate matrix entries of an analytic family of continuous endomorphisms in any finite basis
are analytic. -/
theorem AnalyticAt.adjugate_entry_clm {S : 𝕜 → W →L[𝕜] W} {z₀ : 𝕜} (hS : AnalyticAt 𝕜 S z₀)
    (b : Module.Basis ι 𝕜 W) (i j : ι) :
    AnalyticAt 𝕜 (fun z ↦ (LinearMap.toMatrix b b (S z : W →ₗ[𝕜] W)).adjugate i j) z₀ := by
  let M : 𝕜 → Matrix ι ι 𝕜 := fun z ↦ LinearMap.toMatrix b b (S z : W →ₗ[𝕜] W)
  have hEq : (fun z ↦ (M z).adjugate i j) = fun z ↦
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
        ∏ k, if σ k = j then Pi.single i (1 : 𝕜) k else M z (σ k) k := by
    ext z
    simp only [Matrix.adjugate_apply, Matrix.det_apply', Matrix.updateRow_apply]
  rw [hEq]
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun k _ ↦ ?_)
  by_cases hk : σ k = j
  · simp [hk, analyticAt_const]
  · simp only [hk, ↓reduceIte]
    exact hS.toMatrix_entry_clm b (σ k) k

end BasisEntries

variable [FiniteDimensional 𝕜 W]

/-- The determinant of an analytic family of continuous endomorphisms on a finite-dimensional
normed space over a complete nontrivially normed field is analytic. -/
theorem AnalyticAt.det_clm {S : 𝕜 → W →L[𝕜] W} {z₀ : 𝕜} (hS : AnalyticAt 𝕜 S z₀) :
    AnalyticAt 𝕜 (fun z ↦ LinearMap.det (S z : W →ₗ[𝕜] W)) z₀ := by
  let b := Module.finBasis 𝕜 W
  have hdet_eq : ∀ z, LinearMap.det (S z : W →ₗ[𝕜] W) =
      ∑ σ : Equiv.Perm (Fin (Module.finrank 𝕜 W)),
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, (LinearMap.toMatrix b b (S z : W →ₗ[𝕜] W)) (σ i) i :=
    fun z ↦ by rw [← LinearMap.det_toMatrix b (S z : W →ₗ[𝕜] W), Matrix.det_apply']
  simp_rw [hdet_eq]
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ ↦ hS.toMatrix_entry_clm b (σ i) i)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 W] in
private theorem eq_det_smul_one_of_toMatrix_adjugate
    (b : Module.Basis (Fin (Module.finrank 𝕜 W)) 𝕜 W) (S J : W →L[𝕜] W)
    (hJ : (J : W →ₗ[𝕜] W) = Matrix.toLin b b (LinearMap.toMatrix b b (S : W →ₗ[𝕜] W)).adjugate) :
    S.comp J = LinearMap.det (S : W →ₗ[𝕜] W) • 1 ∧
      J.comp S = LinearMap.det (S : W →ₗ[𝕜] W) • 1 := by
  refine ⟨ContinuousLinearMap.coe_injective <| (LinearMap.toMatrix b b).injective ?_,
    ContinuousLinearMap.coe_injective <| (LinearMap.toMatrix b b).injective ?_⟩
  · simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix_comp b b b, hJ,
      LinearMap.toMatrix_toLin, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id, map_smul,
      LinearMap.toMatrix_id, ← LinearMap.det_toMatrix b (S : W →ₗ[𝕜] W)]
    exact Matrix.mul_adjugate _
  · simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix_comp b b b, hJ,
      LinearMap.toMatrix_toLin, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id, map_smul,
      LinearMap.toMatrix_id, ← LinearMap.det_toMatrix b (S : W →ₗ[𝕜] W)]
    exact Matrix.adjugate_mul _

/-- An analytic family of continuous endomorphisms on a finite-dimensional normed space over a
complete nontrivially normed field admits an analytic family of adjugate continuous endomorphisms
satisfying the Cramer identities on both sides. -/
theorem AnalyticAt.exists_adjugate_clm {S : 𝕜 → W →L[𝕜] W} {z₀ : 𝕜} (hS : AnalyticAt 𝕜 S z₀) :
    ∃ J : 𝕜 → W →L[𝕜] W, AnalyticAt 𝕜 J z₀ ∧
      ∀ z, (S z).comp (J z) = LinearMap.det (S z : W →ₗ[𝕜] W) • 1 ∧
        (J z).comp (S z) = LinearMap.det (S z : W →ₗ[𝕜] W) • 1 := by
  let b := Module.finBasis 𝕜 W
  let adjEntry : Fin (Module.finrank 𝕜 W) → Fin (Module.finrank 𝕜 W) → 𝕜 → 𝕜 :=
    fun i j z ↦ (LinearMap.toMatrix b b (S z : W →ₗ[𝕜] W)).adjugate i j
  let Eij : Fin (Module.finrank 𝕜 W) → Fin (Module.finrank 𝕜 W) → W →L[𝕜] W :=
    fun i j ↦ (b.coord j).toContinuousLinearMap.smulRight (b i)
  let J : 𝕜 → W →L[𝕜] W := fun z ↦ ∑ i, ∑ j, adjEntry i j z • Eij i j
  have hJ_an : AnalyticAt 𝕜 J z₀ :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦
      (hS.adjugate_entry_clm b i j).smul analyticAt_const
  have hJ_eq : ∀ z, (J z : W →ₗ[𝕜] W) =
      Matrix.toLin b b (LinearMap.toMatrix b b (S z : W →ₗ[𝕜] W)).adjugate := by
    intro z
    apply b.ext
    intro k
    simp only [J, ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, Eij,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, Module.Basis.repr_self, Matrix.toLin_self]
    rw [Finset.sum_comm]
    simp [adjEntry, Finsupp.single_apply]
  exact ⟨J, hJ_an, fun z ↦ eq_det_smul_one_of_toMatrix_adjugate b (S z) (J z) (hJ_eq z)⟩
