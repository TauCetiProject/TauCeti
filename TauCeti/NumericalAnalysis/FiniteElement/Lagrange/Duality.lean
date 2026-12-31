/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Approximation

/-!
# Aubin–Nitsche duality for conforming Lagrange elements

Adjoint `H²` regularity gives an extra factor of the mesh size in the `L²` error of the
Dirichlet Galerkin solution. The adjoint solution has zero boundary values, so its
Scott–Zhang interpolant is an admissible test function. The gradient estimate for this
interpolant uses only degree one of approximation, even for higher degree elements.

With Céa's lemma this bounds the difference of the exact and the discrete solution operators in the
operator norm of `L²(Ω)` by a multiple of the mesh size.

## Main results

* `TauCeti.exists_norm_value_le_mul_meshSize_of_orthogonal`: the estimate on one mesh for every
  function that is orthogonal to the Lagrange space in the energy form.
* `TauCeti.exists_aubinNitsche`: the estimate for the error of the Galerkin solution.
* `TauCeti.exists_norm_solutionOperator_sub_le`: for the solution maps `S₀` on `H¹₀(Ω)` and `S` on a
  Lagrange space of an elliptic compact form pair with value map `j`, `‖j ∘ S₀ - j ∘ S‖ ≤ C h`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Lemma 32.11 and (32.18), p. 122.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, (4.8.7)–(4.8.16), pp. 122–123, and (5.4.7)–(5.4.8), p. 137.
* The Dirichlet duality estimate used here is
  `TauCeti.HasAdjointH2Regularity.norm_value_le`.
  The abstract argument was also formalized in [lean-NASC](https://github.com/bjbraams/lean-NASC),
  commit `8efdbf7`, `NASC/Galerkin.lean`, `NASC.norm_weak_galerkinError_le_of_dualApproximation`.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal Matrix

namespace TauCeti

open PDE

/-- **Aubin–Nitsche estimate for an energy-orthogonal function.** In positive dimension, for every
positive degree `k` and all real `σ`, `Creg` and `Lam` there is a constant `C ≥ 0` such that the
following holds for every open `Ω`, every coefficient matrix `A` bounded by `Lam` and almost
everywhere strongly measurable on `Ω` whose adjoint Dirichlet problem has `H²` regularity with
constant `Creg`, and every simplicial mesh of `Ω` with connected stars and `h_K ≤ σ ρ_K` on each
cell. If `e ∈ H¹₀(Ω)` satisfies `a(e, v) = 0` for every conforming Lagrange function `v` of degree
`k`, then `‖e‖_{L²} ≤ C h ‖∇e‖_{L²}`, where `h` is the mesh size. -/
theorem exists_norm_value_le_mul_meshSize_of_orthogonal {d : ℕ} [NeZero d] {k : ℕ} (hk : 1 ≤ k)
    (σ Creg Lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))}
      {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ eta xi : EuclideanSpace ℝ (Fin d),
        |eta ⬝ᵥ (A x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖) →
      AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      HasAdjointH2Regularity volume Ω A Creg →
      ∀ M : SimplicialMesh d, M.domainOpens = Ω →
        (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
        ∀ e : W1p0 volume Ω 2,
          (∀ v ∈ M.lagrangeSubmoduleW1p0 k Ω 2,
            energyFormH1 A 0 0 (e : W1p volume Ω 2) (v : W1p volume Ω 2) = 0) →
          ‖W1p.value (e : W1p volume Ω 2)‖ ≤
            C * M.meshSize * ‖W1p.gradient (e : W1p volume Ω 2)‖ := by
  obtain ⟨D, hD, happ⟩ := exists_lagrangeSubmoduleW1p0_norm_gradient_sub_le
    (d := d) (p := 2) (by norm_num) k σ
  refine ⟨|Lam| * (D * |Creg|), by positivity, fun {Ω A} hA hAm hreg M hΩ hσ hM e he ↦ ?_⟩
  have hA' (x) (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) (eta xi : EuclideanSpace ℝ (Fin d)) :
      |eta ⬝ᵥ (A x *ᵥ xi)| ≤ |Lam| * ‖eta‖ * ‖xi‖ :=
    (hA x hx eta xi).trans (by gcongr; exact le_abs_self Lam)
  refine ((hreg.mono (le_abs_self Creg)).norm_value_le (Vh := M.lagrangeSubmoduleW1p0 k Ω 2)
    (eps := D * M.meshSize) (abs_nonneg Lam) (memLp_energyIntegrand_zero_zero_of_abs_le hAm
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hA'))
    hA' he (mul_nonneg hD M.meshSize_nonneg) fun w z hz ↦ ?_).trans_eq (by ring)
  simpa only [pow_one] using happ M hΩ hσ hM 1 hk w z hz

/-- **Aubin–Nitsche estimate.** In positive dimension, let `A` be bounded by `Lam` and almost
everywhere strongly measurable on `Ω`. Suppose the adjoint Dirichlet problem has `H²` regularity
with constant `Creg`. For every positive degree `k` and shape bound `σ`, there is a constant
`C ≥ 0` uniform over all mesh families covering `Ω` with shape bound `σ` and connected stars.
For every weak Dirichlet solution `u` of `-div(A ∇u) = f` and conforming Lagrange Galerkin
solution `uh` of degree `k` on a mesh of the family, the error satisfies
`‖u - uh‖_{L²} ≤ C h ‖∇(u - uh)‖_{L²}`, where `h` is the mesh size. -/
theorem exists_aubinNitsche {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Lam σ Creg : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hA_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ eta xi : EuclideanSpace ℝ (Fin d),
      |eta ⬝ᵥ (A x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hreg : HasAdjointH2Regularity volume Ω A Creg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ → SimplicialMesh d, (∀ n, (T n).domainOpens = Ω) →
      IsShapeRegular T σ → (∀ n, (T n).HasConnectedStars) →
      ∀ {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
        {u : W1p0 volume Ω 2}, IsWeakSolutionDirichlet A 0 0 f u →
        ∀ n (uh : W1p0 volume Ω 2),
          IsGalerkinSolution A 0 0 f ((T n).lagrangeSubmoduleW1p0 k Ω 2) uh →
          ‖W1p.value ((u : W1p volume Ω 2) - (uh : W1p volume Ω 2))‖ ≤
            C * (T n).meshSize * ‖W1p.gradient ((u : W1p volume Ω 2) - (uh : W1p volume Ω 2))‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_value_le_mul_meshSize_of_orthogonal (d := d) hk σ Creg Lam
  refine ⟨C, hC, fun T hT hσ hstars f u hu n uh huh ↦ ?_⟩
  rw [← Submodule.coe_sub _ u uh]
  exact h hA_bound hAm hreg (T n) (hT n) (fun i ↦ by
    rw [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def]
    exact isShapeRegular_iff.mp hσ n i) (hstars n) (u - uh)
    (huh.energyFormH1_coe_sub_eq_zero hAm hA_bound hu)

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace in
/-- **Norm convergence of the discrete solution operators.** In positive dimension, let `P` be the
compact form pair of the value map `H¹₀(Ω) → L²(Ω)` and the energy form of `-div(A ∇u)`, with `A`
almost everywhere uniformly elliptic and strongly measurable, and let the adjoint problem have `H²`
regularity. For every degree `k ≥ 1` and shape bound `σ` there is one constant `C` such that, for
every mesh of `Ω` with connected stars and `h_K ≤ σ ρ_K` on each cell, the solution operators on
`H¹₀(Ω)` and on the Lagrange space of degree `k` with zero boundary values differ by at most `C h`
in the operator norm of `L²(Ω)`, where `h` is the mesh size. -/
theorem exists_norm_solutionOperator_sub_le {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {P : CompactFormPair ℝ (W1p0 volume Ω 2)
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam Lam Creg : ℝ} {k : ℕ} (σ : ℝ)
    (hk : 1 ≤ k) (hval : P.inclusion = W1p0.valueL)
    (hform : ∀ u v, P.form u v = energyFormH1 A 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2))
    (hA : IsUniformlyEllipticAE volume (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hreg : HasAdjointH2Regularity volume Ω A Creg)
    {S₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] W1p0 volume Ω 2}
    (hS₀ : P.IsSolutionMap ⊤ S₀) :
    ∃ C : ℝ, ∀ M : SimplicialMesh d, M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ S, P.IsSolutionMap (M.lagrangeSubmoduleW1p0 k Ω 2) S →
        ‖P.inclusion ∘L S₀ - P.inclusion ∘L S‖ ≤ C * M.meshSize := by
  -- Replace `A` by an almost everywhere equal field that is elliptic at every point.
  obtain ⟨B, hAB, hB⟩ := hA.exists_ae_eq_uniformlyEllipticOn
  replace hB := hB.mono_set (Set.subset_univ (Ω : Set (EuclideanSpace ℝ (Fin d))))
  replace hAm := hAm.congr hAB
  replace hform (u v) := (hform u v).trans (energyFormH1_congr_ae hAB .rfl .rfl _ _)
  have hL : 0 ≤ Lam / lam := div_nonneg hB.upper_nonneg hB.pos.le
  obtain ⟨C, hC, hAN⟩ := exists_aubinNitsche (σ := σ) hk
    (fun _ hx ↦ hB.upper_bound hx) hAm (hreg.congr_ae hAB)
  refine ⟨C * (Lam / lam * ‖S₀‖), fun M hM hσ hstar S hS ↦ ?_⟩
  have hh := M.meshSize_nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  have hu := isGalerkinSolution_top_iff.1 (hS₀.isGalerkinSolution hval hform f)
  have huh := hS.isGalerkinSolution hval hform f
  have hcea := norm_gradient_sub_le_div_mul_norm_gradient_sub hB hAm hu huh (zero_mem _)
  rw [ZeroMemClass.coe_zero, sub_zero] at hcea
  calc ‖(P.inclusion ∘L S₀ - P.inclusion ∘L S) f‖
      = ‖W1p.value ((S₀ f : W1p volume Ω 2) - (S f : W1p volume Ω 2))‖ := by
        simp [hval, sub_apply]
    _ ≤ C * M.meshSize * ‖W1p.gradient ((S₀ f : W1p volume Ω 2) - (S f : W1p volume Ω 2))‖ :=
        hAN _ (fun _ ↦ hM) (isShapeRegular_const_iff.2 hσ) (fun _ ↦ hstar) hu 0 _ huh
    _ ≤ C * M.meshSize * (Lam / lam * (‖S₀‖ * ‖f‖)) := by
        gcongr
        refine hcea.trans ?_
        gcongr
        refine (W1p.norm_gradient_le _).trans ?_
        rw [Submodule.norm_coe]
        exact S₀.le_opNorm f
    _ = C * (Lam / lam * ‖S₀‖) * M.meshSize * ‖f‖ := by ring

end TauCeti
