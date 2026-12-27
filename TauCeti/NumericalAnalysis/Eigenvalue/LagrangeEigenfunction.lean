/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CourantFischer
public import TauCeti.Analysis.PDE.DirichletProblem.LaplacianForm
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
import TauCeti.Analysis.InnerProductSpace.Variational.Form.Kernel
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.EnergyForm.Poincare
import TauCeti.NumericalAnalysis.Eigenvalue.EigenvectorError
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Duality
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Rate

/-!
# The `L²` rate for eigenfunctions of elliptic operators with Lagrange elements

Let `-div(A ∇u)` be a uniformly elliptic operator on `Ω ⊆ ℝᵈ`, `d ≥ 1`, whose energy form on
`H¹₀(Ω)` is symmetric and, with the value map `H¹₀(Ω) → L²(Ω)`, is a compact form pair `P`. Its
variational eigenvectors are the eigenfunctions of the operator with zero boundary values. The
conforming Lagrange method of degree `k` computes discrete eigenfunctions in the space `V_h` of
continuous piecewise polynomials of degree `k` that vanish on the boundary.

Suppose that the eigenfunctions of an eigenvalue `λ` lie in `H^{s+1}(Ω)`, `s ≤ k`, and that the
source problem has `H²` regularity. Then every eigenfunction `u` of `λ` has a combination `v` of the
discrete eigenfunctions at the positions of `λ` with

`‖u - v‖_{L²} ≤ C h^{s+1} ‖u‖_{L²}` and `‖∇(u - v)‖_{L²} ≤ C h^s ‖u‖_{L²}`.

The error in `L²(Ω)` is thus one power of the mesh size `h` smaller than the error of the gradient,
as for the source problem. One function `v` satisfies both bounds, and `C` is the same for all
meshes with a given shape bound.

## Proof

By `TauCeti.CompactFormPair.exists_eventually_exists_mem_span_norm_sub_le`, `v` can be chosen so
that `u - v` is bounded by the error `u - u_h` of the Galerkin approximation `u_h` of `u`, both in
`L²(Ω)` and in `H¹(Ω)`. Here `u_h` solves the discrete source problem with right-hand side `λ u`, so
its error has the rates `h^s` in the gradient (`TauCeti.exists_galerkin_rate`) and, by duality,
`h^{s+1}` in `L²(Ω)` (`TauCeti.exists_aubinNitsche`). The hypothesis of the abstract theorem, that
the discrete solution operators converge in norm, follows from the same duality bound: they differ
from the exact one by `O(h)`.

## Main results

* `TauCeti.exists_ellipticEigenfunction_L2_rate`: the rates for a symmetric elliptic operator in
  divergence form.
* `TauCeti.exists_dirichletEigenfunction_L2_rate`: the case of the Dirichlet Laplacian on a bounded
  open set.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Theorem 10.5, p. 68, and Corollary 9.4, p. 62.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Lemma 32.11, p. 122, for the duality estimate.
-/

public section

open Bornology Filter MeasureTheory Module Submodule TopologicalSpace
open scoped InnerProductSpace Topology

namespace TauCeti

open PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {P : CompactFormPair ℝ (W1p0 volume Ω 2)
    (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
  {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam Lam σ Creg mu : ℝ} {k s : ℕ}

/-- The energy of an elliptic pair is coercive. -/
private theorem exists_pos_mul_norm_sq_le_energy_of_elliptic [NeZero d]
    (hform : ∀ u v, P.form u v = energyFormH1 A 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2))
    (hA : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ α > 0, ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u := by
  have hq (u : W1p0 volume Ω 2) : 0 ≤ P.energy u := by
    rw [CompactFormPair.energy_def, RCLike.re_to_real, hform]
    exact (mul_nonneg hA.pos.le (sq_nonneg _)).trans
      (hA.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (gamma := 0) hAm
        aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) _)
  have hker : P.formKernel = ⊥ := (Submodule.eq_bot_iff _).2 fun u hu ↦
    hA.eq_zero_of_energyFormH1_self_eq_zero (gamma := 0) hAm aestronglyMeasurable_const
      (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
      ((hform u u).symm.trans (CompactFormPair.mem_formKernel.1 hu u))
  obtain ⟨α, hα, h⟩ := P.exists_pos_mul_norm_sq_le_energy hq
  have htop : P.kernelOrthogonal = ⊤ := by
    simpa [hker] using P.isCompl_formKernel.sup_eq_top
  exact ⟨α, hα, fun u ↦ h u (htop ▸ mem_top)⟩

/-- A solution map of an elliptic pair on a trial space `L` sends `f` to the Galerkin solution in
`L` of `-div(A ∇u) = f`. -/
private theorem isGalerkinSolution_solutionMap (hval : P.inclusion = W1p0.valueL)
    (hform : ∀ u v, P.form u v = energyFormH1 A 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2))
    {L : Submodule ℝ (W1p0 volume Ω 2)}
    {S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] W1p0 volume Ω 2}
    (hS : P.IsSolutionMap L S) (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsGalerkinSolution A 0 0 f L (S f) :=
  isGalerkinSolution_iff.2 ⟨hS.apply_mem f, fun v hv ↦ by
    rw [← hform, hS.form_apply f hv, hval, W1p0.valueL_apply, dirichletForcing_apply]⟩

/-- A mesh satisfying the shape bound `σ` is shape regular as a constant sequence of meshes. -/
private theorem isShapeRegular_const [NeZero d] {M : SimplicialMesh d}
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) :
    IsShapeRegular (fun _ ↦ M) σ :=
  isShapeRegular_iff.2 fun _ i ↦ by
    rw [← Affine.Simplex.cellDiam_def, ← Affine.Simplex.cellInball_def]
    exact hσ i

/-- Under `H²` regularity the solution operators of the Lagrange method converge in the operator
norm of `L²(Ω)`, with an error of order `h`. -/
private theorem exists_norm_solutionOperator_sub_le [NeZero d] (σ : ℝ) (hk : 1 ≤ k)
    (hval : P.inclusion = W1p0.valueL)
    (hform : ∀ u v, P.form u v = energyFormH1 A 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2))
    (hA : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hreg2 : HasAdjointH2Regularity volume Ω A Creg)
    {S₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] W1p0 volume Ω 2}
    (hS₀ : P.IsSolutionMap ⊤ S₀) :
    ∃ K : ℝ, ∀ M : SimplicialMesh d, M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ S, P.IsSolutionMap (M.lagrangeSubmoduleW1p0 k Ω 2) S →
        ‖P.inclusion ∘L S₀ - P.inclusion ∘L S‖ ≤ K * M.meshSize := by
  have hL : 0 ≤ Lam / lam := div_nonneg hA.upper_nonneg hA.pos.le
  obtain ⟨C, hC, hAN⟩ := exists_aubinNitsche (σ := σ) hk hA.upper_nonneg
    (fun _ hx ↦ hA.upper_bound hx) hAm hreg2
  refine ⟨C * (Lam / lam * ‖S₀‖), fun M hM hσ hstar S hS ↦ ?_⟩
  have hh := M.meshSize_nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  have hu := isGalerkinSolution_top_iff.1 (isGalerkinSolution_solutionMap hval hform hS₀ f)
  have huh := isGalerkinSolution_solutionMap hval hform hS f
  have hσ' := isShapeRegular_const hσ
  have hcea := norm_gradient_sub_le_div_mul_norm_gradient_sub hA hAm hu huh (zero_mem _)
  rw [ZeroMemClass.coe_zero, sub_zero] at hcea
  calc ‖(P.inclusion ∘L S₀ - P.inclusion ∘L S) f‖
      = ‖W1p.value ((S₀ f : W1p volume Ω 2) - (S f : W1p volume Ω 2))‖ := by
        simp [hval, sub_apply]
    _ ≤ C * M.meshSize * ‖W1p.gradient ((S₀ f : W1p volume Ω 2) - (S f : W1p volume Ω 2))‖ :=
        hAN _ (fun _ ↦ hM) hσ' (fun _ ↦ hstar) hu 0 _ huh
    _ ≤ C * M.meshSize * (Lam / lam * (‖S₀‖ * ‖f‖)) := by
        gcongr
        refine hcea.trans ?_
        gcongr
        exact (W1p.norm_gradient_le _).trans (S₀.le_opNorm f)
    _ = C * (Lam / lam * ‖S₀‖) * M.meshSize * ‖f‖ := by ring

/-- The Galerkin approximation of an eigenfunction `u` in `H^{s+1}(Ω)`, that is the discrete
solution with right-hand side `mu u`, has the error `h^s` in the gradient and `h^{s+1}` in
`L²(Ω)`. -/
private theorem exists_eigenfunction_galerkin_error_le [NeZero d] (σ : ℝ) (hk : 1 ≤ k) (hsk : s ≤ k)
    (hval : P.inclusion = W1p0.valueL)
    (hform : ∀ u v, P.form u v = energyFormH1 A 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2))
    (hA : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hreg2 : HasAdjointH2Regularity volume Ω A Creg)
    (hreg : ∀ u ∈ P.formEigenspace mu, ∃ w : Wkp volume Ω 2 (s + 1),
      Wkp.firstOrder s w = (u : W1p volume Ω 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d, M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ S, P.IsSolutionMap (M.lagrangeSubmoduleW1p0 k Ω 2) S → ∀ u ∈ P.formEigenspace mu,
        ‖W1p.value ((u : W1p volume Ω 2) - (S (mu • P.inclusion u) : W1p volume Ω 2))‖ ≤
          C * M.meshSize ^ (s + 1) * ‖W1p.value (u : W1p volume Ω 2)‖ ∧
        ‖W1p.gradient ((u : W1p volume Ω 2) - (S (mu • P.inclusion u) : W1p volume Ω 2))‖ ≤
          C * M.meshSize ^ s * ‖W1p.value (u : W1p volume Ω 2)‖ := by
  obtain ⟨C₁, -, hAN⟩ := exists_aubinNitsche (σ := σ) hk hA.upper_nonneg
    (fun _ hx ↦ hA.upper_bound hx) hAm hreg2
  obtain ⟨C₂, hC₂, hrate⟩ := exists_galerkin_rate (σ := σ) hsk hA hAm
  obtain ⟨K, hK, hKu⟩ := P.exists_norm_le_mul_norm_inclusion_of_mem_formEigenspace mu
  -- The eigenspace is finite dimensional, so its lift to `H^{s+1}(Ω)` can be chosen linear and is
  -- then bounded.
  obtain ⟨R, hR⟩ := projective_lifting_property
    (Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) s).toLinearMap.rangeRestrict
    (((W1p0 volume Ω 2).subtype ∘ₗ (P.formEigenspace mu).subtype).codRestrict _
      fun u ↦ (hreg u u.property).imp fun w hw ↦ (Wkp.firstOrderL_apply s w).trans hw)
    (LinearMap.surjective_rangeRestrict _)
  let R' : P.formEigenspace mu →L[ℝ] Wkp volume Ω 2 (s + 1) := R.toContinuousLinearMap
  have hG : 0 ≤ C₂ * (‖R'‖ * K) := by positivity
  refine ⟨max 1 C₁ * (C₂ * (‖R'‖ * K)), by positivity, fun M hM hσ hstar S hS u hu ↦ ?_⟩
  have hh := M.meshSize_nonneg
  have hσ' := isShapeRegular_const hσ
  have hweak : IsWeakSolutionDirichlet A 0 0 (mu • P.inclusion u) u :=
    (isWeakSolutionDirichlet_iff_inner _ _).2 fun v ↦ by
      rw [← hform, CompactFormPair.mem_formEigenspace.1 hu v, real_inner_smul_left, hval,
        W1p0.valueL_apply, W1p0.valueL_apply]
      rfl
  have huh := isGalerkinSolution_solutionMap hval hform hS (mu • P.inclusion u)
  have hw : Wkp.firstOrder s (R' ⟨u, hu⟩) = (u : W1p volume Ω 2) :=
    (Wkp.firstOrderL_apply s _).symm.trans
      (congrArg Subtype.val (LinearMap.congr_fun hR ⟨u, hu⟩))
  have hKu' : ‖u‖ ≤ K * ‖W1p.value (u : W1p volume Ω 2)‖ := by
    simpa only [hval, W1p0.valueL_apply] using hKu mu le_rfl u hu
  have hgrad : ‖W1p.gradient ((u : W1p volume Ω 2) - (S (mu • P.inclusion u) : W1p volume Ω 2))‖ ≤
      C₂ * (‖R'‖ * K) * M.meshSize ^ s * ‖W1p.value (u : W1p volume Ω 2)‖ :=
    calc _ ≤ C₂ * M.meshSize ^ s * Wkp.seminorm (s + 1) (s + 1) le_rfl (R' ⟨u, hu⟩) :=
          hrate _ (fun _ ↦ hM) hσ' (fun _ ↦ hstar) _ hw hweak 0 _ huh
      _ ≤ C₂ * M.meshSize ^ s * (‖R'‖ * (K * ‖W1p.value (u : W1p volume Ω 2)‖)) := by
          gcongr
          exact ((Wkp.seminorm_le_norm _ _).trans (R'.le_opNorm _)).trans (by gcongr; exact hKu')
      _ = _ := by ring
  constructor
  · calc _ ≤ C₁ * M.meshSize * _ := hAN _ (fun _ ↦ hM) hσ' (fun _ ↦ hstar) hweak 0 _ huh
      _ ≤ max 1 C₁ * M.meshSize *
          (C₂ * (‖R'‖ * K) * M.meshSize ^ s * ‖W1p.value (u : W1p volume Ω 2)‖) := by
          gcongr
          exact le_max_right _ _
      _ = _ := by ring
  · refine hgrad.trans ?_
    gcongr ?_ * _ * _
    exact le_mul_of_one_le_left hG (le_max_left _ _)

variable (P σ k) in
/-- `M` is a mesh of `Ω` with connected stars and shape bound `σ`, and `w j`, `j < dim V`, are
discrete eigenvectors of `P` in its Lagrange space `V` of degree `k` with zero boundary values, for
the Ritz values of `V` and with orthonormal images. -/
private structure IsLagrangeEigenbasis [NeZero d] (M : SimplicialMesh d)
    (w : ℕ → W1p0 volume Ω 2) : Prop where
  domainOpens_eq : M.domainOpens = Ω
  cellDiam_le : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball
  hasConnectedStars : M.HasConnectedStars
  mem : ∀ j < finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2), w j ∈ M.lagrangeSubmoduleW1p0 k Ω 2
  orthonormal : Orthonormal ℝ fun j : Fin (finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2)) ↦
    P.inclusion (w j)
  form_eq : ∀ j < finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2), ∀ v ∈ M.lagrangeSubmoduleW1p0 k Ω 2,
    P.form (w j) v = P.rayleighMinMax (M.lagrangeSubmoduleW1p0 k Ω 2) j *
      ⟪P.inclusion (w j), P.inclusion v⟫_ℝ

/-- The rates of `TauCeti.exists_ellipticEigenfunction_L2_rate` along a family of meshes whose sizes
tend to zero. -/
private theorem exists_eventually_ellipticEigenfunction_L2_rate [NeZero d] (hk : 1 ≤ k)
    (hsk : s ≤ k) (hval : P.inclusion = W1p0.valueL)
    (hform : ∀ u v, P.form u v = energyFormH1 A 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2))
    (hA : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hreg2 : HasAdjointH2Regularity volume Ω A Creg)
    (hreg : ∀ u ∈ P.formEigenspace mu, ∃ w : Wkp volume Ω 2 (s + 1),
      Wkp.firstOrder s w = (u : W1p volume Ω 2))
    {ι : Type*} {l : Filter ι} {M : ι → SimplicialMesh d} {w : ι → ℕ → W1p0 volume Ω 2}
    (hw : ∀ i, IsLagrangeEigenbasis P σ k (M i) (w i))
    (hh : Tendsto (fun i ↦ (M i).meshSize) l (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ u ∈ P.formEigenspace mu,
      ∃ v ∈ span ℝ (w i '' {j | j < finrank ℝ ((M i).lagrangeSubmoduleW1p0 k Ω 2) ∧
          P.rayleighMinMax ⊤ j = mu}),
        ‖W1p.value ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ ≤
          C * (M i).meshSize ^ (s + 1) * ‖W1p.value (u : W1p volume Ω 2)‖ ∧
        ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ ≤
          C * (M i).meshSize ^ s * ‖W1p.value (u : W1p volume Ω 2)‖ := by
  obtain ⟨α, hα, hcoer⟩ := exists_pos_mul_norm_sq_le_energy_of_elliptic hform hA hAm
  obtain ⟨S₀, hS₀, -⟩ :=
    P.existsUnique_isSolutionMap hα (L := ⊤) (fun u _ ↦ hcoer u) isClosed_univ
  choose S hS _ using fun i ↦ P.existsUnique_isSolutionMap hα
    (L := (M i).lagrangeSubmoduleW1p0 k Ω 2) (fun u _ ↦ hcoer u)
    (Submodule.isClosed_of_finiteDimensional _)
  obtain ⟨K, hK⟩ := exists_norm_solutionOperator_sub_le σ hk hval hform hA hAm hreg2 hS₀
  have hconv : Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ hK _ (hw i).domainOpens_eq
      (hw i).cellDiam_le (hw i).hasConnectedStars _ (hS i))
      (by simpa using hh.const_mul K)
  obtain ⟨B, hB⟩ := P.exists_eventually_exists_mem_span_norm_sub_le hS₀ hS hconv
    (fun i ↦ (hw i).mem) (fun i ↦ (hw i).orthonormal) (fun i ↦ (hw i).form_eq) mu
  obtain ⟨C, hC, hCu⟩ :=
    exists_eigenfunction_galerkin_error_le σ hk hsk hval hform hA hAm hreg2 hreg
  refine ⟨|B| * (2 * C), (hB.and (hh.eventually_le_const one_pos)).mono fun i hi u hu ↦ ?_⟩
  obtain ⟨v, hv, hvH, hvV⟩ := hi.1 u
  obtain ⟨h₀, h₁⟩ := hCu _ (hw i).domainOpens_eq (hw i).cellDiam_le (hw i).hasConnectedStars _
    (hS i) u hu
  have hh₀ := (M i).meshSize_nonneg
  rw [hval, W1p0.valueL_apply, W1p0.valueL_apply, ← hval] at hvH
  refine ⟨v, hv, ?_, ?_⟩
  · calc _ ≤ B * _ := hvH
      _ ≤ |B| * (C * (M i).meshSize ^ (s + 1) * ‖W1p.value (u : W1p volume Ω 2)‖) := by
          gcongr
          · exact le_abs_self B
          · exact h₀
      _ ≤ |B| * (2 * C * (M i).meshSize ^ (s + 1) * ‖W1p.value (u : W1p volume Ω 2)‖) := by
          gcongr
          linarith only [hC]
      _ = _ := by ring
  · have h₂ : ‖u - S i (mu • P.inclusion u)‖ ≤
        2 * C * (M i).meshSize ^ s * ‖W1p.value (u : W1p volume Ω 2)‖ := by
      refine (W1p.norm_le_norm_value_add_norm_gradient _).trans ((add_le_add h₀ h₁).trans ?_)
      have h₃ : C * (M i).meshSize ^ (s + 1) ≤ C * (M i).meshSize ^ s := by
        gcongr C * ?_
        exact pow_le_pow_of_le_one hh₀ hi.2 s.le_succ
      rw [← add_mul]
      gcongr
      linarith only [h₃]
    calc _ ≤ ‖u - v‖ := W1p.norm_gradient_le _
      _ ≤ B * _ := hvV
      _ ≤ |B| * (2 * C * (M i).meshSize ^ s * ‖W1p.value (u : W1p volume Ω 2)‖) := by
          gcongr
          exact le_abs_self B
      _ = _ := by ring

/-- For mesh sizes `h` bounded below by `δ > 0`, a constant is at most a multiple of `h ^ n`, with
one factor for all `n ≤ m`. -/
private theorem le_mul_pow_mul_pow_of_le {K δ h : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (hh : δ ≤ h)
    {n m : ℕ} (hn : n ≤ m) : K ≤ K * (1 + δ⁻¹) ^ m * h ^ n := by
  have h₀ : 0 ≤ h := hδ.le.trans hh
  have h₁ : 1 ≤ (1 + δ⁻¹) * h := by
    rw [add_mul, one_mul]
    exact le_add_of_nonneg_of_le h₀ ((one_le_inv_mul₀ hδ).2 hh)
  calc K ≤ K * ((1 + δ⁻¹) * h) ^ n := le_mul_of_one_le_right hK (one_le_pow₀ h₁)
    _ = K * (1 + δ⁻¹) ^ n * h ^ n := by rw [mul_pow, mul_assoc]
    _ ≤ K * (1 + δ⁻¹) ^ m * h ^ n := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)

variable (σ) in
/-- **The `L²` rate for eigenfunctions of an elliptic operator.** In positive dimension, let `P` be
the compact form pair of the value map `H¹₀(Ω) → L²(Ω)` and the energy form of `-div(A ∇u)`, with
`A` uniformly elliptic, and let the adjoint source problem have `H²` regularity. If every
eigenfunction for the eigenvalue `mu` lies in `H^{s+1}(Ω)`, `s ≤ k` and `1 ≤ k`, then there is one
constant `C` such that the following holds for every mesh `M` of `Ω` with connected stars and
`h_K ≤ σ ρ_K` on each cell.

Let `V` be the Lagrange space of degree `k` with zero boundary values, and let `w j`, `j < dim V`,
be discrete eigenfunctions for its Ritz values, orthonormal in `L²(Ω)`. Every eigenfunction `u` for
`mu` has a combination `v` of the `w j` at the positions `j < dim V` of `mu` in the list of
eigenvalues with `‖u - v‖ ≤ C h^{s+1} ‖u‖` and `‖∇(u - v)‖ ≤ C h^s ‖u‖` in `L²(Ω)`. -/
theorem exists_ellipticEigenfunction_L2_rate [NeZero d] (hk : 1 ≤ k) (hsk : s ≤ k)
    (hval : P.inclusion = W1p0.valueL)
    (hform : ∀ u v, P.form u v = energyFormH1 A 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2))
    (hA : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hreg2 : HasAdjointH2Regularity volume Ω A Creg)
    (hreg : ∀ u ∈ P.formEigenspace mu, ∃ w : Wkp volume Ω 2 (s + 1),
      Wkp.firstOrder s w = (u : W1p volume Ω 2)) :
    ∃ C : ℝ, ∀ M : SimplicialMesh d, M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ w : ℕ → W1p0 volume Ω 2,
        (∀ j < finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2), w j ∈ M.lagrangeSubmoduleW1p0 k Ω 2) →
        (Orthonormal ℝ fun j : Fin (finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2)) ↦
          P.inclusion (w j)) →
        (∀ j < finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2), ∀ v ∈ M.lagrangeSubmoduleW1p0 k Ω 2,
          P.form (w j) v = P.rayleighMinMax (M.lagrangeSubmoduleW1p0 k Ω 2) j *
            ⟪P.inclusion (w j), P.inclusion v⟫_ℝ) →
        ∀ u ∈ P.formEigenspace mu,
          ∃ v ∈ span ℝ (w '' {j | j < finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2) ∧
              P.rayleighMinMax ⊤ j = mu}),
            ‖W1p.value ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ ≤
              C * M.meshSize ^ (s + 1) * ‖W1p.value (u : W1p volume Ω 2)‖ ∧
            ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ ≤
              C * M.meshSize ^ s * ‖W1p.value (u : W1p volume Ω 2)‖ := by
  obtain ⟨K, hK, hKu⟩ := P.exists_norm_le_mul_norm_inclusion_of_mem_formEigenspace mu
  -- Apply the rate along the family of all admissible meshes and discrete eigenfunctions, as the
  -- mesh size tends to zero. This gives a constant for all meshes of size less than some `δ`.
  let ι := {x : SimplicialMesh d × (ℕ → W1p0 volume Ω 2) // IsLagrangeEigenbasis P σ k x.1 x.2}
  obtain ⟨C, hC⟩ := exists_eventually_ellipticEigenfunction_L2_rate (ι := ι) hk hsk hval hform hA
    hAm hreg2 hreg (fun x ↦ x.property) tendsto_comap
  obtain ⟨δ, hδ, hCδ⟩ := Metric.eventually_nhds_iff.1 (eventually_comap.1 hC)
  refine ⟨max C ((1 + K) * (1 + δ⁻¹) ^ (s + 1)), fun M hM hσ hstar w hwL hw heq u hu ↦ ?_⟩
  have hh := M.meshSize_nonneg
  by_cases hMδ : M.meshSize < δ
  · obtain ⟨v, hv, h₀, h₁⟩ := hCδ (by rwa [Real.dist_0_eq_abs, abs_of_nonneg hh])
      ⟨(M, w), hM, hσ, hstar, hwL, hw, heq⟩ rfl u hu
    exact ⟨v, hv, h₀.trans (by gcongr; exact le_max_left _ _),
      h₁.trans (by gcongr; exact le_max_left _ _)⟩
  -- On the other meshes `v = 0` satisfies both bounds.
  have hKu' : ‖u‖ ≤ K * ‖W1p.value (u : W1p volume Ω 2)‖ := by
    simpa only [hval, W1p0.valueL_apply] using hKu mu le_rfl u hu
  have key {n : ℕ} (hn : n ≤ s + 1) :
      1 + K ≤ max C ((1 + K) * (1 + δ⁻¹) ^ (s + 1)) * M.meshSize ^ n :=
    (le_mul_pow_mul_pow_of_le (by positivity) hδ (not_lt.1 hMδ) hn).trans
      (by gcongr; exact le_max_right _ _)
  refine ⟨0, zero_mem _, ?_, ?_⟩ <;> rw [ZeroMemClass.coe_zero, sub_zero]
  · refine (le_mul_of_one_le_left (norm_nonneg _) ?_).trans
      (mul_le_mul_of_nonneg_right (key le_rfl) (norm_nonneg _))
    exact le_add_of_nonneg_right hK
  · refine ((W1p.norm_gradient_le _).trans hKu').trans
      (mul_le_mul_of_nonneg_right (le_trans ?_ (key s.le_succ)) (norm_nonneg _))
    exact le_add_of_nonneg_left zero_le_one

variable (σ) in
/-- **The `L²` rate for eigenfunctions of the Dirichlet Laplacian** (Boffi, Theorem 10.5). Let `Ω`
be a bounded open set of positive dimension on which Poisson's equation with zero boundary values
has `H²` regularity. If every eigenfunction of the Dirichlet Laplacian for the eigenvalue `mu` lies
in `H^{s+1}(Ω)`, `s ≤ k` and `1 ≤ k`, then there is one constant `C` such that the following holds
for every mesh `M` of `Ω` with connected stars and `h_K ≤ σ ρ_K` on each cell.

Let `V` be the Lagrange space of degree `k` with zero boundary values, and let `w j`, `j < dim V`,
be discrete eigenfunctions for its Ritz values, orthonormal in `L²(Ω)`. Every eigenfunction `u` for
`mu` has a combination `v` of the `w j` at the positions `j < dim V` of `mu` in the list of
eigenvalues with `‖u - v‖ ≤ C h^{s+1} ‖u‖` and `‖∇(u - v)‖ ≤ C h^s ‖u‖` in `L²(Ω)`. If `mu` is the
`l`-th eigenvalue and has multiplicity `m`, starting at the position `l`, these are the `w j` with
`l ≤ j < l + m` and `j < dim V`. -/
theorem exists_dirichletEigenfunction_L2_rate [NeZero d]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hk : 1 ≤ k) (hsk : s ≤ k)
    (hreg2 : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    (hreg : ∀ u ∈ (dirichletLaplacianFormPair hΩ).formEigenspace mu,
      ∃ w : Wkp volume Ω 2 (s + 1), Wkp.firstOrder s w = (u : W1p volume Ω 2)) :
    ∃ C : ℝ, ∀ M : SimplicialMesh d, M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ w : ℕ → W1p0 volume Ω 2,
        (∀ j < finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2), w j ∈ M.lagrangeSubmoduleW1p0 k Ω 2) →
        (Orthonormal ℝ fun j : Fin (finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2)) ↦
          W1p.value (w j : W1p volume Ω 2)) →
        (∀ j < finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2), ∀ v ∈ M.lagrangeSubmoduleW1p0 k Ω 2,
          ⟪W1p.gradient (w j : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
            (dirichletLaplacianFormPair hΩ).rayleighMinMax (M.lagrangeSubmoduleW1p0 k Ω 2) j *
              ⟪W1p.value (w j : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) →
        ∀ u ∈ (dirichletLaplacianFormPair hΩ).formEigenspace mu,
          ∃ v ∈ span ℝ (w '' {j | j < finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2) ∧
              (dirichletLaplacianFormPair hΩ).rayleighMinMax ⊤ j = mu}),
            ‖W1p.value ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ ≤
              C * M.meshSize ^ (s + 1) * ‖W1p.value (u : W1p volume Ω 2)‖ ∧
            ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ ≤
              C * M.meshSize ^ s * ‖W1p.value (u : W1p volume Ω 2)‖ := by
  obtain ⟨C, hC⟩ := exists_ellipticEigenfunction_L2_rate σ hk hsk
    (dirichletLaplacianFormPair_inclusion hΩ)
    (fun u v ↦ by rw [dirichletLaplacianFormPair_form, dirichletFormH1L0_apply])
    (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const hreg2 hreg
  refine ⟨C, fun M hM hσ hstar w hwL hw heq ↦ hC M hM hσ hstar w hwL
    (by simpa only [dirichletLaplacianFormPair_inclusion, W1p0.valueL_apply] using hw)
    fun j hj v hv ↦ ?_⟩
  rw [dirichletLaplacianFormPair_form, dirichletLaplacianFormPair_inclusion, W1p0.valueL_apply,
    W1p0.valueL_apply, ← heq j hj v hv]
  exact dirichletFormH1L0_apply_eq_inner _ _

end TauCeti
