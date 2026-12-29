/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CourantFischer
public import TauCeti.Analysis.PDE.DirichletProblem.LaplacianForm
public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.Algebra.Order.Field.Power
import TauCeti.Analysis.PDE.DirichletProblem.EllipticForm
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

Suppose that the source problem has `H²` regularity and that the eigenfunctions of an eigenvalue `λ`
lie in `H^{s+1}(Ω)`, where `s ≤ k` and `1 ≤ k`; for `s ≤ 1` this follows from the `H²` regularity.
Then every eigenfunction `u` of `λ` has a combination `v` of discrete eigenfunctions with

`‖u - v‖_{L²} ≤ C h^{s+1} ‖u‖_{L²}` and `‖∇(u - v)‖_{L²} ≤ C h^s ‖u‖_{L²}`.

The combination uses the discrete eigenfunctions with the indices `j < dim V_h` at which `λ` stands
in the nondecreasing list `λ₀ ≤ λ₁ ≤ ⋯` of the eigenvalues of the operator on `H¹₀(Ω)`, counted with
multiplicity and numbered from zero. One function `v` satisfies both bounds, and the bound in
`L²(Ω)` contains one more power of the mesh size `h`, as for the source problem. The constant `C` is
the same for all meshes of `Ω` with connected stars and a given shape bound.

## Proof

On sufficiently fine meshes, `TauCeti.CompactFormPair.exists_eventually_exists_mem_span_norm_sub_le`
gives a `v` for which `u - v` is bounded by the error `u - u_h` of the Galerkin approximation `u_h`
of `u`, both in `L²(Ω)` and in `H¹(Ω)`. Here `u_h` solves the discrete source problem with
right-hand side `λ u`, so its error has the rates `h^s` in the gradient
(`TauCeti.exists_galerkin_rate`) and, by duality, `h^{s+1}` in `L²(Ω)`
(`TauCeti.exists_galerkin_L2_rate`). The hypothesis of the abstract theorem, that the discrete
solution operators converge in norm, is `TauCeti.exists_norm_solutionOperator_sub_le`: they differ
from the exact one by `O(h)`. On the remaining meshes `h` is bounded below, and `v = 0` satisfies
both bounds.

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

/-- Eigenfunctions of an elliptic pair have the regularity `H^{s+1}(Ω)` if they are assumed to have
it for `s > 1`: for `s = 0` there is nothing to prove, and for `s = 1` it is the `H²` regularity of
the source problem, which is its own adjoint because the form is symmetric. -/
private theorem exists_firstOrder_eq_of_mem_formEigenspace (hval : P.inclusion = W1p0.valueL)
    (hform : ∀ u v, P.form u v = energyFormH1 A 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2))
    (hreg2 : HasAdjointH2Regularity volume Ω A Creg)
    (hreg : 1 < s → ∀ u ∈ P.formEigenspace mu, ∃ w : Wkp volume Ω 2 (s + 1),
      Wkp.firstOrder s w = (u : W1p volume Ω 2))
    {u : W1p0 volume Ω 2} (hu : u ∈ P.formEigenspace mu) :
    ∃ w : Wkp volume Ω 2 (s + 1), Wkp.firstOrder s w = (u : W1p volume Ω 2) := by
  match s, hreg with
  | 0, _ => exact ⟨(u : W1p volume Ω 2), Wkp.firstOrder_zero _⟩
  | 1, _ =>
    choose z hz w hw _ using hasAdjointH2Regularity_iff.1 hreg2
    have hzform (g) (v : W1p0 volume Ω 2) : P.form v (z g) = ⟪g, P.inclusion v⟫_ℝ := by
      rw [hform, ← energyFormH1_zero_drift_transpose_apply,
        (isWeakSolutionDirichlet_iff_inner _ _).1 (hz g) v, hval, W1p0.valueL_apply]
    -- `z (mu • u)` and `u` solve the same source problem. Solutions are unique because the problem
    -- is solvable for every right-hand side `g`.
    have hzu : z (mu • P.inclusion u) = u := by
      refine P.injective (ext_inner_left ℝ fun g ↦ ?_)
      rw [← hzform, ← hzform, P.hermitian, star_trivial, hzform,
        CompactFormPair.mem_formEigenspace.1 hu, real_inner_smul_left, RCLike.ofReal_real_eq_id,
        id_eq]
    exact ⟨w _, (hw _).trans (congrArg Subtype.val hzu)⟩
  | s + 2, hreg => exact hreg (by omega) u hu

/-- If the eigenfunctions for `mu` lie in `H^{s+1}(Ω)`, they have a bounded linear lift to
`H^{s+1}(Ω)`, because the eigenspace is finite dimensional. -/
private theorem exists_continuousLinearMap_firstOrder_eq
    (hreg : ∀ u ∈ P.formEigenspace mu, ∃ w : Wkp volume Ω 2 (s + 1),
      Wkp.firstOrder s w = (u : W1p volume Ω 2)) :
    ∃ R : P.formEigenspace mu →L[ℝ] Wkp volume Ω 2 (s + 1), ∀ u : P.formEigenspace mu,
      Wkp.firstOrder s (R u) = ((u : W1p0 volume Ω 2) : W1p volume Ω 2) := by
  obtain ⟨R, hR⟩ := exists_comp_eq_of_range_le
    (a := (W1p0 volume Ω 2).subtype ∘ₗ (P.formEigenspace mu).subtype)
    (b := (Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) s).toLinearMap) (by
      rintro _ ⟨u, rfl⟩
      obtain ⟨w, hw⟩ := hreg u u.property
      refine ⟨w, ?_⟩
      rw [ContinuousLinearMap.coe_coe, Wkp.firstOrderL_apply, hw, LinearMap.comp_apply,
        Submodule.subtype_apply, Submodule.subtype_apply])
  refine ⟨R.toContinuousLinearMap, fun u ↦ ?_⟩
  have h := LinearMap.congr_fun hR u
  rwa [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Wkp.firstOrderL_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, Submodule.subtype_apply] at h

/-- The Galerkin approximation of an eigenfunction `u` in `H^{s+1}(Ω)`, that is the discrete
solution with right-hand side `mu u`, has the error `h^s` in the gradient and `h^{s+1}` in
`L²(Ω)`. -/
private theorem exists_eigenfunction_galerkin_error_le [NeZero d] (σ : ℝ) (hk : 1 ≤ k) (hsk : s ≤ k)
    (hval : P.inclusion = W1p0.valueL)
    (hform : ∀ u v, P.form u v = energyFormH1 A 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2))
    (hA : IsUniformlyEllipticAE volume (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hreg2 : HasAdjointH2Regularity volume Ω A Creg)
    (hreg : 1 < s → ∀ u ∈ P.formEigenspace mu, ∃ w : Wkp volume Ω 2 (s + 1),
      Wkp.firstOrder s w = (u : W1p volume Ω 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d, M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ S, P.IsSolutionMap (M.lagrangeSubmoduleW1p0 k Ω 2) S → ∀ u ∈ P.formEigenspace mu,
        ‖W1p.value ((u : W1p volume Ω 2) - (S (mu • P.inclusion u) : W1p volume Ω 2))‖ ≤
          C * M.meshSize ^ (s + 1) * ‖W1p.value (u : W1p volume Ω 2)‖ ∧
        ‖W1p.gradient ((u : W1p volume Ω 2) - (S (mu • P.inclusion u) : W1p volume Ω 2))‖ ≤
          C * M.meshSize ^ s * ‖W1p.value (u : W1p volume Ω 2)‖ := by
  obtain ⟨R, hR⟩ := exists_continuousLinearMap_firstOrder_eq fun u hu ↦
    exists_firstOrder_eq_of_mem_formEigenspace hval hform hreg2 hreg hu
  -- Replace `A` by an almost everywhere equal field that is elliptic at every point.
  obtain ⟨B, hAB, hB⟩ := hA.exists_ae_eq_uniformlyEllipticOn
  replace hB := hB.mono_set (Set.subset_univ (Ω : Set (EuclideanSpace ℝ (Fin d))))
  replace hAm := hAm.congr hAB
  replace hform (u v) := (hform u v).trans (energyFormH1_congr_ae hAB .rfl .rfl _ _)
  obtain ⟨C₁, hC₁, hL2⟩ := exists_galerkin_L2_rate (σ := σ) hk hsk hB hAm (hreg2.congr_ae hAB)
  obtain ⟨C₂, -, hrate⟩ := exists_galerkin_rate (σ := σ) hsk hB hAm
  obtain ⟨K, hK, hKu⟩ := P.exists_norm_le_mul_norm_inclusion_of_mem_formEigenspace mu
  refine ⟨max C₁ C₂ * (‖R‖ * K), by positivity, fun M hM hσ hstar S hS u hu ↦ ?_⟩
  have hh := M.meshSize_nonneg
  have hσ' := isShapeRegular_const_iff.2 hσ
  have hweak : IsWeakSolutionDirichlet B 0 0 (mu • P.inclusion u) u :=
    (isWeakSolutionDirichlet_iff_inner _ _).2 fun v ↦ by
      simpa only [hform, hval, W1p0.valueL_apply, real_inner_smul_left, RCLike.ofReal_real_eq_id,
        id_eq] using CompactFormPair.mem_formEigenspace.1 hu v
  have huh := hS.isGalerkinSolution hval hform (mu • P.inclusion u)
  have hsemi : Wkp.seminorm (s + 1) (s + 1) le_rfl (R ⟨u, hu⟩) ≤
      ‖R‖ * (K * ‖W1p.value (u : W1p volume Ω 2)‖) := by
    refine ((Wkp.seminorm_le_norm _ _).trans (R.le_opNorm _)).trans ?_
    gcongr
    rw [← Submodule.norm_coe]
    simpa only [hval, W1p0.valueL_apply] using hKu mu le_rfl u hu
  -- Both rates have the form `c h^n |R u|` with `c ≤ max C₁ C₂`.
  have key {c x : ℝ} {n : ℕ} (hc : c ≤ max C₁ C₂)
      (hx : x ≤ c * M.meshSize ^ n * Wkp.seminorm (s + 1) (s + 1) le_rfl (R ⟨u, hu⟩)) :
      x ≤ max C₁ C₂ * (‖R‖ * K) * M.meshSize ^ n * ‖W1p.value (u : W1p volume Ω 2)‖ :=
    calc x ≤ max C₁ C₂ * M.meshSize ^ n * (‖R‖ * (K * ‖W1p.value (u : W1p volume Ω 2)‖)) :=
          hx.trans (by gcongr)
      _ = _ := by ring
  exact ⟨key (le_max_left _ _)
      (hL2 _ (fun _ ↦ hM) hσ' (fun _ ↦ hstar) _ (hR ⟨u, hu⟩) hweak 0 _ huh),
    key (le_max_right _ _)
      (hrate _ (fun _ ↦ hM) hσ' (fun _ ↦ hstar) _ (hR ⟨u, hu⟩) hweak 0 _ huh)⟩

variable (P σ k) in
/-- `M` is a mesh of `Ω` with connected stars and shape bound `σ`, and `w j`, `j < dim V`, are
discrete eigenvectors of `P` in its Lagrange space `V` of degree `k` with zero boundary values, for
the Ritz values of `V` and with orthonormal images. -/
private structure IsLagrangeEigenbasisOnAdmissibleMesh [NeZero d] (M : SimplicialMesh d)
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
    (hA : IsUniformlyEllipticAE volume (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hreg2 : HasAdjointH2Regularity volume Ω A Creg)
    (hreg : 1 < s → ∀ u ∈ P.formEigenspace mu, ∃ w : Wkp volume Ω 2 (s + 1),
      Wkp.firstOrder s w = (u : W1p volume Ω 2))
    {ι : Type*} {l : Filter ι} {M : ι → SimplicialMesh d} {w : ι → ℕ → W1p0 volume Ω 2}
    (hw : ∀ i, IsLagrangeEigenbasisOnAdmissibleMesh P σ k (M i) (w i))
    (hh : Tendsto (fun i ↦ (M i).meshSize) l (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ u ∈ P.formEigenspace mu,
      ∃ v ∈ span ℝ (w i '' {j | j < finrank ℝ ((M i).lagrangeSubmoduleW1p0 k Ω 2) ∧
          P.rayleighMinMax ⊤ j = mu}),
        ‖W1p.value ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ ≤
          C * (M i).meshSize ^ (s + 1) * ‖W1p.value (u : W1p volume Ω 2)‖ ∧
        ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ ≤
          C * (M i).meshSize ^ s * ‖W1p.value (u : W1p volume Ω 2)‖ := by
  obtain ⟨α, hα, hcoer⟩ :=
    CompactFormPair.exists_pos_mul_norm_sq_le_energy_of_isUniformlyEllipticAE hform hA hAm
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
  have hincl (x y : W1p0 volume Ω 2) :
      P.inclusion (x - y) = W1p.value ((x : W1p volume Ω 2) - (y : W1p volume Ω 2)) := by
    rw [hval, W1p0.valueL_apply, Submodule.coe_sub]
  rw [hincl u v, hincl u] at hvH
  have key {x y h c : ℝ} (hx : x ≤ B * y) (hy₀ : 0 ≤ y) (hy : y ≤ 2 * C * h * c) :
      x ≤ |B| * (2 * C) * h * c :=
    calc x ≤ |B| * (2 * C * h * c) :=
          hx.trans (mul_le_mul (le_abs_self B) hy hy₀ (abs_nonneg B))
      _ = _ := by ring
  refine ⟨v, hv, key hvH (norm_nonneg _) (h₀.trans (by gcongr; linarith only [hC])), ?_⟩
  have h₂ : ‖u - S i (mu • P.inclusion u)‖ ≤
      2 * C * (M i).meshSize ^ s * ‖W1p.value (u : W1p volume Ω 2)‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_sub]
    refine (W1p.norm_le_norm_value_add_norm_gradient _).trans ((add_le_add h₀ h₁).trans ?_)
    have h₃ : C * (M i).meshSize ^ (s + 1) ≤ C * (M i).meshSize ^ s := by
      gcongr C * ?_
      exact pow_le_pow_of_le_one hh₀ hi.2 s.le_succ
    rw [← add_mul]
    gcongr
    linarith only [h₃]
  refine le_trans ?_ (key hvV (norm_nonneg _) h₂)
  rw [← Submodule.norm_coe, Submodule.coe_sub]
  exact W1p.norm_gradient_le _

variable (σ) in
/-- **The `L²` rate for eigenfunctions of an elliptic operator.** In positive dimension, let `P` be
the compact form pair of the value map `H¹₀(Ω) → L²(Ω)` and the energy form of `-div(A ∇u)`, with
`A` almost everywhere uniformly elliptic, and let the adjoint source problem have `H²` regularity.
Let `s ≤ k` and `1 ≤ k`, and if `s > 1` let every eigenfunction for the eigenvalue `mu` lie in
`H^{s+1}(Ω)`; for `s ≤ 1` this follows from the `H²` regularity. Then there is one constant `C` such
that the following holds for every mesh `M` of `Ω` with connected stars and `h_K ≤ σ ρ_K` on each
cell.

Let `V` be the Lagrange space of degree `k` with zero boundary values, and let `w j`, `j < dim V`,
be discrete eigenfunctions for its Ritz values, orthonormal in `L²(Ω)`. Let `λ₀ ≤ λ₁ ≤ ⋯` be the
eigenvalues of the operator on `H¹₀(Ω)`, counted with multiplicity. Every eigenfunction `u` for `mu`
has a combination `v` of the `w j` with `j < dim V` and `λ_j = mu` such that
`‖u - v‖ ≤ C h^{s+1} ‖u‖` and `‖∇(u - v)‖ ≤ C h^s ‖u‖` in `L²(Ω)`. -/
theorem exists_ellipticEigenfunction_L2_rate [NeZero d] (hk : 1 ≤ k) (hsk : s ≤ k)
    (hval : P.inclusion = W1p0.valueL)
    (hform : ∀ u v, P.form u v = energyFormH1 A 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2))
    (hA : IsUniformlyEllipticAE volume (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hreg2 : HasAdjointH2Regularity volume Ω A Creg)
    (hreg : 1 < s → ∀ u ∈ P.formEigenspace mu, ∃ w : Wkp volume Ω 2 (s + 1),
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
  let ι := {x : SimplicialMesh d × (ℕ → W1p0 volume Ω 2) //
    IsLagrangeEigenbasisOnAdmissibleMesh P σ k x.1 x.2}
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
  · have hgrad := W1p.norm_gradient_le (u : W1p volume Ω 2)
    rw [Submodule.norm_coe] at hgrad
    refine (hgrad.trans hKu').trans
      (mul_le_mul_of_nonneg_right (le_trans ?_ (key s.le_succ)) (norm_nonneg _))
    exact le_add_of_nonneg_left zero_le_one

variable (σ) in
/-- **The `L²` rate for eigenfunctions of the Dirichlet Laplacian** (Boffi, Theorem 10.5). Let `Ω`
be a bounded open set of positive dimension on which Poisson's equation with zero boundary values
has `H²` regularity. Let `s ≤ k` and `1 ≤ k`, and if `s > 1` let every eigenfunction of the
Dirichlet Laplacian for the eigenvalue `mu` lie in `H^{s+1}(Ω)`; for `s ≤ 1` this follows from the
`H²` regularity. Then there is one constant `C` such that the following holds for every mesh `M` of
`Ω` with connected stars and `h_K ≤ σ ρ_K` on each cell.

Let `V` be the Lagrange space of degree `k` with zero boundary values, and let `w j`, `j < dim V`,
be discrete eigenfunctions for its Ritz values, orthonormal in `L²(Ω)`. Let `λ₀ ≤ λ₁ ≤ ⋯` be the
eigenvalues of the operator on `H¹₀(Ω)`, counted with multiplicity. Every eigenfunction `u` for `mu`
has a combination `v` of the `w j` with `j < dim V` and `λ_j = mu` such that
`‖u - v‖ ≤ C h^{s+1} ‖u‖` and `‖∇(u - v)‖ ≤ C h^s ‖u‖` in `L²(Ω)`. If `mu` has
multiplicity `m ≥ 1` and `l` is the least index with `λ_l = mu`, these are the `w j` with
`l ≤ j < l + m` and `j < dim V`. -/
theorem exists_dirichletEigenfunction_L2_rate [NeZero d]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hk : 1 ≤ k) (hsk : s ≤ k)
    (hreg2 : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    (hreg : 1 < s → ∀ u ∈ (dirichletLaplacianFormPair hΩ).formEigenspace mu,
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
    ((uniformlyEllipticOn_const_one_one _).isUniformlyEllipticAE
      Ω.isOpen.measurableSet.nullMeasurableSet) aestronglyMeasurable_const hreg2 hreg
  refine ⟨C, fun M hM hσ hstar w hwL hw heq ↦ hC M hM hσ hstar w hwL
    (by simpa only [dirichletLaplacianFormPair_inclusion, W1p0.valueL_apply] using hw)
    fun j hj v hv ↦ ?_⟩
  rw [dirichletLaplacianFormPair_form, dirichletLaplacianFormPair_inclusion, W1p0.valueL_apply,
    W1p0.valueL_apply, ← heq j hj v hv]
  exact dirichletFormH1L0_apply_eq_inner _ _

end TauCeti
