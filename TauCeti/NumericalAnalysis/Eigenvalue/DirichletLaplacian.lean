/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.LaplacePair
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SolutionMap
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.NormConvergence
import TauCeti.NumericalAnalysis.Eigenvalue.EigenvectorError
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.BoundaryValues
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.DirichletConvergence
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Gap
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Lagrange finite element approximation of the Dirichlet eigenvalues

Let `T n` be shape-regular simplicial meshes of a fixed open set `Ω ⊆ ℝᵈ`, `d ≥ 1`, with connected
stars and mesh sizes `h`. The Rayleigh–Ritz method in the conforming Lagrange spaces
of degree `k`, with zero boundary values, approximates the eigenvalues of the Dirichlet Laplacian on
`Ω`, listed with multiplicity as the min–max values `λ_l = P.rayleighMinMax ⊤ l` of the pair `P` of
the value map `H¹₀(Ω) → L²(Ω)` and the Dirichlet integral. This file proves the rates of convergence
when the eigenfunctions of one eigenvalue lie in `H^{s+1}(Ω)`, `s ≤ k`:

* if `h → 0`, the min–max value `λ_{l,h}` of the trial space satisfies `λ_{l,h} ≤ λ_l + C h^{2s}`
  for all fine meshes, twice the order of the best approximation of the eigenfunctions in the energy
  norm;
* every eigenfunction `u` is approximated by a combination `v` of the available discrete
  eigenfunctions at the positions of its eigenvalue with `‖∇(u - v)‖ ≤ C h^s ‖u‖`, in the norms of
  `L²(Ω)`. The constant `C` is the same for all meshes of `Ω` with a given shape bound and connected
  stars and for all choices of the discrete eigenfunctions. The mesh sizes need not tend to zero.

A trial space `V_h` has discrete eigenvalues and eigenfunctions only at the positions `l < dim V_h`.
For `l ≥ dim V_h` the min–max value `λ_{l,h}` is `0` by convention, and `v` is a combination of the
discrete eigenfunctions at the positions below `dim V_h` only. For `s = 0` both bounds hold, but
they do not give convergence.

Only the eigenfunctions of the eigenvalue under consideration need to be regular, not those of the
lower eigenvalues. The regularity is a hypothesis, since it depends on the boundary of `Ω`: at a
reentrant corner it can fail for `s = 1`.

The rates combine the abstract bounds of the eigenvalue and eigenvector errors by the directed gap
from the eigenspace to the trial space with the approximation of a finite-dimensional space of
regular functions by Lagrange elements (`TauCeti.exists_directedGap_lagrangeSubmoduleW1p0_le`). The
abstract bounds need norm convergence of the discrete solution operators, which follows from the
convergence of the Galerkin method for each right-hand side by compactness.

## Main results

* `TauCeti.PDE.IsDirichletLaplacePair.isGalerkinSolution`: the solution maps of the pair solve the
  Galerkin problems of Poisson's equation.
* `TauCeti.PDE.IsDirichletLaplacePair.tendsto_norm_solutionOperator_sub`: the discrete solution
  operators of the Lagrange method converge in the operator norm of `L²(Ω)`.
* `TauCeti.exists_dirichletEigenvalue_rate`: the rate `h^{2s}` for the eigenvalues.
* `TauCeti.exists_dirichletEigenfunction_H1_rate`: the rate `h^s` for the gradients of the
  eigenfunctions, uniformly in the mesh.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Theorems 10.3 and 10.4, p. 67.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Theorem 48.8, p. 339.
-/

public section

open Filter MeasureTheory Module Submodule TopologicalSpace
open scoped InnerProductSpace Topology

namespace TauCeti

open PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- A solution map `S` of the Dirichlet Laplace pair on a trial space `L` sends `f ∈ L²(Ω)` to the
Galerkin solution in `L` of `-Δu = f` with zero boundary values. -/
theorem PDE.IsDirichletLaplacePair.isGalerkinSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ ι)}
    {P : CompactFormPair ℝ (W1p0 μ Ω 2) (Lp ℝ 2 (μ.restrict (Ω : Set (EuclideanSpace ℝ ι))))}
    (hP : IsDirichletLaplacePair P) {L : Submodule ℝ (W1p0 μ Ω 2)}
    {S : Lp ℝ 2 (μ.restrict (Ω : Set (EuclideanSpace ℝ ι))) →L[ℝ] W1p0 μ Ω 2}
    (hS : P.IsSolutionMap L S) (f : Lp ℝ 2 (μ.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    IsGalerkinSolution (fun _ ↦ 1) 0 0 f L (S f) :=
  isGalerkinSolution_iff.2 ⟨hS.apply_mem f, fun v hv ↦ by
    rw [energyFormH1_one_zero_zero_eq_inner, ← hP.form_apply, hS.form_apply f hv,
      hP.inclusion_apply, dirichletForcing_apply]⟩

variable {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {P : CompactFormPair ℝ (W1p0 volume Ω 2)
    (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
  {T : ℕ → SimplicialMesh d} {σ : ℝ} {k s : ℕ}

/-- **Norm convergence of the discrete solution operators.** On shape-regular meshes of `Ω` with
mesh sizes tending to zero, the solution operators `L²(Ω) → L²(Ω)` of Poisson's equation in the
Lagrange spaces of positive degree with zero boundary values converge in operator norm to the
solution operator in `H¹₀(Ω)`. -/
theorem PDE.IsDirichletLaplacePair.tendsto_norm_solutionOperator_sub
    (hP : IsDirichletLaplacePair P) (hk : 0 < k) (hT : ∀ n, (T n).domainOpens = Ω)
    (hσ : IsShapeRegular T σ) (hh : Tendsto (fun n ↦ (T n).meshSize) atTop (𝓝 0))
    {S₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] W1p0 volume Ω 2}
    (hS₀ : P.IsSolutionMap ⊤ S₀)
    {S : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] W1p0 volume Ω 2}
    (hS : ∀ n, P.IsSolutionMap ((T n).lagrangeSubmoduleW1p0 k Ω 2) (S n)) :
    Tendsto (fun n ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S n‖) atTop (𝓝 0) := by
  obtain ⟨α, hα, hcoer⟩ := hP.exists_pos_mul_norm_sq_le_energy
  refine P.tendsto_norm_of_tendsto_apply (fun u ↦ le_trans (by positivity) (hcoer u)) _ hS₀ hS
    fun f ↦ (P.inclusion.continuous.tendsto _).comp ?_
  -- The gradients of the errors tend to zero, and they bound the errors by coercivity.
  have hgrad := tendsto_galerkin hk (uniformlyEllipticOn_const_one_one _)
    aestronglyMeasurable_const T hT hσ hh
    (isGalerkinSolution_top_iff.1 (hP.isGalerkinSolution hS₀ f))
    fun n ↦ hP.isGalerkinSolution (hS n) f
  refine tendsto_of_dist_pow_le_of_tendsto_zero (n := 2) (.of_forall fun n ↦ ?_)
    (by simpa using (hgrad.pow 2).div_const α)
  have h := hcoer (S₀ f - S n f)
  rw [hP.energy_eq, Submodule.coe_sub] at h
  rwa [dist_comm, dist_eq_norm, le_div_iff₀ hα, mul_comm, ← map_sub]

/-- The abstract error bounds apply to the Lagrange spaces: the pair is coercive and has solution
maps on `H¹₀(Ω)` and on the Lagrange spaces, whose solution operators converge in norm. -/
private theorem exists_solutionMap_lagrange (hP : IsDirichletLaplacePair P) (hk : 0 < k)
    (hT : ∀ n, (T n).domainOpens = Ω) (hσ : IsShapeRegular T σ)
    (hh : Tendsto (fun n ↦ (T n).meshSize) atTop (𝓝 0)) :
    ∃ α > 0, (∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) ∧ ∃ S₀, P.IsSolutionMap ⊤ S₀ ∧
      ∃ S : ℕ → _, (∀ n, P.IsSolutionMap ((T n).lagrangeSubmoduleW1p0 k Ω 2) (S n)) ∧
        Tendsto (fun n ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S n‖) atTop (𝓝 0) := by
  obtain ⟨α, hα, hcoer⟩ := hP.exists_pos_mul_norm_sq_le_energy
  obtain ⟨S₀, hS₀, -⟩ :=
    P.existsUnique_isSolutionMap hα (L := ⊤) (fun u _ ↦ hcoer u) isClosed_univ
  choose S hS _ using fun n ↦ P.existsUnique_isSolutionMap hα
    (L := (T n).lagrangeSubmoduleW1p0 k Ω 2) (fun u _ ↦ hcoer u)
    (Submodule.isClosed_of_finiteDimensional _)
  exact ⟨α, hα, hcoer, S₀, hS₀, S, hS, hP.tendsto_norm_solutionOperator_sub hk hT hσ hh hS₀ hS⟩

/-- **Eigenvalue rate for Lagrange elements.** Let `T n` be shape-regular meshes of `Ω` with
connected stars and mesh sizes tending to zero. If every eigenfunction of the `l`-th eigenvalue
`λ_l` of the Dirichlet Laplacian on `Ω`, counted from `0` with multiplicity, lies in `H^{s+1}(Ω)`,
and `s ≤ k`, then the `l`-th min–max value of the Lagrange space `V_n` of degree `k` with zero
boundary values is at most `λ_l + C h^{2s}` for all large `n`. This value is the `l`-th discrete
eigenvalue if `l < dim V_n`, and `0` by convention otherwise. For `s = 0` the bound does not give
convergence. -/
theorem exists_dirichletEigenvalue_rate (hsk : s ≤ k) (hP : IsDirichletLaplacePair P)
    (hT : ∀ n, (T n).domainOpens = Ω) (hσ : IsShapeRegular T σ)
    (hstar : ∀ n, (T n).HasConnectedStars)
    (hh : Tendsto (fun n ↦ (T n).meshSize) atTop (𝓝 0)) (l : ℕ)
    (hreg : ∀ u ∈ P.formEigenspace (P.rayleighMinMax ⊤ l), ∃ w : Wkp volume Ω 2 (s + 1),
      Wkp.firstOrder s w = (u : W1p volume Ω 2)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, P.rayleighMinMax ((T n).lagrangeSubmoduleW1p0 k Ω 2) l ≤
      P.rayleighMinMax ⊤ l + C * (T n).meshSize ^ (2 * s) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- At degree zero the trial space is trivial and its Ritz values are `0`.
    obtain rfl := Nat.le_zero.1 hsk
    refine ⟨-P.rayleighMinMax ⊤ l, .of_forall fun n ↦ ?_⟩
    rw [CompactFormPair.rayleighMinMax_eq_zero fun M hM ↦ ?_]
    · simp
    · rw [(T n).lagrangeSubmoduleW1p0_zero (hT n), le_bot_iff] at hM
      subst hM
      simp
  obtain ⟨α, hα, hcoer, S₀, hS₀, S, hS, hconv⟩ := exists_solutionMap_lagrange hP hk hT hσ hh
  obtain ⟨C, hC⟩ := P.rayleighMinMax_le_add_sq_directedGap hα hcoer _ hS₀ hS hconv l
  obtain ⟨B, -, hB⟩ :=
    exists_directedGap_lagrangeSubmoduleW1p0_le (by norm_num) hsk σ hreg
  have hcell (n i) : ((T n).cell i).cellDiam ≤ σ * ((T n).cell i).cellInball := by
    rw [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def]
    exact isShapeRegular_iff.1 hσ n i
  refine ⟨|C| * B ^ 2, hC.mono fun n hn ↦ hn.trans ?_⟩
  have hgap := pow_le_pow_left₀ (directedGap_nonneg _ _) (hB (T n) (hT n) (hcell n)
    (hstar n)) 2
  rw [mul_assoc, mul_comm 2 s, pow_mul, ← mul_pow]
  gcongr
  exact le_abs_self C

/-- The rate of `TauCeti.exists_dirichletEigenfunction_H1_rate` for all large `n`, along a sequence
of meshes whose sizes tend to zero. -/
private theorem exists_eventually_dirichletEigenfunction_H1_rate (hsk : s ≤ k)
    (hP : IsDirichletLaplacePair P) (hT : ∀ n, (T n).domainOpens = Ω) (hσ : IsShapeRegular T σ)
    (hstar : ∀ n, (T n).HasConnectedStars)
    (hh : Tendsto (fun n ↦ (T n).meshSize) atTop (𝓝 0)) {lam : ℝ}
    (hreg : ∀ u ∈ P.formEigenspace lam, ∃ w : Wkp volume Ω 2 (s + 1),
      Wkp.firstOrder s w = (u : W1p volume Ω 2))
    {w : ℕ → ℕ → W1p0 volume Ω 2}
    (hwL : ∀ n, ∀ j < finrank ℝ ((T n).lagrangeSubmoduleW1p0 k Ω 2),
      w n j ∈ (T n).lagrangeSubmoduleW1p0 k Ω 2)
    (hw : ∀ n, Orthonormal ℝ fun j : Fin (finrank ℝ ((T n).lagrangeSubmoduleW1p0 k Ω 2)) ↦
      W1p.value (w n j : W1p volume Ω 2))
    (heq : ∀ n, ∀ j < finrank ℝ ((T n).lagrangeSubmoduleW1p0 k Ω 2),
      ∀ v ∈ (T n).lagrangeSubmoduleW1p0 k Ω 2,
        ⟪W1p.gradient (w n j : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
          P.rayleighMinMax ((T n).lagrangeSubmoduleW1p0 k Ω 2) j *
            ⟪W1p.value (w n j : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ u ∈ P.formEigenspace lam,
      ∃ v ∈ span ℝ (w n '' {j | j < finrank ℝ ((T n).lagrangeSubmoduleW1p0 k Ω 2) ∧
          P.rayleighMinMax ⊤ j = lam}),
        ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ ≤
          C * (T n).meshSize ^ s * ‖W1p.value (u : W1p volume Ω 2)‖ := by
  obtain ⟨K, -, hKu⟩ := P.exists_norm_le_mul_norm_inclusion_of_mem_formEigenspace lam
  have hKu' (u) (hu : u ∈ P.formEigenspace lam) := hP.inclusion_apply u ▸ hKu lam le_rfl u hu
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl := Nat.le_zero.1 hsk
    refine ⟨K, .of_forall fun n u hu ↦ ⟨0, zero_mem _, ?_⟩⟩
    simpa using (W1p.norm_gradient_le _).trans (hKu' u hu)
  obtain ⟨α, hα, hcoer, S₀, hS₀, S, hS, hconv⟩ := exists_solutionMap_lagrange hP hk hT hσ hh
  obtain ⟨C, hC⟩ := P.exists_mem_span_norm_sub_le hα hcoer hS₀ hS hconv hwL
    (by simpa only [hP.inclusion_apply] using hw)
    (by simpa only [hP.inclusion_apply, hP.form_apply] using heq) lam
  obtain ⟨B, hB₀, hB⟩ :=
    exists_directedGap_lagrangeSubmoduleW1p0_le (by norm_num) hsk σ hreg
  have hcell (n i) : ((T n).cell i).cellDiam ≤ σ * ((T n).cell i).cellInball := by
    rw [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def]
    exact isShapeRegular_iff.1 hσ n i
  refine ⟨|C| * B * K, hC.mono fun n hn u hu ↦ ?_⟩
  obtain ⟨v, hv, huv⟩ := hn u hu
  refine ⟨v, hv, ?_⟩
  have hgap := hB (T n) (hT n) (hcell n) (hstar n)
  have hmesh := (T n).meshSize_nonneg
  calc ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖
      ≤ ‖u - v‖ := W1p.norm_gradient_le _
    _ ≤ C * directedGap (P.formEigenspace lam) ((T n).lagrangeSubmoduleW1p0 k Ω 2) * ‖u‖ := huv
    _ ≤ |C| * (B * (T n).meshSize ^ s) * (K * ‖W1p.value (u : W1p volume Ω 2)‖) := by
        gcongr
        · exact directedGap_nonneg _ _
        · exact le_abs_self C
        · exact hKu' u hu
    _ = _ := by ring

variable (σ) in
/-- **Eigenfunction rate in `H¹` for Lagrange elements.** If every eigenfunction of the Dirichlet
Laplacian on `Ω` for the eigenvalue `lam` lies in `H^{s+1}(Ω)`, and `s ≤ k`, then there is one
constant `C` such that the following holds for every mesh `M` of `Ω` with connected stars and
`h_K ≤ σ ρ_K` on each cell. Let `V` be the Lagrange space of degree `k` with zero boundary values,
and let `w j`, `j < dim V`, be discrete eigenfunctions for its Ritz values, orthonormal in `L²(Ω)`.
Every eigenfunction `u` for `lam` satisfies `‖∇(u - v)‖ ≤ C h^s ‖u‖` for some combination `v` of the
`w j` at the positions `j < dim V` of `lam` in the list of eigenvalues.

If `lam` is the `l`-th eigenvalue and has multiplicity `m`, starting at the position `l`, these are
the `w j` with `l ≤ j < l + m` and `j < dim V`; on a small trial space some or all of the cluster
may be missing. The mesh sizes need not tend to zero: on meshes whose size is bounded below, `v = 0`
satisfies the bound. For `s = 0` the bound does not give convergence. -/
theorem exists_dirichletEigenfunction_H1_rate (hsk : s ≤ k) (hP : IsDirichletLaplacePair P)
    {lam : ℝ} (hreg : ∀ u ∈ P.formEigenspace lam, ∃ w : Wkp volume Ω 2 (s + 1),
      Wkp.firstOrder s w = (u : W1p volume Ω 2)) :
    ∃ C : ℝ, ∀ M : SimplicialMesh d, M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ w : ℕ → W1p0 volume Ω 2,
        (∀ j < finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2), w j ∈ M.lagrangeSubmoduleW1p0 k Ω 2) →
        (Orthonormal ℝ fun j : Fin (finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2)) ↦
          W1p.value (w j : W1p volume Ω 2)) →
        (∀ j < finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2), ∀ v ∈ M.lagrangeSubmoduleW1p0 k Ω 2,
          ⟪W1p.gradient (w j : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
            P.rayleighMinMax (M.lagrangeSubmoduleW1p0 k Ω 2) j *
              ⟪W1p.value (w j : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) →
        ∀ u ∈ P.formEigenspace lam,
          ∃ v ∈ span ℝ (w '' {j | j < finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω 2) ∧
              P.rayleighMinMax ⊤ j = lam}),
            ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ ≤
              C * M.meshSize ^ s * ‖W1p.value (u : W1p volume Ω 2)‖ := by
  obtain ⟨K, -, hKu⟩ := P.exists_norm_le_mul_norm_inclusion_of_mem_formEigenspace lam
  -- Otherwise choose for each `j` a mesh `M j` and discrete eigenfunctions `w j` for which the
  -- constant `max j (K (j + 1)^s)` fails.
  by_contra! hcon
  choose M hM hσ hstar w hwL hw heq u hu hfail using
    fun j : ℕ ↦ hcon (max j (K * (j + 1) ^ s))
  -- Its size is less than `1 / (j + 1)`, because otherwise `v = 0` satisfies the bound.
  have hsize (j : ℕ) : (M j).meshSize < 1 / (j + 1) := by
    by_contra! hj
    refine (hfail j 0 (zero_mem _)).not_ge ?_
    have h₁ : 1 ≤ (j + 1 : ℝ) ^ s * (M j).meshSize ^ s := by
      rw [← mul_pow]
      exact one_le_pow₀ ((div_le_iff₀' (by positivity)).1 hj)
    have hK := hP.inclusion_apply (u j) ▸ hKu lam le_rfl (u j) (hu j)
    calc ‖W1p.gradient ((u j : W1p volume Ω 2) - ((0 : W1p0 volume Ω 2) : W1p volume Ω 2))‖
        ≤ K * ‖W1p.value (u j : W1p volume Ω 2)‖ := by
          simpa using (W1p.norm_gradient_le _).trans hK
      _ ≤ K * ‖W1p.value (u j : W1p volume Ω 2)‖ * ((j + 1 : ℝ) ^ s * (M j).meshSize ^ s) :=
          le_mul_of_one_le_right ((norm_nonneg _).trans hK) h₁
      _ = K * (j + 1) ^ s * (M j).meshSize ^ s * ‖W1p.value (u j : W1p volume Ω 2)‖ := by ring
      _ ≤ _ := by
          have := (M j).meshSize_nonneg
          gcongr
          exact le_max_right _ _
  -- So these mesh sizes tend to zero, and the rate holds along them with a fixed constant.
  obtain ⟨C, hC⟩ := exists_eventually_dirichletEigenfunction_H1_rate hsk hP hM
    (isShapeRegular_iff.2 fun j i ↦ by
      rw [← Affine.Simplex.cellDiam_def, ← Affine.Simplex.cellInball_def]
      exact hσ j i)
    hstar
    (squeeze_zero (fun j ↦ (M j).meshSize_nonneg) (fun j ↦ (hsize j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat) hreg hwL hw heq
  obtain ⟨j, hj, hCj⟩ := (hC.and (eventually_ge_atTop ⌈C⌉₊)).exists
  obtain ⟨v, hv, huv⟩ := hj (u j) (hu j)
  refine (hfail j v hv).not_ge (huv.trans ?_)
  have := (M j).meshSize_nonneg
  gcongr
  exact (Nat.ceil_le.1 hCj).trans (le_max_left _ _)

end TauCeti
