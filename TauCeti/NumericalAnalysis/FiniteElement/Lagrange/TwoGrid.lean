/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.SubspaceHierarchy
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.NodalBasis
public import TauCeti.NumericalAnalysis.Parabolic.RitzError
import TauCeti.Analysis.Matrix.IterativeMethods.ApproximationProperty
import TauCeti.Analysis.Matrix.IterativeMethods.TwoGrid.Richardson
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.InverseEstimate
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ZeroBoundaryApproximation

/-!
# Two-grid convergence for Lagrange finite elements

Let `T 0, T 1, …` be nested shape-regular simplicial meshes of a Lipschitz domain `Ω ⊆ ℝᵈ`,
`1 ≤ d ≤ 3`, with mesh sizes `h_ℓ`, and assume that the Dirichlet problem for `-Δ` on `Ω` is `H²`
regular. The Lagrange finite element spaces of degree `k ≥ 1` in `H¹₀(Ω)`, with the inclusions as
prolongations and their transposes as restrictions, form a multigrid hierarchy for the stiffness
matrices `A_ℓ`. This file proves that the two-grid method with Richardson smoothing converges in
the energy norm at a rate that does not depend on the level:

`‖M^TG(ν, 0)‖_A ≤ C / √(2ν + 1)` and `‖M^TG(ν₁, ν₂)‖_A ≤ C / √((2ν₁ + 1)(2ν₂ + 1))`.

The two ingredients are the spectral bound `‖A_ℓ‖ ≤ C h_ℓ⁻²`, from the inverse estimate, and the
approximation property `‖A_{ℓ+1}⁻¹ - p A_ℓ⁻¹ r‖ ≤ C h_ℓ²`, from Aubin–Nitsche duality.

The matrices depend on the bases of the finite element spaces. The estimates hold for all bases,
with constants that measure their `L²` stability: `‖∑ xᵢ bᵢ‖ ≤ c ‖x‖` for the spectral bound and
`‖x‖ ≤ c ‖∑ xᵢ bᵢ‖` for the approximation property. The powers of `h_ℓ` above are those for bases
that are orthonormal in `L²`, or for a mesh-dependent inner product equivalent to it. For the nodal
basis on quasi-uniform meshes the constants are proportional to `h_ℓ ^ (d / 2)` and
`h_ℓ ^ (-d / 2)`, so the spectral bound is `‖A_ℓ‖ ≤ C h_ℓ ^ (d - 2)`, and the two-grid rate is again
independent of the level.

## Main definitions

* `TauCeti.lagrangeHierarchy`: the multigrid hierarchy of the finite element spaces.

## Main results

* `TauCeti.exists_l2_opNorm_lagrangeHierarchy_A_le`,
  `TauCeti.exists_l2_opNorm_lagrangeHierarchy_lagrangeNodalBasis_A_le`: the spectral bound, for a
  general basis and for the nodal basis.
* `TauCeti.exists_norm_value_le_mul_meshSize_mul_norm_gradient`: the duality estimate for functions
  orthogonal to the finite element space.
* `TauCeti.exists_approximationProperty_lagrangeHierarchy`: the approximation property.
* `TauCeti.exists_energyOpNorm_twoGridMatrix_lagrangeHierarchy_le`,
  `TauCeti.exists_energyOpNorm_twoGridMatrix_lagrangeNodalBasis_le`: two-grid convergence, for a
  general basis and for the nodal basis.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 6.2.7, p. 157, Lemma 6.2.8, p. 158, Lemma 6.4.3 and Corollary 6.4.4, p. 162,
  and Theorem 6.5.8, p. 164.
* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Applied
  Mathematical Sciences 95, Springer, 2016, Theorem 11.47, p. 306.
-/

public section

open MeasureTheory Module TopologicalSpace TauCeti.PDE Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace TauCeti

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {k : ℕ}

/-! ### The hierarchy -/

section Hierarchy

variable {T : ℕ → SimplicialMesh d} {size : ℕ → ℕ}

/-- The multigrid hierarchy of the Lagrange finite element spaces of degree `k` in `H¹₀(Ω)` on
nested meshes `T 0, T 1, …`, for the Dirichlet form. In the basis `b ℓ` of the space on `T ℓ`, the
level matrix is the stiffness matrix `(∫ ∇bᵢ · ∇bⱼ)ᵢⱼ`, the prolongation is the matrix of the
inclusion, the restriction is its transpose, and the smoother is Richardson's iteration with
damping `(Λ ℓ)⁻¹`. -/
noncomputable abbrev lagrangeHierarchy (hT : ∀ ℓ, (T (ℓ + 1)).IsRefinement (T ℓ))
    (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2)) (Λ : ℕ → ℝ) :
    LevelHierarchy ℝ :=
  .ofSubmodules (dirichletFormH1L0 Ω).toLinearMap₁₂ (fun ℓ ↦ (hT ℓ).lagrangeSubmoduleW1p0_le) b
    fun ℓ ↦ (Λ ℓ)⁻¹ • 1

variable (hT : ∀ ℓ, (T (ℓ + 1)).IsRefinement (T ℓ))
  (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2)) (Λ : ℕ → ℝ) (ℓ : ℕ)

/-- The entries of the level matrix are the entries `∫ ∇bᵢ · ∇bⱼ` of the stiffness matrix. -/
theorem lagrangeHierarchy_A_apply (i j : Fin (size ℓ)) :
    (lagrangeHierarchy hT b Λ).A ℓ i j =
      dirichletFormH1L0 Ω (b ℓ i : W1p0 volume Ω 2) (b ℓ j : W1p0 volume Ω 2) :=
  LevelHierarchy.ofSubmodules_A_apply ..

private theorem isSymm_dirichletFormH1L0 :
    LinearMap.BilinForm.IsSymm (dirichletFormH1L0 Ω).toLinearMap₁₂ :=
  ⟨fun u v ↦ dirichletFormH1L0_comm u v⟩

/-- Two successive levels of the finite element hierarchy are in the Galerkin setting, in dimension
at least one. -/
theorem isGalerkinLevel_lagrangeHierarchy [NeZero d] :
    (lagrangeHierarchy hT b Λ).IsGalerkinLevel ℓ :=
  LevelHierarchy.isGalerkinLevel_ofSubmodules _ b _ isSymm_dirichletFormH1L0
    fun _ _ hv ↦ dirichletFormH1L0_self_pos hv

/-- The energy norm of a coordinate vector `x` is the `L²` norm of the gradient of the finite
element function `∑ xᵢ bᵢ`. -/
theorem energyNorm_lagrangeHierarchy_A (x : Fin (size ℓ) → ℝ) :
    energyNorm ((lagrangeHierarchy hT b Λ).A ℓ) x =
      ‖W1p.gradient (((b ℓ).equivFun.symm x : W1p0 volume Ω 2) : W1p volume Ω 2)‖ := by
  rw [LevelHierarchy.energyNorm_ofSubmodules_A, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    dirichletFormH1L0_self, Real.sqrt_sq (norm_nonneg _)]

end Hierarchy

variable [NeZero d]

/-! ### The spectral bound -/

/-- **The spectral bound of the stiffness matrices** (Brenner–Scott, Lemma 6.2.8). On shape-regular
and quasi-uniform families of nested meshes there is `C ≥ 0`, independent of the family and of the
level `ℓ`, such that a basis of the finite element space on `T ℓ` with `‖∑ xᵢ bᵢ‖_{L²} ≤ c ‖x‖` has
a stiffness matrix with `‖A_ℓ‖ ≤ (C c h_ℓ⁻¹)²`, where `h_ℓ` is the mesh size. For bases that are
orthonormal in `L²` this is `λ_max(A_ℓ) ≤ C² h_ℓ⁻²`. -/
theorem exists_l2_opNorm_lagrangeHierarchy_A_le (σ τ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ → SimplicialMesh d, IsShapeRegular T σ → IsQuasiUniform T τ →
      ∀ (hT : ∀ ℓ, (T (ℓ + 1)).IsRefinement (T ℓ)) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
        {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2))
        (Λ : ℕ → ℝ) (ℓ : ℕ), (T ℓ).domainOpens = Ω → ∀ {c : ℝ},
        (∀ x, ‖W1p.value (((b ℓ).equivFun.symm x : W1p0 volume Ω 2) : W1p volume Ω 2)‖ ≤
          c * ‖WithLp.toLp 2 x‖) →
        ‖(lagrangeHierarchy hT b Λ).A ℓ‖ ≤ (C * (c * (T ℓ).meshSize⁻¹)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_global_inverse_estimate (d := d) (p := 2) σ τ k
  refine ⟨C, hC, fun T hσ hτ hT Ω size b Λ ℓ hΩ c hb ↦ ?_⟩
  subst hΩ
  refine (LevelHierarchy.l2_opNorm_ofSubmodules_A_le _ b _
    ((W1p.value (mu := volume) (Omega := (T ℓ).domainOpens) (p := 2)).toLinearMap ∘ₗ
      (W1p0 volume (T ℓ).domainOpens 2).subtype)
    (δ := C * (T ℓ).meshSize⁻¹) isSymm_dirichletFormH1L0
    (fun v _ ↦ dirichletFormH1L0_self_nonneg v) (fun v hv ↦ ?_) hb).trans_eq (by ring)
  rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, dirichletFormH1L0_self,
    Real.sqrt_sq (norm_nonneg _)]
  exact h T hσ hτ ℓ _ ((T ℓ).mem_lagrangeSubmoduleW1p0_iff.1 hv)

/-! ### The approximation property -/

/-- **Duality estimate for the zero-boundary Lagrange space.** Let `0 < d ≤ 3` and `k ≥ 1`. For all
real `σ` and `Creg` there is `C ≥ 0` such that for every mesh whose cells satisfy `h_K ≤ σ ρ_K`,
whose open domain `Ω` is a Lipschitz domain, and on which the Dirichlet problem for `-Δ` is `H²`
regular with constant `Creg`, every `e ∈ H¹₀(Ω)` with `∫ ∇v · ∇e = 0` for all Lagrange finite
element functions `v ∈ H¹₀(Ω)` of degree `k` satisfies `‖e‖_{L²} ≤ C h ‖∇e‖_{L²}`, where `h` is the
mesh size. -/
theorem exists_norm_value_le_mul_meshSize_mul_norm_gradient (hd : d ≤ 3) (σ Creg : ℝ)
    (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
      (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain E →
      HasAdjointH2Regularity volume M.domainOpens
        (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ e : W1p0 volume M.domainOpens 2,
        (∀ v ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2,
          dirichletFormH1L0 M.domainOpens v e = 0) →
        ‖W1p.value (e : W1p volume M.domainOpens 2)‖ ≤
          C * M.meshSize * ‖W1p.gradient (e : W1p volume M.domainOpens 2)‖ := by
  obtain ⟨C, hC, h⟩ := exists_mem_lagrangeSubmoduleW1p0_norm_gradient_sub_le (d := d) (p := 2)
    ENNReal.ofNat_ne_top (by norm_num; exact_mod_cast hd.trans_lt (by norm_num)) σ hk
  refine ⟨C * max Creg 0, by positivity, fun M hM E _ _ hΩ hreg e he ↦ ?_⟩
  refine ((hreg.mono (le_max_left Creg 0)).norm_value_le
    (Vh := M.lagrangeSubmoduleW1p0 k M.domainOpens 2) zero_le_one
    (memLp_energyIntegrand_const_zero_zero 1) (fun x hx ↦
      (uniformlyEllipticOn_const_one_one _).upper_bound hx)
    (fun v hv ↦ ?_) (mul_nonneg hC M.meshSize_nonneg) (h M hM hΩ)).trans_eq (by ring)
  rw [← dirichletFormH1L0_apply, dirichletFormH1L0_comm, he v hv]

/-- **The approximation property** (Brenner–Scott, Lemma 6.4.3 and Corollary 6.4.4). Let
`0 < d ≤ 3` and `k ≥ 1`. On shape-regular families of nested meshes of a Lipschitz domain `Ω` on
which the Dirichlet problem for `-Δ` is `H²` regular with constant `Creg`, there is `C ≥ 0`,
depending only on `d`, `k`, `Creg` and the shape constant, such that for every level `ℓ` and every
basis of the fine space with `‖x‖ ≤ c ‖∑ xᵢ bᵢ‖_{L²}`,

* `‖A⁻¹ - p A_c⁻¹ r‖ ≤ (C c h_ℓ)²`, and
* the coarse-grid correction, the complement of the energy projection onto the coarse space,
  satisfies `‖(I - p A_c⁻¹ r A) x‖_A ≤ C c h_ℓ ‖A x‖`,

where `A` is the stiffness matrix at level `ℓ + 1`, `A_c` the one at level `ℓ`, and `h_ℓ` is the
coarse mesh size. -/
theorem exists_approximationProperty_lagrangeHierarchy (hd : d ≤ 3) (σ Creg : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ → SimplicialMesh d, IsShapeRegular T σ →
      ∀ (hT : ∀ ℓ, (T (ℓ + 1)).IsRefinement (T ℓ)) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
        {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
        (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain E →
        HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2))
        (Λ : ℕ → ℝ) (ℓ : ℕ), (T ℓ).domainOpens = Ω → ∀ {c : ℝ},
        (∀ x, ‖WithLp.toLp 2 x‖ ≤
          c * ‖W1p.value (((b (ℓ + 1)).equivFun.symm x : W1p0 volume Ω 2) : W1p volume Ω 2)‖) →
        let H := lagrangeHierarchy hT b Λ
        ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ (C * (c * (T ℓ).meshSize)) ^ 2 ∧
          ∀ x, energyNorm (H.A (ℓ + 1)) (H.coarseCorrection ℓ *ᵥ x) ≤
            C * (c * (T ℓ).meshSize) * ‖WithLp.toLp 2 (H.A (ℓ + 1) *ᵥ x)‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_value_le_mul_meshSize_mul_norm_gradient hd σ Creg hk
  refine ⟨C, hC, fun T hσ hT Ω E _ _ hLip hreg size b Λ ℓ hΩ c hb ↦ ?_⟩
  subst hΩ
  intro H
  have hG : H.IsGalerkinLevel ℓ := isGalerkinLevel_lagrangeHierarchy hT b Λ ℓ
  have hdual (y) (hy : (H.prol ℓ)ᴴ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0) :
      ‖WithLp.toLp 2 y‖ ≤ C * (c * (T ℓ).meshSize) * energyNorm (H.A (ℓ + 1)) y := by
    refine (LevelHierarchy.norm_le_mul_energyNorm_ofSubmodules_A _ b _
      ((W1p.value (mu := volume) (Omega := (T ℓ).domainOpens) (p := 2)).toLinearMap ∘ₗ
      (W1p0 volume (T ℓ).domainOpens 2).subtype)
      (δ := C * (T ℓ).meshSize) (fun e _ he ↦ ?_) hb y hy).trans_eq (by ring)
    rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, dirichletFormH1L0_self,
      Real.sqrt_sq (norm_nonneg _)]
    exact h (T ℓ) (fun i ↦ by
      simpa only [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def] using
        isShapeRegular_iff.1 hσ ℓ i) hLip hreg e he
  refine ⟨hG.l2_opNorm_inv_sub_coarse_le hdual, fun x ↦ ?_⟩
  rcases le_total 0 c with hc | hc
  · exact hG.energyNorm_coarseCorrection_mulVec_le
      (mul_nonneg hC (mul_nonneg hc (T ℓ).meshSize_nonneg)) hdual x
  · -- For `c ≤ 0` the hypothesis on the basis forces `x = 0`.
    have h0 : x = 0 := by
      simpa using (hb x).trans (mul_nonpos_of_nonpos_of_nonneg hc (norm_nonneg _))
    simp [h0]

/-! ### Two-grid convergence -/

/-- The convergence rates of the abstract two-grid theorem in terms of the number of smoothing
steps, from `η₀(ν) ≤ 1 / (ν + 1)`. -/
private theorem richardson_rate_le {C_A : ℝ} (hC : 0 ≤ C_A) (ν₁ ν₂ : ℕ) :
    C_A * √(richardsonEta (2 * ν₁) * richardsonEta (2 * ν₂)) ≤
        max C_A √C_A / √((2 * ν₁ + 1) * (2 * ν₂ + 1)) ∧
      √(C_A * richardsonEta (2 * ν₁)) ≤ max C_A √C_A / √(2 * ν₁ + 1) := by
  have hη (ν : ℕ) : richardsonEta (2 * ν) ≤ (2 * (ν : ℝ) + 1)⁻¹ := by
    simpa using richardsonEta_le_inv (2 * ν)
  constructor
  · rw [div_eq_mul_inv, ← Real.sqrt_inv, mul_inv]
    gcongr
    · exact le_max_left _ _
    · exact (richardsonEta_pos _).le
    · exact hη ν₁
    · exact hη ν₂
  · rw [Real.sqrt_mul hC, div_eq_mul_inv, ← Real.sqrt_inv]
    gcongr
    · exact le_max_right _ _
    · exact hη ν₁

/-- **Two-grid convergence for Lagrange finite elements** (Brenner–Scott, Theorem 6.5.8). Let
`0 < d ≤ 3` and `k ≥ 1`. For all real `σ`, `Creg`, `ρ`, `κ` there is `C ≥ 0` such that the following
holds for every shape-regular family of nested meshes with shape constant `σ`, of a Lipschitz domain
`Ω` on which the Dirichlet problem for `-Δ` is `H²` regular with constant `Creg`, and at every level
`ℓ` with `h_ℓ ≤ ρ h_{ℓ+1}`. If the fine basis satisfies `‖x‖ ≤ c ‖∑ xᵢ bᵢ‖_{L²}`, and the damping
satisfies `‖A_{ℓ+1}‖ ≤ Λ_{ℓ+1}` and `Λ_{ℓ+1} (c h_{ℓ+1})² ≤ κ`, then the two-grid matrix with `ν₁`
pre- and `ν₂` post-smoothing steps has energy norm at most `C / √((2ν₁ + 1)(2ν₂ + 1))`, and without
post-smoothing at most `C / √(2ν₁ + 1)`. -/
theorem exists_energyOpNorm_twoGridMatrix_lagrangeHierarchy_le (hd : d ≤ 3) (σ Creg ρ κ : ℝ)
    (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ → SimplicialMesh d, IsShapeRegular T σ →
      ∀ (hT : ∀ ℓ, (T (ℓ + 1)).IsRefinement (T ℓ)) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
        {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
        (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain E →
        HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2))
        (Λ : ℕ → ℝ) (ℓ : ℕ), (T ℓ).domainOpens = Ω →
        (T ℓ).meshSize ≤ ρ * (T (ℓ + 1)).meshSize → ∀ {c : ℝ},
        (∀ x, ‖WithLp.toLp 2 x‖ ≤
          c * ‖W1p.value (((b (ℓ + 1)).equivFun.symm x : W1p0 volume Ω 2) : W1p volume Ω 2)‖) →
        let H := lagrangeHierarchy hT b Λ
        ‖H.A (ℓ + 1)‖ ≤ Λ (ℓ + 1) → Λ (ℓ + 1) * (c * (T (ℓ + 1)).meshSize) ^ 2 ≤ κ →
        ∀ ν₁ ν₂ : ℕ,
          energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ ν₂ ℓ) ≤
              C / √((2 * ν₁ + 1) * (2 * ν₂ + 1)) ∧
            energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ 0 ℓ) ≤ C / √(2 * ν₁ + 1) := by
  obtain ⟨C, _, h⟩ := exists_approximationProperty_lagrangeHierarchy hd σ Creg hk
  set C_A := (C * ρ) ^ 2 * |κ|
  have hC_A : 0 ≤ C_A := by positivity
  refine ⟨max C_A √C_A, hC_A.trans (le_max_left _ _),
    fun T hσ hT Ω E _ _ hLip hreg size b Λ ℓ hΩ hρ c hb ↦ ?_⟩
  intro H hΛ hκ ν₁ ν₂
  have hΛ0 : 0 ≤ Λ (ℓ + 1) := (norm_nonneg _).trans hΛ
  have hh := (T ℓ).meshSize_nonneg
  -- The approximation property, with the coarse mesh size bounded by the fine one.
  have happrox : Λ (ℓ + 1) * ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ C_A :=
    calc _ ≤ Λ (ℓ + 1) * (C * (c * (T ℓ).meshSize)) ^ 2 :=
          mul_le_mul_of_nonneg_left (h T hσ hT hLip hreg b Λ ℓ hΩ hb).1 hΛ0
      _ = Λ (ℓ + 1) * ((C * c) ^ 2 * (T ℓ).meshSize ^ 2) := by ring
      _ ≤ Λ (ℓ + 1) * ((C * c) ^ 2 * (ρ * (T (ℓ + 1)).meshSize) ^ 2) := by gcongr
      _ = (C * ρ) ^ 2 * (Λ (ℓ + 1) * (c * (T (ℓ + 1)).meshSize) ^ 2) := by ring
      _ ≤ C_A := mul_le_mul_of_nonneg_left (hκ.trans (le_abs_self κ)) (sq_nonneg _)
  have hmain := H.energyOpNorm_twoGridMatrix_le_richardson
    (isGalerkinLevel_lagrangeHierarchy hT b Λ ℓ) hΛ rfl happrox ν₁ ν₂
  have hrate := richardson_rate_le hC_A ν₁ ν₂
  exact ⟨hmain.1.trans hrate.1, hmain.2.trans hrate.2⟩

/-! ### The nodal basis -/

/-- **The spectral bound of the stiffness matrices in the nodal basis.** For all real `σ`, `τ` and
`k ≥ 1` there is `C ≥ 0` such that for every shape-regular and quasi-uniform family of nested meshes
with these parameters, the stiffness matrix of the zero-boundary Lagrange space of degree `k` in the
nodal basis satisfies `‖A_ℓ‖ ≤ C h_ℓ ^ d / h_ℓ ^ 2` at every level `ℓ`. -/
theorem exists_l2_opNorm_lagrangeHierarchy_lagrangeNodalBasis_A_le (σ τ : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ → SimplicialMesh d, IsShapeRegular T σ → IsQuasiUniform T τ →
      ∀ (hT : ∀ ℓ, (T (ℓ + 1)).IsRefinement (T ℓ)) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
        (hΩ : ∀ ℓ, (T ℓ).domainOpens = Ω) (Λ : ℕ → ℝ) (ℓ : ℕ),
        ‖(lagrangeHierarchy hT
            (fun ℓ ↦ (T ℓ).lagrangeNodalBasis (hΩ ℓ) hk ENNReal.ofNat_ne_top) Λ).A ℓ‖ ≤
          C * ((T ℓ).meshSize ^ d / (T ℓ).meshSize ^ 2) := by
  obtain ⟨C₁, _, h₁⟩ := exists_l2_opNorm_lagrangeHierarchy_A_le (d := d) σ τ k
  obtain ⟨C₂, _, h₂⟩ := exists_lagrangeNodalBasis_stable (d := d) σ τ hk
  refine ⟨(C₁ * C₂) ^ 2, by positivity, fun T hσ hτ hT Ω hΩ Λ ℓ ↦ ?_⟩
  have hh := (T ℓ).meshSize_nonneg
  have h := h₁ T hσ hτ hT (fun ℓ ↦ (T ℓ).lagrangeNodalBasis (hΩ ℓ) hk ENNReal.ofNat_ne_top) Λ ℓ
    (hΩ ℓ) (c := C₂ * √((T ℓ).meshSize ^ d))
    fun x ↦ (h₂ (T ℓ) (fun i ↦ ?_) (fun i ↦ ?_) (hΩ ℓ) x).1
  · refine h.trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow]
    ring
  · simpa only [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def] using
      isShapeRegular_iff.1 hσ ℓ i
  · simpa only [Affine.Simplex.cellDiam_def] using isQuasiUniform_iff.1 hτ ℓ i

omit [NeZero d] in
/-- The damping bound of the nodal basis in the normalization of the general two-grid theorem: the
powers of the mesh size cancel. -/
private theorem nodal_damping_le {κ Λ C m : ℝ} (hm : 0 ≤ m) (hΛ : Λ ≤ κ * (m ^ d / m ^ 2)) :
    Λ * (C * (√(m ^ d))⁻¹ * m) ^ 2 ≤ |κ| * C ^ 2 := by
  rcases hm.eq_or_lt with rfl | hpos
  · rw [mul_zero, zero_pow two_ne_zero, mul_zero]
    positivity
  · calc Λ * (C * (√(m ^ d))⁻¹ * m) ^ 2
        ≤ |κ| * (m ^ d / m ^ 2) * (C * (√(m ^ d))⁻¹ * m) ^ 2 := by
          gcongr
          exact hΛ.trans (mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity))
      _ = |κ| * C ^ 2 := by
          rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
          field_simp

/-- **Two-grid convergence for Lagrange finite elements in the nodal basis.** Let `0 < d ≤ 3` and
`k ≥ 1`. For all real `σ`, `τ`, `Creg`, `ρ`, `κ` there is `C ≥ 0` such that the following holds for
every shape-regular and quasi-uniform family of nested meshes with parameters `σ` and `τ`, of a
Lipschitz domain `Ω` on which the Dirichlet problem for `-Δ` is `H²` regular with constant `Creg`,
and at every level `ℓ` with `h_ℓ ≤ ρ h_{ℓ+1}`. If the damping of Richardson's iteration for the
stiffness matrix in the nodal basis satisfies `‖A_{ℓ+1}‖ ≤ Λ_{ℓ+1} ≤ κ h_{ℓ+1} ^ d / h_{ℓ+1} ^ 2`,
then the two-grid matrix with `ν₁` pre- and `ν₂` post-smoothing steps has energy norm at most
`C / √((2ν₁ + 1)(2ν₂ + 1))`, and without post-smoothing at most `C / √(2ν₁ + 1)`. By
`TauCeti.exists_l2_opNorm_lagrangeHierarchy_lagrangeNodalBasis_A_le`, such a damping exists for some
`κ` that depends only on `d`, `k`, `σ` and `τ`. -/
theorem exists_energyOpNorm_twoGridMatrix_lagrangeNodalBasis_le (hd : d ≤ 3) (σ τ Creg ρ κ : ℝ)
    (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ → SimplicialMesh d, IsShapeRegular T σ → IsQuasiUniform T τ →
      ∀ (hT : ∀ ℓ, (T (ℓ + 1)).IsRefinement (T ℓ)) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
        (hΩ : ∀ ℓ, (T ℓ).domainOpens = Ω)
        {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
        (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain E →
        HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ (Λ : ℕ → ℝ) (ℓ : ℕ), (T ℓ).meshSize ≤ ρ * (T (ℓ + 1)).meshSize →
        let H := lagrangeHierarchy hT
          (fun ℓ ↦ (T ℓ).lagrangeNodalBasis (hΩ ℓ) hk ENNReal.ofNat_ne_top) Λ
        ‖H.A (ℓ + 1)‖ ≤ Λ (ℓ + 1) →
        Λ (ℓ + 1) ≤ κ * ((T (ℓ + 1)).meshSize ^ d / (T (ℓ + 1)).meshSize ^ 2) →
        ∀ ν₁ ν₂ : ℕ,
          energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ ν₂ ℓ) ≤
              C / √((2 * ν₁ + 1) * (2 * ν₂ + 1)) ∧
            energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ 0 ℓ) ≤ C / √(2 * ν₁ + 1) := by
  obtain ⟨C₂, _, h₂⟩ := exists_lagrangeNodalBasis_stable (d := d) σ τ hk
  obtain ⟨C, hC, h⟩ := exists_energyOpNorm_twoGridMatrix_lagrangeHierarchy_le hd σ Creg ρ
    (|κ| * C₂ ^ 2) hk
  refine ⟨C, hC, fun T hσ hτ hT Ω hΩ E _ _ hLip hreg Λ ℓ hρ ↦ ?_⟩
  intro H hΛ hκ
  set m := (T (ℓ + 1)).meshSize
  have hm : 0 ≤ m := (T (ℓ + 1)).meshSize_nonneg
  refine h T hσ hT hLip hreg _ Λ ℓ (hΩ ℓ) hρ (c := C₂ * (√(m ^ d))⁻¹)
    (fun x ↦ (h₂ (T (ℓ + 1)) (fun i ↦ ?_) (fun i ↦ ?_) (hΩ (ℓ + 1)) x).2) hΛ
    (nodal_damping_le hm hκ)
  · simpa only [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def] using
      isShapeRegular_iff.1 hσ (ℓ + 1) i
  · simpa only [Affine.Simplex.cellDiam_def] using isQuasiUniform_iff.1 hτ (ℓ + 1) i

end TauCeti
