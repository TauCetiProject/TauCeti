/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.Multigrid
public import TauCeti.Analysis.Matrix.IterativeMethods.SubspaceHierarchy
public import TauCeti.Analysis.PDE.DirichletProblem.LaplacianForm
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
import TauCeti.Analysis.Matrix.IterativeMethods.TwoGrid.ApproximationProperty
import TauCeti.Analysis.Matrix.IterativeMethods.TwoGrid.Richardson
import TauCeti.Analysis.Matrix.IterativeMethods.VCycle
import TauCeti.Analysis.Matrix.IterativeMethods.WCycle.Energy
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Duality
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.InverseEstimate

/-!
# Multigrid convergence for Lagrange finite elements

Let `T 0, T 1, …` be shape-regular simplicial meshes with connected stars whose open mesh domains
are all equal to one open set `Ω ⊆ ℝᵈ`, `d ≥ 1`. Let `h_ℓ` be the mesh sizes, and assume that the
Lagrange spaces `V_ℓ ⊆ H¹₀(Ω)` of degree `k` are nested, as they are when `T (ℓ + 1)` refines `T ℓ`.
Assume that the Dirichlet problem for `-Δ` on `Ω` is `H²` regular. The spaces `V_ℓ`, with the
inclusions as prolongations and their transposes as restrictions, form a multigrid hierarchy for the
stiffness matrices `A_ℓ`.

The matrices depend on the bases of the spaces `V_ℓ`, which are arbitrary here. Let `c_ℓ` be a
stability constant of the basis of `V_ℓ`, that is, `‖y‖ ≤ c_ℓ ‖∑ yᵢ bᵢ‖_{L²}`; for a basis that is
orthonormal in `L²`, `c_ℓ = 1`. This bound is needed only for the coordinates `y` of functions whose
energy product with every function in `V_{ℓ-1}` is zero, that is, for `r A_ℓ y = 0`. The smoother
is Richardson's iteration `N_ℓ = Λ_ℓ⁻¹ I` with `‖A_ℓ‖ ≤ Λ_ℓ` and `Λ_ℓ (c_ℓ h_ℓ)² ≤ κ` at every fine
level, and the ratios `h_ℓ / h_{ℓ+1}` are assumed bounded. An upper bound on `Λ_ℓ` is needed: if
`‖A_ℓ‖ / Λ_ℓ → 0`, the smoothers `I - Λ_ℓ⁻¹ A_ℓ` tend to the identity.

This file proves that the two-grid method, the W-cycle and the symmetric V-cycle converge in the
energy norm, with rates that do not depend on the level:

* `‖M^TG(ν₁, ν₂)‖_A ≤ C / √((2ν₁ + 1)(2ν₂ + 1))` and `‖M^TG(ν, 0)‖_A ≤ √C / √(2ν + 1)`;
* the cycle with `γ ≥ 2` coarse cycles contracts by a prescribed `0 < ζ < 1` after sufficiently many
  smoothing steps;
* the symmetric V-cycle with `m` pre- and `m` post-smoothing steps has energy norm at most
  `C / (C + 2m)` for every `m`, which is less than `1` for `m ≥ 1`.

The main ingredient is the approximation property `‖A_{ℓ+1}⁻¹ - p A_ℓ⁻¹ r‖ ≤ (C c_{ℓ+1} h_ℓ)²`,
which follows from Aubin–Nitsche duality
(`TauCeti.exists_norm_value_le_mul_meshSize_of_orthogonal`) and the stability of the basis.

The damping is admissible for the natural choice `Λ_ℓ = (C c'_ℓ / h_ℓ)²` on quasi-uniform meshes:
if `‖∑ yᵢ bᵢ‖_{L²} ≤ c'_ℓ ‖y‖`, the global inverse estimate gives the spectral bound
`‖A_ℓ‖ ≤ (C c'_ℓ / h_ℓ)²` of the stiffness matrices, and then `Λ_ℓ (c_ℓ h_ℓ)² ≤ (C c_ℓ c'_ℓ)²`. This
is bounded by a level-independent `κ` when the products `c_ℓ c'_ℓ` of the two stability constants
are bounded, for instance for uniformly `L²`-stable bases.

## Main definitions

* `TauCeti.lagrangeHierarchy`: the multigrid hierarchy of the finite element spaces.

## Main results

* `TauCeti.isGalerkinLevel_lagrangeHierarchy`: the levels are in the Galerkin setting.
* `TauCeti.exists_l2_opNorm_lagrangeHierarchy_A_le`: the spectral bound `‖A_ℓ‖ ≤ (C c' / h_ℓ)²` of
  the stiffness matrices on quasi-uniform meshes.
* `TauCeti.exists_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le` and
  `TauCeti.exists_mul_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le`: the approximation property,
  in terms of the coarse mesh size and scaled by the damping.
* `TauCeti.exists_energyOpNorm_twoGridMatrix_lagrangeHierarchy_le`: two-grid convergence.
* `TauCeti.exists_energyOpNorm_multigridMatrix_lagrangeHierarchy_le`: convergence of the W-cycle,
  and of the cycles with more than two coarse cycles.
* `TauCeti.exists_energyOpNorm_vCycle_lagrangeHierarchy_le`: convergence of the symmetric V-cycle.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 6.2.8, p. 158, Lemma 6.4.3 and Corollary 6.4.4, p. 162, Theorem 6.5.8,
  p. 164, Theorem 6.5.9, p. 165, and Theorem 6.6.12, p. 169.
* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Applied
  Mathematical Sciences 95, Springer, 2016, Theorem 11.47, p. 306, and Theorem 11.59, pp. 310–311.
-/

public section

open MeasureTheory Module TopologicalSpace TauCeti.PDE Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace TauCeti

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {k : ℕ}

/-! ### The hierarchy -/

section Hierarchy

variable {T : ℕ → SimplicialMesh d} {size : ℕ → ℕ}

/-- The multigrid hierarchy of nested Lagrange finite element spaces of degree `k` in `H¹₀(Ω)` on
meshes `T 0, T 1, …`, for the Dirichlet form. In the basis `b ℓ` of the space on `T ℓ`, the level
matrix is the stiffness matrix `(∫ ∇bᵢ · ∇bⱼ)ᵢⱼ`, the prolongation is the matrix of the inclusion,
the restriction is its transpose, and the smoother is Richardson's iteration with damping
`(Λ ℓ)⁻¹`. -/
noncomputable abbrev lagrangeHierarchy
    (hT : ∀ ℓ, (T ℓ).lagrangeSubmoduleW1p0 k Ω 2 ≤ (T (ℓ + 1)).lagrangeSubmoduleW1p0 k Ω 2)
    (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2)) (Λ : ℕ → ℝ) :
    LevelHierarchy ℝ :=
  .ofSubmodules (dirichletFormH1L0 Ω).toLinearMap₁₂ hT b fun ℓ ↦ (Λ ℓ)⁻¹ • 1

variable (hT : ∀ ℓ, (T ℓ).lagrangeSubmoduleW1p0 k Ω 2 ≤ (T (ℓ + 1)).lagrangeSubmoduleW1p0 k Ω 2)
  (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2)) (Λ : ℕ → ℝ) (ℓ : ℕ)

/-- The finite element hierarchy is the hierarchy of nested subspaces for the Dirichlet form, with
the approximate inverses `(Λ ℓ)⁻¹ • 1` of Richardson's iteration. -/
theorem lagrangeHierarchy_eq_ofSubmodules : lagrangeHierarchy hT b Λ =
    .ofSubmodules (dirichletFormH1L0 Ω).toLinearMap₁₂ hT b fun ℓ ↦ (Λ ℓ)⁻¹ • 1 := rfl

/-- Two successive levels of the finite element hierarchy are in the Galerkin setting, in dimension
at least one. -/
theorem isGalerkinLevel_lagrangeHierarchy [NeZero d] :
    (lagrangeHierarchy hT b Λ).IsGalerkinLevel ℓ := by
  refine LevelHierarchy.isGalerkinLevel_ofSubmodules _ b _ ⟨fun u v ↦ ?_⟩ fun v _ hv ↦ ?_
  · simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
    exact dirichletFormH1L0_comm _ _
  · rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
    exact dirichletFormH1L0_self_pos hv

/-- The energy norm of a coordinate vector `x` is the `L²` norm of the gradient of the finite
element function `∑ xᵢ bᵢ`. -/
theorem energyNorm_lagrangeHierarchy_A (x : Fin (size ℓ) → ℝ) :
    energyNorm ((lagrangeHierarchy hT b Λ).A ℓ) x =
      ‖W1p.gradient (((b ℓ).equivFun.symm x : W1p0 volume Ω 2) : W1p volume Ω 2)‖ := by
  rw [LevelHierarchy.energyNorm_ofSubmodules_A, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    dirichletFormH1L0_self, Real.sqrt_sq (norm_nonneg _)]

end Hierarchy

variable [NeZero d]

/-! ### The spectral bound of the stiffness matrices -/

/-- **The spectral bound of the stiffness matrices** (Brenner–Scott, Lemma 6.2.8). Let `d ≥ 1`.
For all real `σ`, `τ` and every degree `k` there is `C ≥ 0` such that the following holds for every
family of meshes `T` whose Lagrange spaces of degree `k` in `H¹₀(Ω)` are nested. At every level `ℓ`
whose mesh `T ℓ` has open mesh domain `Ω`, shape constant `σ` (`h_K ≤ σ ρ_K` on every cell) and
quasi-uniformity constant `τ` (`h_ℓ ≤ τ h_K` on every cell), if the basis of the space on `T ℓ`
satisfies `‖∑ yᵢ bᵢ‖_{L²} ≤ c ‖y‖`, the stiffness matrix satisfies `‖A_ℓ‖ ≤ (C c / h_ℓ)²`, where
`h_ℓ` is the mesh size.

So `Λ_ℓ = (C c / h_ℓ)²` is an admissible damping `‖A_ℓ‖ ≤ Λ_ℓ` for Richardson's smoother. If the
basis also satisfies `‖y‖ ≤ c₀ ‖∑ yᵢ bᵢ‖_{L²}`, the stability constant of the convergence theorems
below, then `Λ_ℓ (c₀ h_ℓ)² ≤ (C c₀ c)²`, which is bounded independently of the level when the
product `c₀ c` of the two stability constants is. -/
theorem exists_l2_opNorm_lagrangeHierarchy_A_le (σ τ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℕ → SimplicialMesh d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
        (hT : ∀ ℓ, (T ℓ).lagrangeSubmoduleW1p0 k Ω 2 ≤ (T (ℓ + 1)).lagrangeSubmoduleW1p0 k Ω 2)
        {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2))
        (Λ : ℕ → ℝ) {ℓ : ℕ}, (T ℓ).domainOpens = Ω →
        (∀ i, ((T ℓ).cell i).cellDiam ≤ σ * ((T ℓ).cell i).cellInball) →
        (∀ i, (T ℓ).meshSize ≤ τ * Metric.diam ((T ℓ).cell i).closedInterior) → ∀ {c : ℝ},
        (∀ y, ‖W1p.value (((b ℓ).equivFun.symm y : W1p0 volume Ω 2) : W1p volume Ω 2)‖ ≤
          c * ‖WithLp.toLp 2 y‖) →
        ‖(lagrangeHierarchy hT b Λ).A ℓ‖ ≤ (C * c / (T ℓ).meshSize) ^ 2 := by
  obtain ⟨C, hC, hinv⟩ := exists_global_inverse_estimate (d := d) (p := 2) σ τ k
  refine ⟨C, hC, fun {T Ω} hT {size} b Λ {ℓ} hΩ hσ hτ {c} hb ↦ ?_⟩
  subst hΩ
  have hA := (isGalerkinLevel_lagrangeHierarchy hT b Λ ℓ).posDef_coarse.posSemidef
  rcases lt_or_ge c 0 with hc | hc
  · -- For `c < 0` the stability hypothesis forces every coordinate vector to vanish.
    refine ((hA.l2_opNorm_le_sq_iff_forall_energyNorm_le le_rfl).2 fun y ↦ ?_).trans
      (by rw [zero_pow two_ne_zero]; exact sq_nonneg _)
    have hy : ‖WithLp.toLp 2 y‖ = 0 := le_antisymm
      (nonpos_of_mul_nonneg_right ((norm_nonneg _).trans (hb y)) hc) (norm_nonneg _)
    rw [norm_eq_zero, WithLp.toLp_eq_zero] at hy
    simp [hy]
  have hh := (T ℓ).meshSize_nonneg
  refine (hA.l2_opNorm_le_sq_iff_forall_energyNorm_le (by positivity)).2 fun y ↦ ?_
  rw [energyNorm_lagrangeHierarchy_A]
  calc
    _ ≤ C * (T ℓ).meshSize⁻¹ *
          ‖W1p.value (((b ℓ).equivFun.symm y : W1p0 volume (T ℓ).domainOpens 2) :
            W1p volume (T ℓ).domainOpens 2)‖ :=
        hinv (fun _ ↦ T ℓ) (isShapeRegular_const_iff.2 hσ)
          (isQuasiUniform_iff.2 fun _ ↦ hτ) 0 _
          ((T ℓ).mem_lagrangeSubmoduleW1p0_iff.1 ((b ℓ).equivFun.symm y).property)
    _ ≤ C * (T ℓ).meshSize⁻¹ * (c * ‖WithLp.toLp 2 y‖) := by gcongr; exact hb y
    _ = C * c / (T ℓ).meshSize * ‖WithLp.toLp 2 y‖ := by ring

/-! ### The approximation property -/

/-- **The approximation property** (Brenner–Scott, Lemma 6.4.3 and Corollary 6.4.4). Let `d ≥ 1`.
There is `C ≥ 0`, depending only on `d`, `k`, `Creg` and the shape constant `σ`, such that
the following holds for every family of meshes with nested Lagrange spaces of degree `k` in
`H¹₀(Ω)`, where the Dirichlet problem for `-Δ` on `Ω` is `H²` regular with constant `Creg`. At every
level `ℓ` whose mesh `T ℓ` has open mesh domain `Ω`, connected stars and shape constant `σ`, and for
every basis of the fine space with `‖y‖ ≤ c ‖∑ yᵢ bᵢ‖_{L²}` whenever `r A y = 0`,

* `‖A⁻¹ - p A_c⁻¹ r‖ ≤ (C c h_ℓ)²`, and
* the coarse-grid correction, the complement of the energy projection onto the coarse space,
  satisfies `‖(I - p A_c⁻¹ r A) x‖_A ≤ C |c| h_ℓ ‖A x‖`,

where `A` is the stiffness matrix at level `ℓ + 1`, `A_c` the one at level `ℓ`, and `h_ℓ` is the
coarse mesh size. -/
theorem exists_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le (σ Creg : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℕ → SimplicialMesh d} {Ω : Opens (EuclideanSpace ℝ (Fin d))},
        HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ (hT : ∀ ℓ, (T ℓ).lagrangeSubmoduleW1p0 k Ω 2 ≤ (T (ℓ + 1)).lagrangeSubmoduleW1p0 k Ω 2)
        {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2))
        (Λ : ℕ → ℝ) {ℓ : ℕ}, (T ℓ).domainOpens = Ω →
        (∀ i, ((T ℓ).cell i).cellDiam ≤ σ * ((T ℓ).cell i).cellInball) → (T ℓ).HasConnectedStars →
        let H := lagrangeHierarchy hT b Λ
        ∀ {c : ℝ},
        (∀ y, H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0 → ‖WithLp.toLp 2 y‖ ≤
          c * ‖W1p.value (((b (ℓ + 1)).equivFun.symm y : W1p0 volume Ω 2) : W1p volume Ω 2)‖) →
        ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ (C * (c * (T ℓ).meshSize)) ^ 2 ∧
          ∀ x, energyNorm (H.A (ℓ + 1)) (H.coarseCorrection ℓ *ᵥ x) ≤
            C * (|c| * (T ℓ).meshSize) * ‖WithLp.toLp 2 (H.A (ℓ + 1) *ᵥ x)‖ := by
  rcases k.eq_zero_or_pos with rfl | hk
  · -- The zero-boundary space of degree `0` is trivial, so the fine level has no unknowns.
    refine ⟨0, le_rfl, fun {T Ω} _ hT {size} b Λ {ℓ} _ _ _ ↦ ?_⟩
    have : IsEmpty (Fin (size (ℓ + 1))) := ⟨fun i ↦ (b (ℓ + 1)).ne_zero i <| Subtype.ext <|
      (Submodule.eq_bot_iff _).1 (T (ℓ + 1)).lagrangeSubmoduleW1p0_zero _ (b (ℓ + 1) i).property⟩
    intro H c _
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Subsingleton.elim ((H.A (ℓ + 1))⁻¹ - _) 0, norm_zero]
      positivity
    · rw [Subsingleton.elim (H.coarseCorrection ℓ *ᵥ x) 0, energyNorm_zero]
      simp
  obtain ⟨C, hC, h⟩ := exists_norm_value_le_mul_meshSize_of_orthogonal (d := d) hk σ Creg 1
  refine ⟨C, hC, fun {T Ω} hreg hT {size} b Λ {ℓ} hΩ hσ hM ↦ ?_⟩
  intro H c hb
  have hG : H.IsGalerkinLevel ℓ := isGalerkinLevel_lagrangeHierarchy hT b Λ ℓ
  have hdual (y) (hy : H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0) :
      ‖WithLp.toLp 2 y‖ ≤ C * (c * (T ℓ).meshSize) * energyNorm (H.A (ℓ + 1)) y := by
    refine (LevelHierarchy.norm_le_mul_energyNorm_ofSubmodules_A _ b _
      (fun v ↦ W1p.value (v : W1p volume Ω 2))
      (δ := C * (T ℓ).meshSize) (fun e _ he ↦ ?_) (hb y hy) hy).trans_eq (by ring)
    rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, dirichletFormH1L0_self,
      Real.sqrt_sq (norm_nonneg _)]
    refine h (fun x hx ↦ (uniformlyEllipticOn_const_one_one
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).upper_bound hx) aestronglyMeasurable_const hreg (T ℓ)
      hΩ hσ hM e fun v hv ↦ ?_
    rw [← dirichletFormH1L0_apply, dirichletFormH1L0_comm,
      ← ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, he v hv]
  refine ⟨hG.l2_opNorm_inv_sub_coarse_le hdual, fun x ↦ ?_⟩
  have hh := (T ℓ).meshSize_nonneg
  refine hG.energyNorm_coarseCorrection_mulVec_le (by positivity) (fun y hy ↦ ?_) x
  refine (hdual y hy).trans (mul_le_mul_of_nonneg_right ?_ (energyNorm_nonneg _ _))
  gcongr
  exact le_abs_self c

/-- The approximation property in the form used by the convergence theorems: if moreover
`h_ℓ ≤ ρ h_{ℓ+1}` and the damping satisfies `Λ_{ℓ+1} (c h_{ℓ+1})² ≤ κ`, then
`Λ_{ℓ+1} ‖A⁻¹ - p A_c⁻¹ r‖` is bounded independently of the level. -/
theorem exists_mul_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le (σ Creg ρ κ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℕ → SimplicialMesh d} {Ω : Opens (EuclideanSpace ℝ (Fin d))},
        HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ (hT : ∀ ℓ, (T ℓ).lagrangeSubmoduleW1p0 k Ω 2 ≤ (T (ℓ + 1)).lagrangeSubmoduleW1p0 k Ω 2)
        {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2))
        {Λ : ℕ → ℝ} {ℓ : ℕ}, (T ℓ).domainOpens = Ω →
        (∀ i, ((T ℓ).cell i).cellDiam ≤ σ * ((T ℓ).cell i).cellInball) → (T ℓ).HasConnectedStars →
        (T ℓ).meshSize ≤ ρ * (T (ℓ + 1)).meshSize →
        let H := lagrangeHierarchy hT b Λ
        ∀ {c : ℝ},
        (∀ y, H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0 → ‖WithLp.toLp 2 y‖ ≤
          c * ‖W1p.value (((b (ℓ + 1)).equivFun.symm y : W1p0 volume Ω 2) : W1p volume Ω 2)‖) →
        Λ (ℓ + 1) * (c * (T (ℓ + 1)).meshSize) ^ 2 ≤ κ →
        Λ (ℓ + 1) * ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ C := by
  obtain ⟨C, _, h⟩ := exists_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le (d := d) σ Creg k
  refine ⟨(C * ρ) ^ 2 * |κ|, by positivity,
    fun {T Ω} hreg hT {size} b {Λ ℓ} hΩ hσ hM hρ ↦ ?_⟩
  intro H c hb hκ
  rcases le_total (Λ (ℓ + 1)) 0 with hΛ | hΛ
  · exact (mul_nonpos_of_nonpos_of_nonneg hΛ (norm_nonneg _)).trans (by positivity)
  have hh := (T ℓ).meshSize_nonneg
  calc
    _ ≤ Λ (ℓ + 1) * (C * (c * (T ℓ).meshSize)) ^ 2 :=
        mul_le_mul_of_nonneg_left (h hreg hT b Λ hΩ hσ hM hb).1 hΛ
    _ = Λ (ℓ + 1) * ((C * c) ^ 2 * (T ℓ).meshSize ^ 2) := by ring
    _ ≤ Λ (ℓ + 1) * ((C * c) ^ 2 * (ρ * (T (ℓ + 1)).meshSize) ^ 2) := by gcongr
    _ = (C * ρ) ^ 2 * (Λ (ℓ + 1) * (c * (T (ℓ + 1)).meshSize) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hκ.trans (le_abs_self κ)) (sq_nonneg _)

/-! ### Convergence -/

/-- **Two-grid convergence for Lagrange finite elements** (Brenner–Scott, Theorem 6.5.8). Let
`d ≥ 1`. For all real `σ`, `Creg`, `ρ`, `κ` there is `C ≥ 0` such that the following
holds for every family of meshes with nested Lagrange spaces of degree `k` in `H¹₀(Ω)`, where the
Dirichlet problem for `-Δ` on `Ω` is `H²` regular with constant `Creg`, and at every level `ℓ` whose
mesh `T ℓ` has open mesh domain `Ω`, connected stars and shape constant `σ`, with
`h_ℓ ≤ ρ h_{ℓ+1}`. If the fine basis satisfies `‖y‖ ≤ c ‖∑ yᵢ bᵢ‖_{L²}` whenever
`r A_{ℓ+1} y = 0`, and the damping satisfies `‖A_{ℓ+1}‖ ≤ Λ_{ℓ+1}` and
`Λ_{ℓ+1} (c h_{ℓ+1})² ≤ κ`, then the two-grid matrix with `ν₁` pre- and `ν₂` post-smoothing steps
has energy norm at most `C / √((2ν₁ + 1)(2ν₂ + 1))`, and without post-smoothing at most
`√C / √(2ν₁ + 1)`. -/
theorem exists_energyOpNorm_twoGridMatrix_lagrangeHierarchy_le (σ Creg ρ κ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℕ → SimplicialMesh d} {Ω : Opens (EuclideanSpace ℝ (Fin d))},
        HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ (hT : ∀ ℓ, (T ℓ).lagrangeSubmoduleW1p0 k Ω 2 ≤ (T (ℓ + 1)).lagrangeSubmoduleW1p0 k Ω 2)
        {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2))
        {Λ : ℕ → ℝ} {ℓ : ℕ}, (T ℓ).domainOpens = Ω →
        (∀ i, ((T ℓ).cell i).cellDiam ≤ σ * ((T ℓ).cell i).cellInball) → (T ℓ).HasConnectedStars →
        (T ℓ).meshSize ≤ ρ * (T (ℓ + 1)).meshSize →
        let H := lagrangeHierarchy hT b Λ
        ∀ {c : ℝ},
        (∀ y, H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0 → ‖WithLp.toLp 2 y‖ ≤
          c * ‖W1p.value (((b (ℓ + 1)).equivFun.symm y : W1p0 volume Ω 2) : W1p volume Ω 2)‖) →
        ‖H.A (ℓ + 1)‖ ≤ Λ (ℓ + 1) → Λ (ℓ + 1) * (c * (T (ℓ + 1)).meshSize) ^ 2 ≤ κ →
        ∀ ν₁ ν₂ : ℕ,
          energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ ν₂ ℓ) ≤
              C / √((2 * ν₁ + 1) * (2 * ν₂ + 1)) ∧
            energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ 0 ℓ) ≤ √C / √(2 * ν₁ + 1) := by
  obtain ⟨C, hC, h⟩ := exists_mul_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le (d := d) σ Creg ρ κ
    k
  refine ⟨C, hC, fun {T Ω} hreg hT {size} b {Λ ℓ} hΩ hσ hM hρ ↦ ?_⟩
  intro H c hb hΛ hκ ν₁ ν₂
  exact H.energyOpNorm_twoGridMatrix_le_div_sqrt_richardson
    (isGalerkinLevel_lagrangeHierarchy hT b Λ ℓ) hΛ
    (congrFun (LevelHierarchy.ofSubmodules_N _ hT b _) (ℓ + 1))
    (h hreg hT b hΩ hσ hM hρ hb hκ) ν₁ ν₂

/-- **W-cycle convergence for Lagrange finite elements** (Brenner–Scott, Theorem 6.5.9, for
`γ = 2`). For all real `σ`, `Creg`, `ρ`, `κ` there is `C ≥ 0` such that the following holds in the
setting of `TauCeti.exists_energyOpNorm_twoGridMatrix_lagrangeHierarchy_le`, if its hypotheses hold
at every level, with stability constants `c (ℓ + 1)` of the fine bases. For `ζ ≥ 0`, the multigrid
iteration with `γ` coarse cycles, `ν₁` pre- and `ν₂` post-smoothing steps has energy norm at most
`ζ` at every level if `C / √((2ν₁ + 1)(2ν₂ + 1)) ≤ ζ - ζ ^ γ`. For `0 < ζ < 1` and `γ ≥ 2` the right
side is positive, and without post-smoothing the condition is `C / √(2ν₁ + 1) ≤ ζ - ζ ^ γ`, which
holds as soon as `ν₁ ≥ (C / (ζ - ζ ^ γ))²`. -/
theorem exists_energyOpNorm_multigridMatrix_lagrangeHierarchy_le (σ Creg ρ κ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℕ → SimplicialMesh d}, IsShapeRegular T σ →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))},
        HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ (hT : ∀ ℓ, (T ℓ).lagrangeSubmoduleW1p0 k Ω 2 ≤ (T (ℓ + 1)).lagrangeSubmoduleW1p0 k Ω 2)
        {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2))
        {Λ c : ℕ → ℝ}, (∀ ℓ, (T ℓ).domainOpens = Ω) → (∀ ℓ, (T ℓ).HasConnectedStars) →
        (∀ ℓ, (T ℓ).meshSize ≤ ρ * (T (ℓ + 1)).meshSize) →
        let H := lagrangeHierarchy hT b Λ
        (∀ ℓ y, H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0 → ‖WithLp.toLp 2 y‖ ≤
          c (ℓ + 1) *
            ‖W1p.value (((b (ℓ + 1)).equivFun.symm y : W1p0 volume Ω 2) : W1p volume Ω 2)‖) →
        (∀ ℓ, ‖H.A (ℓ + 1)‖ ≤ Λ (ℓ + 1)) →
        (∀ ℓ, Λ (ℓ + 1) * (c (ℓ + 1) * (T (ℓ + 1)).meshSize) ^ 2 ≤ κ) →
        ∀ {ζ : ℝ} {γ ν₁ ν₂ : ℕ}, 0 ≤ ζ → C / √((2 * ν₁ + 1) * (2 * ν₂ + 1)) ≤ ζ - ζ ^ γ →
        ∀ ℓ, energyOpNorm (H.A ℓ) (H.multigridMatrix ν₁ ν₂ γ ℓ) ≤ ζ := by
  obtain ⟨C, hC, h⟩ := exists_energyOpNorm_twoGridMatrix_lagrangeHierarchy_le (d := d) σ Creg ρ κ k
  refine ⟨C, hC, fun {T} hσ {Ω} hreg hT {size} b {Λ c} hΩ hM hρ ↦ ?_⟩
  have hσ' (ℓ i) : ((T ℓ).cell i).cellDiam ≤ σ * ((T ℓ).cell i).cellInball := by
    simpa only [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def] using
      isShapeRegular_iff.1 hσ ℓ i
  intro H hb hΛ hκ ζ γ ν₁ ν₂ hζ hν
  exact LevelHierarchy.energyOpNorm_multigridMatrix_le_of_twoGrid hζ
    (fun ℓ ↦ isGalerkinLevel_lagrangeHierarchy hT b Λ ℓ) hΛ
    (fun ℓ ↦ congrFun (LevelHierarchy.ofSubmodules_N _ hT b _) (ℓ + 1)) fun ℓ ↦
      (h hreg hT b (hΩ ℓ) (hσ' ℓ) (hM ℓ) (hρ ℓ) (hb ℓ) (hΛ ℓ) (hκ ℓ) ν₁ ν₂).1.trans hν

/-- **V-cycle convergence for Lagrange finite elements** (Brenner–Scott, Theorem 6.6.12). For
all real `σ`, `Creg`, `ρ`, `κ` there is `C ≥ 0` such that, in the setting of
`TauCeti.exists_energyOpNorm_twoGridMatrix_lagrangeHierarchy_le` with its hypotheses at every level
and stability constants `c (ℓ + 1)` of the fine bases, the symmetric V-cycle with `m` pre- and `m`
post-smoothing steps has energy norm at most `C / (C + 2m)` at every level. For `m ≥ 1` the bound is
less than `1`, so the V-cycle is a contraction; for `m = 0` it is `1`, or `0` if `C = 0`. -/
theorem exists_energyOpNorm_vCycle_lagrangeHierarchy_le (σ Creg ρ κ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℕ → SimplicialMesh d}, IsShapeRegular T σ →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))},
        HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ (hT : ∀ ℓ, (T ℓ).lagrangeSubmoduleW1p0 k Ω 2 ≤ (T (ℓ + 1)).lagrangeSubmoduleW1p0 k Ω 2)
        {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2))
        {Λ c : ℕ → ℝ}, (∀ ℓ, (T ℓ).domainOpens = Ω) → (∀ ℓ, (T ℓ).HasConnectedStars) →
        (∀ ℓ, (T ℓ).meshSize ≤ ρ * (T (ℓ + 1)).meshSize) →
        let H := lagrangeHierarchy hT b Λ
        (∀ ℓ y, H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0 → ‖WithLp.toLp 2 y‖ ≤
          c (ℓ + 1) *
            ‖W1p.value (((b (ℓ + 1)).equivFun.symm y : W1p0 volume Ω 2) : W1p volume Ω 2)‖) →
        (∀ ℓ, ‖H.A (ℓ + 1)‖ ≤ Λ (ℓ + 1)) →
        (∀ ℓ, Λ (ℓ + 1) * (c (ℓ + 1) * (T (ℓ + 1)).meshSize) ^ 2 ≤ κ) →
        ∀ m ℓ : ℕ, energyOpNorm (H.A ℓ) (H.multigridMatrix m m 1 ℓ) ≤ C / (C + 2 * m) := by
  obtain ⟨C, hC, h⟩ := exists_mul_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le (d := d) σ Creg ρ κ
    k
  refine ⟨C, hC, fun {T} hσ {Ω} hreg hT {size} b {Λ c} hΩ hM hρ ↦ ?_⟩
  have hσ' (ℓ i) : ((T ℓ).cell i).cellDiam ≤ σ * ((T ℓ).cell i).cellInball := by
    simpa only [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def] using
      isShapeRegular_iff.1 hσ ℓ i
  intro H hb hΛ hκ
  exact LevelHierarchy.vCycle_energyOpNorm_le_richardson
    (fun ℓ ↦ isGalerkinLevel_lagrangeHierarchy hT b Λ ℓ) hΛ
    (fun ℓ ↦ congrFun (LevelHierarchy.ofSubmodules_N _ hT b _) (ℓ + 1)) fun ℓ ↦
      h hreg hT b (hΩ ℓ) (hσ' ℓ) (hM ℓ) (hρ ℓ) (hb ℓ) (hκ ℓ)

end TauCeti
