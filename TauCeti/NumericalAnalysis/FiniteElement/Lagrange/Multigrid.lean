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
import TauCeti.Analysis.Matrix.IterativeMethods.ApproximationProperty
import TauCeti.Analysis.Matrix.IterativeMethods.TwoGrid.Richardson
import TauCeti.Analysis.Matrix.IterativeMethods.VCycle
import TauCeti.Analysis.Matrix.IterativeMethods.WCycle.Energy
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Approximation

/-!
# Multigrid convergence for Lagrange finite elements

Let `T 0, T 1, …` be shape-regular simplicial meshes of an open set `Ω ⊆ ℝᵈ`, `d ≥ 1`, with mesh
sizes `h_ℓ`, whose Lagrange spaces `V_ℓ ⊆ H¹₀(Ω)` of degree `k` are nested, as they are when
`T (ℓ + 1)` refines `T ℓ`. Assume that the Dirichlet problem for `-Δ` on `Ω` is `H²` regular. The
spaces `V_ℓ`, with the inclusions as prolongations and their transposes as restrictions, form a
multigrid hierarchy for the stiffness matrices `A_ℓ`. This file proves that the two-grid method, the
W-cycle and the symmetric V-cycle with Richardson smoothing `N_ℓ = Λ_ℓ⁻¹ I` converge in the energy
norm, with rates that do not depend on the level:

* `‖M^TG(ν₁, ν₂)‖_A ≤ C / √((2ν₁ + 1)(2ν₂ + 1))` and `‖M^TG(ν, 0)‖_A ≤ C / √(2ν + 1)`;
* the cycle with `γ ≥ 2` coarse cycles contracts by a prescribed `0 < ζ < 1` after sufficiently many
  smoothing steps;
* the symmetric V-cycle with `m` pre- and `m` post-smoothing steps contracts by `C / (C + 2m)`.

The main ingredient is the approximation property `‖A_{ℓ+1}⁻¹ - p A_ℓ⁻¹ r‖ ≤ C h_ℓ²`, which follows
from Aubin–Nitsche duality. The ratios `h_ℓ / h_{ℓ+1}` are assumed bounded, and the damping is
assumed to satisfy `‖A_ℓ‖ ≤ Λ_ℓ ≤ κ h_ℓ⁻²`. The upper bound on `Λ_ℓ` is needed: as `Λ_ℓ → ∞` the
smoother tends to the identity.

The matrices depend on the bases of the finite element spaces. The estimates hold for all bases, and
the stability constant `c` in `‖x‖ ≤ c ‖∑ xᵢ bᵢ‖_{L²}` enters through the product `c h_ℓ`; the
powers of `h_ℓ` above are those for `c = 1`, for instance for bases that are orthonormal in `L²`.

## Main definitions

* `TauCeti.lagrangeHierarchy`: the multigrid hierarchy of the finite element spaces.

## Main results

* `TauCeti.isGalerkinLevel_lagrangeHierarchy`: the levels are in the Galerkin setting.
* `TauCeti.exists_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le` and
  `TauCeti.exists_mul_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le`: the approximation property,
  in terms of the coarse mesh size and scaled by the damping.
* `TauCeti.exists_energyOpNorm_twoGridMatrix_lagrangeHierarchy_le`: two-grid convergence.
* `TauCeti.exists_energyOpNorm_multigridMatrix_lagrangeHierarchy_le`: convergence of the W-cycle,
  and of the cycles with more than two coarse cycles.
* `TauCeti.exists_energyOpNorm_vCycle_lagrangeHierarchy_le`: convergence of the symmetric V-cycle.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 6.4.3 and Corollary 6.4.4, p. 162, Theorem 6.5.8, p. 164, Theorem 6.5.9,
  p. 165, and Theorem 6.6.12, p. 169.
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

/-- The entries of the level matrix are the entries `∫ ∇bᵢ · ∇bⱼ` of the stiffness matrix. -/
theorem lagrangeHierarchy_A_apply (i j : Fin (size ℓ)) :
    (lagrangeHierarchy hT b Λ).A ℓ i j =
      dirichletFormH1L0 Ω (b ℓ i : W1p0 volume Ω 2) (b ℓ j : W1p0 volume Ω 2) :=
  LevelHierarchy.ofSubmodules_A_apply ..

/-- The approximate inverse at level `ℓ`, which defines the smoother, is that of Richardson's
iteration with damping `(Λ ℓ)⁻¹`. -/
theorem lagrangeHierarchy_N : (lagrangeHierarchy hT b Λ).N ℓ = (Λ ℓ)⁻¹ • 1 := rfl

/-- Two successive levels of the finite element hierarchy are in the Galerkin setting, in dimension
at least one. -/
theorem isGalerkinLevel_lagrangeHierarchy [NeZero d] :
    (lagrangeHierarchy hT b Λ).IsGalerkinLevel ℓ :=
  LevelHierarchy.isGalerkinLevel_ofSubmodules _ b _ ⟨fun _ _ ↦ dirichletFormH1L0_comm _ _⟩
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

/-! ### The approximation property -/

/-- Duality for the Lagrange space of one mesh: under `H²` regularity of the Dirichlet problem, a
function of `H¹₀(Ω)` whose gradient is orthogonal to those of the Lagrange functions has
`‖e‖_{L²} ≤ C h ‖∇e‖`. -/
private theorem exists_norm_value_le_mul_meshSize (σ Creg : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (M : SimplicialMesh d),
      M.domainOpens = Ω → (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      M.HasConnectedStars →
      HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ e : W1p0 volume Ω 2, (∀ v ∈ M.lagrangeSubmoduleW1p0 k Ω 2, dirichletFormH1L0 Ω v e = 0) →
        ‖W1p.value (e : W1p volume Ω 2)‖ ≤
          C * M.meshSize * ‖W1p.gradient (e : W1p volume Ω 2)‖ := by
  obtain ⟨C, hC, happ⟩ := exists_lagrangeSubmoduleW1p0_norm_gradient_sub_le
    (d := d) (p := 2) (by norm_num) k σ
  refine ⟨C * max Creg 0, by positivity, fun {Ω} M hΩ hσ hM hreg e he ↦ ?_⟩
  refine ((hreg.mono (le_max_left Creg 0)).norm_value_le (Vh := M.lagrangeSubmoduleW1p0 k Ω 2)
    (eps := C * M.meshSize) zero_le_one (memLp_energyIntegrand_const_zero_zero 1) (fun x hx ↦
      (uniformlyEllipticOn_const_one_one (Ω : Set (EuclideanSpace ℝ (Fin d)))).upper_bound hx)
    (fun v hv ↦ ?_) (mul_nonneg hC M.meshSize_nonneg) fun w z hz ↦ ?_).trans_eq (by ring)
  · rw [← dirichletFormH1L0_apply, dirichletFormH1L0_comm, he v hv]
  · simpa only [pow_one] using happ M hΩ hσ hM 1 hk w z hz

/-- **The approximation property** (Brenner–Scott, Lemma 6.4.3 and Corollary 6.4.4). Let `d ≥ 1`.
There is `C ≥ 0`, depending only on `d`, `k`, `Creg` and the shape constant `σ`, such that
the following holds for every shape-regular family of meshes with nested Lagrange spaces of degree
`k` in `H¹₀(Ω)`, where the Dirichlet problem for `-Δ` on `Ω` is `H²` regular with constant `Creg`.
At every level `ℓ` whose mesh `T ℓ` covers `Ω` and has connected stars, and for every basis of the
fine space with `‖x‖ ≤ c ‖∑ xᵢ bᵢ‖_{L²}`,

* `‖A⁻¹ - p A_c⁻¹ r‖ ≤ (C c h_ℓ)²`, and
* the coarse-grid correction, the complement of the energy projection onto the coarse space,
  satisfies `‖(I - p A_c⁻¹ r A) x‖_A ≤ C c h_ℓ ‖A x‖`,

where `A` is the stiffness matrix at level `ℓ + 1`, `A_c` the one at level `ℓ`, and `h_ℓ` is the
coarse mesh size. -/
theorem exists_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le (σ Creg : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℕ → SimplicialMesh d}, IsShapeRegular T σ →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))},
        HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ (hT : ∀ ℓ, (T ℓ).lagrangeSubmoduleW1p0 k Ω 2 ≤ (T (ℓ + 1)).lagrangeSubmoduleW1p0 k Ω 2)
        {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2))
        (Λ : ℕ → ℝ) {ℓ : ℕ}, (T ℓ).domainOpens = Ω → (T ℓ).HasConnectedStars → ∀ {c : ℝ},
        (∀ x, ‖WithLp.toLp 2 x‖ ≤
          c * ‖W1p.value (((b (ℓ + 1)).equivFun.symm x : W1p0 volume Ω 2) : W1p volume Ω 2)‖) →
        let H := lagrangeHierarchy hT b Λ
        ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ (C * (c * (T ℓ).meshSize)) ^ 2 ∧
          ∀ x, energyNorm (H.A (ℓ + 1)) (H.coarseCorrection ℓ *ᵥ x) ≤
            C * (c * (T ℓ).meshSize) * ‖WithLp.toLp 2 (H.A (ℓ + 1) *ᵥ x)‖ := by
  rcases k.eq_zero_or_pos with rfl | hk
  · -- The zero-boundary space of degree `0` is trivial, so the fine level has no unknowns.
    refine ⟨0, le_rfl, fun {T} _ {Ω} _ hT {size} b Λ {ℓ} _ _ {c} _ ↦ ?_⟩
    have : IsEmpty (Fin (size (ℓ + 1))) := ⟨fun i ↦ (b (ℓ + 1)).ne_zero i <| Subtype.ext <|
      (Submodule.eq_bot_iff _).1
        ((T (ℓ + 1)).lagrangeSubmoduleW1p0_zero (p := 2) ENNReal.ofNat_ne_top) _
        (b (ℓ + 1) i).property⟩
    intro H
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Subsingleton.elim ((H.A (ℓ + 1))⁻¹ - _) 0, norm_zero]
      positivity
    · rw [Subsingleton.elim (H.coarseCorrection ℓ *ᵥ x) 0, energyNorm_zero]
      simp
  obtain ⟨C, hC, h⟩ := exists_norm_value_le_mul_meshSize (d := d) σ Creg hk
  refine ⟨C, hC, fun {T} hσ {Ω} hreg hT {size} b Λ {ℓ} hΩ hM {c} hb ↦ ?_⟩
  intro H
  have hG : H.IsGalerkinLevel ℓ := isGalerkinLevel_lagrangeHierarchy hT b Λ ℓ
  have hdual (y) (hy : H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ y) = 0) :
      ‖WithLp.toLp 2 y‖ ≤ C * (c * (T ℓ).meshSize) * energyNorm (H.A (ℓ + 1)) y := by
    refine (LevelHierarchy.norm_le_mul_energyNorm_ofSubmodules_A _ b _
      (fun v ↦ W1p.value (v : W1p volume Ω 2))
      (δ := C * (T ℓ).meshSize) (fun e _ he ↦ ?_) hb y hy).trans_eq (by ring)
    rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, dirichletFormH1L0_self,
      Real.sqrt_sq (norm_nonneg _)]
    exact h (T ℓ) hΩ (fun i ↦ by
      simpa only [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def] using
        isShapeRegular_iff.1 hσ ℓ i) hM hreg e he
  refine ⟨hG.l2_opNorm_inv_sub_coarse_le hdual, fun x ↦ ?_⟩
  rcases le_total 0 c with hc | hc
  · exact hG.energyNorm_coarseCorrection_mulVec_le
      (mul_nonneg hC (mul_nonneg hc (T ℓ).meshSize_nonneg)) hdual x
  · -- For `c ≤ 0` the hypothesis on the basis forces `x = 0`.
    have h0 : x = 0 := by
      simpa using (hb x).trans (mul_nonpos_of_nonpos_of_nonneg hc (norm_nonneg _))
    simp [h0]

/-- The approximation property in the form used by the convergence theorems: if moreover
`h_ℓ ≤ ρ h_{ℓ+1}` and the damping satisfies `Λ_{ℓ+1} (c h_{ℓ+1})² ≤ κ`, then
`Λ_{ℓ+1} ‖A⁻¹ - p A_c⁻¹ r‖` is bounded independently of the level. -/
theorem exists_mul_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le (σ Creg ρ κ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℕ → SimplicialMesh d}, IsShapeRegular T σ →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))},
        HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ (hT : ∀ ℓ, (T ℓ).lagrangeSubmoduleW1p0 k Ω 2 ≤ (T (ℓ + 1)).lagrangeSubmoduleW1p0 k Ω 2)
        {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2))
        {Λ : ℕ → ℝ} {ℓ : ℕ}, (T ℓ).domainOpens = Ω → (T ℓ).HasConnectedStars →
        (T ℓ).meshSize ≤ ρ * (T (ℓ + 1)).meshSize → ∀ {c : ℝ},
        (∀ x, ‖WithLp.toLp 2 x‖ ≤
          c * ‖W1p.value (((b (ℓ + 1)).equivFun.symm x : W1p0 volume Ω 2) : W1p volume Ω 2)‖) →
        Λ (ℓ + 1) * (c * (T (ℓ + 1)).meshSize) ^ 2 ≤ κ →
        let H := lagrangeHierarchy hT b Λ
        Λ (ℓ + 1) * ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ C := by
  obtain ⟨C, _, h⟩ := exists_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le (d := d) σ Creg k
  refine ⟨(C * ρ) ^ 2 * |κ|, by positivity,
    fun {T} hσ {Ω} hreg hT {size} b {Λ ℓ} hΩ hM hρ {c} hb hκ ↦ ?_⟩
  rcases le_total (Λ (ℓ + 1)) 0 with hΛ | hΛ
  · exact (mul_nonpos_of_nonpos_of_nonneg hΛ (norm_nonneg _)).trans (by positivity)
  have hh := (T ℓ).meshSize_nonneg
  calc
    _ ≤ Λ (ℓ + 1) * (C * (c * (T ℓ).meshSize)) ^ 2 :=
        mul_le_mul_of_nonneg_left (h hσ hreg hT b Λ hΩ hM hb).1 hΛ
    _ = Λ (ℓ + 1) * ((C * c) ^ 2 * (T ℓ).meshSize ^ 2) := by ring
    _ ≤ Λ (ℓ + 1) * ((C * c) ^ 2 * (ρ * (T (ℓ + 1)).meshSize) ^ 2) := by gcongr
    _ = (C * ρ) ^ 2 * (Λ (ℓ + 1) * (c * (T (ℓ + 1)).meshSize) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hκ.trans (le_abs_self κ)) (sq_nonneg _)

/-! ### Convergence -/

/-- **Two-grid convergence for Lagrange finite elements** (Brenner–Scott, Theorem 6.5.8). Let
`d ≥ 1`. For all real `σ`, `Creg`, `ρ`, `κ` there is `C ≥ 0` such that the following
holds for every family of meshes with shape constant `σ` and nested Lagrange spaces of degree `k` in
`H¹₀(Ω)`, where the Dirichlet problem for `-Δ` on `Ω` is `H²` regular with constant `Creg`, and at
every level `ℓ` whose mesh `T ℓ` covers `Ω` and has connected stars, with `h_ℓ ≤ ρ h_{ℓ+1}`. If the
fine basis satisfies `‖x‖ ≤ c ‖∑ xᵢ bᵢ‖_{L²}`, and the damping satisfies `‖A_{ℓ+1}‖ ≤ Λ_{ℓ+1}` and
`Λ_{ℓ+1} (c h_{ℓ+1})² ≤ κ`, then the two-grid matrix with `ν₁` pre- and `ν₂` post-smoothing steps
has energy norm at most `C / √((2ν₁ + 1)(2ν₂ + 1))`, and without post-smoothing at most
`C / √(2ν₁ + 1)`. -/
theorem exists_energyOpNorm_twoGridMatrix_lagrangeHierarchy_le (σ Creg ρ κ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℕ → SimplicialMesh d}, IsShapeRegular T σ →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))},
        HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ (hT : ∀ ℓ, (T ℓ).lagrangeSubmoduleW1p0 k Ω 2 ≤ (T (ℓ + 1)).lagrangeSubmoduleW1p0 k Ω 2)
        {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2))
        {Λ : ℕ → ℝ} {ℓ : ℕ}, (T ℓ).domainOpens = Ω → (T ℓ).HasConnectedStars →
        (T ℓ).meshSize ≤ ρ * (T (ℓ + 1)).meshSize → ∀ {c : ℝ},
        (∀ x, ‖WithLp.toLp 2 x‖ ≤
          c * ‖W1p.value (((b (ℓ + 1)).equivFun.symm x : W1p0 volume Ω 2) : W1p volume Ω 2)‖) →
        let H := lagrangeHierarchy hT b Λ
        ‖H.A (ℓ + 1)‖ ≤ Λ (ℓ + 1) → Λ (ℓ + 1) * (c * (T (ℓ + 1)).meshSize) ^ 2 ≤ κ →
        ∀ ν₁ ν₂ : ℕ,
          energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ ν₂ ℓ) ≤
              C / √((2 * ν₁ + 1) * (2 * ν₂ + 1)) ∧
            energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ 0 ℓ) ≤ C / √(2 * ν₁ + 1) := by
  obtain ⟨C, hC, h⟩ := exists_mul_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le (d := d) σ Creg ρ κ
    k
  refine ⟨max C √C, hC.trans (le_max_left _ _),
    fun {T} hσ {Ω} hreg hT {size} b {Λ ℓ} hΩ hM hρ {c} hb ↦ ?_⟩
  intro H hΛ hκ ν₁ ν₂
  have hmain := H.energyOpNorm_twoGridMatrix_le_div_sqrt_richardson
    (isGalerkinLevel_lagrangeHierarchy hT b Λ ℓ) hΛ (lagrangeHierarchy_N hT b Λ (ℓ + 1))
    (h hσ hreg hT b hΩ hM hρ hb hκ) ν₁ ν₂
  exact ⟨hmain.1.trans (by gcongr; exact le_max_left _ _),
    hmain.2.trans (by gcongr; exact le_max_right _ _)⟩

/-- **W-cycle convergence for Lagrange finite elements** (Brenner–Scott, Theorem 6.5.9, for
`γ = 2`). For all real `σ`, `Creg`, `ρ`, `κ` there is `C ≥ 0` such that the following holds in the
setting of `TauCeti.exists_energyOpNorm_twoGridMatrix_lagrangeHierarchy_le`, if its hypotheses hold
at every level, with stability constants `c (ℓ + 1)` of the fine bases. For `ζ ≥ 0`, the multigrid
iteration with `γ` coarse cycles and `m` pre-smoothing steps has energy norm at most `ζ` at every
level if `C / √(2m + 1) ≤ ζ - ζ ^ γ`. For `0 < ζ < 1` and `γ ≥ 2` the right side is positive, and
the condition holds as soon as `m ≥ (C / (ζ - ζ ^ γ))²`. -/
theorem exists_energyOpNorm_multigridMatrix_lagrangeHierarchy_le (σ Creg ρ κ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℕ → SimplicialMesh d}, IsShapeRegular T σ →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))},
        HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ (hT : ∀ ℓ, (T ℓ).lagrangeSubmoduleW1p0 k Ω 2 ≤ (T (ℓ + 1)).lagrangeSubmoduleW1p0 k Ω 2)
        {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2))
        {Λ c : ℕ → ℝ}, (∀ ℓ, (T ℓ).domainOpens = Ω) → (∀ ℓ, (T ℓ).HasConnectedStars) →
        (∀ ℓ, (T ℓ).meshSize ≤ ρ * (T (ℓ + 1)).meshSize) →
        (∀ ℓ x, ‖WithLp.toLp 2 x‖ ≤
          c (ℓ + 1) *
            ‖W1p.value (((b (ℓ + 1)).equivFun.symm x : W1p0 volume Ω 2) : W1p volume Ω 2)‖) →
        let H := lagrangeHierarchy hT b Λ
        (∀ ℓ, ‖H.A (ℓ + 1)‖ ≤ Λ (ℓ + 1)) →
        (∀ ℓ, Λ (ℓ + 1) * (c (ℓ + 1) * (T (ℓ + 1)).meshSize) ^ 2 ≤ κ) →
        ∀ {ζ : ℝ} {γ m : ℕ}, 0 ≤ ζ → C / √(2 * m + 1) ≤ ζ - ζ ^ γ →
        ∀ ℓ, energyOpNorm (H.A ℓ) (H.multigridMatrix m 0 γ ℓ) ≤ ζ := by
  obtain ⟨C, hC, h⟩ := exists_energyOpNorm_twoGridMatrix_lagrangeHierarchy_le (d := d) σ Creg ρ κ k
  refine ⟨C, hC, fun {T} hσ {Ω} hreg hT {size} b {Λ c} hΩ hM hρ hb ↦ ?_⟩
  intro H hΛ hκ ζ γ m hζ hm
  exact LevelHierarchy.energyOpNorm_multigridMatrix_le_of_twoGrid hζ
    (fun ℓ ↦ isGalerkinLevel_lagrangeHierarchy hT b Λ ℓ) hΛ
    (fun ℓ ↦ lagrangeHierarchy_N hT b Λ (ℓ + 1)) fun ℓ ↦
      (h hσ hreg hT b (hΩ ℓ) (hM ℓ) (hρ ℓ) (hb ℓ) (hΛ ℓ) (hκ ℓ) m 0).2.trans hm

/-- **V-cycle convergence for Lagrange finite elements** (Brenner–Scott, Theorem 6.6.12). For
all real `σ`, `Creg`, `ρ`, `κ` there is `C ≥ 0` such that, in the setting of
`TauCeti.exists_energyOpNorm_twoGridMatrix_lagrangeHierarchy_le` with its hypotheses at every level
and stability constants `c (ℓ + 1)` of the fine bases, the symmetric V-cycle with `m` pre- and `m`
post-smoothing steps contracts the energy norm by `C / (C + 2m)` at every level. For `m = 0` the
bound is `1`, or `0` if `C = 0`. -/
theorem exists_energyOpNorm_vCycle_lagrangeHierarchy_le (σ Creg ρ κ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℕ → SimplicialMesh d}, IsShapeRegular T σ →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))},
        HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg →
      ∀ (hT : ∀ ℓ, (T ℓ).lagrangeSubmoduleW1p0 k Ω 2 ≤ (T (ℓ + 1)).lagrangeSubmoduleW1p0 k Ω 2)
        {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ ((T ℓ).lagrangeSubmoduleW1p0 k Ω 2))
        {Λ c : ℕ → ℝ}, (∀ ℓ, (T ℓ).domainOpens = Ω) → (∀ ℓ, (T ℓ).HasConnectedStars) →
        (∀ ℓ, (T ℓ).meshSize ≤ ρ * (T (ℓ + 1)).meshSize) →
        (∀ ℓ x, ‖WithLp.toLp 2 x‖ ≤
          c (ℓ + 1) *
            ‖W1p.value (((b (ℓ + 1)).equivFun.symm x : W1p0 volume Ω 2) : W1p volume Ω 2)‖) →
        let H := lagrangeHierarchy hT b Λ
        (∀ ℓ, ‖H.A (ℓ + 1)‖ ≤ Λ (ℓ + 1)) →
        (∀ ℓ, Λ (ℓ + 1) * (c (ℓ + 1) * (T (ℓ + 1)).meshSize) ^ 2 ≤ κ) →
        ∀ m ℓ : ℕ, energyOpNorm (H.A ℓ) (H.multigridMatrix m m 1 ℓ) ≤ C / (C + 2 * m) := by
  obtain ⟨C, hC, h⟩ := exists_mul_l2_opNorm_inv_sub_coarse_lagrangeHierarchy_le (d := d) σ Creg ρ κ
    k
  refine ⟨C, hC, fun {T} hσ {Ω} hreg hT {size} b {Λ c} hΩ hM hρ hb ↦ ?_⟩
  intro H hΛ hκ
  exact LevelHierarchy.vCycle_energyOpNorm_le_richardson
    (fun ℓ ↦ isGalerkinLevel_lagrangeHierarchy hT b Λ ℓ) hΛ
    (fun ℓ ↦ lagrangeHierarchy_N hT b Λ (ℓ + 1)) fun ℓ ↦
      h hσ hreg hT b (hΩ ℓ) (hM ℓ) (hρ ℓ) (hb ℓ) (hκ ℓ)

end TauCeti
