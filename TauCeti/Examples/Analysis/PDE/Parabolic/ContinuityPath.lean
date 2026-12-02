/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Solvability
public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.Bilinear
public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.SpaceIndependent
public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.TimeIndependent
import TauCeti.Analysis.InnerProductSpace.Laplacian.PlaneWave

/-!
# Separated solutions along the method-of-continuity path from `Δ` to `2 Δ`

The Cauchy problem `∂ₜu - aⁱʲ ∂ᵢ∂ⱼu - bⁱ ∂ᵢu - c u = f`, `u(·, 0) = g` on `ℝⁿ × [0, T]` is solved
in `C_b^{2+α,1+α/2}` by the method of continuity, starting from the heat operator `∂ₜ - Δ`
(`TauCeti.ParabolicC2HolderSpace.euclideanInitialDataCLE`). This file follows the simplest such
path, the scalar coefficients `a = θ I`, `1 ≤ θ ≤ 2`, from the heat operator to `∂ₜ - 2 Δ`, on
explicit solutions.

For `μ ∈ ℝ` and `g ∈ C_b^{2,α}(E)`, the separated map `(x, t) ↦ exp (-μ t) g x` lies in
`C_b^{2+α,1+α/2}(E × [0, T])` (`TauCeti.Examples.ParabolicContinuityPath.separatedMap`), with norm
at most `122472 max (1, μ)² ‖g‖` for `μ ≥ 0`
(`TauCeti.Examples.ParabolicContinuityPath.norm_separatedMap_le`): the bound depends on `μ` only
through `max (1, μ)`, and not on `T`. When `g` is an eigenfunction of the Laplacian,
`θ Δg = -μ g`, the separated map solves `∂ₜu - θ Δu = 0` with initial datum `g`
(`TauCeti.Examples.ParabolicContinuityPath.euclideanParabolicOperatorL_smul_one_separatedMap`), so
for `θ > 0` it is the solution given by the initial-data isomorphism of the operator
(`TauCeti.Examples.ParabolicContinuityPath.euclideanInitialDataCLE_symm_zero_eq_separatedMap`).
This is the classical counterpart of the weak separated solutions of
`TauCeti.Analysis.PDE.Parabolic.SeparatedSolution`.

For the plane wave `g = cos ⟪ξ, ·⟫`, with `Δg = -‖ξ‖² g`, this gives the solutions
`u_θ(x, t) = exp (-θ ‖ξ‖² t) cos ⟪ξ, x⟫` of `∂ₜu - θ Δu = 0`, `u(·, 0) = cos ⟪ξ, ·⟫`, along the
whole path `1 ≤ θ ≤ 2`, and their norms are bounded uniformly in `θ` (in the namespace
`TauCeti.Examples.ParabolicContinuityPath`,
`exists_forall_euclideanInitialDataCLE_symm_apply_eq_and_norm_le`).
On the line with `ξ = 1` these are `e^{-θ t} cos x`, and at `θ = 2` the solution of
`∂ₜu - 2 ∂ₓ²u = 0`, `u(·, 0) = cos`, is `e^{-2t} cos x`. A uniform bound along the path is what
the a priori estimate of the method of continuity provides
(`TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanInitialDataCLE_symm_le`); here it is computed
directly on the solutions.

## References

* A. Lunardi, *Linear and nonlinear diffusion problems*, Cortona lecture notes, 2004,
  Corollary 4.2.10 (the Cauchy problem in parabolic Hölder spaces by the method of continuity).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity).
-/

public section

noncomputable section

namespace TauCeti.Examples.ParabolicContinuityPath

open Set Real ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal RealInnerProductSpace Laplacian

variable {α T : ℝ≥0} {hT : (0 : ℝ) < T}

/-! ### Separated maps -/

section Separated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The separated map `(x, t) ↦ exp (-μ t) g x` on `E × [0, T]`, for `μ ∈ ℝ` and
`g ∈ C_b^{2,α}(E)`, as an element of `C_b^{2+α,1+α/2}(E × [0, T])`. -/
def separatedMap (hα : α ≤ 1) (μ : ℝ) (g : CkHolderSpace 2 α E ℝ) :
    ParabolicC2HolderSpace α E ℝ hT :=
  ParabolicCkHolderSpace.equivParabolicC2HolderSpace
    ((ContinuousLinearMap.mul ℝ ℝ).compParabolicCkHolder₂ hα
      (ParabolicCkHolderSpace.compSlabTime hα (g := fun t ↦ exp (-μ * t)) (by fun_prop))
      (CkHolderSpace.compSlabSpaceL (hab := hT) g))

theorem separatedMap_def (hα : α ≤ 1) (μ : ℝ) (g : CkHolderSpace 2 α E ℝ) :
    separatedMap (hT := hT) hα μ g =
      ParabolicCkHolderSpace.equivParabolicC2HolderSpace
        ((ContinuousLinearMap.mul ℝ ℝ).compParabolicCkHolder₂ hα
          (ParabolicCkHolderSpace.compSlabTime hα (g := fun t ↦ exp (-μ * t)) (by fun_prop))
          (CkHolderSpace.compSlabSpaceL (hab := hT) g)) := (rfl)

/-- The separated map takes the value `exp (-μ t) g x` at `(x, t)`. -/
@[simp]
theorem separatedMap_apply (hα : α ≤ 1) (μ : ℝ) (g : CkHolderSpace 2 α E ℝ)
    (p : slab (E := E) 0 T) :
    separatedMap (hT := hT) hα μ g p =
      exp (-μ * (p : ParabolicSpaceTime E).time) * g (p : ParabolicSpaceTime E).space := by
  simp [separatedMap]

/-- The separated map has initial trace `g`. -/
@[simp]
theorem spatialTrace_separatedMap (hα : α ≤ 1) (μ : ℝ) (g : CkHolderSpace 2 α E ℝ) :
    spatialTrace (separatedMap (hT := hT) hα μ g) ⟨0, left_mem_Icc.2 hT.le⟩ = g :=
  CkHolderSpace.ext fun x ↦ by simp [spatialTrace_apply, time_slabMk, space_slabMk]

/-- **The norm of a separated map.** For `μ ≥ 0`, the norm of `(x, t) ↦ exp (-μ t) g x` in
`C_b^{2+α,1+α/2}(E × [0, T])` is at most `122472 max (1, μ)² ‖g‖`, whatever `T`. The time factor
and its first two derivatives are bounded by `max (1, μ)²` on `[0, T]`; the constant collects the
bounds of the map of time alone, of the time-independent lift and of the product. -/
theorem norm_separatedMap_le (hα : α ≤ 1) {μ : ℝ} (hμ : 0 ≤ μ) (g : CkHolderSpace 2 α E ℝ) :
    ‖separatedMap (hT := hT) hα μ g‖ ≤ 122472 * max 1 μ ^ 2 * ‖g‖ := by
  -- The time factor and its first two derivatives are bounded by `max (1, μ)²` on `[0, T]`.
  have hM : ∀ r ≤ 2 / 2 + 1, ∀ t ∈ Icc (0 : ℝ) T,
      ‖iteratedDeriv r (fun t ↦ exp (-μ * t)) t‖ ≤ (max 1 μ ^ 2).toNNReal := by
    intro r hr t ht
    have h1 : exp (-μ * t) ≤ 1 := exp_le_one_iff.2 (by nlinarith [ht.1])
    have h2 : μ ^ r ≤ max 1 μ ^ 2 :=
      (pow_le_pow_left₀ hμ (le_max_right 1 μ) r).trans
        (pow_le_pow_right₀ (le_max_left 1 μ) (by omega))
    rw [iteratedDeriv_exp_const_mul, Real.coe_toNNReal _ (by positivity), norm_mul, norm_pow,
      norm_neg, Real.norm_of_nonneg hμ, Real.norm_of_nonneg (exp_pos _).le]
    nlinarith [pow_nonneg hμ r]
  -- The norm of `C_b^{2+α,1+α/2}` is at most the order-two norm, and the product bound applies.
  -- All bounds are elaborated before they are combined: unifying a bound on the norm of
  -- `C_b^{2+α,1+α/2}` against the goal while its arguments are still metavariables fails.
  set v := ParabolicCkHolderSpace.compSlabTime (E := E) (hab := hT) (k := 2) hα
    (g := fun t ↦ exp (-μ * t)) (by fun_prop)
  set w := CkHolderSpace.compSlabSpaceL (hab := hT) g
  have he := ParabolicCkHolderSpace.norm_equivParabolicC2HolderSpace_le
    ((ContinuousLinearMap.mul ℝ ℝ).compParabolicCkHolder₂ hα v w)
  have hvw := ContinuousLinearMap.norm_mul_compParabolicCkHolder₂_apply_le hα v w
  have hv : ‖v‖ ≤ 81 * max 1 μ ^ 2 := by
    have h := ParabolicCkHolderSpace.norm_compSlabTime_le (E := E) (hab := hT) (k := 2) hα
      (g := fun t ↦ exp (-μ * t)) (by fun_prop) hM
    rw [Real.coe_toNNReal _ (by positivity)] at h
    exact h.trans_eq (by norm_num)
  have hw : ‖w‖ ≤ 2 * ‖g‖ := CkHolderSpace.norm_compSlabSpaceL_apply_le g
  have hfin : (21 * ((2 : ℕ) + 1 : ℝ) ^ 2 * 2 ^ 2 * (‖v‖ * ‖w‖) : ℝ) ≤
      122472 * max 1 μ ^ 2 * ‖g‖ := by
    have := norm_nonneg v
    have := norm_nonneg w
    calc (21 * ((2 : ℕ) + 1 : ℝ) ^ 2 * 2 ^ 2 * (‖v‖ * ‖w‖) : ℝ)
        ≤ 756 * ((81 * max 1 μ ^ 2) * (2 * ‖g‖)) := by
          norm_num
          gcongr
      _ = 122472 * max 1 μ ^ 2 * ‖g‖ := by ring
  have hsep : separatedMap (hT := hT) hα μ g =
      ParabolicCkHolderSpace.equivParabolicC2HolderSpace
        ((ContinuousLinearMap.mul ℝ ℝ).compParabolicCkHolder₂ hα v w) := separatedMap_def hα μ g
  rw [hsep]
  exact he.trans (hvw.trans hfin)

end Separated

/-! ### Separated solutions of `∂ₜu - θ Δu = 0` -/

section Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar coefficient matrix `θ I` is uniformly elliptic with constant `θ` when `θ > 0`. -/
theorem exists_pos_forall_mul_norm_sq_le_smul_one {θ : ℝ} (hθ : 0 < θ) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ (p : slab (E := EuclideanSpace ℝ ι) 0 T) (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦
        HolderSpace.const (α := α) ((θ • (1 : Matrix ι ι ℝ)) i j) p).toQuadraticForm' ξ := by
  refine ⟨θ, hθ, fun p ξ ↦ le_of_eq ?_⟩
  have hI : (Matrix.of fun i j ↦
      HolderSpace.const (α := α) ((θ • (1 : Matrix ι ι ℝ)) i j) p) = θ • 1 := by
    ext i j
    simp
  rw [hI, Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- **Separated solutions.** If `g ∈ C_b^{2,α}(ℝⁿ)` satisfies `θ Δg = -μ g`, then the separated map
`(x, t) ↦ exp (-μ t) g x` solves `∂ₜu - θ Δu = 0` on `ℝⁿ × [0, T]`. -/
theorem euclideanParabolicOperatorL_smul_one_separatedMap (hα : α ≤ 1) {θ μ : ℝ}
    {g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ} (hg : ∀ x, θ * Δ (⇑g) x = -μ * g x) :
    euclideanParabolicOperatorL hα (fun i j ↦ HolderSpace.const ((θ • (1 : Matrix ι ι ℝ)) i j))
      0 0 (separatedMap (hT := hT) hα μ g) = 0 := by
  ext p
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  rw [euclideanParabolicOperatorL_smul_one_apply, HolderSpace.zero_apply, slabTime_slabMk,
    space_slabMk]
  -- The time derivative of `exp (-μ s) g x` within `[0, T]`.
  have hd : HasDerivWithinAt (fun s ↦ exp (-μ * s) * g x) (-μ * exp (-μ * t) * g x)
      (Icc (0 : ℝ) T) t :=
    ((((hasDerivAt_id' (t : ℝ)).const_mul (-μ)).exp.mul_const (g x)).congr_deriv
      (by ring)).hasDerivWithinAt
  have ht :
      timeDerivL (separatedMap (hT := hT) hα μ g) (slabMk x t) = -μ * exp (-μ * t) * g x := by
    rw [← derivWithin_eq]
    refine (hd.congr_of_mem (fun s hs ↦ ?_) t.property).derivWithin
      (uniqueDiffOn_Icc hT t t.property)
    simp [timeExtension_def, projIcc_of_mem hT.le hs, time_slabMk, space_slabMk]
  -- The time slice is `exp (-μ t) • g`.
  have hs : (fun y ↦ separatedMap (hT := hT) hα μ g (slabMk y t)) = exp (-μ * t) • ⇑g := by
    funext y
    simp [time_slabMk, space_slabMk]
  rw [ht, hs, InnerProductSpace.laplacian_smul _ (g.contDiff.contDiffAt (n := 2)), smul_eq_mul,
    mul_left_comm, hg x]
  ring

/-- **The separated solution is the solution of the Cauchy problem.** For `θ > 0` and
`g ∈ C_b^{2,α}(ℝⁿ)` with `θ Δg = -μ g`, the solution of `∂ₜu - θ Δu = 0`, `u(·, 0) = g` given by
the initial-data isomorphism is the separated map `(x, t) ↦ exp (-μ t) g x`. -/
theorem euclideanInitialDataCLE_symm_zero_eq_separatedMap (hα₀ : 0 < α) (hα₁ : α < 1) {θ μ : ℝ}
    (hθ : 0 < θ) {g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ}
    (hg : ∀ x, θ * Δ (⇑g) x = -μ * g x) :
    (euclideanInitialDataCLE hα₀ hα₁ hT
        (fun i j ↦ HolderSpace.const ((θ • (1 : Matrix ι ι ℝ)) i j)) 0 0
        (exists_pos_forall_mul_norm_sq_le_smul_one hθ)).symm (0, g) =
      separatedMap hα₁.le μ g := by
  rw [ContinuousLinearEquiv.symm_apply_eq, euclideanInitialDataCLE_apply,
    euclideanParabolicOperatorL_smul_one_separatedMap hα₁.le hg, spatialTrace_separatedMap]

/-- **The plane waves along the method-of-continuity path.** Let `ξ ∈ ℝⁿ` and let
`g ∈ C_b^{2,α}(ℝⁿ)` be the plane wave `cos ⟪ξ, ·⟫`. Along the path of coefficients `a = θ I`,
`1 ≤ θ ≤ 2`, from the heat operator `∂ₜ - Δ` to `∂ₜ - 2 Δ`, the solution of `∂ₜu - θ Δu = 0`,
`u(·, 0) = g` is `exp (-θ ‖ξ‖² t) cos ⟪ξ, x⟫`, and the norms of these solutions in
`C_b^{2+α,1+α/2}(ℝⁿ × [0, T])` are bounded by one constant. -/
theorem exists_forall_euclideanInitialDataCLE_symm_apply_eq_and_norm_le (hα₀ : 0 < α)
    (hα₁ : α < 1) (ξ : EuclideanSpace ℝ ι) {g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ}
    (hg : ⇑g = fun x ↦ cos ⟪ξ, x⟫) :
    ∃ C : ℝ, ∀ (θ : ℝ) (hθ : θ ∈ Icc (1 : ℝ) 2),
      (∀ p : slab (E := EuclideanSpace ℝ ι) 0 T,
        (euclideanInitialDataCLE hα₀ hα₁ hT
            (fun i j ↦ HolderSpace.const ((θ • (1 : Matrix ι ι ℝ)) i j)) 0 0
            (exists_pos_forall_mul_norm_sq_le_smul_one (one_pos.trans_le hθ.1))).symm (0, g) p =
          exp (-(θ * ‖ξ‖ ^ 2) * (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time) *
            cos ⟪ξ, (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).space⟫) ∧
      ‖(euclideanInitialDataCLE hα₀ hα₁ hT
          (fun i j ↦ HolderSpace.const ((θ • (1 : Matrix ι ι ℝ)) i j)) 0 0
          (exists_pos_forall_mul_norm_sq_le_smul_one (one_pos.trans_le hθ.1))).symm (0, g)‖ ≤
        C := by
  refine ⟨122472 * max 1 (2 * ‖ξ‖ ^ 2) ^ 2 * ‖g‖, fun θ hθ ↦ ?_⟩
  -- The plane wave is an eigenfunction: `θ Δg = -(θ ‖ξ‖²) g`.
  have hΔ : ∀ x, θ * Δ (⇑g) x = -(θ * ‖ξ‖ ^ 2) * g x := fun x ↦ by
    rw [hg, laplacian_cos_inner]
    ring
  rw [euclideanInitialDataCLE_symm_zero_eq_separatedMap hα₀ hα₁ (one_pos.trans_le hθ.1) hΔ]
  refine ⟨fun p ↦ by rw [separatedMap_apply, hg], ?_⟩
  have hμ : 0 ≤ θ * ‖ξ‖ ^ 2 := mul_nonneg (zero_le_one.trans hθ.1) (sq_nonneg _)
  refine (norm_separatedMap_le hα₁.le hμ g).trans ?_
  gcongr
  exact hθ.2

end Euclidean

end TauCeti.Examples.ParabolicContinuityPath
