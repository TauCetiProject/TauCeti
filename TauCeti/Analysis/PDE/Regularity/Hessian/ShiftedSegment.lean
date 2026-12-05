/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.Regularity.Hessian.Sobolev
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Analysis.Sobolev.Wkp.Chain

/-!
# The segment of shifted operators from `Δ - μ` to `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ - μ`

For a coefficient matrix `a` on `ℝ^{n+1}`, the method of continuity joins the shifted Laplacian
`Δ - μ` to the operator `u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` through the coefficients
`aₜ = t a + (1 - t) I`, `t ∈ [0, 1]`. This file collects what the whole-space and the half-space
solvability theorems for coefficients of vanishing mean oscillation share about this segment. The
operators are built on an arbitrary open set `Ω`.

* `TauCeti.PDE.uniformlyEllipticOn_smul_add_one_sub_smul_one`,
  `TauCeti.PDE.memVMO_smul_add_one_sub_smul_one`: the coefficients `aₜ` are uniformly elliptic
  with the constants `min λ 1` and `max Λ 1`, and have vanishing mean oscillation when `a` has.
* `TauCeti.PDE.exists_continuousLinearMap_contraction_sub_mul`: for measurable, essentially
  bounded `a`, `u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` is bounded from `W^{2,p}(Ω)` to `Lᵖ(Ω)`.
* `TauCeti.PDE.ae_sum_mul_inner_sub_mul_eq_lineMap_apply`: the point `lineMap L₀ L₁ t` of the
  segment is the operator with the coefficients `aₜ`.
* `TauCeti.PDE.norm_sub_le_mul_norm_iteratedGradient`: the ends of the segment differ by at most
  `(n + 1)² (Λ + 1) ‖D²u‖`.
* `TauCeti.PDE.lineMap_apply_ae_eq_of_value_ae_eq`: the segments in `Lᵖ` and in `L^r` agree on
  functions with almost everywhere equal values.
* `TauCeti.PDE.exists_forall_norm_le_mul_norm_lineMap_of_forall_mem_Icc`: if the a priori
  estimate `μ ‖u‖ + √μ ‖∇u‖ + ‖D²u‖ ≤ C ‖Lₜ u‖` holds for each `t` above a threshold depending
  on `t`, then `‖u‖ ≤ 2 C ‖Lₜ u‖` holds above one threshold for the whole segment. The operators
  `Lₜ u - Lₛ u = (t - s) ∑ᵢⱼ (aᵢⱼ - δᵢⱼ) ∂ᵢ∂ⱼu` differ by at most `K |t - s| ‖D²u‖`, and the
  estimate controls `‖D²u‖` with no factor of `μ`, so a radius independent of `μ` lets the
  estimate pass between nearby parameters
  (`TauCeti.exists_forall_mem_Icc_le_two_mul_of_forall_mem_Icc`).

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, proof of Theorem 2.6.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

open Matrix

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-! ### The coefficients along the segment -/

/-- The coefficients `t a + (1 - t) I`, `0 ≤ t ≤ 1`, are uniformly elliptic with the constants
`min λ 1` and `max Λ 1`. -/
theorem uniformlyEllipticOn_smul_add_one_sub_smul_one {lam Lam t : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) (ht : t ∈ Icc (0 : ℝ) 1) :
    UniformlyEllipticOn univ (fun x => t • a x + (1 - t) • 1) (min lam 1) (max Lam 1) := by
  have hone : UniformlyEllipticOn univ (fun _ : EuclideanSpace ℝ (Fin (n + 1)) =>
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) (min lam 1) (max Lam 1) := by
    simpa using uniformlyEllipticOn_const_smul_one (n := Fin (n + 1)) univ (c := 1)
      (lt_min hell.pos one_pos) (min_le_right _ _) (le_max_right _ _)
  exact (hell.mono_constants (lt_min hell.pos one_pos) (min_le_left _ _)
    (le_max_left _ _)).smul_add_one_sub_smul hone (χ := fun _ => t) (fun _ => ht)
    (fun x hx => absurd (mem_univ x) hx)

/-- The coefficients `t a + (1 - t) I` have vanishing mean oscillation when `a` has. -/
theorem memVMO_smul_add_one_sub_smul_one
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) (t : ℝ) :
    MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ)
      (t • a x + (1 - t) • 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) volume := by
  have hone : MemVMO (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => (1 - t) •
      toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) volume := memVMO_const _
  refine ((hvmo.const_smul t).add hone).congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]

/-! ### The shifted operators on an open set -/

/-- **The shifted operator on an open set.** For a coefficient matrix `a`, measurable and
essentially bounded on `Ω`, and `μ ∈ ℝ`, `u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` is a bounded operator from
`W^{2,p}(Ω)` to `Lᵖ(Ω)`. -/
theorem exists_continuousLinearMap_contraction_sub_mul
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (μ : ℝ) {Lam : ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hΛ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ‖toEuclideanCLM (𝕜 := ℝ) (a x)‖ ≤ Lam) :
    ∃ T : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2 →L[ℝ]
        Lp ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        T u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x := by
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) (A := fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) (Λ := Lam) (b := 0) (β := 0)
    (c := fun _ => -μ) (γ := |μ|) (aestronglyMeasurable_toEuclideanCLM_iff.2 ha) hΛ
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
  refine ⟨T, fun u => ?_⟩
  filter_upwards [hT u] with x hx
  rw [hx, contraction_apply_eq_traceCLM, Pi.zero_apply, inner_zero_left, add_zero, neg_mul,
    ← sub_eq_add_neg]

/-- If `T₀` is the shifted operator with the identity matrix and `T₁` the one with `a`, then the
point `lineMap T₀ T₁ t` of the segment between them is the shifted operator with
`t a + (1 - t) I`. -/
theorem ae_sum_mul_inner_sub_mul_eq_lineMap_apply {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {μ : ℝ}
    {T₀ T₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2 →L[ℝ]
      Lp ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      T₀ u x = contraction 1 (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      T₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) (t : ℝ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, (t • a x + (1 - t) • 1) i j *
        ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ -
          μ * Wkp.value 2 u x = AffineMap.lineMap T₀ T₁ t u x := by
  rw [AffineMap.lineMap_apply_module, _root_.add_apply, _root_.smul_apply, _root_.smul_apply]
  filter_upwards [hT₀ u, hT₁ u, Lp.coeFn_add ((1 - t) • T₀ u) (t • T₁ u),
    Lp.coeFn_smul (1 - t) (T₀ u), Lp.coeFn_smul t (T₁ u)] with x h₀ h₁ h₂ h₃ h₄
  rw [h₂, Pi.add_apply, h₃, h₄, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h₀, h₁,
    ← contraction_apply, contraction_add, contraction_smul, contraction_smul]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The shifted operators with `a` and with the identity matrix differ by
`∑ᵢⱼ (aᵢⱼ - δᵢⱼ) ∂ᵢ∂ⱼu`, whose norm is at most `(n + 1)² (Λ + 1) ‖D²u‖` when `|aᵢⱼ| ≤ Λ`
almost everywhere on `Ω`. -/
theorem norm_sub_le_mul_norm_iteratedGradient {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {Lam : ℝ} (hΛ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∀ i j, |a x i j| ≤ Lam) {μ : ℝ}
    {T₀ T₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2 →L[ℝ]
      Lp ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      T₀ u x = contraction 1 (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      T₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2) :
    ‖T₁ u - T₀ u‖ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (Lam + 1) * ‖Wkp.iteratedGradient 1 u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hT₀ u, hT₁ u, Lp.coeFn_sub (T₁ u) (T₀ u), hΛ] with x h₀ h₁ h₂ hx
  rw [h₂, Pi.sub_apply, h₁, h₀, sub_sub_sub_cancel_right, Real.norm_eq_abs,
    show contraction (a x) (Wkp.iteratedGradient 1 u x) -
        contraction 1 (Wkp.iteratedGradient 1 u x) =
      contraction (a x - 1) (Wkp.iteratedGradient 1 u x) by
        rw [contraction_sub, _root_.sub_apply]]
  refine abs_contraction_le (fun i j => ?_) _
  rw [Matrix.sub_apply]
  refine (abs_sub _ _).trans (add_le_add (hx i j) ?_)
  rw [Matrix.one_apply]
  split_ifs <;> simp

/-- The points of the segments of shifted operators in `Lᵖ` and in `L^r` agree on functions with
almost everywhere equal values, since these have almost everywhere equal Hessians. -/
theorem lineMap_apply_ae_eq_of_value_ae_eq {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {r : ℝ≥0∞} [Fact (1 ≤ r)] {μ : ℝ}
    {T₀ T₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2 →L[ℝ]
      Lp ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {T₀' T₁' : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega r 2 →L[ℝ]
      Lp ℝ r (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      T₀ u x = contraction 1 (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      T₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hT₀' : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      T₀' u x = contraction 1 (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hT₁' : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      T₁' u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) (t : ℝ)
    {z₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2}
    {z₂ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega r 2}
    (hz : (Wkp.value 2 z₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] Wkp.value 2 z₂) :
    ⇑(AffineMap.lineMap T₀ T₁ t z₁) =ᵐ[volume.restrict
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] ⇑(AffineMap.lineMap T₀' T₁' t z₂) := by
  filter_upwards [ae_sum_mul_inner_sub_mul_eq_lineMap_apply hT₀ hT₁ t z₁,
    ae_sum_mul_inner_sub_mul_eq_lineMap_apply hT₀' hT₁' t z₂, hz,
    Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hz] with x h₁ h₂ h₃ h₄
  rw [← h₁, ← h₂, h₃, h₄]

/-! ### The segment with one bound -/

open scoped Matrix.Norms.L2Operator in
/-- **The segment with one bound.** Let `a` be a measurable coefficient matrix on `ℝ^{n+1}` with
`‖a(x)‖ ≤ Λ` almost everywhere, and let `P Ω u` single out the admissible functions
`u ∈ W^{2,p}(Ω)` on open sets `Ω`, for instance the functions on the whole space or those with
zero boundary values on a half-space. Suppose that for each `t ∈ [0, 1]` there is a threshold above
which every admissible solution of `∑ᵢⱼ (t aᵢⱼ + (1 - t) δᵢⱼ) ∂ᵢ∂ⱼu - μ u = f` satisfies

`μ ‖u‖_{Lᵖ} + √μ ‖∇u‖_{Lᵖ} + ‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`,

with `C` independent of `t`. Then there are, for every `μ` and every open `Ω`, the shifted
operators `T₀ μ Ω u = Δu - μ u` and `T₁ μ Ω u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` from `W^{2,p}(Ω)` to
`Lᵖ(Ω)`, and one threshold `λ₀ ≥ 1` such that `‖u‖ ≤ 2 C ‖lineMap (T₀ μ Ω) (T₁ μ Ω) t u‖` for
every `μ ≥ λ₀`, `t ∈ [0, 1]` and admissible `u`. -/
theorem exists_forall_norm_le_mul_norm_lineMap_of_forall_mem_Icc {Lam C : ℝ} (hC : 0 ≤ C)
    (ha : AEStronglyMeasurable a volume) (hΛ : ∀ᵐ x, ‖toEuclideanCLM (𝕜 := ℝ) (a x)‖ ≤ Lam)
    (P : ∀ Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))),
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2 → Prop)
    (hest : ∀ t ∈ Icc (0 : ℝ) 1, ∃ lam₁ : ℝ, ∀ μ : ℝ, lam₁ ≤ μ →
      ∀ (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
        (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : Lp ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))),
        P Omega u →
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, (t • a x + (1 - t) • 1) i j *
            ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖) :
    ∃ (T₀ T₁ : ∀ (_ : ℝ) (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
        Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2 →L[ℝ]
          Lp ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
      (lam₀ : ℝ), 1 ≤ lam₀ ∧
      (∀ μ Omega u, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        T₀ μ Omega u x = contraction 1 (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
      (∀ μ Omega u, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        T₁ μ Omega u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
      ∀ μ : ℝ, lam₀ ≤ μ → ∀ t ∈ Icc (0 : ℝ) 1, ∀ Omega u, P Omega u →
        ‖u‖ ≤ 2 * C * ‖AffineMap.lineMap (T₀ μ Omega) (T₁ μ Omega) t u‖ := by
  choose T₀ hT₀ using fun (μ : ℝ) (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) =>
    exists_continuousLinearMap_contraction_sub_mul (p := p) (Omega := Omega)
      (a := fun _ => 1) μ aestronglyMeasurable_const (ae_of_all _ fun _ => le_rfl)
  choose T₁ hT₁ using fun (μ : ℝ) (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) =>
    exists_continuousLinearMap_contraction_sub_mul (p := p) (Omega := Omega) μ ha.restrict
      (ae_restrict_of_ae hΛ)
  -- An entry of a matrix is at most its operator norm on Euclidean space.
  have hentry : ∀ᵐ x, ∀ i j, |a x i j| ≤ Lam := hΛ.mono fun x hx i j => by
    have h := norm_apply_le_l2_opNorm (a x) i j
    rw [← l2_opNorm_toEuclideanCLM, Real.norm_eq_abs] at h
    exact h.trans hx
  set K : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * (Lam + 1)
  have hK : 0 ≤ K := by
    obtain ⟨x, hx⟩ := hΛ.exists
    have := (norm_nonneg _).trans hx
    positivity
  -- The admissible functions, indexed by their open set.
  obtain ⟨lam₀, hlam₀⟩ := exists_forall_mem_Icc_le_two_mul_of_forall_mem_Icc
    (ι := Σ Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))),
      {u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2 // P Omega u})
    (X := fun μ i => μ * ‖Wkp.value 2 i.snd.val‖ +
      √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 i.snd.val)‖ +
        ‖Wkp.iteratedGradient 1 i.snd.val‖) (D := fun i => ‖Wkp.iteratedGradient 1 i.snd.val‖)
    (F := fun t μ i => ‖AffineMap.lineMap (T₀ μ i.fst) (T₁ μ i.fst) t i.snd.val‖) hC hK
    (fun i => norm_nonneg _)
    (fun μ hμ i => le_add_of_nonneg_left (add_nonneg (by positivity) (by positivity)))
    (fun s t μ i => by
      -- `‖Lₜ u‖ ≤ ‖Lₛ u‖ + ‖Lₜ u - Lₛ u‖` and `Lₜ u - Lₛ u = (t - s) (T₁ u - T₀ u)`.
      refine (norm_le_norm_add_norm_sub' _
        (AffineMap.lineMap (T₀ μ i.fst) (T₁ μ i.fst) s i.snd.val)).trans (add_le_add_right ?_ _)
      rw [ContinuousLinearMap.lineMap_apply_sub_lineMap_apply, norm_smul, Real.norm_eq_abs,
        mul_comm K, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_sub_le_mul_norm_iteratedGradient
        (ae_restrict_of_ae hentry) (hT₀ μ i.fst) (hT₁ μ i.fst) _) (abs_nonneg _))
    fun t ht => by
      obtain ⟨lam₁, h⟩ := hest t ht
      exact ⟨lam₁, fun μ hμ i => h μ hμ i.fst i.snd.val _ i.snd.property
        (ae_sum_mul_inner_sub_mul_eq_lineMap_apply (hT₀ μ i.fst) (hT₁ μ i.fst) t i.snd.val)⟩
  refine ⟨T₀, T₁, max lam₀ 1, le_max_right _ _, hT₀, hT₁, fun μ hμ t ht Omega u hu => ?_⟩
  exact (Wkp.norm_le_mul_norm_add_sqrt_mul_norm_add_norm ((le_max_right _ _).trans hμ) u).trans
    (hlam₀ t ht μ ((le_max_left _ _).trans hμ) ⟨Omega, u, hu⟩)

end PDE

end TauCeti
