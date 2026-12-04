/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift
import TauCeti.Analysis.Matrix.Contraction
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Analysis.PDE.Regularity.Hessian.Resolvent
import TauCeti.Analysis.PDE.Regularity.Hessian.Sobolev
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.FixedPoint
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Solvability and regularity of Krylov's shifted whole-space equation in `W^{2,p}`

Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `0 < λ ≤ Λ`,
neither symmetric nor continuous in general, whose operators `a(x)` have vanishing mean
oscillation, and let `1 < p < ∞`. This file proves that there is `λ₀ > 0` such that for every
`μ ≥ λ₀` and every `f ∈ Lᵖ(ℝ^{n+1})` the equation

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere in `ℝ^{n+1}`

has exactly one strong solution `u ∈ W^{2,p}(ℝ^{n+1})`
(`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO`). Together with the
a priori estimate
`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`,

`μ ‖u‖_{Lᵖ} + √μ ‖∇u‖_{Lᵖ} + ‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`,

this is Krylov's whole-space theorem for `1 < p < ∞`: for `μ` above both thresholds,
`u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` is a bijection from `W^{2,p}(ℝ^{n+1})` onto `Lᵖ(ℝ^{n+1})` whose inverse
obeys the estimate.

These inverses agree across exponents. For `1 < p, r < ∞` there is `λ₀ > 0` such that for
`μ ≥ λ₀`, solutions `u ∈ W^{2,p}(ℝ^{n+1})` and `w ∈ W^{2,r}(ℝ^{n+1})` of the same equation are
equal almost everywhere
(`TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO`). So the
equation improves integrability: if `u ∈ W^{2,p}(ℝ^{n+1})` and `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u ∈ L^r`, then
`u ∈ W^{2,r}(ℝ^{n+1})`
(`TauCeti.PDE.exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO`). The a
priori estimate alone gives no such conclusion, since it assumes `u ∈ W^{2,r}`. A local strong
solution multiplied by a cutoff solves the shifted equation on the whole space, with the
lower-order terms of the cutoff on the right, which is the form in which this regularity applies
to local solutions.

Without the shift this is the counterpart of Gilbarg–Trudinger's Lemma 9.16 for coefficients of
vanishing mean oscillation: a strong solution `u ∈ W^{2,p}(ℝ^{n+1})` of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` with
`u, f ∈ Lʳ(ℝ^{n+1})` lies in `W^{2,r}(ℝ^{n+1})`, with the same weak Hessian
(`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`). For coefficients uniformly
close to a constant elliptic operator this is
`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le`; coefficients of
vanishing mean oscillation are close to constants only in mean, so the solution operator of `Δ - μ`
alone does not give a contraction.

## The argument

* **The segment.** The coefficients `aₜ = t a + (1 - t) I`, `t ∈ [0, 1]`, are uniformly elliptic
  with the constants `min λ 1` and `max Λ 1`, and have vanishing mean oscillation. So the a priori
  estimate holds for each of them with one constant `C`, above a threshold `λ₀(t)` that depends on
  `t` through the radius below which the mean oscillation of `aₜ` is small.
* **One threshold.** The operators `Lₜ u = ∑ᵢⱼ (aₜ)ᵢⱼ ∂ᵢ∂ⱼu - μ u` satisfy
  `Lₜ u - Lₛ u = (t - s) ∑ᵢⱼ (aᵢⱼ - δᵢⱼ) ∂ᵢ∂ⱼu`, which is at most `K |t - s| ‖D²u‖`. The a priori
  estimate controls `‖D²u‖` by `C ‖Lₜ u‖` with no factor of `μ`, so for
  `|s - t| < 1 / (2 (C K + 1))` the estimate passes from `t` to `s` with the constant `2 C`, at
  every `μ ≥ λ₀(t)`: the radius does not depend on `μ`. Finitely many such neighbourhoods
  cover `[0, 1]`, and the largest of their thresholds serves the whole segment
  (`TauCeti.exists_forall_mem_Icc_le_two_mul_of_forall_mem_Icc`).
* **The method of continuity.** For `μ ≥ 1` this bounds the `W^{2,p}` norm of `u` by `2 C ‖Lₜ u‖`
  uniformly in `t`. At `t = 0` the operator is `Δ - μ`, which is onto
  (`TauCeti.Wkp.smul_valueL_sub_laplacianL_surjective`), so the method of continuity
  (`ContinuousLinearMap.surjective_iff_of_forall_norm_le_lineMap`) makes `L₁` onto, and the bound
  makes it injective.
* **Agreement across exponents.** At `t = 0` the solutions in `W^{2,p}` and in `W^{2,r}` agree,
  since both are convolutions with the heat resolvent kernel
  (`TauCeti.Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq`). If they agree at `t` and
  `C K |t - s| ≤ 1 / 2`, then a solution of `Lₛ v = g` is the fixed point of the contraction
  `z ↦ Lₜ⁻¹ (g + (Lₜ - Lₛ) z)`, since `‖(Lₜ - Lₛ) z‖ ≤ K |t - s| ‖z‖`. The contractions in
  `W^{2,p}` and in `W^{2,r}` preserve agreement, since equal values have equal weak Hessians
  (`TauCeti.Wkp.iteratedGradient_ae_eq_of_value_ae_eq`), so their fixed points agree
  (`TauCeti.Wkp.value_ae_eq_of_contractingWith`). The segment `[0, 1]` is connected, so agreement
  reaches `t = 1` (`TauCeti.Wkp.value_ae_eq_of_lineMap_ae_eq`, applied to the segment
  `Lₜ = lineMap L₀ L₁ t`).

The operators `Lₜ` are built on an arbitrary open set `Ω`, so that the half-space counterpart of
this file uses them too: `u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` is bounded from `W^{2,p}(Ω)` to `Lᵖ(Ω)`
(`TauCeti.PDE.exists_continuousLinearMap_contraction_sub_mul`), the point `lineMap L₀ L₁ t` of the
segment is the operator with the coefficients `t a + (1 - t) I`
(`TauCeti.PDE.ae_sum_mul_inner_sub_mul_eq_lineMap_apply`), its ends differ by at most
`(n + 1)² (Λ + 1) ‖D²u‖` (`TauCeti.PDE.norm_sub_le_mul_norm_iteratedGradient`), and the segments
in `Lᵖ` and in `L^r` agree on functions with equal values
(`TauCeti.PDE.lineMap_apply_ae_eq_of_value_ae_eq`).

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.6.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity) and Lemma 9.16 (agreement of solutions across exponents
  by the same iterates, for continuous coefficients).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

open Matrix

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The segment from the identity to `a` -/

section Segment

variable {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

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

/-- **The shifted operator on an open set.** For a uniformly elliptic coefficient matrix `a` and
`μ ∈ ℝ`, `u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` is a bounded operator from `W^{2,p}(Ω)` to `Lᵖ(Ω)`. -/
theorem exists_continuousLinearMap_contraction_sub_mul
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (μ : ℝ) {lam Lam : ℝ}
    (ha : AEStronglyMeasurable a volume) (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ T : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2 →L[ℝ]
        Lp ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        T u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x := by
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) (A := fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) (Λ := Lam) (b := 0) (β := 0)
    (c := fun _ => -μ) (γ := |μ|) (aestronglyMeasurable_toEuclideanCLM_iff.2 ha).restrict
    (ae_of_all _ fun x => by
      rw [← norm_matrixBilinearForm_eq_norm_toEuclideanCLM]
      exact hell.opNorm_matrixBilinearForm_le (mem_univ x))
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
`∑ᵢⱼ (aᵢⱼ - δᵢⱼ) ∂ᵢ∂ⱼu`, whose norm is at most `(n + 1)² (Λ + 1) ‖D²u‖`. -/
theorem norm_sub_le_mul_norm_iteratedGradient {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {lam Lam : ℝ} (hell : UniformlyEllipticOn univ a lam Lam) {μ : ℝ}
    {T₀ T₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2 →L[ℝ]
      Lp ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      T₀ u x = contraction 1 (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      T₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2) :
    ‖T₁ u - T₀ u‖ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (Lam + 1) * ‖Wkp.iteratedGradient 1 u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hT₀ u, hT₁ u, Lp.coeFn_sub (T₁ u) (T₀ u)] with x h₀ h₁ h₂
  rw [h₂, Pi.sub_apply, h₁, h₀, sub_sub_sub_cancel_right, Real.norm_eq_abs,
    show contraction (a x) (Wkp.iteratedGradient 1 u x) -
        contraction 1 (Wkp.iteratedGradient 1 u x) =
      contraction (a x - 1) (Wkp.iteratedGradient 1 u x) by
        rw [contraction_sub, _root_.sub_apply]]
  refine abs_contraction_le (fun i j => ?_) _
  rw [Matrix.sub_apply]
  refine (abs_sub _ _).trans (add_le_add (hell.abs_apply_le (mem_univ x) i j) ?_)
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

end Segment

/-! ### The segment with one bound -/

/-- **The segment with one bound.** For `1 < p < ∞` and `a` uniformly elliptic with vanishing mean
oscillation there are, for every `μ`, the shifted operators `T₀ μ u = Δu - μ u` and
`T₁ μ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` from `W^{2,p}(ℝ^{n+1})` to `Lᵖ(ℝ^{n+1})`, with
`‖T₁ μ u - T₀ μ u‖ ≤ K ‖D²u‖`, and constants `C ≥ 0` and `λ₀ ≥ 1` such that
`‖u‖ ≤ C ‖lineMap (T₀ μ) (T₁ μ) t u‖` for every `μ ≥ λ₀`, `t ∈ [0, 1]` and
`u ∈ W^{2,p}(ℝ^{n+1})`. -/
private theorem exists_segment (hp : 1 < p) (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ (T₀ T₁ : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2 →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))))
      (K C lam₀ : ℝ), 0 ≤ K ∧ 0 ≤ C ∧ 1 ≤ lam₀ ∧
      (∀ μ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
        T₀ μ u x = contraction 1 (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
      (∀ μ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
        T₁ μ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
      (∀ μ u, ‖T₁ μ u - T₀ μ u‖ ≤ K * ‖Wkp.iteratedGradient 1 u‖) ∧
      ∀ μ : ℝ, lam₀ ≤ μ → ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
        ‖u‖ ≤ C * ‖AffineMap.lineMap (T₀ μ) (T₁ μ) t u‖ := by
  have ha : AEStronglyMeasurable a volume := aestronglyMeasurable_toEuclideanCLM_iff.1
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable
  choose T₀ hT₀ using fun μ : ℝ =>
    exists_continuousLinearMap_contraction_sub_mul (p := p) (Omega := ⊤) μ
      aestronglyMeasurable_const (uniformlyEllipticOn_const_one_one univ)
  choose T₁ hT₁ using fun μ : ℝ =>
    exists_continuousLinearMap_contraction_sub_mul (p := p) (Omega := ⊤) μ ha hell
  set K : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * (Lam + 1)
  have hK : 0 ≤ K := by
    have := hell.upper_nonneg
    positivity
  -- One threshold and one constant for the whole segment.
  obtain ⟨C, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO (n := n)
      hp hp_top (min lam 1) (max Lam 1)
  obtain ⟨lam₀, hest⟩ := exists_forall_mem_Icc_le_two_mul_of_forall_mem_Icc
    (X := fun μ u => μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
      ‖Wkp.iteratedGradient 1 u‖) (D := fun u => ‖Wkp.iteratedGradient 1 u‖)
    (F := fun t μ u => ‖AffineMap.lineMap (T₀ μ) (T₁ μ) t u‖) C.coe_nonneg hK
    (fun u => norm_nonneg _)
    (fun μ hμ u => le_add_of_nonneg_left (add_nonneg (by positivity) (by positivity)))
    (fun s t μ u => by
      -- `‖Lₜ u‖ ≤ ‖Lₛ u‖ + ‖Lₜ u - Lₛ u‖` and `Lₜ u - Lₛ u = (t - s) (T₁ u - T₀ u)`.
      refine (norm_le_norm_add_norm_sub' _
        (AffineMap.lineMap (T₀ μ) (T₁ μ) s u)).trans (add_le_add_right ?_ _)
      rw [ContinuousLinearMap.lineMap_apply_sub_lineMap_apply, norm_smul, Real.norm_eq_abs,
        mul_comm K, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (norm_sub_le_mul_norm_iteratedGradient hell (hT₀ μ) (hT₁ μ) _) (abs_nonneg _))
    fun t ht => by
      obtain ⟨lam₁, -, h⟩ := hC (memVMO_smul_add_one_sub_smul_one hvmo t)
        (uniformlyEllipticOn_smul_add_one_sub_smul_one hell ht)
      refine ⟨lam₁, fun μ hμ u => h μ hμ u _ ?_⟩
      rw [← Measure.ae_restrict_coe_opens_top]
      exact ae_sum_mul_inner_sub_mul_eq_lineMap_apply (hT₀ μ) (hT₁ μ) t u
  refine ⟨T₀, T₁, K, 2 * C, max lam₀ 1, hK, by positivity, le_max_right _ _, hT₀, hT₁,
    fun μ u => norm_sub_le_mul_norm_iteratedGradient hell (hT₀ μ) (hT₁ μ) u,
    fun μ hμ t ht u => ?_⟩
  exact (Wkp.norm_le_mul_norm_add_sqrt_mul_norm_add_norm ((le_max_right _ _).trans hμ) u).trans
    (hest t ht μ ((le_max_left _ _).trans hμ) u)

/-! ### Solvability -/

/-- **`Δ - μ` is onto**, in the form of the shifted operator with the identity matrix. -/
private theorem surjective_of_contraction_one (hp : 1 < p) (hp_top : p ≠ ⊤) {μ : ℝ} (hμ : 0 < μ)
    {T₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hT₀ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      T₀ u x = contraction 1 (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) :
    Function.Surjective T₀ := by
  intro f
  obtain ⟨w, hw⟩ := Wkp.smul_valueL_sub_laplacianL_surjective hp hp_top hμ (-f)
  refine ⟨w, Lp.ext ?_⟩
  have hf := Lp.coeFn_neg f
  rw [← hw] at hf
  have h₀ := hT₀ w
  rw [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top] at hf ⊢
  rw [Measure.ae_restrict_coe_opens_top] at h₀
  filter_upwards [hf, (Wkp.smul_valueL_sub_laplacianL_ae μ w).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top, h₀] with x h₁ h₂ h₃
  rw [h₂, Pi.neg_apply] at h₁
  rw [h₃, contraction_one, traceCLM_apply]
  linarith

/-- **Krylov's shifted whole-space equation is uniquely solvable in `W^{2,p}`.** Let `1 < p < ∞`,
and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose
operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that for every
`μ ≥ λ₀` and every `f ∈ Lᵖ(ℝ^{n+1})` there is exactly one `u ∈ W^{2,p}(ℝ^{n+1})` with

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere.

The solution satisfies the a priori estimate
`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`
once `μ` is also above the threshold of that estimate. -/
theorem exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))),
        ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
          ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x := by
  obtain ⟨T₀, T₁, -, C, lam₀, -, -, hlam₀, hT₀, hT₁, -, hnorm⟩ := exists_segment hp hp_top hvmo hell
  refine ⟨lam₀, zero_lt_one.trans_le hlam₀, fun μ hμ f => ?_⟩
  have hiff : ∀ v, (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 v x
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 v x = f x) ↔
        T₁ μ v = f := fun v => by
    have h₁ := hT₁ μ v
    rw [Measure.ae_restrict_coe_opens_top] at h₁
    rw [Lp.ext_iff, Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top]
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> filter_upwards [h, h₁] with x hx hx'
    · rw [hx', contraction_apply, hx]
    · rw [← hx, hx', contraction_apply]
  -- `Δ - μ` is onto, hence so is `T₁ μ`, by the method of continuity.
  obtain ⟨u, hu⟩ := (ContinuousLinearMap.surjective_iff_of_forall_norm_le_lineMap
    (hnorm μ hμ)).1 (surjective_of_contraction_one hp hp_top
      (zero_lt_one.trans_le (hlam₀.trans hμ)) (hT₀ μ)) f
  refine ⟨u, (hiff u).2 hu, fun v hv => ?_⟩
  have h := hnorm μ hμ 1 (right_mem_Icc.2 zero_le_one) (v - u)
  rw [AffineMap.lineMap_apply_one, map_sub, (hiff v).1 hv, hu, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-! ### Agreement of solutions across exponents -/

/-- **Solutions of Krylov's shifted equation agree across exponents.** Let `1 < p, r < ∞`, and let
`a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose
operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that for `μ ≥ λ₀`,
if `u ∈ W^{2,p}(ℝ^{n+1})` and `w ∈ W^{2,r}(ℝ^{n+1})` satisfy

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` almost everywhere,

then `u = w` almost everywhere. -/
theorem exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x) →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 w := by
  obtain ⟨T₀, T₁, K₁, C₁, lam₁, hK₁, hC₁, hlam₁, hT₀, hT₁, hTK, hnorm₁⟩ :=
    exists_segment hp hp_top hvmo hell
  obtain ⟨T₀', T₁', K₂, C₂, lam₂, hK₂, hC₂, -, hT₀', hT₁', hT'K, hnorm₂⟩ :=
    exists_segment hr hr_top hvmo hell
  refine ⟨max lam₁ lam₂, zero_lt_one.trans_le (hlam₁.trans (le_max_left _ _)),
    fun μ hμ u w h => ?_⟩
  have hμ0 : 0 < μ := zero_lt_one.trans_le (hlam₁.trans ((le_max_left _ _).trans hμ))
  have : ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)], CompleteSpace (⊤ : Submodule ℝ
      (Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ q 2)) :=
    completeSpace_coe_iff_isComplete.2 (by simpa using isComplete_univ)
  rw [← Measure.ae_restrict_coe_opens_top]
  refine Wkp.value_ae_eq_of_lineMap_ae_eq (M := ⊤) (M' := ⊤) (K := K₁ + K₂) (add_nonneg hC₁ hC₂)
    (fun τ z₁ z₂ hz => lineMap_apply_ae_eq_of_value_ae_eq (hT₀ μ) (hT₁ μ) (hT₀' μ) (hT₁' μ) τ hz)
    (fun z => (hTK μ z).trans (mul_le_mul (by linarith) (Wkp.norm_iteratedGradient_le 1 z)
      (norm_nonneg _) (by linarith)))
    (fun z => (hT'K μ z).trans (mul_le_mul (by linarith) (Wkp.norm_iteratedGradient_le 1 z)
      (norm_nonneg _) (by linarith)))
    (fun t ht v _ =>
      (hnorm₁ μ ((le_max_left _ _).trans hμ) t ht v).trans (by gcongr; linarith))
    (fun t ht v _ =>
      (hnorm₂ μ ((le_max_right _ _).trans hμ) t ht v).trans (by gcongr; linarith))
    (fun g => ⟨_, trivial, (surjective_of_contraction_one hp hp_top hμ0 (hT₀ μ) g).choose_spec⟩)
    (fun g => ⟨_, trivial, (surjective_of_contraction_one hr hr_top hμ0 (hT₀' μ) g).choose_spec⟩)
    (fun v _ w _ h₀ => ?_) trivial trivial ?_
  · -- At `t = 0` the operator is `Δ - μ`, and the solutions are convolutions with the heat
    -- resolvent kernel.
    have h₁ := hT₀ μ v
    have h₂ := hT₀' μ w
    rw [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top] at h₀ ⊢
    rw [Measure.ae_restrict_coe_opens_top] at h₁ h₂
    refine Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq hp_top hr_top hμ0 ?_
    filter_upwards [h₀, h₁, h₂] with x hx h₁ h₂
    rw [h₁, h₂, contraction_one, traceCLM_apply, traceCLM_apply] at hx
    linarith
  · have h₁ := hT₁ μ u
    have h₂ := hT₁' μ w
    rw [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top]
    rw [Measure.ae_restrict_coe_opens_top] at h₁ h₂
    filter_upwards [h, h₁, h₂] with x hx h₁ h₂
    rw [h₁, h₂, contraction_apply, contraction_apply]
    exact hx

/-- **`W^{2,r}` regularity for Krylov's shifted equation.** Let `1 < p, r < ∞`, and let `a` be a
coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose operators `a(x)`
have vanishing mean oscillation. Then there is `λ₀ > 0` such that for `μ ≥ λ₀`, if
`u ∈ W^{2,p}(ℝ^{n+1})` satisfies `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere with
`f ∈ L^r(ℝ^{n+1})`, then `u ∈ W^{2,r}(ℝ^{n+1})`: some `w ∈ W^{2,r}(ℝ^{n+1})` equals `u` almost
everywhere. -/
theorem exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u := by
  obtain ⟨lam₁, hlam₁, h₁⟩ :=
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO hp hp_top hr hr_top hvmo
      hell
  obtain ⟨lam₂, -, h₂⟩ := exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO hr hr_top
    hvmo hell
  refine ⟨max lam₁ lam₂, lt_max_of_lt_left hlam₁, fun μ hμ u f hu => ?_⟩
  obtain ⟨w, hw, -⟩ := h₂ μ ((le_max_right _ _).trans hμ) f
  refine ⟨w, (h₁ μ ((le_max_left _ _).trans hμ) u w ?_).symm⟩
  filter_upwards [hu, hw] with x h₁ h₂
  rw [h₁, h₂]

/-- **Integrability gain for coefficients of vanishing mean oscillation** (the counterpart of
Gilbarg–Trudinger, Lemma 9.16, on the whole space). Let `1 < p, r < ∞` and let `a` be a
coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, neither symmetric nor
continuous in general, whose operators `a(x)` have vanishing mean oscillation. Let
`u ∈ W^{2,p}(ℝ^{n+1})` solve

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere, where `u, f ∈ Lʳ(ℝ^{n+1})`.

Then `u ∈ W^{2,r}(ℝ^{n+1})`: its value is the value of an element `v` of `W^{2,r}(ℝ^{n+1})`, and
the weak Hessians of `u` and `v` agree almost everywhere. For coefficients uniformly close to a
constant elliptic operator this is
`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le`. -/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : MemLp f r volume)
    (hur : MemLp (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) r volume)
    (heq : ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫_ℝ = f x) :
    ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
      (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u ∧
      (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume]
        Wkp.iteratedGradient 1 u := by
  obtain ⟨lam₀, -, h⟩ :=
    exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO hp hp_top hr hr_top
      hvmo hell
  have hg : MemLp (fun x => f x - lam₀ * Wkp.value 2 u x) r
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (hf.sub (hur.const_mul lam₀)).mono_measure Measure.restrict_le_self
  obtain ⟨v, hv⟩ := h lam₀ le_rfl u (hg.toLp _) (by
    have hgv : (hg.toLp _ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume]
        fun x => f x - lam₀ * Wkp.value 2 u x := by
      rw [← Measure.ae_restrict_coe_opens_top]
      exact hg.coeFn_toLp
    filter_upwards [heq, hgv] with x hx hx'
    rw [hx, hx'])
  refine ⟨v, hv, ?_⟩
  rw [← Measure.ae_restrict_coe_opens_top] at hv ⊢
  exact Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hv

end PDE

end TauCeti
