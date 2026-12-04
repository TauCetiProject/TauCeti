/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Resolvent
public import TauCeti.Analysis.PDE.Regularity.Hessian.ShiftedSolvability
public import TauCeti.Analysis.Sobolev.Wkp.FirstOrderZero
import TauCeti.Analysis.Matrix.Contraction
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Analysis.PDE.Regularity.Hessian.Sobolev
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.FixedPoint
import TauCeti.Analysis.Sobolev.Wkp.Interpolation

/-!
# The shifted equation on a half-space for coefficients of vanishing mean oscillation

Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `0 < λ ≤ Λ`,
neither symmetric nor continuous in general, whose operators `a(x)` have vanishing mean
oscillation, let `2 < p < ∞`, and let `H = {x | c₀ < ⟪x, ν⟫}`, `ν ≠ 0`, be a half-space. This file
proves that there is `λ₀ > 0`, independent of `H`, such that for every `μ ≥ λ₀` and every
`f ∈ Lᵖ(H)` the Dirichlet problem

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere in `H`, `u = 0` on `∂H`,

has exactly one strong solution `u ∈ W^{2,p}(H) ∩ W^{1,p}_0(H)`
(`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`).
Together with the a priori estimate
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`
(in the `TauCeti.PDE` namespace) this is the half-space counterpart of Krylov's whole-space theorem
(`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO`).

The solutions agree across exponents: for `2 < p, r < ∞`, solutions in
`W^{2,p}(H) ∩ W^{1,p}_0(H)` and in `W^{2,r}(H) ∩ W^{1,r}_0(H)` of the same equation are equal almost
everywhere
(`TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO_of_inner_lt`). So
the equation improves integrability up to the boundary: a strong solution
`u ∈ W^{2,p}(H) ∩ W^{1,p}_0(H)` of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` with `u, f ∈ Lʳ(H)` lies in
`W^{2,r}(H) ∩ W^{1,r}_0(H)`, with the same weak Hessian
(`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO_of_inner_lt`). This is the
counterpart of Gilbarg–Trudinger's Lemma 9.16 up to a flat boundary for coefficients of vanishing
mean oscillation; for coefficients uniformly close to a constant elliptic operator it is
`TauCeti.exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_norm_sub_le_of_normalHalfSpace`. After a
cutoff near a boundary point and a chart flattening the boundary, it is the boundary step of
global `W^{2,r}` regularity for the Dirichlet problem with coefficients of vanishing mean
oscillation, as the whole-space statement
`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO` is its interior step.

The odd reflection that reduces the Laplacian on a half-space to the whole space changes the sign
of the mixed entries `a₁ⱼ` of a variable coefficient below the hyperplane, so the reflected
coefficient need not have vanishing mean oscillation, and the whole-space theorem does not apply to
it. The argument is repeated on the half-space instead, with the half-space estimate.

## The argument

* **The segment.** The coefficients `aₜ = t a + (1 - t) I`, `t ∈ [0, 1]`, are uniformly elliptic
  with the constants `min λ 1` and `max Λ 1`, and have vanishing mean oscillation, so the
  half-space estimate holds for each of them with one constant `C`, above a threshold depending on
  `t`. The operators `Lₜ u = ∑ᵢⱼ (aₜ)ᵢⱼ ∂ᵢ∂ⱼu - μ u` differ by
  `Lₜ u - Lₛ u = (t - s) ∑ᵢⱼ (aᵢⱼ - δᵢⱼ) ∂ᵢ∂ⱼu`, which is at most `K |t - s| ‖D²u‖`, and the
  estimate controls `‖D²u‖` with no factor of `μ`, so one threshold serves the whole segment
  (`TauCeti.exists_forall_mem_Icc_le_two_mul_of_forall_mem_Icc`).
* **The method of continuity.** At `t = 0` the operator is `Δ - μ`, which maps
  `W^{2,p}(H) ∩ W^{1,p}_0(H)` onto `Lᵖ(H)`
  (`TauCeti.Wkp.exists_firstOrder_mem_w1p0Submodule_and_smul_value_sub_trace_ae_eq_of_inner_lt`), so
  the method of continuity on that space
  (`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap`)
  solves the problem for `L₁`.
* **Agreement across exponents.** At `t = 0` solutions in `W^{2,p}` and in `W^{2,r}` agree, by the
  odd reflection to the whole space
  (`TauCeti.Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq_of_inner_lt`). If they agree at `t` and
  `C K |t - s| ≤ 1 / 2`, a solution of `Lₛ v = g` is the fixed point of the contraction
  `z ↦ Lₜ⁻¹ (g + Lₜ z - Lₛ z)` of `W^{2,p}(H)`, whose values lie in `W^{2,p}(H) ∩ W^{1,p}_0(H)`. The
  contractions in `W^{2,p}` and in `W^{2,r}` preserve agreement, since equal values have equal
  weak Hessians (`TauCeti.Wkp.iteratedGradient_ae_eq_of_value_ae_eq`), so their fixed points agree
  (`TauCeti.Wkp.value_ae_eq_of_contractingWith`). The segment `[0, 1]` is connected, so agreement
  reaches `t = 1` (`TauCeti.Wkp.value_ae_eq_of_lineMap_ae_eq`, with the subspaces of functions with
  zero boundary values).

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.6 (the whole-space theorem whose
  half-space counterpart this is).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity) and Lemma 9.16 (agreement of solutions across exponents
  by the same iterates, for continuous coefficients).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

open Matrix Wkp

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### The operators `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` on an open set -/

/-- **The shifted operator on an open set.** For a uniformly elliptic coefficient matrix `a` and
`μ ∈ ℝ`, `u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` is a bounded operator from `W^{2,p}(Ω)` to `Lᵖ(Ω)`. -/
private theorem exists_continuousLinearMap_contraction_sub_mul {Omega : Opens E} (μ : ℝ)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : AEStronglyMeasurable a volume) (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ T : Wkp (volume : Measure E) Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E)),
      ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
        T u x = contraction (a x) (iteratedGradient 1 u x) - μ * value 2 u x := by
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
private theorem lineMap_apply_ae {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {μ : ℝ}
    {T₀ T₁ : Wkp (volume : Measure E) Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E))}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = contraction 1 (iteratedGradient 1 u x) - μ * value 2 u x)
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₁ u x = contraction (a x) (iteratedGradient 1 u x) - μ * value 2 u x) (t : ℝ)
    (u : Wkp (volume : Measure E) Omega p 2) :
    ∀ᵐ x ∂volume.restrict (Omega : Set E), ∑ i, ∑ j, (t • a x + (1 - t) • 1) i j *
      ⟪iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ -
        μ * value 2 u x = AffineMap.lineMap T₀ T₁ t u x := by
  rw [AffineMap.lineMap_apply_module, _root_.add_apply, _root_.smul_apply, _root_.smul_apply]
  filter_upwards [hT₀ u, hT₁ u, Lp.coeFn_add ((1 - t) • T₀ u) (t • T₁ u),
    Lp.coeFn_smul (1 - t) (T₀ u), Lp.coeFn_smul t (T₁ u)] with x h₀ h₁ h₂ h₃ h₄
  rw [h₂, Pi.add_apply, h₃, h₄, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h₀, h₁,
    ← contraction_apply, contraction_add, contraction_smul, contraction_smul]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The two ends of the segment differ by `∑ᵢⱼ (aᵢⱼ - δᵢⱼ) ∂ᵢ∂ⱼu`, whose norm is at most
`(n + 1)² (Λ + 1) ‖D²u‖`. -/
private theorem norm_sub_le_of_contraction {Omega : Opens E}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) {μ : ℝ}
    {T₀ T₁ : Wkp (volume : Measure E) Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E))}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = contraction 1 (iteratedGradient 1 u x) - μ * value 2 u x)
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₁ u x = contraction (a x) (iteratedGradient 1 u x) - μ * value 2 u x)
    (u : Wkp (volume : Measure E) Omega p 2) :
    ‖T₁ u - T₀ u‖ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (Lam + 1) * ‖iteratedGradient 1 u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hT₀ u, hT₁ u, Lp.coeFn_sub (T₁ u) (T₀ u)] with x h₀ h₁ h₂
  rw [h₂, Pi.sub_apply, h₁, h₀, sub_sub_sub_cancel_right, Real.norm_eq_abs,
    show contraction (a x) (iteratedGradient 1 u x) - contraction 1 (iteratedGradient 1 u x) =
      contraction (a x - 1) (iteratedGradient 1 u x) by
        rw [contraction_sub, _root_.sub_apply]]
  refine abs_contraction_le (fun i j => ?_) _
  rw [Matrix.sub_apply]
  refine (abs_sub _ _).trans (add_le_add (hell.abs_apply_le (mem_univ x) i j) ?_)
  rw [Matrix.one_apply]
  split_ifs <;> simp

/-- The points of the segments of shifted operators in `Lᵖ` and in `L^r` agree on functions with
almost everywhere equal values, since these have almost everywhere equal Hessians. -/
private theorem lineMap_ae_eq_of_value_ae_eq {Omega : Opens E}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {μ : ℝ}
    {T₀ T₁ : Wkp (volume : Measure E) Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E))}
    {T₀' T₁' : Wkp (volume : Measure E) Omega r 2 →L[ℝ] Lp ℝ r (volume.restrict (Omega : Set E))}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = contraction 1 (iteratedGradient 1 u x) - μ * value 2 u x)
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₁ u x = contraction (a x) (iteratedGradient 1 u x) - μ * value 2 u x)
    (hT₀' : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀' u x = contraction 1 (iteratedGradient 1 u x) - μ * value 2 u x)
    (hT₁' : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₁' u x = contraction (a x) (iteratedGradient 1 u x) - μ * value 2 u x) (t : ℝ)
    {z₁ : Wkp (volume : Measure E) Omega p 2} {z₂ : Wkp (volume : Measure E) Omega r 2}
    (hz : (value 2 z₁ : E → ℝ) =ᵐ[volume.restrict (Omega : Set E)] value 2 z₂) :
    ⇑(AffineMap.lineMap T₀ T₁ t z₁) =ᵐ[volume.restrict (Omega : Set E)]
      ⇑(AffineMap.lineMap T₀' T₁' t z₂) := by
  filter_upwards [lineMap_apply_ae hT₀ hT₁ t z₁, lineMap_apply_ae hT₀' hT₁' t z₂, hz,
    iteratedGradient_ae_eq_of_value_ae_eq 1 hz] with x h₁ h₂ h₃ h₄
  rw [← h₁, ← h₂, h₃, h₄]

/-! ### The segment with one threshold -/

/-- **The segment with one threshold.** For `2 < p < ∞` and `a` uniformly elliptic with vanishing
mean oscillation there are, for every `μ` and every open `H`, the shifted operators
`T₀ μ H u = Δu - μ u` and `T₁ μ H u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` from `W^{2,p}(H)` to `Lᵖ(H)`, with
`‖T₁ μ H u - T₀ μ H u‖ ≤ K ‖D²u‖`, and constants `C ≥ 0` and `λ₀ ≥ 1` such that
`‖u‖ ≤ C ‖lineMap (T₀ μ H) (T₁ μ H) t u‖` for every `μ ≥ λ₀`, `t ∈ [0, 1]`, every half-space
`H = {x | c₀ < ⟪x, ν⟫}` and every `u ∈ W^{2,p}(H) ∩ W^{1,p}_0(H)`. -/
private theorem exists_segment (hp : 2 < p) (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ (T₀ T₁ : ∀ (_ : ℝ) (H : Opens E),
        Wkp (volume : Measure E) H p 2 →L[ℝ] Lp ℝ p (volume.restrict (H : Set E)))
      (K C lam₀ : ℝ), 0 ≤ K ∧ 0 ≤ C ∧ 1 ≤ lam₀ ∧
      (∀ μ H u, ∀ᵐ x ∂volume.restrict (H : Set E),
        T₀ μ H u x = contraction 1 (iteratedGradient 1 u x) - μ * value 2 u x) ∧
      (∀ μ H u, ∀ᵐ x ∂volume.restrict (H : Set E),
        T₁ μ H u x = contraction (a x) (iteratedGradient 1 u x) - μ * value 2 u x) ∧
      (∀ μ H u, ‖T₁ μ H u - T₀ μ H u‖ ≤ K * ‖iteratedGradient 1 u‖) ∧
      ∀ μ : ℝ, lam₀ ≤ μ → ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure E) H p 2, firstOrder 1 u ∈ w1p0Submodule volume H p →
        ‖u‖ ≤ C * ‖AffineMap.lineMap (T₀ μ H) (T₁ μ H) t u‖ := by
  have ha : AEStronglyMeasurable a volume := aestronglyMeasurable_toEuclideanCLM_iff.1
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable
  choose T₀ hT₀ using fun (μ : ℝ) (H : Opens E) =>
    exists_continuousLinearMap_contraction_sub_mul (p := p) (Omega := H) μ
      aestronglyMeasurable_const
      (uniformlyEllipticOn_const_one_one univ)
  choose T₁ hT₁ using fun (μ : ℝ) (H : Opens E) =>
    exists_continuousLinearMap_contraction_sub_mul (p := p) (Omega := H) μ ha hell
  set K : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * (Lam + 1)
  have hK : 0 ≤ K := by
    have := hell.upper_nonneg
    positivity
  obtain ⟨C, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt
      (n := n) hp hp_top (min lam 1) (max Lam 1)
  -- The functions on half-spaces vanishing on the boundary, indexed by their half-space.
  obtain ⟨lam₀, hest⟩ := exists_forall_mem_Icc_le_two_mul_of_forall_mem_Icc
    (ι := Σ H : Opens E, {u : Wkp (volume : Measure E) H p 2 //
      (∃ ν : E, ∃ c₀ : ℝ, ν ≠ 0 ∧ ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) ∧
        firstOrder 1 u ∈ w1p0Submodule volume H p})
    (X := fun μ i => μ * ‖value 2 i.snd.val‖ + √μ * ‖iteratedGradient 0 (lowerOrder 1 i.snd.val)‖ +
      ‖iteratedGradient 1 i.snd.val‖) (D := fun i => ‖iteratedGradient 1 i.snd.val‖)
    (F := fun t μ i => ‖AffineMap.lineMap (T₀ μ i.fst) (T₁ μ i.fst) t i.snd.val‖) C.coe_nonneg hK
    (fun i => norm_nonneg _)
    (fun μ hμ i => le_add_of_nonneg_left (add_nonneg (by positivity) (by positivity)))
    (fun s t μ i => by
      -- `‖Lₜ u‖ ≤ ‖Lₛ u‖ + ‖Lₜ u - Lₛ u‖` and `Lₜ u - Lₛ u = (t - s) (T₁ u - T₀ u)`.
      refine (norm_le_norm_add_norm_sub' _
        (AffineMap.lineMap (T₀ μ i.fst) (T₁ μ i.fst) s i.snd.val)).trans (add_le_add_right ?_ _)
      rw [ContinuousLinearMap.lineMap_apply_sub_lineMap_apply, norm_smul, Real.norm_eq_abs,
        mul_comm K, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (norm_sub_le_of_contraction hell (hT₀ μ i.fst) (hT₁ μ i.fst) _) (abs_nonneg _))
    fun t ht => by
      obtain ⟨lam₁, -, h⟩ := hC (memVMO_smul_add_one_sub_smul_one hvmo t)
        (uniformlyEllipticOn_smul_add_one_sub_smul_one hell ht)
      refine ⟨lam₁, fun μ hμ i => ?_⟩
      obtain ⟨H, u, ⟨ν, c₀, hν, hH⟩, hu⟩ := i
      exact h μ hμ hν hH u hu _ (lineMap_apply_ae (hT₀ μ H) (hT₁ μ H) t u)
  refine ⟨T₀, T₁, K, 2 * C, max lam₀ 1, hK, by positivity, le_max_right _ _, hT₀, hT₁,
    fun μ H u => norm_sub_le_of_contraction hell (hT₀ μ H) (hT₁ μ H) u,
    fun μ hμ t ht H ν c₀ hν hH u hu => ?_⟩
  exact (Wkp.norm_le_mul_norm_add_sqrt_mul_norm_add_norm ((le_max_right _ _).trans hμ) u).trans
    (hest t ht μ ((le_max_left _ _).trans hμ) ⟨H, u, ⟨ν, c₀, hν, hH⟩, hu⟩)

/-! ### Solvability -/

/-- **`Δ - μ` is onto from `W^{2,p}(H) ∩ W^{1,p}_0(H)`**, in the form of the shifted operator with
the identity matrix. -/
private theorem exists_firstOrder_mem_w1p0Submodule_and_eq_of_contraction_one (hp : 1 < p)
    (hp_top : p ≠ ⊤) {H : Opens E} {ν : E} {c₀ : ℝ} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) {μ : ℝ} (hμ : 0 < μ)
    {T₀ : Wkp (volume : Measure E) H p 2 →L[ℝ] Lp ℝ p (volume.restrict (H : Set E))}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (H : Set E),
      T₀ u x = contraction 1 (iteratedGradient 1 u x) - μ * value 2 u x)
    (g : Lp ℝ p (volume.restrict (H : Set E))) :
    ∃ u, firstOrder 1 u ∈ w1p0Submodule volume H p ∧ T₀ u = g := by
  obtain ⟨u, hu0, hu⟩ :=
    exists_firstOrder_mem_w1p0Submodule_and_smul_value_sub_trace_ae_eq_of_inner_lt hp hp_top hν hH
      hμ (-g)
  refine ⟨u, hu0, Lp.ext ?_⟩
  filter_upwards [hT₀ u, hu, Lp.coeFn_neg g] with x h₁ h₂ h₃
  rw [h₁, contraction_one, traceCLM_apply]
  rw [h₃, Pi.neg_apply] at h₂
  linarith

/-- **The shifted equation on a half-space is uniquely solvable in `W^{2,p} ∩ W^{1,p}_0`.** Let
`2 < p < ∞`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants
`λ, Λ`, whose operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that
for every `μ ≥ λ₀`, every half-space `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0` and every
`f ∈ Lᵖ(H)` there is exactly one `u ∈ W^{2,p}(H)` whose first-order part lies in `W^{1,p}_0(H)`
and with

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere on `H`.

The threshold does not depend on `H`. The solution satisfies the a priori estimate
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`
(in the `TauCeti.PDE` namespace) once `μ` is also above the threshold of that estimate. -/
theorem exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt (hp : 2 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ f : Lp ℝ p (volume.restrict (H : Set E)),
        ∃! u : Wkp (volume : Measure E) H p 2, firstOrder 1 u ∈ w1p0Submodule volume H p ∧
          ∀ᵐ x ∂volume.restrict (H : Set E), ∑ i, ∑ j, a x i j *
            ⟪iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ -
              μ * value 2 u x = f x := by
  obtain ⟨T₀, T₁, -, C, lam₀, -, -, hlam₀, hT₀, hT₁, -, hnorm⟩ := exists_segment hp hp_top hvmo hell
  refine ⟨lam₀, zero_lt_one.trans_le hlam₀, fun μ hμ H ν c₀ hν hH f => ?_⟩
  have hiff : ∀ u : Wkp (volume : Measure E) H p 2, (∀ᵐ x ∂volume.restrict (H : Set E),
      ∑ i, ∑ j, a x i j * ⟪iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ - μ * value 2 u x = f x) ↔ T₁ μ H u = f := fun u => by
    rw [Lp.ext_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> filter_upwards [h, hT₁ μ H u] with x hx hx'
    · rw [hx', contraction_apply, hx]
    · rw [← hx, hx', contraction_apply]
  refine (existsUnique_congr fun u => and_congr_right fun _ => hiff u).2
    (existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap
      (fun t ht => ⟨C, fun u hu => hnorm μ hμ t ht hν hH u hu⟩)
      (exists_firstOrder_mem_w1p0Submodule_and_eq_of_contraction_one
        (ENNReal.one_lt_two.trans hp) hp_top hν hH (zero_lt_one.trans_le (hlam₀.trans hμ))
        (hT₀ μ H)) f)

/-! ### Agreement of solutions across exponents -/

/-- **Solutions of the shifted equation on a half-space agree across exponents.** Let
`2 < p, r < ∞`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants
`λ, Λ`, whose operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that
for `μ ≥ λ₀` and every half-space `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, if `u ∈ W^{2,p}(H)` and
`w ∈ W^{2,r}(H)` have first-order parts in `W^{1,p}_0(H)` and `W^{1,r}_0(H)` and satisfy

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` almost everywhere on `H`,

then `u = w` almost everywhere on `H`. -/
theorem exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO_of_inner_lt
    (hp : 2 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hr_top : r ≠ ⊤)
    {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ (u : Wkp (volume : Measure E) H p 2) (w : Wkp (volume : Measure E) H r 2),
        firstOrder 1 u ∈ w1p0Submodule volume H p → firstOrder 1 w ∈ w1p0Submodule volume H r →
        (∀ᵐ x ∂volume.restrict (H : Set E), ∑ i, ∑ j, a x i j *
            ⟪iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ -
              μ * value 2 u x =
          ∑ i, ∑ j, a x i j *
            ⟪iteratedGradient 1 w x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ -
              μ * value 2 w x) →
        (value 2 u : E → ℝ) =ᵐ[volume.restrict (H : Set E)] value 2 w := by
  obtain ⟨T₀, T₁, K₁, C₁, lam₁, hK₁, hC₁, hlam₁, hT₀, hT₁, hTK₁, hnorm₁⟩ :=
    exists_segment hp hp_top hvmo hell
  obtain ⟨T₀', T₁', K₂, C₂, lam₂, hK₂, hC₂, -, hT₀', hT₁', hTK₂, hnorm₂⟩ :=
    exists_segment hr hr_top hvmo hell
  refine ⟨max lam₁ lam₂, zero_lt_one.trans_le (hlam₁.trans (le_max_left _ _)),
    fun μ hμ H ν c₀ hν hH u w hu hw h => ?_⟩
  have hμ0 : 0 < μ := zero_lt_one.trans_le (hlam₁.trans ((le_max_left _ _).trans hμ))
  have hK : ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] {K : ℝ} {S₀ S₁ : Wkp (volume : Measure E) H q 2 →L[ℝ]
      Lp ℝ q (volume.restrict (H : Set E))},
      (∀ z, ‖S₁ z - S₀ z‖ ≤ K * ‖iteratedGradient 1 z‖) → K ≤ K₁ + K₂ →
        ∀ z, ‖S₁ z - S₀ z‖ ≤ (K₁ + K₂) * ‖z‖ := fun hS hKle z =>
    (hS z).trans (mul_le_mul hKle (norm_iteratedGradient_le 1 z) (norm_nonneg _)
      (by linarith))
  refine value_ae_eq_of_lineMap_ae_eq (M := firstOrderW1p0Submodule volume H p 1)
    (M' := firstOrderW1p0Submodule volume H r 1) (add_nonneg hC₁ hC₂)
    (fun τ z₁ z₂ hz => lineMap_ae_eq_of_value_ae_eq (hT₀ μ H) (hT₁ μ H) (hT₀' μ H) (hT₁' μ H) τ hz)
    (hK (hTK₁ μ H) (by linarith)) (hK (hTK₂ μ H) (by linarith))
    (fun t ht v hv => (hnorm₁ μ ((le_max_left _ _).trans hμ) t ht hν hH v
      (mem_firstOrderW1p0Submodule.1 hv)).trans (by gcongr; linarith))
    (fun t ht v hv => (hnorm₂ μ ((le_max_right _ _).trans hμ) t ht hν hH v
      (mem_firstOrderW1p0Submodule.1 hv)).trans (by gcongr; linarith))
    (fun g => by
      obtain ⟨v, hv, hvg⟩ := exists_firstOrder_mem_w1p0Submodule_and_eq_of_contraction_one
        (ENNReal.one_lt_two.trans hp) hp_top hν hH hμ0 (hT₀ μ H) g
      exact ⟨v, mem_firstOrderW1p0Submodule.2 hv, hvg⟩)
    (fun g => by
      obtain ⟨v, hv, hvg⟩ := exists_firstOrder_mem_w1p0Submodule_and_eq_of_contraction_one
        (ENNReal.one_lt_two.trans hr) hr_top hν hH hμ0 (hT₀' μ H) g
      exact ⟨v, mem_firstOrderW1p0Submodule.2 hv, hvg⟩)
    (fun v hv w hw h₀ => value_ae_eq_of_smul_value_sub_trace_ae_eq_of_inner_lt hp_top hr_top hν hH
      hμ0 (mem_firstOrderW1p0Submodule.1 hv) (mem_firstOrderW1p0Submodule.1 hw) (by
        filter_upwards [h₀, hT₀ μ H v, hT₀' μ H w] with x a b c
        rw [b, c, contraction_one, traceCLM_apply, traceCLM_apply] at a
        linarith)) (mem_firstOrderW1p0Submodule.2 hu) (mem_firstOrderW1p0Submodule.2 hw) ?_
  filter_upwards [h, hT₁ μ H u, hT₁' μ H w] with x a b c
  rw [b, c, contraction_apply, contraction_apply]
  exact a

/-- **`W^{2,r}` regularity for the shifted equation on a half-space.** Let `2 < p, r < ∞`, and let
`a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose operators
`a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that for `μ ≥ λ₀` and every
half-space `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, if `u ∈ W^{2,p}(H)` has first-order part in
`W^{1,p}_0(H)` and satisfies `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere on `H` with
`f ∈ L^r(H)`, then some `w ∈ W^{2,r}(H)` with first-order part in `W^{1,r}_0(H)` equals `u`
almost everywhere on `H`. -/
theorem exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt
    (hp : 2 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hr_top : r ≠ ⊤)
    {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure E) H p 2, firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ r (volume.restrict (H : Set E)),
        (∀ᵐ x ∂volume.restrict (H : Set E), ∑ i, ∑ j, a x i j *
          ⟪iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ -
            μ * value 2 u x = f x) →
        ∃ w : Wkp (volume : Measure E) H r 2, firstOrder 1 w ∈ w1p0Submodule volume H r ∧
          (value 2 w : E → ℝ) =ᵐ[volume.restrict (H : Set E)] value 2 u := by
  obtain ⟨lam₁, hlam₁, h₁⟩ :=
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO_of_inner_lt hp hp_top hr
      hr_top hvmo hell
  obtain ⟨lam₂, -, h₂⟩ :=
    exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt hr hr_top hvmo hell
  refine ⟨max lam₁ lam₂, lt_max_of_lt_left hlam₁, fun μ hμ H ν c₀ hν hH u hu f hf => ?_⟩
  obtain ⟨w, ⟨hw0, hw⟩, -⟩ := h₂ μ ((le_max_right _ _).trans hμ) hν hH f
  refine ⟨w, hw0, (h₁ μ ((le_max_left _ _).trans hμ) hν hH u w hu hw0 ?_).symm⟩
  filter_upwards [hf, hw] with x h₁ h₂
  rw [h₁, h₂]

/-- **Integrability gain on a half-space for coefficients of vanishing mean oscillation** (the
counterpart of Gilbarg–Trudinger, Lemma 9.16, up to a flat boundary). Let `2 < p, r < ∞`, let `a`
be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, neither symmetric
nor continuous in general, whose operators `a(x)` have vanishing mean oscillation, and let
`H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`. Let `u ∈ W^{2,p}(H)`, with first-order part in
`W^{1,p}_0(H)`, solve

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `H`, where `u, f ∈ Lʳ(H)`.

Then `u ∈ W^{2,r}(H) ∩ W^{1,r}_0(H)`: its value is the value of an element `v` of `W^{2,r}(H)`
whose first-order part lies in `W^{1,r}_0(H)`, and the weak Hessians of `u` and `v` agree almost
everywhere on `H`. For coefficients uniformly close to a constant elliptic operator this is
`TauCeti.exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_norm_sub_le_of_normalHalfSpace`; on the
whole space it is `TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`. -/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO_of_inner_lt (hp : 2 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {H : Opens E} {ν : E} {c₀ : ℝ} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (u : Wkp (volume : Measure E) H p 2)
    (hu : firstOrder 1 u ∈ w1p0Submodule volume H p) {f : E → ℝ}
    (hf : MemLp f r (volume.restrict (H : Set E)))
    (hur : MemLp (value 2 u : E → ℝ) r (volume.restrict (H : Set E)))
    (heq : ∀ᵐ x ∂volume.restrict (H : Set E), ∑ i, ∑ j, a x i j *
      ⟪iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = f x) :
    ∃ v : Wkp (volume : Measure E) H r 2, firstOrder 1 v ∈ w1p0Submodule volume H r ∧
      (value 2 v : E → ℝ) =ᵐ[volume.restrict (H : Set E)] value 2 u ∧
      (iteratedGradient 1 v : E → E →L[ℝ] E) =ᵐ[volume.restrict (H : Set E)]
        iteratedGradient 1 u := by
  obtain ⟨lam₀, -, h⟩ :=
    exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt hp hp_top
      hr hr_top hvmo hell
  have hg : MemLp (fun x => f x - lam₀ * value 2 u x) r (volume.restrict (H : Set E)) :=
    hf.sub (hur.const_mul lam₀)
  obtain ⟨v, hv0, hv⟩ := h lam₀ le_rfl hν hH u hu (hg.toLp _) (by
    filter_upwards [heq, hg.coeFn_toLp] with x hx hx'
    rw [hx, hx'])
  exact ⟨v, hv0, hv, iteratedGradient_ae_eq_of_value_ae_eq 1 hv⟩

end PDE

end TauCeti
