/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Contraction
public import TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift
import TauCeti.Analysis.Matrix.Contraction.LpNorm
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.PDE.Ellipticity.ScalarWeight
import TauCeti.Analysis.PDE.Regularity.Hessian.Sobolev
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.FirstOrderZero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The segment from `Δ - μ` to Krylov's shifted operator

Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `0 < λ ≤ Λ`,
neither symmetric nor continuous in general, whose operators `a(x)` have vanishing mean
oscillation. The method of continuity for the shifted equation `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` deforms
`Δ - μ` into this operator along the coefficients `aₜ = t a + (1 - t) I`, `t ∈ [0, 1]`. This file
builds that segment of operators on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, for the open sets `Ω` of any
family on which the shifted a priori estimate holds with one constant and one threshold, and
bounds all of them below with one constant above one threshold for `μ`
(`TauCeti.PDE.exists_forall_norm_le_lineMap_of_memVMO`). When the estimate holds with one
constant and one threshold for all fields whose VMO modulus at a radius `r` is at most `η`, these
serve the whole segment of a field `a` with `η_a(r) ≤ η`
(`TauCeti.PDE.exists_forall_norm_le_lineMap_of_vmoModulus_le`), so the threshold is explicit in the
VMO modulus of `a`. The whole space and the half-spaces are the two families used for Krylov's
theorem (`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le` and
`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt`).

## The argument

The coefficients `aₜ` are uniformly elliptic with the constants `min λ 1` and `max Λ 1`
(`TauCeti.PDE.UniformlyEllipticOn.smul_add_one_sub_smul_one`) and have vanishing mean oscillation,
so the estimate `μ ‖u‖ + √μ ‖∇u‖ + ‖D²u‖ ≤ C ‖f‖` holds for each of them above a threshold `λ₀(t)`.
The operators at `t` and at `s` differ by `(t - s) ∑ᵢⱼ (aᵢⱼ - δᵢⱼ) ∂ᵢ∂ⱼu`, of norm at most
`K |t - s| ‖D²u‖`, and the estimate controls `‖D²u‖` with no factor of `μ`. So for
`C K |t - s| ≤ 1 / 2` the estimate passes from `t` to `s` with the constant `2 C` at every
`μ ≥ λ₀(t)`, and by compactness of `[0, 1]` one threshold serves the whole segment
(`IsCompact.mem_prod_nhdsSet_of_forall`). For `μ ≥ 1` the left side of the estimate bounds the
`W^{2,p}` norm (`TauCeti.Wkp.norm_le_mul_norm_value_add_sqrt_mul_norm_add_norm`).

No compactness is needed when the estimate is stated in terms of the VMO modulus. For
`t ∈ [0, 1]` the field `aₜ` differs from `t a` by a constant, so its VMO modulus is `t η_a ≤ η_a`
(`TauCeti.vmoModulus_add_const`, `TauCeti.vmoModulus_const_smul`), and an estimate holding for all
fields with the constants `min λ 1`, `max Λ 1` and VMO modulus at most `η` at the radius `r` holds
for every `aₜ` at once, with its own constant and threshold. For every `μ > 0` the left side of the
estimate bounds `(1 + μ⁻¹)⁻¹` times the `W^{2,p}` norm, which is what the method of continuity
needs at thresholds below `1`.

Two such segments, in `W^{2,p}(Ω)` and in `W^{2,r}(Ω)`, carry agreement of solutions across
exponents from `Δ - μ` to `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ - μ`
(`TauCeti.PDE.value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_forall_norm_le_lineMap`), since equal
values have equal weak Hessians and so the perturbations `L₁ - L₀` agree on them.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, proof of Theorem 2.6.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

open Matrix

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-! ### The coefficients and operators of the segment -/

/-- As a field of operators, the coefficients `t a + (1 - t) I` are `t` times the field of `a`
plus a constant. -/
private theorem toEuclideanCLM_smul_add_one_sub_smul_one (t : ℝ) :
    (fun x => toEuclideanCLM (𝕜 := ℝ)
      (t • a x + (1 - t) • 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) =
      fun x => (t • fun y => toEuclideanCLM (𝕜 := ℝ) (a y)) x +
        (1 - t) • toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  funext x
  simp only [map_add, map_smul, Pi.smul_apply]

/-- The coefficients `t a + (1 - t) I` have vanishing mean oscillation when `a` has. -/
private theorem memVMO_smul_add_one_sub_smul_one
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) (t : ℝ) :
    MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ)
      (t • a x + (1 - t) • 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) volume := by
  rw [toEuclideanCLM_smul_add_one_sub_smul_one]
  exact (hvmo.const_smul t).add (memVMO_const _)

/-- The coefficients `t a + (1 - t) I` are locally integrable when `a` is. -/
private theorem locallyIntegrable_smul_add_one_sub_smul_one
    (hloc : LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) (t : ℝ) :
    LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ)
      (t • a x + (1 - t) • 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) volume := by
  rw [toEuclideanCLM_smul_add_one_sub_smul_one]
  exact (hloc.smul t).add (locallyIntegrable_const _)

/-- For `t ∈ [0, 1]`, the coefficients `t a + (1 - t) I` oscillate in mean no more than `a`: their
VMO modulus is `t η_a`. -/
private theorem vmoModulus_smul_add_one_sub_smul_one_le
    (ha : AEStronglyMeasurable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ)
      (t • a x + (1 - t) • 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) volume r ≤
      vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r := by
  rw [toEuclideanCLM_smul_add_one_sub_smul_one, vmoModulus_add_const (ha.const_smul t),
    vmoModulus_const_smul]
  refine mul_le_of_le_one_left zero_le ?_
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ENNReal.ofReal_le_one.2 ht.2

/-- **The shifted operator is bounded.** For a uniformly elliptic, almost everywhere strongly
measurable coefficient field `a`, an open set `Ω` and `μ ∈ ℝ`,
`u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` is a bounded operator from `W^{2,p}(Ω)` to `Lᵖ(Ω)`. -/
private theorem exists_continuousLinearMap_contraction_sub_mul {lam Lam : ℝ}
    (ha : AEStronglyMeasurable a volume) (hell : UniformlyEllipticOn univ a lam Lam)
    (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (μ : ℝ) :
    ∃ L : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2 →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω),
      ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
        L u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x := by
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (μ := volume) (Omega := Ω) (A := fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) (Λ := Lam)
    (aestronglyMeasurable_toEuclideanCLM_iff.2 ha).restrict
    (ae_of_all _ fun x => by
      rw [← norm_matrixBilinearForm_eq_norm_toEuclideanCLM]
      exact hell.opNorm_matrixBilinearForm_le (mem_univ x))
    (b := 0) (β := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
    (c := fun _ => -μ) (γ := |μ|) aestronglyMeasurable_const (ae_of_all _ fun _ => (abs_neg μ).le)
  refine ⟨L, fun u => (hL u).mono fun x hx => ?_⟩
  rw [hx, contraction_apply_eq_traceCLM, Pi.zero_apply, inner_zero_left]
  ring

/-- **The perturbation of the segment.** For a uniformly elliptic coefficient field `a` with upper
constant `Λ`, the contraction of the weak Hessian of `u ∈ W^{2,p}(Ω)` with `a - I` is an `Lᵖ(Ω)`
function of norm at most `(n + 1)² (Λ + 1) ‖D²u‖`. -/
private theorem exists_lp_contraction_sub_one {lam Lam : ℝ} (ha : AEStronglyMeasurable a volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2) :
    ∃ g : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω),
      (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω]
          (fun x => contraction (a x - 1) (Wkp.iteratedGradient 1 u x)) ∧
      ‖g‖ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (Lam + 1) * ‖Wkp.iteratedGradient 1 u‖ := by
  have hbd : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
      ∀ i j, |(a x - 1) i j| ≤ Lam + 1 := ae_of_all _ fun x i j => by
    rw [Matrix.sub_apply]
    refine (abs_sub _ _).trans (add_le_add (hell.abs_apply_le (mem_univ x) i j) ?_)
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have ha' : AEStronglyMeasurable (fun x => a x - 1)
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω) :=
    (ha.sub aestronglyMeasurable_const).restrict
  obtain ⟨hm, hle⟩ := Matrix.memLp_contraction_and_lpNorm_le ha' hbd
    (Lp.memLp (Wkp.iteratedGradient 1 u))
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  rw [Lp.norm_eq_lpNorm_of_ae_eq hm.coeFn_toLp,
    Lp.norm_eq_lpNorm_of_ae_eq EventuallyEq.rfl]
  exact hle

/-- `(L₁ - L₀) z` is the contraction of `D²z` with `a - I`, for `L₀ = Δ - μ` and
`L₁ = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ - μ` on `W^{2,p}(Ω)`. -/
private theorem coeFn_sub_ae_eq_contraction_sub_one {μ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {L₀ L₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω)}
    (hL₀ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
      L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hL₁ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
      L₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (z : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2) :
    ((L₁ - L₀) z : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω]
        fun x => contraction (a x - 1) (Wkp.iteratedGradient 1 z x) := by
  filter_upwards [Lp.coeFn_sub (L₁ z) (L₀ z), hL₀ z, hL₁ z] with x h₁ h₂ h₃
  rw [_root_.sub_apply, h₁, Pi.sub_apply, h₂, h₃, contraction_sub, _root_.sub_apply,
    contraction_one, traceCLM_apply]
  ring

/-- The equation `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` holds almost everywhere on `Ω` exactly when `L₁ u = f`
almost everywhere on `Ω`, for an operator `L₁` given by the left-hand side. -/
theorem ae_sum_mul_inner_sub_mul_eq_iff_coeFn_ae_eq {μ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {L₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω)}
    (hL₁ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
      L₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) ↔
      (L₁ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω] f := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> filter_upwards [h, hL₁ u] with x hx hx'
  · rw [hx', contraction_apply, hx]
  · rw [← hx, hx', contraction_apply]

/-! ### One threshold for the whole segment -/

/-- Along the segment, `t a + (1 - t) I = (s a + (1 - s) I) + (t - s) (a - I)`. -/
private theorem contraction_smul_add_one_sub_smul_one (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (s t : ℝ) (G : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    contraction (t • A + (1 - t) • 1) G =
      contraction (s • A + (1 - s) • 1) G + (t - s) * contraction (A - 1) G := by
  have h : t • A + (1 - t) • 1 = (s • A + (1 - s) • 1) + (t - s) • (A - 1) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [h, contraction_add, contraction_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]

/-- The shifted estimate `μ ‖u‖ + √μ ‖∇u‖ + ‖D²u‖ ≤ C ‖f‖` with the coefficients `b`, for every
`Ω` of the family `𝒪`, every `u ∈ W^{2,p}(Ω)` whose first-order part lies in `W^{1,p}_0(Ω)` and
every `f ∈ Lᵖ(Ω)` with `∑ᵢⱼ bᵢⱼ ∂ᵢ∂ⱼu - μ u = f`. -/
private abbrev ShiftedEstimate (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (𝒪 : Opens (EuclideanSpace ℝ (Fin (n + 1))) → Prop)
    (b : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (μ C : ℝ) : Prop :=
  ∀ Ω, 𝒪 Ω → ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2,
    Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω p →
    ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω),
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
        contraction (b x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x = f x) →
      μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖

/-- **The estimate passes along the segment.** Suppose that `u ∈ W^{2,p}(Ω)` satisfies the shifted
estimate `μ ‖u‖ + √μ ‖∇u‖ + ‖D²u‖ ≤ C ‖f'‖` whenever `∑ᵢⱼ (aₜ)ᵢⱼ ∂ᵢ∂ⱼu - μ u = f'`, for the
coefficients `aₜ = t a + (1 - t) I`. If the contraction of `D²u` with `a - I` has norm at most
`K ‖D²u‖` and `C K |t - s| ≤ 1 / 2`, then the estimate holds for `aₛ` with the constant `2 C`: the
change of coefficients is absorbed by the Hessian term. -/
private theorem mul_norm_add_le_two_mul_of_abs_sub_le {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2} {μ C K s t : ℝ}
    (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    {g : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω)}
    (hg : (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω]
        (fun x => contraction (a x - 1) (Wkp.iteratedGradient 1 u x)))
    (hgK : ‖g‖ ≤ K * ‖Wkp.iteratedGradient 1 u‖) (hst : C * K * |t - s| ≤ 1 / 2)
    (hest : ∀ f' : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω),
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
        contraction (t • a x + (1 - t) • 1) (Wkp.iteratedGradient 1 u x) -
          μ * Wkp.value 2 u x = f' x) →
      μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f'‖)
    {f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω)}
    (heq : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
      contraction (s • a x + (1 - s) • 1) (Wkp.iteratedGradient 1 u x) -
        μ * Wkp.value 2 u x = f x) :
    μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
      ‖Wkp.iteratedGradient 1 u‖ ≤ 2 * C * ‖f‖ := by
  set X := μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
    ‖Wkp.iteratedGradient 1 u‖
  have hDX : ‖Wkp.iteratedGradient 1 u‖ ≤ X := by
    have := mul_nonneg hμ (norm_nonneg (Wkp.value 2 u))
    have := mul_nonneg (Real.sqrt_nonneg μ)
      (norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)))
    linarith
  -- At `t` the right-hand side is `f + (t - s) g`.
  have hX := hest (f + (t - s) • g) (by
    filter_upwards [heq, hg, Lp.coeFn_add f ((t - s) • g), Lp.coeFn_smul (t - s) g]
      with x hx h₁ h₂ h₃
    rw [h₂, Pi.add_apply, h₃, Pi.smul_apply, h₁, ← hx, smul_eq_mul,
      contraction_smul_add_one_sub_smul_one (a x) s t]
    ring)
  have htri : ‖f + (t - s) • g‖ ≤ ‖f‖ + |t - s| * (K * ‖Wkp.iteratedGradient 1 u‖) := by
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hgK (abs_nonneg _)
  have hsmall : C * (|t - s| * (K * ‖Wkp.iteratedGradient 1 u‖)) ≤ X / 2 := by
    calc C * (|t - s| * (K * ‖Wkp.iteratedGradient 1 u‖))
        = C * K * |t - s| * ‖Wkp.iteratedGradient 1 u‖ := by ring
      _ ≤ 1 / 2 * X := mul_le_mul hst hDX (norm_nonneg _) (by norm_num)
      _ = X / 2 := by ring
  have := hX.trans (mul_le_mul_of_nonneg_left htri hC)
  linarith

/-- **One threshold for the whole segment.** If for each `t ∈ [0, 1]` the shifted estimate with the
coefficients `t a + (1 - t) I` and the constant `C` holds for every `μ` above a threshold, then one
threshold serves every `t ∈ [0, 1]`, with the constant `2 C`. -/
private theorem exists_forall_shiftedEstimate {lam Lam : ℝ} (ha : AEStronglyMeasurable a volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {𝒪 : Opens (EuclideanSpace ℝ (Fin (n + 1))) → Prop}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ lam₀ : ℝ, ∀ μ : ℝ, lam₀ ≤ μ →
      ShiftedEstimate p 𝒪 (fun x => t • a x + (1 - t) • 1) μ C) :
    ∃ lam₀ : ℝ, ∀ μ : ℝ, lam₀ ≤ μ → ∀ t ∈ Icc (0 : ℝ) 1,
      ShiftedEstimate p 𝒪 (fun x => t • a x + (1 - t) • 1) μ (2 * C) := by
  set K : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * (Lam + 1)
  have hK0 : 0 ≤ K := by
    have := hell.pos.le.trans hell.le
    positivity
  -- Near each `t`, the estimate for `aₜ` passes to its neighbours with the constant `2 C`.
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, {z : ℝ × ℝ | ShiftedEstimate p 𝒪
      (fun x => z.2 • a x + (1 - z.2) • 1) z.1 (2 * C)} ∈ atTop ×ˢ 𝓝 t := by
    intro t ht
    obtain ⟨lam₁, hest⟩ := h t ht
    obtain ⟨ε, hε0, hCKε⟩ := exists_pos_mul_lt one_half_pos (C * K)
    refine mem_of_superset (prod_mem_prod (Ici_mem_atTop (max lam₁ 0))
      (Metric.ball_mem_nhds t hε0)) ?_
    rintro ⟨μ, s⟩ ⟨hμ, hs⟩ Ω hΩ u hu f heq
    obtain ⟨g, hg, hgK⟩ := exists_lp_contraction_sub_one ha hell u
    have hst : C * K * |t - s| ≤ 1 / 2 := by
      refine hCKε.le.trans' (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC hK0))
      rw [abs_sub_comm]
      exact (Metric.mem_ball.1 hs).le
    exact mul_norm_add_le_two_mul_of_abs_sub_le ((le_max_right _ _).trans hμ) hC hg hgK hst
      (hest μ ((le_max_left _ _).trans hμ) Ω hΩ u hu) heq
  -- Finitely many such neighbourhoods cover `[0, 1]`.
  have hall : ∀ᶠ z in atTop ×ˢ 𝓝ˢ (Icc (0 : ℝ) 1),
      ShiftedEstimate p 𝒪 (fun x => z.2 • a x + (1 - z.2) • 1) z.1 (2 * C) :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall hloc
  exact eventually_atTop.1 (hall.curry.mono fun _ h => h.self_of_nhdsSet)

/-- **The segment from `Δ - μ` under one estimate.** Let `a` be uniformly elliptic with constants
`λ, Λ` and let `𝒪` be a family of open sets of `ℝ^{n+1}`. If for every `μ ≥ λ₁` and `t ∈ [0, 1]`
the shifted estimate with the coefficients `t a + (1 - t) I` holds with the constant `C` on every
`Ω` of `𝒪`, then for such `μ` the operators `L₀ u = tr D²u - μ u` and
`L₁ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` satisfy `‖(L₁ - L₀) u‖ ≤ K ‖u‖` and
`μ ‖u‖ + √μ ‖∇u‖ + ‖D²u‖ ≤ C ‖(1 - t) L₀ u + t L₁ u‖`. -/
private theorem exists_forall_mul_norm_add_le_lineMap {lam Lam : ℝ}
    (ha : AEStronglyMeasurable a volume) (hell : UniformlyEllipticOn univ a lam Lam)
    {𝒪 : Opens (EuclideanSpace ℝ (Fin (n + 1))) → Prop} {C lam₁ : ℝ}
    (hest : ∀ μ : ℝ, lam₁ ≤ μ → ∀ t ∈ Icc (0 : ℝ) 1,
      ShiftedEstimate p 𝒪 (fun x => t • a x + (1 - t) • 1) μ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ μ : ℝ, lam₁ ≤ μ → ∀ Ω, 𝒪 Ω →
      ∃ L₀ L₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2 →L[ℝ]
          Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω),
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
          L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
          L₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ‖(L₁ - L₀) u‖ ≤ K * ‖u‖) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω p →
          μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
            ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖AffineMap.lineMap L₀ L₁ t u‖ := by
  set K : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * (Lam + 1)
  have hK0 : 0 ≤ K := by
    have := hell.pos.le.trans hell.le
    positivity
  refine ⟨K, hK0, fun μ hμ Ω hΩ => ?_⟩
  obtain ⟨L₀, hL₀⟩ := exists_continuousLinearMap_contraction_sub_mul (p := p)
    aestronglyMeasurable_const
    (uniformlyEllipticOn_const_one_one (n := Fin (n + 1)) univ) Ω μ
  obtain ⟨L₁, hL₁⟩ := exists_continuousLinearMap_contraction_sub_mul (p := p) ha hell Ω μ
  have hL₀' : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
      L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x := fun u => by
    filter_upwards [hL₀ u] with x hx
    rw [hx, contraction_one, traceCLM_apply]
  refine ⟨L₀, L₁, hL₀', hL₁, fun u => ?_, fun t ht u hu => ?_⟩
  · obtain ⟨g, hg, hgK⟩ := exists_lp_contraction_sub_one ha hell u
    rw [show (L₁ - L₀) u = g from
      Lp.ext ((coeFn_sub_ae_eq_contraction_sub_one hL₀' hL₁ u).trans hg.symm)]
    exact hgK.trans (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 u) hK0)
  · -- `(1 - t) L₀ + t L₁` is the shifted operator with the coefficients `t a + (1 - t) I`.
    refine hest μ hμ t ht Ω hΩ u hu _ ?_
    rw [AffineMap.lineMap_apply_module]
    filter_upwards [Lp.coeFn_add (((1 - t) • L₀) u) ((t • L₁) u),
      Lp.coeFn_smul (1 - t) (L₀ u), Lp.coeFn_smul t (L₁ u), hL₀ u, hL₁ u] with x h₁ h₂ h₃ h₄ h₅
    simp only [_root_.add_apply, _root_.smul_apply] at h₁ ⊢
    simp only [h₁, h₂, h₃, h₄, h₅, Pi.add_apply, Pi.smul_apply, smul_eq_mul, contraction_add,
      contraction_smul, _root_.add_apply, _root_.smul_apply]
    ring

/-- **The segment from `Δ - μ` with one bound.** Let `a` be uniformly elliptic with constants
`λ, Λ` and have vanishing mean oscillation, and let `𝒪` be a family of open sets of `ℝ^{n+1}`.
Suppose that for every coefficient field `b` uniformly elliptic with the constants `min λ 1` and
`max Λ 1` and of vanishing mean oscillation, the shifted estimate

`μ ‖u‖ + √μ ‖∇u‖ + ‖D²u‖ ≤ C ‖f‖` whenever `∑ᵢⱼ bᵢⱼ ∂ᵢ∂ⱼu - μ u = f`

holds for every `u ∈ W^{2,p}(Ω)` whose first-order part lies in `W^{1,p}_0(Ω)`, for every `Ω` of
`𝒪` and every `μ` above a threshold depending on `b` but not on `Ω`. Then there are constants
`K, C' ≥ 0` and `λ₀ ≥ 1` such that for every `μ ≥ λ₀` and `Ω` of `𝒪` the operators
`L₀ u = tr D²u - μ u` and `L₁ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` from `W^{2,p}(Ω)` to `Lᵖ(Ω)` satisfy
`‖(L₁ - L₀) u‖ ≤ K ‖u‖`, and `‖u‖ ≤ C' ‖(1 - t) L₀ u + t L₁ u‖` for every `t ∈ [0, 1]` and every
`u` whose first-order part lies in `W^{1,p}_0(Ω)`. When the estimate is stated in terms of the
VMO modulus, the threshold and the constant are those of the estimate
(`TauCeti.PDE.exists_forall_norm_le_lineMap_of_vmoModulus_le`). -/
theorem exists_forall_norm_le_lineMap_of_memVMO {lam Lam : ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam)
    {𝒪 : Opens (EuclideanSpace ℝ (Fin (n + 1))) → Prop} {C : ℝ≥0}
    (hC : ∀ {b : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (b x)) volume →
      UniformlyEllipticOn univ b (min lam 1) (max Lam 1) →
      ∃ lam₀ : ℝ, ∀ μ : ℝ, lam₀ ≤ μ → ∀ Ω, 𝒪 Ω →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω p →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω),
        (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
          ∑ i, ∑ j, b x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖) :
    ∃ K C' lam₀ : ℝ, 0 ≤ K ∧ 0 ≤ C' ∧ 1 ≤ lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ → ∀ Ω, 𝒪 Ω →
      ∃ L₀ L₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2 →L[ℝ]
          Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω),
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
          L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
          L₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ‖(L₁ - L₀) u‖ ≤ K * ‖u‖) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω p →
          ‖u‖ ≤ C' * ‖AffineMap.lineMap L₀ L₁ t u‖ := by
  have ha : AEStronglyMeasurable a volume := aestronglyMeasurable_toEuclideanCLM_iff.1
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable
  obtain ⟨lam₁, hest⟩ := exists_forall_shiftedEstimate ha hell C.coe_nonneg fun t ht => by
    obtain ⟨lam₁, hest⟩ := hC (memVMO_smul_add_one_sub_smul_one hvmo t)
      (hell.smul_add_one_sub_smul_one ht)
    exact ⟨lam₁, fun μ hμ Ω hΩ u hu f hf => hest μ hμ Ω hΩ u hu f (by
      filter_upwards [hf] with x hx
      rwa [← contraction_apply])⟩
  obtain ⟨K, hK0, hseg⟩ := exists_forall_mul_norm_add_le_lineMap (lam₁ := max lam₁ 1) ha hell
    fun μ hμ => hest μ ((le_max_left _ _).trans hμ)
  refine ⟨K, 2 * C, max lam₁ 1, hK0, by positivity, le_max_right _ _, fun μ hμ Ω hΩ => ?_⟩
  obtain ⟨L₀, L₁, hL₀, hL₁, hLK, hest'⟩ := hseg μ hμ Ω hΩ
  -- For `μ ≥ 1` the left side of the shifted estimate bounds the `W^{2,p}` norm.
  exact ⟨L₀, L₁, hL₀, hL₁, hLK, fun t ht u hu =>
    (Wkp.norm_le_mul_norm_value_add_sqrt_mul_norm_add_norm ((le_max_right _ _).trans hμ)
      u).trans (hest' t ht u hu)⟩

/-- **The segment from `Δ - μ`, explicit in the VMO modulus.** Let `a` be locally integrable and
uniformly elliptic with constants `λ, Λ`, let `r` be a radius at which its VMO modulus satisfies
`η_a(r) ≤ η`, and let `𝒪` be a family of open sets of `ℝ^{n+1}`. Suppose that for every locally
integrable coefficient field `b` uniformly elliptic with the constants `min λ 1` and `max Λ 1` and
with `η_b(r) ≤ η`, the shifted estimate

`μ ‖u‖ + √μ ‖∇u‖ + ‖D²u‖ ≤ C ‖f‖` whenever `∑ᵢⱼ bᵢⱼ ∂ᵢ∂ⱼu - μ u = f`

holds for every `u ∈ W^{2,p}(Ω)` whose first-order part lies in `W^{1,p}_0(Ω)`, for every `Ω` of
`𝒪` and every `μ ≥ λ₁`. Then there is `K ≥ 0` such that for every `μ ≥ λ₁` with `μ > 0` and every
`Ω` of `𝒪` the operators `L₀ u = tr D²u - μ u` and `L₁ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` from
`W^{2,p}(Ω)` to `Lᵖ(Ω)` satisfy `‖(L₁ - L₀) u‖ ≤ K ‖u‖`, and

`‖u‖ ≤ (1 + μ⁻¹) C ‖(1 - t) L₀ u + t L₁ u‖`

for every `t ∈ [0, 1]` and every `u` whose first-order part lies in `W^{1,p}_0(Ω)`.

The threshold is the `λ₁` of the hypothesis: the coefficients `t a + (1 - t) I` have VMO modulus
`t η_a ≤ η`, so the hypothesis covers the whole segment at once. For coefficients of vanishing mean
oscillation with a threshold depending on each field, see
`TauCeti.PDE.exists_forall_norm_le_lineMap_of_memVMO`. -/
theorem exists_forall_norm_le_lineMap_of_vmoModulus_le {lam Lam : ℝ}
    (hloc : LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {r : ℝ} {η : ℝ≥0∞}
    (hη : vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r ≤ η)
    {𝒪 : Opens (EuclideanSpace ℝ (Fin (n + 1))) → Prop} {C : ℝ≥0} {lam₁ : ℝ}
    (hC : ∀ {b : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (b x)) volume →
      UniformlyEllipticOn univ b (min lam 1) (max Lam 1) →
      vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (b x)) volume r ≤ η →
      ∀ μ : ℝ, lam₁ ≤ μ → ∀ Ω, 𝒪 Ω →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω p →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω),
        (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
          ∑ i, ∑ j, b x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ μ : ℝ, lam₁ ≤ μ → 0 < μ → ∀ Ω, 𝒪 Ω →
      ∃ L₀ L₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2 →L[ℝ]
          Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω),
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
          L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
          L₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ‖(L₁ - L₀) u‖ ≤ K * ‖u‖) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω p →
          ‖u‖ ≤ (1 + μ⁻¹) * C * ‖AffineMap.lineMap L₀ L₁ t u‖ := by
  have ha : AEStronglyMeasurable a volume :=
    aestronglyMeasurable_toEuclideanCLM_iff.1 hloc.aestronglyMeasurable
  -- The hypothesis applies to every `t a + (1 - t) I` at once.
  obtain ⟨K, hK0, hseg⟩ := exists_forall_mul_norm_add_le_lineMap (C := C) (lam₁ := lam₁) ha hell
    fun μ hμ t ht Ω hΩ u hu f hf =>
      hC (locallyIntegrable_smul_add_one_sub_smul_one hloc t) (hell.smul_add_one_sub_smul_one ht)
        ((vmoModulus_smul_add_one_sub_smul_one_le hloc.aestronglyMeasurable ht r).trans hη) μ hμ
        Ω hΩ u hu f (by
          filter_upwards [hf] with x hx
          rwa [← contraction_apply])
  refine ⟨K, hK0, fun μ hμ hμ0 Ω hΩ => ?_⟩
  obtain ⟨L₀, L₁, hL₀, hL₁, hLK, hest⟩ := hseg μ hμ Ω hΩ
  refine ⟨L₀, L₁, hL₀, hL₁, hLK, fun t ht u hu => ?_⟩
  -- For `μ > 0` the left side of the shifted estimate bounds `(1 + μ⁻¹)⁻¹ ‖u‖_{W^{2,p}}`, since
  -- `(1 + μ⁻¹) μ ≥ 1` and `(1 + μ⁻¹) √μ = √μ + 1 / √μ ≥ 1`.
  have h₁ := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u
  have h₂ := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 0 (Wkp.lowerOrder 1 u)
  rw [Wkp.lowerOrder_zero, Wkp.value_lowerOrder_one] at h₂
  have hs := Real.sq_sqrt hμ0.le
  have hs0 := Real.sqrt_nonneg μ
  have hc₁ : 1 ≤ (1 + μ⁻¹) * μ := by
    rw [add_mul, inv_mul_cancel₀ hμ0.ne']
    linarith
  have hc₂ : 1 ≤ (1 + μ⁻¹) * √μ := by
    rw [← mul_le_mul_iff_of_pos_left hμ0, mul_one, ← mul_assoc, mul_add, mul_one,
      mul_inv_cancel₀ hμ0.ne']
    nlinarith [sq_nonneg (√μ - 1)]
  have hc₃ : 1 ≤ 1 + μ⁻¹ := le_add_of_nonneg_right (inv_nonneg.2 hμ0.le)
  have hX := hest t ht u hu
  have hv := norm_nonneg (Wkp.value 2 u)
  have hg := norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))
  have hD := norm_nonneg (Wkp.iteratedGradient 1 u)
  calc ‖u‖ ≤ ‖Wkp.value 2 u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
        ‖Wkp.iteratedGradient 1 u‖ := by linarith
    _ ≤ (1 + μ⁻¹) * (μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
        ‖Wkp.iteratedGradient 1 u‖) := by nlinarith
    _ ≤ (1 + μ⁻¹) * C * ‖AffineMap.lineMap L₀ L₁ t u‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hX (by positivity)

/-! ### Agreement across exponents along the segment -/

/-- **Agreement across exponents along the segment.** On an open set `Ω`, let `L₀ = Δ - μ` and
`L₁ = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ - μ` on `W^{2,p}(Ω)`, and `L₀'`, `L₁'` the same operators on `W^{2,r}(Ω)`.
Suppose that both segments are bounded below on the functions vanishing on `∂Ω`, that `L₀` and `L₀'`
map these functions onto `Lᵖ(Ω)` and `Lʳ(Ω)`, and that solutions of `L₀ v = L₀' w` vanishing on `∂Ω`
agree. Then solutions `u ∈ W^{2,p}(Ω)` and `w ∈ W^{2,r}(Ω)`, both vanishing on `∂Ω`, of

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` almost everywhere on `Ω`

agree almost everywhere on `Ω`. -/
theorem value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_forall_norm_le_lineMap {r : ℝ≥0∞}
    [Fact (1 ≤ r)] {μ K K' C C' : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K') (hC : 0 ≤ C) (hC' : 0 ≤ C')
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {L₀ L₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω)}
    {L₀' L₁' : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω r 2 →L[ℝ]
      Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω)}
    (hL₀ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
      L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hL₁ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
      L₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hL₀' : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
      L₀' u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hL₁' : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
      L₁' u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hLK : ∀ u, ‖(L₁ - L₀) u‖ ≤ K * ‖u‖) (hLK' : ∀ u, ‖(L₁' - L₀') u‖ ≤ K' * ‖u‖)
    (hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω p →
      ‖u‖ ≤ C * ‖AffineMap.lineMap L₀ L₁ t u‖)
    (hnorm' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω r →
      ‖u‖ ≤ C' * ‖AffineMap.lineMap L₀' L₁' t u‖)
    (hL₀s : ∀ g, ∃ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω p ∧ L₀ u = g)
    (hL₀s' : ∀ g, ∃ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω r ∧ L₀' u = g)
    (h₀ : ∀ v w, Wkp.firstOrder 1 v ∈ w1p0Submodule volume Ω p →
      Wkp.firstOrder 1 w ∈ w1p0Submodule volume Ω r →
      (L₀ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω] L₀' w →
      (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω] Wkp.value 2 w)
    {u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2}
    {w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω r 2}
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω p)
    (hw : Wkp.firstOrder 1 w ∈ w1p0Submodule volume Ω r)
    (h : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x) :
    (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω] Wkp.value 2 w := by
  have hn := fun t ht u hu => (hnorm t ht u hu).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC') (norm_nonneg _))
  have hn' := fun t ht u hu => (hnorm' t ht u hu).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (norm_nonneg _))
  -- Equal values have equal weak Hessians, so `L₁ - L₀` and `L₁' - L₀'` agree on them.
  have hcompat : ∀ z z', (Wkp.value 2 z : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω] Wkp.value 2 z' →
      ((L₁ - L₀) z : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω] (L₁' - L₀') z' :=
    fun z z' hz => by
      filter_upwards [coeFn_sub_ae_eq_contraction_sub_one hL₀ hL₁ z,
        coeFn_sub_ae_eq_contraction_sub_one hL₀' hL₁' z',
        Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hz] with x h₁ h₂ h₃
      rw [h₁, h₂, h₃]
  refine Wkp.value_ae_eq_of_coeFn_ae_eq_of_forall_norm_le_lineMap (add_nonneg hC hC')
    (add_nonneg hK hK') hn hn' hL₀s hL₀s' (fun z => (hLK z).trans (by gcongr; linarith))
    (fun z => (hLK' z).trans (by gcongr; linarith)) hcompat h₀ hu hw ?_
  filter_upwards [h, hL₁ u, hL₁' w] with x hx h₁ h₂
  rw [h₁, h₂, contraction_apply, contraction_apply, hx]

end PDE

end TauCeti
