/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.RowDivergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.PlaneWave
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.EnergyForm.Drift
import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# The antisymmetric part of a principal coefficient is a drift

Let `Ω ⊆ ℝⁿ` be open and let `K` be a matrix field on `Ω` with smooth entries and antisymmetric
values, `Kᵀ = -K`. Write `g` for its row divergence, `gᵢ = ∑ⱼ ∂ⱼ Kᵢⱼ`. Then for every `u ∈ H¹(Ω)`
and every test function `v` on `Ω`,

`∫_Ω ⟨K ∇u, ∇v⟩ = ∫_Ω ⟪g, ∇u⟫ v`,

that is, `-∂ᵢ(Kⁱʲ ∂ⱼu) = gⁱ ∂ᵢu` weakly
(`TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_of_transpose_eq_neg`). So the principal part of a
divergence-form operator `-∂ᵢ(aⁱʲ ∂ⱼu)` with a smooth antisymmetric part changes, when that part is
removed, only by the first-order drift `g`; the quadratic form `ξ · a ξ`, which is all that
ellipticity sees, does not change at all. The identity extends to every `v ∈ H¹₀(Ω)` when `K`
and `g` are bounded, and then it needs only entries of `K` that are locally Lipschitz on `Ω`, with
`g` defined almost everywhere by Rademacher's theorem
(`TauCeti.PDE.energyFormH1_eq_of_transpose_eq_neg`). This covers `K` Lipschitz on `Ω`, whose
row divergence is bounded in terms of its Lipschitz constant
(`TauCeti.norm_le_of_eq_sum_fderiv_of_lipschitzOnWith`), and adding such a `K` to a bounded
principal coefficient `a` is the same as adding `g` to the drift
(`TauCeti.PDE.energyFormH1_add_eq_of_transpose_eq_neg`). In particular an inverse-coercive `a`
whose antisymmetric part `a - aₛ` is Lipschitz on `Ω` has, on `H¹(Ω) × H¹₀(Ω)`, the energy form of
its symmetric part `aₛ = (a + aᵀ) / 2` with the row divergence of `a - aₛ` added to the drift
(`TauCeti.PDE.exists_energyFormH1_eq_coefficientSymmetricPart`). A constant antisymmetric matrix has
`g = 0`, so adding it to the principal coefficient does not change the energy form on
`H¹(Ω) × H¹₀(Ω)` (`TauCeti.PDE.energyFormH1_add_const_eq_of_transpose_eq_neg`); without
lower-order terms this is `TauCeti.PDE.energyFormH1_const_coefficientSymmetricPart`. The test
functions must vanish on the boundary: on `H¹(Ω) × H¹(Ω)` the antisymmetric part contributes
boundary terms. For two functions with constant gradients `p` and `q`, a constant matrix `A` added
to the principal coefficient adds `|Ω| qᵀ A p` to the energy form
(`TauCeti.PDE.energyFormH1_add_const_eq_add_of_gradient_ae_eq`), so on a nonempty bounded open set
every nonzero constant `A`, antisymmetric or not, changes the energy form on `H¹(Ω) × H¹(Ω)`
(`TauCeti.PDE.exists_energyFormH1_add_const_ne`). These boundary terms are absent when `K`
vanishes near `∂Ω`: for `K` with compact support inside `Ω` the identity holds for all
`u, v ∈ H¹(Ω)` (`TauCeti.PDE.energyFormH1_eq_of_transpose_eq_neg_of_hasCompactSupport`), and
adding `K` to the principal coefficient is adding `g` to the drift on all of `H¹(Ω) × H¹(Ω)`
(`TauCeti.PDE.energyFormH1_add_eq_of_transpose_eq_neg_of_hasCompactSupport`).

In the plane, with `J = !![0, -1; 1, 0]`, the constant coefficient `1 + k J` has the energy form
of the Laplacian (`TauCeti.PDE.energyFormH1_one_add_const_smul_skew`), so `div ((1 + k J) ∇u) = 0`
and `Δu = 0` have the same weak solutions, although the ellipticity constants of `1 + k J` are
`1` and `√(1 + k²)`. The variable coefficient `1 + x₀ J` satisfies `ξ · (1 + x₀ J) ξ = ‖ξ‖²`, yet
its operator is `-Δu + ∂₁u` (`TauCeti.PDE.energyFormH1_one_add_coord_smul_skew`), with a
different solution set; here the coordinates are `x₀, x₁` and `∂₁` differentiates in `x₁`. Its
energy form `B` is not symmetric on `H¹₀(Ω)` for nonempty bounded `Ω`
(`TauCeti.PDE.exists_energyFormH1_one_add_coord_smul_skew_ne`). Its antisymmetric part is twice
the drift: `B(u, v) - B(v, u) = -2 ∫_Ω u ∂₁v` for all `u, v ∈ H¹₀(Ω)`
(`TauCeti.PDE.energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_setIntegral`).
On a test function `ψ` and its derivative `∂₁ψ` the two orders differ by `2 ∫_Ω (∂₁ψ)²`
(`TauCeti.PDE.energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq`), and on `ψ` and `x₁ ψ`
by `-∫_Ω ψ²` (in `TauCeti`,
`PDE.energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_smulLeftCLM_eq_neg_setIntegral`).
The solution sets differ too: a function `u ∈ H¹(Ω)` represented by `exp x₁` solves
`div ((1 + x₀ J) ∇u) = 0`, that is `Δu - ∂₁u = 0`, weakly
(`TauCeti.PDE.energyFormH1_one_add_coord_smul_skew_eq_zero_of_value_ae_eq_exp`), but not `Δu = 0`
(`TauCeti.PDE.exists_energyFormH1_one_zero_zero_ne_zero_of_value_ae_eq_exp`), and on every nonempty
bounded open set such a `u` exists
(`TauCeti.PDE.exists_forall_energyFormH1_one_add_coord_smul_skew_eq_zero_and_exists_ne_zero`). So
the coefficient `1 + x₀ J`, whose quadratic form is that of the Laplacian, defines a drifted
equation. Its inverse-coercive constants on the unit disc are `(1, 2)`
(`TauCeti.PDE.isLeast_isUniformlyEllipticAE_one_add_coord_smul_skew_ball`), and these are the
constants with which the divergence-form regularity theory under inverse-coercive ellipticity
applies to that equation.

## The argument

For a test function `ψ`, the test vector field `W = Kᵀ ∇ψ - ψ g` is divergence free. Indeed
`div (Kᵀ ∇ψ) = ⟪g, ∇ψ⟫ + ∑ᵢⱼ Kᵢⱼ ∂ᵢ∂ⱼψ`, and the last sum vanishes because the Hessian of `ψ` is
symmetric and `K` is antisymmetric
(`TauCeti.sum_sum_smul_fderiv_fderiv_apply_eq_zero_of_transpose_eq_neg`); and
`div (ψ g) = ⟪∇ψ, g⟫ + ψ ∑ᵢⱼ ∂ᵢ∂ⱼ Kᵢⱼ`, where the double divergence of `K` vanishes for the same
reason (`TauCeti.sum_fderiv_sum_fderiv_apply_eq_zero_of_transpose_eq_neg`). Pairing the weak
gradient of `u` with `W` (`TauCeti.HasWeakFDerivOn.integral_divergenceCLM_smul_eq_neg_integral`)
gives `∫ ⟪∇u, W⟫ = 0`, which is the identity.

For `K` with locally Lipschitz entries the field `W` is no longer smooth, and the argument runs the
other way, with `u` smooth. If `u ∈ H¹(Ω)` is represented by a function `f` smooth on `Ω`, each
product `(∂ⱼf) Kᵢⱼ` is locally Lipschitz, with weak derivative `∂ⱼf ∂ᵢKᵢⱼ + ∂ᵢ∂ⱼf Kᵢⱼ` by the
Leibniz rule (`TauCeti.HasWeakLineDerivOn.contDiffOn_smul`). Integrating by parts against `ψ` leaves
`-∫ ψ ∑ᵢⱼ (∂ᵢKᵢⱼ ∂ⱼf + Kᵢⱼ ∂ᵢ∂ⱼf)`, in which the Hessian term vanishes by symmetry and
`∑ᵢ ∂ᵢKᵢⱼ = -gⱼ` by antisymmetry. When `K` and `g` are bounded, both sides are continuous in `u`
on `H¹(Ω)`, where smooth functions are dense (Meyers–Serrin,
`TauCeti.Wkp.dense_contDiffOn_representatives`), and continuous in `v`, where test functions are
dense in `H¹₀(Ω)`. For `K` with compact support inside `Ω`, a cutoff `χ` equal to `1` near the
support of `K` gives `χ v ∈ H¹₀(Ω)` with the same jet as `v` where `K` and `g` do not vanish, so the
identity for `χ v` is the identity for `v`.

## Main declarations

All in the `TauCeti.PDE` namespace, except
`MeasureTheory.AEStronglyMeasurable.coefficientSymmetricPart`.

* `energyFormH1_ofTestFunctionₗ_eq_of_transpose_eq_neg`: a smooth antisymmetric principal
  coefficient is the drift given by its row divergence, against test functions.
* `energyFormH1_eq_of_transpose_eq_neg`: the same against `H¹₀(Ω)`, for bounded `K` with locally
  Lipschitz entries and essentially bounded `g`.
* `energyFormH1_add_eq_of_transpose_eq_neg`: adding such an antisymmetric matrix field to the
  principal coefficient adds its row divergence to the drift.
* `exists_energyFormH1_eq_coefficientSymmetricPart`: an inverse-coercive coefficient with
  Lipschitz antisymmetric part may be replaced by its symmetric part and a bounded drift.
* `MeasureTheory.AEStronglyMeasurable.coefficientSymmetricPart`: the symmetric part of a measurable
  coefficient field is measurable, as `exists_energyFormH1_eq_coefficientSymmetricPart` requires.
* `energyFormH1_add_const_eq_of_transpose_eq_neg`: adding a constant antisymmetric matrix to the
  principal coefficient does not change the energy form on `H¹(Ω) × H¹₀(Ω)`.
* `energyFormH1_const_zero_zero_of_gradient_ae_eq` and
  `energyFormH1_add_const_eq_add_of_gradient_ae_eq`: a constant principal coefficient `A`
  contributes `|Ω| qᵀ A p` to the energy form of two functions with constant gradients `p` and `q`.
* `exists_energyFormH1_add_const_ne`: on `H¹(Ω) × H¹(Ω)` a nonzero constant matrix added to the
  principal coefficient changes the energy form, even when it is antisymmetric.
* `energyFormH1_eq_of_transpose_eq_neg_of_hasCompactSupport` and
  `energyFormH1_add_eq_of_transpose_eq_neg_of_hasCompactSupport`: the same two statements on all of
  `H¹(Ω) × H¹(Ω)`, for `K` with compact support inside `Ω`.
* `energyFormH1_one_add_const_smul_skew` and `energyFormH1_one_add_coord_smul_skew`: the planar
  witnesses `1 + k J` and `1 + x₀ J`.
* `exists_energyFormH1_one_add_coord_smul_skew_ne`: the energy form of `1 + x₀ J` is not
  symmetric.
* `energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_setIntegral`: its
  antisymmetric part on `H¹₀(Ω)` is `-2 ∫_Ω u ∂₁v`, with the witnesses
  `energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq` for `(ψ, ∂₁ψ)` and
  `energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_smulLeftCLM_eq_neg_setIntegral` for
  `(ψ, x₁ ψ)`.
* `energyFormH1_one_add_coord_smul_skew_eq_zero_of_value_ae_eq_exp`,
  `exists_energyFormH1_one_zero_zero_ne_zero_of_value_ae_eq_exp` and
  `exists_forall_energyFormH1_one_add_coord_smul_skew_eq_zero_and_exists_ne_zero`: `exp x₁` solves
  the equation of `1 + x₀ J` but not Laplace's equation.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 8.1 (the weak formulation of divergence-form operators).
* G. Seregin, L. Silvestre, V. Šverák, A. Zlatoš, *On divergence-free drifts*, J. Differential
  Equations **252** (2012), 505–540 (a divergence-free drift as the divergence of an
  antisymmetric matrix field).
-/

public section

open MeasureTheory Set TopologicalSpace TestFunction Filter Laplacian
open scoped ContDiff Distributions InnerProductSpace Gradient LineDeriv Matrix NNReal Topology

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}
  {K : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- The test vector field `Kᵀ ∇ψ - ψ g`, for the row divergence `g` of a smooth antisymmetric
matrix field `K`, is divergence free. -/
private theorem divergenceCLM_sum_sub_eq_zero (hK : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) Ω)
    (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    (hg : ∀ x ∈ Ω, ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    (hr : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ WithLp.toLp 2 (K x i)) Ω) (hgs : ContDiffOn ℝ ∞ g Ω)
    (ψ : 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ ι) :
    divergenceCLM (∑ i, smulTestField (hr i) (lineDerivCLM ℝ (EuclideanSpace.single i 1) ψ) -
      smulTestField hgs ψ) x = 0 := by
  by_cases hx : x ∈ Ω
  swap
  · exact image_eq_zero_of_notMem_tsupport fun h ↦ hx ((divergenceCLM _).tsupport_subset h)
  -- The divergence of each row `Kᵢ` is the entry `gᵢ`.
  have htr : ∀ i, LinearMap.trace ℝ _ (fderiv ℝ (fun y ↦ WithLp.toLp 2 (K y i)) x :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = g x i := fun i ↦ by
    rw [trace_fderiv_eq_sum_fderiv_apply_single
      (((hr i).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)), hg x hx i]
  -- The divergence of `g` is the double divergence of `K`, which vanishes.
  have htrg : LinearMap.trace ℝ _ (fderiv ℝ g x :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = 0 := by
    rw [trace_fderiv_eq_sum_fderiv_apply_single
        ((hgs.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)),
      ← sum_fderiv_sum_fderiv_apply_eq_zero_of_transpose_eq_neg
        (fun i j ↦ (hK i j).contDiffAt (Ω.isOpen.mem_nhds hx)) (by simp)
        (Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) hKt) fun j ↦ EuclideanSpace.single j 1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx)
      fun y hy ↦ hg y hy i)]
  -- The Hessian of `ψ`, contracted with the antisymmetric matrix `K x`, vanishes.
  have hhess : ∑ i, ⟪∇ (fun y ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) y
      (EuclideanSpace.single i 1)) x, WithLp.toLp 2 (K x i)⟫_ℝ = 0 := by
    rw [← sum_sum_smul_fderiv_fderiv_apply_eq_zero_of_transpose_eq_neg
      (ψ.contDiff.contDiffAt (x := x)) (by simp) (fun j ↦ EuclideanSpace.single j 1) (hKt x hx)]
    simp [-inner_gradient_left, TestFunction.lineDeriv_eq_fderiv ψ le_top, PiLp.inner_apply,
      gradient_apply_eq_fderiv_apply_single,
      (ψ.contDiff.contDiffAt.hasFDerivAt_fderiv_apply (by simp) _).fderiv]
  have hgrad : ⟪∇ (ψ : EuclideanSpace ℝ ι → ℝ) x, g x⟫_ℝ =
      ∑ i, lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x (EuclideanSpace.single i 1) * g x i := by
    simp [-inner_gradient_left, PiLp.inner_apply, gradient_apply_eq_fderiv_apply_single,
      TestFunction.lineDeriv_eq_fderiv ψ le_top, mul_comm]
  rw [map_sub, map_sum, sub_apply, sum_apply, Finset.sum_congr rfl fun i _ ↦
      divergenceCLM_smulTestField (hr i) _ hx, divergenceCLM_smulTestField hgs ψ hx,
    Finset.sum_add_distrib]
  simp only [coe_lineDerivCLM _ le_top]
  rw [hhess, htrg, hgrad]
  simp [htr]

omit [DecidableEq ι] in
/-- The rows of a matrix field with smooth entries are smooth vector fields. -/
private theorem contDiffOn_toLp_row (hK : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) Ω) (i : ι) :
    ContDiffOn ℝ ∞ (fun x ↦ WithLp.toLp 2 (K x i)) Ω :=
  contDiffOn_piLp' 2 fun j ↦ hK i j

/-- The row divergence of a matrix field with smooth entries is smooth. -/
private theorem contDiffOn_of_eq_sum_fderiv (hK : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) Ω)
    (hg : ∀ x ∈ Ω, ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1)) :
    ContDiffOn ℝ ∞ g Ω :=
  contDiffOn_piLp' 2 fun i ↦ (ContDiffOn.sum fun j _ ↦
    ((hK i j).fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const).congr
      fun x hx ↦ hg x hx i

omit [DecidableEq ι] in
/-- A matrix field with entries locally Lipschitz on `Ω` is continuous on `Ω`. -/
private theorem continuousOn_of_locallyLipschitzOn_apply
    (hK : ∀ i j, LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x i j)) :
    ContinuousOn K Ω :=
  continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (hK i j).continuousOn

variable {mu : Measure (EuclideanSpace ℝ ι)}

omit [DecidableEq ι] in
/-- A bounded matrix field with entries locally Lipschitz on `Ω`, as a principal coefficient alone,
has an essentially bounded field of pointwise energy forms on `Ω`. -/
private theorem memLp_energyIntegrand_of_locallyLipschitzOn_apply
    (hK : ∀ i j, LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x i j)) {Λ : ℝ}
    (hKb : ∀ x ∈ Ω, ‖matrixBilinearForm (K x)‖ ≤ Λ) :
    MemLp (fun x ↦ energyIntegrand (K x) ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
      ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤ (mu.restrict Ω) :=
  memLp_energyIntegrand_of_continuousOn_of_norm_le (b := 0) (c := 0)
    (continuousOn_of_locallyLipschitzOn_apply hK) continuousOn_const continuousOn_const hKb
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)

/-- The essentially bounded row divergence of a matrix field, as a drift alone, has an essentially
bounded field of pointwise energy forms on `Ω`. -/
private theorem memLp_energyIntegrand_drift_of_ae_eq_sum_fderiv
    (hg : ∀ᵐ x ∂mu.restrict Ω, ∀ i,
      g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    {β : ℝ} (hgb : ∀ᵐ x ∂mu.restrict Ω, ‖g x‖ ≤ β) :
    MemLp (fun x ↦ energyIntegrand ((0 : EuclideanSpace ℝ ι → Matrix ι ι ℝ) x) (g x)
      ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤ (mu.restrict Ω) :=
  memLp_energyIntegrand_of_memLp_top (Lam := 0) le_rfl aestronglyMeasurable_const
    (fun _ _ _ _ ↦ by simp) (memLp_top_of_bound (aestronglyMeasurable_of_ae_eq_sum_fderiv hg) β hgb)
    (memLp_top_const 0)

variable [mu.IsAddHaarMeasure]

/-- **The antisymmetric part of a principal coefficient is a drift.** Let `K` be a matrix field
with entries smooth on `Ω` and antisymmetric values, `Kᵀ = -K`, and let `g` be its row divergence,
`gᵢ = ∑ⱼ ∂ⱼ Kᵢⱼ` on `Ω`. Then `∫_Ω ⟨K ∇u, ∇ψ⟩ = ∫_Ω ⟪g, ∇u⟫ ψ` for every `u ∈ H¹(Ω)` and every
test function `ψ`: weakly, `-∂ᵢ(Kⁱʲ ∂ⱼu) = gⁱ ∂ᵢu`. No bound on `K` or `g` is needed. -/
theorem energyFormH1_ofTestFunctionₗ_eq_of_transpose_eq_neg
    (hK : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) Ω) (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    (hg : ∀ x ∈ Ω, ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    (u : W1p mu Ω 2) (ψ : 𝓓(Ω, ℝ)) :
    energyFormH1 K 0 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      energyFormH1 0 g 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) := by
  have hr := contDiffOn_toLp_row hK
  have hgs := contDiffOn_of_eq_sum_fderiv hK hg
  have hdiv := divergenceCLM_sum_sub_eq_zero hK hKt hg hr hgs ψ
  set Φ : 𝓓(Ω, EuclideanSpace ℝ ι) :=
    ∑ i, smulTestField (hr i) (lineDerivCLM ℝ (EuclideanSpace.single i 1) ψ)
  set Ψ : 𝓓(Ω, EuclideanSpace ℝ ι) := smulTestField hgs ψ
  have hloc := W1p.locallyIntegrableOn_gradient u
  -- A test vector field vanishes off `Ω`, so its pairing with `∇u` may be integrated over `E`.
  have hpair : ∀ Θ : 𝓓(Ω, EuclideanSpace ℝ ι), ∫ x in Ω, ⟪Θ x, W1p.gradient u x⟫_ℝ ∂mu =
      ∫ x, ⟪Θ x, W1p.gradient u x⟫_ℝ ∂mu := fun Θ ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (Θ.tsupport_subset h), inner_zero_left]
  have hΦ : energyFormH1 K 0 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      ∫ x, ⟪Φ x, W1p.gradient u x⟫_ℝ ∂mu := by
    rw [energyFormH1_zero_zero_eq_setIntegral, ← hpair]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 ψ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx, matrixBilinearForm_apply]
    simp [Φ, sum_apply, sum_inner, inner_smul_left, dotProduct, Matrix.mulVec,
      gradient_apply_eq_fderiv_apply_single, TestFunction.lineDeriv_eq_fderiv ψ le_top,
      PiLp.inner_apply, mul_comm (K _ _ _)]
  have hΨ : energyFormH1 0 g 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      ∫ x, ⟪Ψ x, W1p.gradient u x⟫_ℝ ∂mu := by
    rw [energyFormH1_def, ← hpair]
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := mu) 2 ψ] with x hx
    simp [Ψ, energyIntegrand_apply, driftForm_apply, massForm_apply, jetField_apply, hx,
      inner_smul_left, mul_comm]
  have hzero := (W1p.hasWeakFDerivOn u).integral_divergenceCLM_smul_eq_neg_integral (Φ - Ψ)
  simp only [hdiv, zero_smul, integral_zero, zero_eq_neg] at hzero
  rw [hΦ, hΨ, ← sub_eq_zero, ← integral_sub (TestFunction.integrable_inner hloc Φ)
    (TestFunction.integrable_inner hloc Ψ), ← hzero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [innerSL_apply_apply, sub_apply, inner_sub_right]
  rw [real_inner_comm (Φ x), real_inner_comm (Ψ x)]

/-- Integration by parts of the products `(∂ⱼf) Kᵢⱼ` against a test function `ψ`, for `f` smooth
and `K` with entries locally Lipschitz on `Ω`: by the Leibniz rule, `(∂ⱼf) Kᵢⱼ` has the weak
derivative `∂ⱼf ∂ᵢKᵢⱼ + ∂ᵢ∂ⱼf Kᵢⱼ` in the direction `eᵢ`. -/
private theorem integral_sum_sum_lineDeriv_smul_eq_neg
    (hK : ∀ i j, LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x i j))
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (ψ : 𝓓(Ω, ℝ)) :
    ∫ x, ∑ i, ∑ j, lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x (EuclideanSpace.single i 1) •
        (fderiv ℝ f x (EuclideanSpace.single j 1) • K x i j) ∂mu =
      -∫ x, ∑ i, ∑ j, (ψ : EuclideanSpace ℝ ι → ℝ) x •
        (fderiv ℝ f x (EuclideanSpace.single j 1) •
            fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1) • K x i j) ∂mu := by
  have hw : ∀ i j, HasWeakLineDerivOn mu Ω
      (fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1) • K x i j)
      (fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1) •
          fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) • K x i j) (EuclideanSpace.single i 1) := fun i j ↦
    ((LocallyLipschitzOn.hasWeakFDerivOn_fderiv (μ := mu) (hK i j)).hasWeakLineDerivOn
      _).contDiffOn_smul ((hf.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const)
  have hA := fun i j ↦ integrable_lineDeriv_smul_of_locallyIntegrableOn
    (hw i j).locallyIntegrableOn ψ (EuclideanSpace.single i 1)
  have hB := fun i j ↦ ψ.integrable_smul (hw i j).locallyIntegrableOn_deriv
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hA i j,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hB i j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hA i j, integral_finsetSum _ fun j _ ↦ hB i j,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (hw i j).integral_lineDeriv_smul_eq_neg_integral_smul ψ

/-- The integrand left by integrating by parts is `-⟪g, ∇f⟫` at every point of `Ω` where `g` is the
row divergence of the antisymmetric field `K`: the Hessian of `f` contracted with `K` vanishes,
and `∑ᵢ ∂ᵢKᵢⱼ = -gⱼ` by antisymmetry. -/
private theorem sum_sum_smul_add_smul_eq_neg_inner (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ Ω)
    (hgx : ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1)) :
    ∑ i, ∑ j, (fderiv ℝ f x (EuclideanSpace.single j 1) •
          fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) • K x i j) = -⟪g x, ∇ f x⟫_ℝ := by
  -- The Hessian of `f`, contracted with `K x`, vanishes.
  have hhess : ∑ i, ∑ j, fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) • K x i j = 0 := by
    have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (Ω.isOpen.mem_nhds hx)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hfx.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have h := sum_sum_smul_fderiv_fderiv_apply_eq_zero_of_transpose_eq_neg hfx (by simp)
      (fun i ↦ EuclideanSpace.single i (1 : ℝ)) (A := (K x)ᵀ)
      (by rw [Matrix.transpose_transpose, hKt x hx, neg_neg])
    rw [Finset.sum_comm] at h
    simp only [fderiv_clm_apply_const_apply hdiff, Matrix.transpose_apply] at h ⊢
    simpa [smul_eq_mul, mul_comm] using h
  -- The drift term: `∑ᵢ ∂ᵢKᵢⱼ = -∑ᵢ ∂ᵢKⱼᵢ = -gⱼ`.
  have hdrift : ∑ i, ∑ j, fderiv ℝ f x (EuclideanSpace.single j 1) •
      fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single i 1) = -⟪g x, ∇ f x⟫_ℝ := by
    have h1 : ∀ i j, fderiv ℝ f x (EuclideanSpace.single j 1) •
        fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single i 1) =
          -(fderiv ℝ f x (EuclideanSpace.single j 1) •
            fderiv ℝ (fun y ↦ K y j i) x (EuclideanSpace.single i 1)) := fun i j ↦ by
      have heq : (fun y ↦ K y i j) =ᶠ[𝓝 x] fun y ↦ -K y j i :=
        Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ by
          simpa using congrFun (congrFun (hKt y hy) j) i
      rw [heq.fderiv_eq, fderiv_fun_neg]
      simp
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h1 i j]
    simp only [Finset.sum_neg_distrib, neg_inj]
    rw [Finset.sum_comm]
    simp only [smul_eq_mul, ← Finset.mul_sum]
    simp [-inner_gradient_left, -inner_gradient_right, PiLp.inner_apply,
      gradient_apply_eq_fderiv_apply_single, hgx]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib, hhess,
    add_zero, hdrift]

/-- The identity for a test function and an element of `H¹(Ω)` represented by a function `f`
smooth on `Ω`, for `K` with entries only locally Lipschitz: integrating by parts
(`integral_sum_sum_lineDeriv_smul_eq_neg`) leaves `-∫ ψ ∑ᵢⱼ (∂ᵢKᵢⱼ ∂ⱼf + Kᵢⱼ ∂ᵢ∂ⱼf)`, which is
`∫ ψ ⟪g, ∇f⟫` (`sum_sum_smul_add_smul_eq_neg_inner`). -/
private theorem energyFormH1_ofTestFunctionₗ_eq_of_contDiffOn
    (hK : ∀ i j, LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x i j))
    (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    (hg : ∀ᵐ x ∂mu.restrict Ω, ∀ i,
      g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    {u : W1p mu Ω 2} {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hu : W1p.value u =ᵐ[mu.restrict Ω] f) (ψ : 𝓓(Ω, ℝ)) :
    energyFormH1 K 0 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      energyFormH1 0 g 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) := by
  have hψΩ : ∀ x, x ∉ (Ω : Set (EuclideanSpace ℝ ι)) → (ψ : EuclideanSpace ℝ ι → ℝ) x = 0 ∧
      ∀ v, lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x v = 0 := fun x hx ↦ by
    have h0 : (ψ : EuclideanSpace ℝ ι → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (ψ.tsupport_subset h)
    refine ⟨h0.eq_of_nhds, fun v ↦ ?_⟩
    rw [TestFunction.lineDeriv_eq_fderiv ψ le_top, h0.fderiv_eq]
    simp
  have hgradu := W1p.gradient_ae_eq_of_contDiffOn u (hf.of_le (by simp)) hu
  -- The left side is `∫ ∑ᵢⱼ ∂ᵢψ (∂ⱼf) Kᵢⱼ`; the integrand vanishes off `Ω`.
  have hL : energyFormH1 K 0 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      ∫ x, ∑ i, ∑ j, lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x (EuclideanSpace.single i 1) •
        (fderiv ℝ f x (EuclideanSpace.single j 1) • K x i j) ∂mu := by
    rw [energyFormH1_zero_zero_eq_setIntegral,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (EuclideanSpace ℝ ι)))
        (f := fun x ↦ ∑ i, ∑ j, lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x
          (EuclideanSpace.single i 1) • (fderiv ℝ f x (EuclideanSpace.single j 1) • K x i j))
        fun x hx ↦ by simp [(hψΩ x hx).2]]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 ψ, hgradu] with x hx hxu
    rw [W1p.gradient_ofTestFunctionₗ, hx, hxu, matrixBilinearForm_apply]
    simp [dotProduct, Matrix.mulVec, gradient_apply_eq_fderiv_apply_single,
      TestFunction.lineDeriv_eq_fderiv ψ le_top, Finset.mul_sum, mul_comm, mul_left_comm]
  -- The right side is `∫ ψ ⟪g, ∇f⟫`, again with an integrand vanishing off `Ω`.
  have hR : energyFormH1 0 g 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      -∫ x, ∑ i, ∑ j, (ψ : EuclideanSpace ℝ ι → ℝ) x •
        (fderiv ℝ f x (EuclideanSpace.single j 1) •
            fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1) • K x i j) ∂mu := by
    rw [← integral_neg, energyFormH1_def,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (EuclideanSpace ℝ ι)))
        (f := fun x ↦ -∑ i, ∑ j, (ψ : EuclideanSpace ℝ ι → ℝ) x •
          (fderiv ℝ f x (EuclideanSpace.single j 1) •
              fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single i 1) +
            fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
              (EuclideanSpace.single i 1) • K x i j))
        fun x hx ↦ by simp [(hψΩ x hx).1]]
    refine integral_congr_ae ?_
    filter_upwards [hg, hgradu, testFunctionLp_apply_ae (mu := mu) 2 ψ,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hgx hxu hψx hxΩ
    simp only [energyIntegrand_apply, driftForm_apply, massForm_apply, jetField_apply,
      W1p.value_ofTestFunctionₗ, hψx, hxu, Pi.zero_apply, matrixBilinearForm_zero, zero_apply,
      zero_mul, zero_add, add_zero]
    simp_rw [← Finset.smul_sum]
    rw [sum_sum_smul_add_smul_eq_neg_inner hKt hf hxΩ hgx, smul_eq_mul]
    ring
  rw [hL, hR, integral_sum_sum_lineDeriv_smul_eq_neg hK hf ψ]

/-- **The antisymmetric part of a principal coefficient is a drift**, on `H¹₀(Ω)`. Let `K` be a
bounded matrix field with entries locally Lipschitz on `Ω` and antisymmetric values, whose row
divergence `gᵢ = ∑ⱼ ∂ⱼ Kᵢⱼ`, defined almost everywhere by Rademacher's theorem, is essentially
bounded on `Ω`. Then `∫_Ω ⟨K ∇u, ∇v⟩ = ∫_Ω ⟪g, ∇u⟫ v` for every `u ∈ H¹(Ω)` and every
`v ∈ H¹₀(Ω)`. In particular this holds for `K` Lipschitz on `Ω`, or for a bounded field smooth on
`Ω` with bounded derivatives. -/
theorem energyFormH1_eq_of_transpose_eq_neg
    (hK : ∀ i j, LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x i j))
    (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    (hg : ∀ᵐ x ∂mu.restrict Ω, ∀ i,
      g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    {Λ β : ℝ} (hKb : ∀ x ∈ Ω, ‖matrixBilinearForm (K x)‖ ≤ Λ)
    (hgb : ∀ᵐ x ∂mu.restrict Ω, ‖g x‖ ≤ β) (u : W1p mu Ω 2) (v : W1p0 mu Ω 2) :
    energyFormH1 K 0 0 u v = energyFormH1 0 g 0 u v := by
  have hcK := memLp_energyIntegrand_of_locallyLipschitzOn_apply (mu := mu) hK hKb
  have hcg := memLp_energyIntegrand_drift_of_ae_eq_sum_fderiv (mu := mu) hg hgb
  -- Against a test function, the identity holds on the dense set of smooth elements of `H¹(Ω)`.
  have htest : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 K 0 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      energyFormH1 0 g 0 u (W1p.ofTestFunctionₗ mu Ω 2 ψ) := fun ψ ↦ by
    have hclosed : IsClosed {w : W1p mu Ω 2 | energyFormH1L hcK w (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
        energyFormH1L hcg w (W1p.ofTestFunctionₗ mu Ω 2 ψ)} :=
      isClosed_eq ((energyFormH1L hcK).continuous.clm_apply continuous_const)
        ((energyFormH1L hcg).continuous.clm_apply continuous_const)
    have hmem : u ∈ {w : W1p mu Ω 2 | energyFormH1L hcK w (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
        energyFormH1L hcg w (W1p.ofTestFunctionₗ mu Ω 2 ψ)} := by
      refine closure_minimal ?_ hclosed
        (Wkp.dense_contDiffOn_representatives (p := 2) ENNReal.ofNat_ne_top 1 u)
      rintro (w : Wkp mu Ω 2 1) ⟨f, hf, hw⟩
      rw [Wkp.value_one] at hw
      exact (energyFormH1L_apply hcK w _).trans
        ((energyFormH1_ofTestFunctionₗ_eq_of_contDiffOn hK hKt hg hf hw ψ).trans
          (energyFormH1L_apply hcg w _).symm)
    simpa only [Set.mem_ofPred_eq, energyFormH1L_apply] using hmem
  have hclosed : IsClosed {w : W1p mu Ω 2 | energyFormH1L hcK u w = energyFormH1L hcg u w} :=
    isClosed_eq (energyFormH1L hcK u).continuous (energyFormH1L hcg u).continuous
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun ψ ↦ by
    simpa only [Set.mem_ofPred_eq, energyFormH1L_apply] using htest ψ) v.property
  simpa only [Set.mem_ofPred_eq, energyFormH1L_apply] using hmem

/-- Adding `K` to the principal coefficient of a bounded coefficient triple `(a, b, c)` has the same
effect on `a(u, v)` as adding `g` to the drift, as soon as `∫_Ω ⟨K ∇u, ∇v⟩ = ∫_Ω ⟪g, ∇u⟫ v` for this
pair `u, v`. -/
private theorem energyFormH1_add_eq_add_drift_of_eq {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Ω))
    (hK : ∀ i j, LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x i j))
    (hg : ∀ᵐ x ∂mu.restrict Ω, ∀ i,
      g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    {Λ β : ℝ} (hKb : ∀ x ∈ Ω, ‖matrixBilinearForm (K x)‖ ≤ Λ)
    (hgb : ∀ᵐ x ∂mu.restrict Ω, ‖g x‖ ≤ β)
    {u v : W1p mu Ω 2} (h : energyFormH1 K 0 0 u v = energyFormH1 0 g 0 u v) :
    energyFormH1 (a + K) b c u v = energyFormH1 a (b + g) c u v := by
  have hcK := memLp_energyIntegrand_of_locallyLipschitzOn_apply (mu := mu) hK hKb
  have hcg := memLp_energyIntegrand_drift_of_ae_eq_sum_fderiv (mu := mu) hg hgb
  calc energyFormH1 (a + K) b c u v = energyFormH1 (a + K) (b + 0) (c + 0) u v := by simp
    _ = energyFormH1 a b c u v + energyFormH1 K 0 0 u v := energyFormH1_add hcoeff hcK u v
    _ = energyFormH1 a b c u v + energyFormH1 0 g 0 u v := by rw [h]
    _ = energyFormH1 (a + 0) (b + g) (c + 0) u v := (energyFormH1_add hcoeff hcg u v).symm
    _ = energyFormH1 a (b + g) c u v := by simp

/-- **Moving the antisymmetric part of the principal coefficient into the drift.** Adding to the
principal coefficient of a bounded coefficient triple `(a, b, c)` a bounded matrix field `K` with
entries locally Lipschitz on `Ω` and antisymmetric values, whose row divergence `g` is essentially
bounded, has the same effect on the energy form on `H¹(Ω) × H¹₀(Ω)` as adding `g` to the drift. -/
theorem energyFormH1_add_eq_of_transpose_eq_neg {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Ω))
    (hK : ∀ i j, LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x i j))
    (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    (hg : ∀ᵐ x ∂mu.restrict Ω, ∀ i,
      g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    {Λ β : ℝ} (hKb : ∀ x ∈ Ω, ‖matrixBilinearForm (K x)‖ ≤ Λ)
    (hgb : ∀ᵐ x ∂mu.restrict Ω, ‖g x‖ ≤ β) (u : W1p mu Ω 2) (v : W1p0 mu Ω 2) :
    energyFormH1 (a + K) b c u v = energyFormH1 a (b + g) c u v :=
  energyFormH1_add_eq_add_drift_of_eq hcoeff hK hg hKb hgb
    (energyFormH1_eq_of_transpose_eq_neg hK hKt hg hKb hgb u v)

/-- The symmetric part `x ↦ (a x + (a x)ᵀ) / 2` of an almost everywhere strongly measurable
coefficient field is almost everywhere strongly measurable. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.coefficientSymmetricPart {n X : Type*}
    [MeasurableSpace X] {μ : Measure X} {a : X → Matrix n n ℝ} (ha : AEStronglyMeasurable a μ) :
    AEStronglyMeasurable (fun x ↦ coefficientSymmetricPart (a x)) μ := by
  simp_rw [coefficientSymmetricPart_def]
  exact ((continuous_id.add continuous_id.matrix_transpose).const_smul
    (1 / 2 : ℝ)).comp_aestronglyMeasurable ha

/-- **The antisymmetric part of the principal coefficient is a bounded drift.** Let `a` be
inverse-coercive on `Ω` (`TauCeti.PDE.IsUniformlyEllipticAE`), with measurable symmetric part
`aₛ = (a + aᵀ) / 2`, and let `b`, `c` be measurable and bounded almost everywhere on `Ω`. If the
antisymmetric part `a - aₛ` of `a` is `L`-Lipschitz on `Ω` as a field of bilinear forms, there is a
measurable field `g`, bounded on `Ω` by `n² L`, such that on `H¹(Ω) × H¹₀(Ω)` the energy form of
`(a, b, c)` is that of `(aₛ, b + g, c)`. The field `g` is the row divergence
`gᵢ = ∑ⱼ ∂ⱼ(a - aₛ)ᵢⱼ` of `a - aₛ`. -/
theorem exists_energyFormH1_eq_coefficientSymmetricPart {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    {lam Lam beta gamma : ℝ}
    (hS : AEStronglyMeasurable (fun x ↦ coefficientSymmetricPart (a x)) (mu.restrict Ω))
    (hell : IsUniformlyEllipticAE mu (Ω : Set (EuclideanSpace ℝ ι)) a lam Lam) {L : ℝ≥0}
    (hL : LipschitzOnWith L (fun x ↦ matrixBilinearForm (a x - coefficientSymmetricPart (a x))) Ω)
    (hb : AEStronglyMeasurable b (mu.restrict Ω)) (hc : AEStronglyMeasurable c (mu.restrict Ω))
    (hb_bound : ∀ᵐ x ∂mu.restrict Ω, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Ω, ‖c x‖ ≤ gamma) :
    ∃ g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, AEStronglyMeasurable g (mu.restrict Ω) ∧
      (∀ x ∈ Ω, ‖g x‖ ≤ Fintype.card ι ^ 2 * L) ∧
      (∀ x i, g x i = ∑ j, fderiv ℝ (fun y ↦ (a y - coefficientSymmetricPart (a y)) i j) x
        (EuclideanSpace.single j 1)) ∧
      ∀ (u : W1p mu Ω 2) (v : W1p0 mu Ω 2), energyFormH1 a b c u v =
        energyFormH1 (fun x ↦ coefficientSymmetricPart (a x)) (b + g) c u v := by
  set S : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun x ↦ coefficientSymmetricPart (a x)
  set K : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun x ↦ a x - S x
  have hKij : ∀ i j, LipschitzOnWith L (fun x ↦ K x i j) Ω :=
    lipschitzOnWith_apply_apply_of_matrixBilinearForm hL
  set g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ (EuclideanSpace.equiv ι ℝ).symm
    fun i ↦ ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1)
  have hgi : ∀ x i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1) :=
    fun x i ↦ by simp [g]
  have hgb : ∀ x ∈ Ω, ‖g x‖ ≤ Fintype.card ι ^ 2 * L := fun x hx ↦
    norm_le_of_eq_sum_fderiv_of_lipschitzOnWith hKij (Ω.isOpen.mem_nhds hx) (hgi x)
  -- `K` is continuous on `Ω`, so its almost-everywhere bound holds at every point of `Ω`.
  have hKc : ContinuousOn (fun x ↦ ‖matrixBilinearForm (K x)‖) Ω :=
    (continuous_norm (E := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)).comp_continuousOn
      hL.continuousOn
  have hKb : ∀ x ∈ Ω, ‖matrixBilinearForm (K x)‖ ≤ Lam + Lam :=
    ContinuousOn.le_of_ae_le (μ := mu) Ω.isOpen hKc continuousOn_const <| by
      filter_upwards [hell.ae_opNorm_matrixBilinearForm_le,
        hell.coefficientSymmetricPart.ae_opNorm_matrixBilinearForm_le] with x hax hSx
      rw [matrixBilinearForm_sub]
      exact (norm_sub_le (matrixBilinearForm (a x)) (matrixBilinearForm (S x))).trans
        (add_le_add hax hSx)
  have hcoeff : MemLp (fun x ↦ energyIntegrand (S x) (b x) (c x)) ⊤ (mu.restrict Ω) :=
    hell.coefficientSymmetricPart.memLp_energyIntegrand hS hb hc hb_bound hc_bound
  refine ⟨g, aestronglyMeasurable_of_ae_eq_sum_fderiv (ae_of_all _ hgi), hgb, hgi, fun u v ↦ ?_⟩
  have haSK : a = S + K := funext fun x ↦ by simp [K]
  rw [haSK]
  exact energyFormH1_add_eq_of_transpose_eq_neg hcoeff (fun i j ↦ (hKij i j).locallyLipschitzOn)
    (fun x _ ↦ transpose_sub_coefficientSymmetricPart_eq_neg (a x)) (ae_of_all _ hgi) hKb
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hgb) u v

omit [DecidableEq ι] in
/-- Adding a constant antisymmetric matrix `A` to the principal coefficient of a bounded coefficient
triple does not change the energy form on `H¹(Ω) × H¹₀(Ω)`. -/
theorem energyFormH1_add_const_eq_of_transpose_eq_neg {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Ω))
    {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) (u : W1p mu Ω 2) (v : W1p0 mu Ω 2) :
    energyFormH1 (fun x ↦ a x + A) b c u v = energyFormH1 a b c u v := by
  classical
  have h := energyFormH1_add_eq_of_transpose_eq_neg (K := fun _ ↦ A) (g := 0) hcoeff
    (fun _ _ ↦ (LocallyLipschitz.const _).locallyLipschitzOn) (fun _ _ ↦ hA)
    (ae_of_all _ fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    (ae_of_all _ fun _ ↦ (norm_zero (E := EuclideanSpace ℝ ι)).le) u v
  rwa [add_zero] at h

/-! ### The boundary term on `H¹(Ω) × H¹(Ω)` -/

omit [DecidableEq ι] in
/-- With a constant principal coefficient `A` and no lower-order terms, the energy form of two
functions whose weak gradients are the constants `p` and `q` on `Ω` is `|Ω| qᵀ A p`. -/
theorem energyFormH1_const_zero_zero_of_gradient_ae_eq (A : Matrix ι ι ℝ) {u v : W1p mu Ω 2}
    {p q : EuclideanSpace ℝ ι} (hu : W1p.gradient u =ᵐ[mu.restrict Ω] fun _ ↦ p)
    (hv : W1p.gradient v =ᵐ[mu.restrict Ω] fun _ ↦ q) :
    energyFormH1 (fun _ ↦ A) 0 0 u v = mu.real Ω * matrixBilinearForm A q p := by
  rw [energyFormH1_def, ← smul_eq_mul, ← setIntegral_const]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with x hux hvx
  simp [jetField_apply, hux, hvx]

omit [DecidableEq ι] in
/-- Adding a constant matrix `A` to the principal coefficient of a bounded coefficient triple adds
`|Ω| qᵀ A p` to the energy form of two functions whose weak gradients are the constants `p` and `q`
on `Ω`. The added term is `∫_Ω ∇v · A ∇u`; for antisymmetric `A` this integral vanishes whenever
`v ∈ H¹₀(Ω)` (`TauCeti.PDE.energyFormH1_add_const_eq_of_transpose_eq_neg`), so it is a boundary
term. -/
theorem energyFormH1_add_const_eq_add_of_gradient_ae_eq {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Ω))
    (A : Matrix ι ι ℝ) {u v : W1p mu Ω 2} {p q : EuclideanSpace ℝ ι}
    (hu : W1p.gradient u =ᵐ[mu.restrict Ω] fun _ ↦ p)
    (hv : W1p.gradient v =ᵐ[mu.restrict Ω] fun _ ↦ q) :
    energyFormH1 (fun x ↦ a x + A) b c u v =
      energyFormH1 a b c u v + mu.real Ω * matrixBilinearForm A q p := by
  have h := energyFormH1_add (a' := fun _ ↦ A) (b' := 0) (c' := 0) hcoeff
    (memLp_energyIntegrand_const_zero_zero A) u v
  rw [add_zero, add_zero, energyFormH1_const_zero_zero_of_gradient_ae_eq A hu hv] at h
  exact h

omit [DecidableEq ι] in
/-- **A constant antisymmetric part is seen on `H¹(Ω) × H¹(Ω)`.** On a nonempty bounded open set,
adding a nonzero constant matrix `A` to the principal coefficient of a bounded coefficient triple
changes the energy form on `H¹(Ω) × H¹(Ω)`: if `Aᵢⱼ ≠ 0`, the coordinate functions `xⱼ` and `xᵢ`
pick up the extra term `|Ω| Aᵢⱼ`. For antisymmetric `A` the energy form is unchanged on
`H¹(Ω) × H¹₀(Ω)` (`TauCeti.PDE.energyFormH1_add_const_eq_of_transpose_eq_neg`), so there the
restriction of the second argument to `H¹₀(Ω)` cannot be dropped. -/
theorem exists_energyFormH1_add_const_ne
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Ω))
    {A : Matrix ι ι ℝ} (hA : A ≠ 0) :
    ∃ u v : W1p mu Ω 2, energyFormH1 (fun x ↦ a x + A) b c u v ≠ energyFormH1 a b c u v := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hA (Matrix.ext h)
  obtain ⟨u, -, hu⟩ := W1p.exists_value_gradient_ae_eq_apply (mu := mu) (p := 2) hΩ j
  obtain ⟨v, -, hv⟩ := W1p.exists_value_gradient_ae_eq_apply (mu := mu) (p := 2) hΩ i
  refine ⟨u, v, ?_⟩
  rw [energyFormH1_add_const_eq_add_of_gradient_ae_eq hcoeff A hu hv, ne_eq, add_eq_left]
  have hpos : 0 < mu.real Ω :=
    ENNReal.toReal_pos (Ω.isOpen.measure_ne_zero mu hne) hΩ.measure_lt_top.ne
  simpa [hpos.ne'] using hij

/-! ### Compactly supported antisymmetric parts -/

/-- The row divergence of a matrix field vanishes at the points of `Ω` outside the support of the
field. -/
private theorem eq_zero_of_notMem_tsupport_of_eq_sum_fderiv
    (hg : ∀ x ∈ Ω, ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    {x : EuclideanSpace ℝ ι} (hxΩ : x ∈ Ω) (hx : x ∉ tsupport K) : g x = 0 := by
  have hK0 : K =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  ext i
  rw [hg x hxΩ i, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hKij : (fun y ↦ K y i j) =ᶠ[𝓝 x] fun _ ↦ 0 := hK0.mono fun y hy ↦ by simp [hy]
  rw [hKij.fderiv_eq]
  simp

/-- A matrix field with entries smooth on `Ω` and compact topological support inside `Ω` is bounded
on `Ω`, and so is its row divergence. -/
private theorem exists_bounds_of_hasCompactSupport
    (hK : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) Ω)
    (hg : ∀ x ∈ Ω, ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    (hKc : HasCompactSupport K) (hKΩ : tsupport K ⊆ Ω) :
    ∃ Λ β : ℝ, (∀ x ∈ Ω, ‖matrixBilinearForm (K x)‖ ≤ Λ) ∧ ∀ x ∈ Ω, ‖g x‖ ≤ β := by
  obtain ⟨Λ, hΛ⟩ := hKc.isCompact.exists_bound_of_continuousOn
    (f := fun x ↦ ∑ i, ∑ j, |K x i j|) (continuousOn_finsetSum _ fun i _ ↦
      continuousOn_finsetSum _ fun j _ ↦ ((hK i j).continuousOn.mono hKΩ).abs)
  obtain ⟨β, hβ⟩ := hKc.isCompact.exists_bound_of_continuousOn
    ((contDiffOn_of_eq_sum_fderiv hK hg).continuousOn.mono hKΩ)
  refine ⟨max Λ 0, max β 0, fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hxK : x ∈ tsupport K
    · refine (norm_matrixBilinearForm_le_sum_abs _).trans ((le_abs_self _).trans ?_)
      exact (Real.norm_eq_abs _ ▸ hΛ x hxK).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hxK]
      exact (norm_matrixBilinearForm_le_sum_abs _).trans (by simp)
  · by_cases hxK : x ∈ tsupport K
    · exact (hβ x hxK).trans (le_max_left _ _)
    · rw [eq_zero_of_notMem_tsupport_of_eq_sum_fderiv hg hx hxK, norm_zero]
      exact le_max_right _ _

/-- **A compactly supported antisymmetric part of the principal coefficient is a drift**, on all of
`H¹(Ω)`. Let `K` be a matrix field with entries smooth on `Ω`, antisymmetric values and compact
topological support inside `Ω`, and let `g` be its row divergence, `gᵢ = ∑ⱼ ∂ⱼ Kᵢⱼ` on `Ω`. Then
`∫_Ω ⟨K ∇u, ∇v⟩ = ∫_Ω ⟪g, ∇u⟫ v` for all `u, v ∈ H¹(Ω)`, with no boundary term, since `K` vanishes
near `∂Ω`. -/
theorem energyFormH1_eq_of_transpose_eq_neg_of_hasCompactSupport
    (hK : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) Ω) (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    (hg : ∀ x ∈ Ω, ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    (hKc : HasCompactSupport K) (hKΩ : tsupport K ⊆ Ω) (u v : W1p mu Ω 2) :
    energyFormH1 K 0 0 u v = energyFormH1 0 g 0 u v := by
  obtain ⟨Λ, β, hKb, hgb⟩ := exists_bounds_of_hasCompactSupport hK hg hKc hKΩ
  -- A cutoff equal to `1` near the support of `K` moves `v` into `H¹₀(Ω)` without changing its jet
  -- where the coefficients live.
  obtain ⟨χ, M, hχ, -, hχ1, hχc, hχΩ, hM, hχM, hgradM⟩ :=
    hKc.isCompact.exists_contDiff_cutoff_with_bounds Ω.isOpen hKΩ
  set w := W1p.contDiffSMul χ hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x) v
  have hw : w ∈ w1p0Submodule mu Ω 2 :=
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by simp) hχ hM _ _ hχc hχΩ v
  have hjet : ∀ᵐ x ∂mu.restrict Ω, x ∈ tsupport K → jetField v x = jetField w x := by
    filter_upwards [W1p.value_contDiffSMul_ae hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x) v,
      W1p.gradient_contDiffSMul_ae hχ hM (fun x _ ↦ hχM x) (fun x _ ↦ hgradM x) v]
      with x hv hgr hx
    have h1 : χ =ᶠ[𝓝 x] fun _ ↦ 1 :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds (hχ1 hx)) fun y hy ↦ interior_subset hy
    have hgr0 : ∇ χ x = 0 := by
      rw [gradient, h1.fderiv_eq]
      simp
    rw [jetField_apply, jetField_apply, hv, hgr, h1.eq_of_nhds, hgr0]
    simp
  rw [energyFormH1_eq_of_ae_jetField_eq (a := K) (b := 0) (c := 0)
      (fun x _ hx ↦ ⟨image_eq_zero_of_notMem_tsupport hx, rfl, rfl⟩) hjet,
    energyFormH1_eq_of_ae_jetField_eq (a := 0) (b := g) (c := 0)
      (fun x hxΩ hx ↦ ⟨rfl, eq_zero_of_notMem_tsupport_of_eq_sum_fderiv hg hxΩ hx, rfl⟩) hjet]
  exact energyFormH1_eq_of_transpose_eq_neg
    (fun i j ↦ ((hK i j).of_le (by simp)).locallyLipschitzOn_of_isOpen Ω.isOpen) hKt
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hg) hKb
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hgb) u ⟨w, hw⟩

/-- **Moving a compactly supported antisymmetric part of the principal coefficient into the
drift**, on all of `H¹(Ω)`. Adding to the principal coefficient of a bounded coefficient triple
`(a, b, c)` a matrix field `K` with entries smooth on `Ω`, antisymmetric values and compact
topological support inside `Ω` has the same effect on the energy form on `H¹(Ω) × H¹(Ω)` as adding
its row divergence `g` to the drift. -/
theorem energyFormH1_add_eq_of_transpose_eq_neg_of_hasCompactSupport
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Ω))
    (hK : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) Ω) (hKt : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    (hg : ∀ x ∈ Ω, ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1))
    (hKc : HasCompactSupport K) (hKΩ : tsupport K ⊆ Ω) (u v : W1p mu Ω 2) :
    energyFormH1 (a + K) b c u v = energyFormH1 a (b + g) c u v := by
  obtain ⟨Λ, β, hKb, hgb⟩ := exists_bounds_of_hasCompactSupport hK hg hKc hKΩ
  exact energyFormH1_add_eq_add_drift_of_eq hcoeff
    (fun i j ↦ ((hK i j).of_le (by simp)).locallyLipschitzOn_of_isOpen Ω.isOpen)
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hg) hKb
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hgb)
    (energyFormH1_eq_of_transpose_eq_neg_of_hasCompactSupport hK hKt hg hKc hKΩ u v)

/-! ### Witnesses in the plane -/

section Plane

variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {mu : Measure (EuclideanSpace ℝ (Fin 2))}
  [mu.IsAddHaarMeasure]

/-- In the plane, the constant coefficient `1 + k J`, with `J = !![0, -1; 1, 0]` the rotation by
a right angle, has the energy form of the Laplacian on `H¹(Ω) × H¹₀(Ω)`: the weak solutions of
`div ((1 + k J) ∇u) = f` and of `Δu = f` coincide. -/
theorem energyFormH1_one_add_const_smul_skew (k : ℝ) (u : W1p mu Ω 2) (v : W1p0 mu Ω 2) :
    energyFormH1 (fun _ ↦ 1 + k • !![0, -1; 1, 0]) 0 0 u v = energyFormH1 1 0 0 u v := by
  refine energyFormH1_add_const_eq_of_transpose_eq_neg (a := 1)
    (memLp_energyIntegrand_const_zero_zero 1) ?_ u v
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- In the plane, the variable coefficient `1 + x₀ J`, with `J = !![0, -1; 1, 0]`, satisfies
`ξ · (1 + x₀ J) ξ = ‖ξ‖²`, but on a bounded open set its energy form on `H¹(Ω) × H¹₀(Ω)` is that of
`-Δu + ∂₁u`: the Laplacian with the constant drift `e₁`. -/
theorem energyFormH1_one_add_coord_smul_skew
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (u : W1p mu Ω 2)
    (v : W1p0 mu Ω 2) :
    energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 u v =
      energyFormH1 1 (fun _ ↦ EuclideanSpace.single 1 1) 0 u v := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
  have hcoord : ∀ (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y :=
    fun y i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h := energyFormH1_add_eq_of_transpose_eq_neg (a := 1) (b := 0) (c := 0)
    (K := fun x ↦ x 0 • !![0, -1; 1, 0]) (g := fun _ ↦ EuclideanSpace.single 1 1)
    (memLp_energyIntegrand_const_zero_zero 1) (fun i j ↦ ?_) (fun x _ ↦ ?_)
    (ae_of_all _ fun x i ↦ ?_) (Λ := 2 * R) (β := 1) (fun x hx ↦ ?_)
    (ae_of_all _ fun _ ↦ by simp) u v
  · rwa [zero_add] at h
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul
      contDiff_const).locallyLipschitz.locallyLipschitzOn
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> simp [((hcoord x 0).mul_const _).fderiv]
  · have h0 : |x 0| ≤ R := (PiLp.norm_apply_le x 0).trans (by simpa using hR hx)
    have hsum : ∑ i, ∑ j, |(x 0 • !![(0 : ℝ), -1; 1, 0]) i j| = 2 * |x 0| := by
      simp [Fin.sum_univ_two, two_mul]
    refine (norm_matrixBilinearForm_le_sum_abs _).trans ?_
    rw [hsum]
    linarith

/-- On `H¹₀(Ω)` the antisymmetric part of the energy form of `1 + x₀ J` is twice its drift `∂₁`:
`B(u, v) - B(v, u) = -2 ∫_Ω (∂₁v) u`. The Dirichlet part of the form is symmetric, and the drift
form of the constant field `e₁` is antisymmetric on `H¹₀(Ω)`. -/
private theorem energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_drift
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (u v : W1p0 mu Ω 2) :
    energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (u : W1p mu Ω 2) (v : W1p mu Ω 2) -
        energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (v : W1p mu Ω 2) (u : W1p mu Ω 2) =
      -2 * energyFormH1 0 (fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0
        (v : W1p mu Ω 2) (u : W1p mu Ω 2) := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hD : MemLp (fun x ↦ energyIntegrand
      ((0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) x) ((fun _ ↦ e) x)
      ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤ (mu.restrict Ω) := by
    simpa using memLp_top_const (μ := mu.restrict Ω) (energyIntegrand 0 e 0)
  -- The form is that of `-Δ + ∂₁`, split into its Dirichlet part and its drift part.
  have hsplit (f g : W1p0 mu Ω 2) :
      energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (f : W1p mu Ω 2) (g : W1p mu Ω 2) =
        energyFormH1 1 0 0 (f : W1p mu Ω 2) (g : W1p mu Ω 2) +
          energyFormH1 0 (fun _ ↦ e) 0 (f : W1p mu Ω 2) (g : W1p mu Ω 2) := by
    have h := energyFormH1_add (a := 1) (b := 0) (c := 0) (a' := 0) (b' := fun _ ↦ e) (c' := 0)
      (memLp_energyIntegrand_const_zero_zero 1) hD (f : W1p mu Ω 2) (g : W1p mu Ω 2)
    simp only [add_zero, zero_add] at h
    rw [← h]
    exact energyFormH1_one_add_coord_smul_skew hΩ _ g
  rw [hsplit, hsplit, energyFormH1_comm_of_isSymm_ae (a := 1)
    (.of_forall fun _ ↦ Matrix.isSymm_one) (u : W1p mu Ω 2),
    energyFormH1_zero_const_eq_neg_of_mem_w1p0Submodule e u.property (v : W1p mu Ω 2)]
  ring

/-- **The antisymmetric part of the energy form of `1 + x₀ J`.** On a bounded open set of the
plane, for `u, v ∈ H¹₀(Ω)`, the energy form `B` of the variable coefficient `1 + x₀ J`, with
`J = !![0, -1; 1, 0]`, satisfies

`B(u, v) - B(v, u) = -2 ∫_Ω u ∂₁v`.

So `B` is symmetric only up to twice the drift `∂₁` of its operator `-Δu + ∂₁u`
(`TauCeti.PDE.energyFormH1_one_add_coord_smul_skew`), although `ξ · (1 + x₀ J) ξ = ‖ξ‖²`. -/
theorem energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_setIntegral
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (u v : W1p0 mu Ω 2) :
    energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (u : W1p mu Ω 2) (v : W1p mu Ω 2) -
        energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (v : W1p mu Ω 2) (u : W1p mu Ω 2) =
      -2 * ∫ x in Ω, W1p.value (u : W1p mu Ω 2) x * W1p.gradient (v : W1p mu Ω 2) x 1 ∂mu := by
  rw [energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_drift hΩ,
    energyFormH1_def]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [energyIntegrand_apply, driftForm_apply, massForm_apply, jetField_apply,
    EuclideanSpace.inner_single_left, mul_comm]

/-- On a bounded open set of the plane, the variable coefficient `1 + x₀ J` gives a form whose
antisymmetric part is twice the drift `∂₁`: for a test function `ψ` and its derivative
`∂₁ψ` along `e₁`, `B(ψ, ∂₁ψ) - B(∂₁ψ, ψ) = 2 ∫_Ω (∂₁ψ)²`. -/
theorem energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (ψ : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (W1p.ofTestFunctionₗ mu Ω 2 ψ)
        (W1p.ofTestFunctionₗ mu Ω 2 (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} ψ)) -
      energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0
        (W1p.ofTestFunctionₗ mu Ω 2 (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} ψ))
        (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      2 * ∫ x in Ω, (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} ψ) x ^ 2 ∂mu := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  refine (energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_drift hΩ
    ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
    ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule (∂_{e} ψ)⟩).trans ?_
  -- Moving the drift back from `∂₁ψ` onto `ψ` gives `2 ∫ (∂₁ψ) ∂₁ψ`.
  rw [energyFormH1_zero_const_eq_neg_of_mem_w1p0Submodule e
    (W1p.ofTestFunctionₗ_mem_w1p0Submodule (∂_{e} ψ)),
    energyFormH1_zero_const_ofTestFunctionₗ_ofTestFunctionₗ]
  simp only [← sq]
  ring

/-- **The witness `(ψ, x₁ ψ)` for the nonsymmetry of the energy form of `1 + x₀ J`.** On a bounded
open set of the plane, for a test function `ψ` and the test function `x₁ ψ`, the energy form `B`
of the variable coefficient `1 + x₀ J` satisfies `B(ψ, x₁ ψ) - B(x₁ ψ, ψ) = -∫_Ω ψ²`, which is
negative for `ψ ≠ 0` (`TestFunction.setIntegral_norm_sq_pos`). -/
theorem energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_smulLeftCLM_eq_neg_setIntegral
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (ψ : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (W1p.ofTestFunctionₗ mu Ω 2 ψ)
        (W1p.ofTestFunctionₗ mu Ω 2
          (smulLeftCLM Ω ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ψ)) -
      energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0
        (W1p.ofTestFunctionₗ mu Ω 2
          (smulLeftCLM Ω ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ψ))
        (W1p.ofTestFunctionₗ mu Ω 2 ψ) =
      -∫ x in Ω, ψ x ^ 2 ∂mu := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  set φ := smulLeftCLM Ω ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ψ
  have hx : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hφ (x : EuclideanSpace ℝ (Fin 2)) : φ x = x 1 * ψ x := by
    simp [φ, smulLeftCLM_apply_apply hx]
  -- The product rule `∂₁(x₁ ψ) = ψ + x₁ ∂₁ψ`.
  have hdφ (x : EuclideanSpace ℝ (Fin 2)) : (∂_{e} φ) x = x 1 * (∂_{e} ψ) x + ψ x := by
    have hd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x =
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.fderiv
    simp [φ, e, lineDerivOp_smulLeftCLM_apply hx, hd]
  have hint (f g : 𝓓(Ω, ℝ)) : Integrable (fun x ↦ f x * g x) (mu.restrict Ω) :=
    ((f.continuous.mul g.continuous).integrable_of_hasCompactSupport
      g.hasCompactSupport.mul_left).restrict
  -- With `A = ∫ (∂₁(x₁ ψ)) ψ`, the drift is antisymmetric, `A = -∫ (∂₁ψ) x₁ ψ`, so that
  -- `2 A = ∫ ψ²`, and the antisymmetric part of the form is `-2 A`.
  have hanti := energyFormH1_zero_const_eq_neg_of_mem_w1p0Submodule (mu := mu) e
    (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ) (W1p.ofTestFunctionₗ mu Ω 2 ψ)
  rw [energyFormH1_zero_const_ofTestFunctionₗ_ofTestFunctionₗ,
    energyFormH1_zero_const_ofTestFunctionₗ_ofTestFunctionₗ] at hanti
  have htwo : 2 * ∫ x in Ω, (∂_{e} φ) x * ψ x ∂mu = ∫ x in Ω, ψ x ^ 2 ∂mu := by
    rw [two_mul]
    nth_rw 2 [hanti]
    rw [← sub_eq_add_neg, ← integral_sub (hint _ _) (hint _ _)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hdφ, hφ]
    ring
  refine (energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq_neg_two_mul_drift hΩ
    ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
    ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans ?_
  rw [energyFormH1_zero_const_ofTestFunctionₗ_ofTestFunctionₗ, ← htwo]
  ring

/-- **The coefficient `1 + x₀ J` gives a nonsymmetric form.** On a nonempty bounded open set of
the plane, the energy form of the variable coefficient `1 + x₀ J` is not symmetric on `H¹₀(Ω)`,
although `ξ · (1 + x₀ J) ξ = ‖ξ‖²` everywhere: the quadratic form of a coefficient does not
determine the symmetry of its energy form. -/
theorem exists_energyFormH1_one_add_coord_smul_skew_ne
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    ∃ u v : W1p0 mu Ω 2,
      energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (u : W1p mu Ω 2) (v : W1p mu Ω 2) ≠
        energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 (v : W1p mu Ω 2) (u : W1p mu Ω 2) := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  -- A nonzero test function `ψ` on `Ω`; its derivative `∂₁ψ` is nonzero too.
  obtain ⟨ψ, -, -, hψ⟩ := TestFunction.exists_nonneg_integral_eq_one (n := ⊤) (μ := mu) Ω.isOpen
    hne subset_rfl
  have hψ' : ∂_{e} ψ ≠ 0 :=
    (lineDerivOp_eq_zero_iff (by simp [e])).not.2 fun h ↦ by simp [h] at hψ
  refine ⟨⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩,
    ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule (∂_{e} ψ)⟩, fun h ↦ ?_⟩
  have hsub := energyFormH1_one_add_coord_smul_skew_sub_energyFormH1_eq (mu := mu) hΩ ψ
  rw [h, sub_self] at hsub
  have hpos := setIntegral_norm_sq_pos (μ := mu) hψ'
  simp only [Real.norm_eq_abs, sq_abs] at hpos
  linarith

/-- The function `exp x₁` is the plane wave `exp ⟪e₁, ·⟫`. -/
private theorem exp_coord_one_eq :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1)) =
      fun x ↦ Real.exp ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ := by
  funext x
  simp [EuclideanSpace.inner_single_left]

/-- The derivative of `exp x₁` is `v ↦ exp x₁ * v₁`. -/
private theorem fderiv_exp_coord_one_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1)) x v = Real.exp (x 1) * v 1 := by
  simp [exp_coord_one_eq, fderiv_comp_inner, EuclideanSpace.inner_single_left, mul_comm]

/-- On a bounded open set of the plane, a function `u ∈ H¹(Ω)` represented by `exp x₁` has
Dirichlet form `∫_Ω ∇u · ∇v = -∫_Ω exp x₁ v` against every `v ∈ H¹₀(Ω)`, since
`Δ exp x₁ = exp x₁`. -/
private theorem energyFormH1_one_zero_zero_eq_setIntegral_neg_exp_mul
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) {u : W1p mu Ω 2}
    (hu : W1p.value u =ᵐ[mu.restrict Ω] fun x ↦ Real.exp (x 1)) (v : W1p0 mu Ω 2) :
    energyFormH1 1 0 0 u (v : W1p mu Ω 2) =
      ∫ x in Ω, -Real.exp (x 1) * W1p.value (v : W1p mu Ω 2) x ∂mu := by
  have hΔ : Δ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1)) = fun x ↦ Real.exp (x 1) := by
    funext x
    simp [exp_coord_one_eq, laplacian_comp_inner, EuclideanSpace.inner_single_left]
  have hw : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1) := by fun_prop
  have h := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul hw.contDiffOn hu ?_ v
  · rwa [hΔ] at h
  rw [hΔ]
  exact (hw.continuous.continuousOn.mono subset_closure).memLp_restrict_of_subset_isCompact
    hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2

/-- **A solution of the drifted equation of `1 + x₀ J`.** On a bounded open set of the plane, a
function `u ∈ H¹(Ω)` represented by `exp x₁` is a weak solution of `div ((1 + x₀ J) ∇u) = 0`, that
is of `Δu - ∂₁u = 0`, since `Δ exp x₁ = ∂₁ exp x₁ = exp x₁`. -/
theorem energyFormH1_one_add_coord_smul_skew_eq_zero_of_value_ae_eq_exp
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) {u : W1p mu Ω 2}
    (hu : W1p.value u =ᵐ[mu.restrict Ω] fun x ↦ Real.exp (x 1)) (v : W1p0 mu Ω 2) :
    energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 u (v : W1p mu Ω 2) = 0 := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hD : MemLp (fun x ↦ energyIntegrand
      ((0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) x) ((fun _ ↦ e) x)
      ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤ (mu.restrict Ω) := by
    simpa using memLp_top_const (μ := mu.restrict Ω) (energyIntegrand 0 e 0)
  -- The form is that of `-Δ + ∂₁`: split it into the Dirichlet part and the drift part.
  have hsplit := energyFormH1_add (a := 1) (b := 0) (c := 0) (a' := 0) (b' := fun _ ↦ e)
    (c' := 0) (memLp_energyIntegrand_const_zero_zero 1) hD u v
  simp only [add_zero, zero_add] at hsplit
  -- The drift part is `∫_Ω ∂₁u v = ∫_Ω exp x₁ v`.
  have hgrad := W1p.gradient_ae_eq_of_contDiffOn u
    ((by fun_prop : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1)).contDiffOn) hu
  have hdrift : energyFormH1 0 (fun _ ↦ e) 0 u (v : W1p mu Ω 2) =
      ∫ x in Ω, Real.exp (x 1) * W1p.value (v : W1p mu Ω 2) x ∂mu := by
    rw [energyFormH1_def]
    refine integral_congr_ae ?_
    filter_upwards [hgrad] with x hx
    simp [energyIntegrand_apply, jetField_apply, driftForm_apply, hx, real_inner_comm _ e,
      inner_gradient_left, fderiv_exp_coord_one_apply, e]
  rw [energyFormH1_one_add_coord_smul_skew hΩ, hsplit, hdrift,
    energyFormH1_one_zero_zero_eq_setIntegral_neg_exp_mul hΩ hu]
  simp only [neg_mul, integral_neg, neg_add_cancel]

/-- **`1 + x₀ J` and the Laplacian have different weak solutions.** On a nonempty bounded open set
of the plane, a function `u ∈ H¹(Ω)` represented by `exp x₁`, which solves
`div ((1 + x₀ J) ∇u) = 0` weakly
(`TauCeti.PDE.energyFormH1_one_add_coord_smul_skew_eq_zero_of_value_ae_eq_exp`), is not a weak
solution of `Δu = 0`. -/
theorem exists_energyFormH1_one_zero_zero_ne_zero_of_value_ae_eq_exp
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) {u : W1p mu Ω 2}
    (hu : W1p.value u =ᵐ[mu.restrict Ω] fun x ↦ Real.exp (x 1)) :
    ∃ v : W1p0 mu Ω 2, energyFormH1 1 0 0 u (v : W1p mu Ω 2) ≠ 0 := by
  -- Test against a nonnegative `ψ` with `∫ ψ = 1`; on `Ω ⊆ B(0, R)`, `exp x₁ ≥ exp (-R)`.
  obtain ⟨ψ, -, hψ0, hψ⟩ := TestFunction.exists_nonneg_integral_eq_one (n := ⊤) (μ := mu)
    Ω.isOpen hne subset_rfl
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
  refine ⟨⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩, fun h ↦ ?_⟩
  rw [energyFormH1_one_zero_zero_eq_setIntegral_neg_exp_mul hΩ hu] at h
  have hψΩ : ∫ x in Ω, ψ x ∂mu = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (ψ.tsupport_subset hx'), hψ]
  have hv := W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) ψ
  have hint : IntegrableOn (fun x ↦ Real.exp (x 1) * ψ x) Ω mu :=
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1)).mul
      ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left |>.integrableOn
  have hle : Real.exp (-R) * ∫ x in Ω, ψ x ∂mu ≤
      ∫ x in Ω, Real.exp (x 1) * W1p.value (W1p.ofTestFunctionₗ mu Ω 2 ψ) x ∂mu := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on_ae
      ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).integrableOn.const_mul _)
      (hint.congr_fun_ae (hv.mono fun x hx ↦ by simp only [hx])) Ω.isOpen.measurableSet ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hv] with x hx hxΩ
    rw [hx hxΩ]
    have hx1 : -R ≤ x 1 := (abs_le.1 ((PiLp.norm_apply_le x 1).trans
      (mem_closedBall_zero_iff.1 (hR hxΩ)))).1
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hx1) (hψ0 x)
  have hpos : 0 < ∫ x in Ω, Real.exp (x 1) * W1p.value (W1p.ofTestFunctionₗ mu Ω 2 ψ) x ∂mu :=
    lt_of_lt_of_le (by rw [hψΩ, mul_one]; positivity) hle
  simp only [neg_mul, integral_neg, neg_eq_zero] at h
  exact hpos.ne' h

/-- **`1 + x₀ J` and the Laplacian have different weak solutions.** On a nonempty bounded open set
of the plane, the function `exp x₁` lies in `H¹(Ω)`, solves `div ((1 + x₀ J) ∇u) = 0` weakly, and
does not solve `Δu = 0` weakly, although `ξ · (1 + x₀ J) ξ = ‖ξ‖²` is the quadratic form of the
Laplacian. -/
theorem exists_forall_energyFormH1_one_add_coord_smul_skew_eq_zero_and_exists_ne_zero
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    ∃ u : W1p mu Ω 2, W1p.value u =ᵐ[mu.restrict Ω] (fun x ↦ Real.exp (x 1)) ∧
      (∀ v : W1p0 mu Ω 2,
        energyFormH1 (fun x ↦ 1 + x 0 • !![0, -1; 1, 0]) 0 0 u (v : W1p mu Ω 2) = 0) ∧
      ∃ v : W1p0 mu Ω 2, energyFormH1 1 0 0 u (v : W1p mu Ω 2) ≠ 0 := by
  obtain ⟨u, hu, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := mu)
    (p := 2) isOpen_univ
    (by fun_prop : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1)).contDiffOn
    hΩ.isCompact_closure subset_closure (subset_univ _)
  exact ⟨u, hu, energyFormH1_one_add_coord_smul_skew_eq_zero_of_value_ae_eq_exp hΩ hu,
    exists_energyFormH1_one_zero_zero_ne_zero_of_value_ae_eq_exp hΩ hne hu⟩

end Plane

end PDE

end TauCeti
