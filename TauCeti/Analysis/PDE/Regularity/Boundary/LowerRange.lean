/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PDE.Regularity.Boundary.Meyers
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Exponent
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Data.ENNReal.Holder

/-!
# The global `W^{1,p}` estimate on a bounded `C¹` domain for `1 < p ≤ 2`

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`): near
each frontier point, `Ω` is the region above the graph of a `C¹` function with bounded derivative.
Let `a` be measurable on `Ω`, uniformly elliptic with constants `λ, Λ` on `closure Ω`, not
necessarily symmetric, and continuous within `Ω` at every point of `closure Ω`. Let `1 < p ≤ 2`, and
let `q ≥ 2` be the conjugate exponent. This file proves the `W^{1,p}` estimate and existence for the
Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`,

with `F ∈ Lᵖ(Ω; ℝ^{n+1})`, which need not be square integrable.

* **The estimate.** There is a constant `C` such that every `u ∈ W^{1,p}_0(Ω)` with
  `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)` satisfies
  `‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`
  (`TauCeti.PDE.exists_eLpNorm_gradient_le_of_continuousWithinAt_of_contDiff_graph_of_le_two`).
  These test functions include `C_c^∞(Ω)`, and every solution `u ∈ H¹₀(Ω)` of the problem with
  `F ∈ L²(Ω)`, tested against all of `H¹₀(Ω)`, is such a solution (`TauCeti.W1p0.ofExponentLEL`).
  The right-hand side involves only `‖F‖_{Lᵖ}`, a weaker norm than `‖F‖_{L²}`.
* **Existence.** For every `F ∈ Lᵖ(Ω; ℝ^{n+1})` there is `u ∈ W^{1,p}_0(Ω)` with
  `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)` and `‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`
  (`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le_of_contDiff_graph`, in
  the `TauCeti.PDE` namespace).
* **The two solution classes agree.** On a bounded Lipschitz domain every `v ∈ H¹₀(Ω)` with
  `∇v ∈ L^q(Ω)` is an element of `W^{1,q}_0(Ω)`, and conversely, so the two weak formulations
  above are the same (`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_isLipschitzDomain`). Hence
  every solution in the second class obeys the estimate
  (`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_contDiff_graph`, in the
  `TauCeti.PDE` namespace).
* **Well-posedness.** For every `F ∈ Lᵖ(Ω; ℝ^{n+1})` the solution in the second class is unique
  (`existsUnique_forall_energyFormIntegral_eq_divergence_of_contDiff_graph`, in the
  `TauCeti.PDE` namespace): the difference of two solutions solves the problem with datum `0`, so
  its gradient vanishes by the estimate, and it vanishes by the Poincaré inequality.

Together with global `W^{1,p}` regularity for `2 < p < ∞`
(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`), this
gives the gradient estimate for the Dirichlet problem on a bounded `C¹` domain at every exponent
`1 < p < ∞`. Unlike Meyers' estimate below `2` on general domains
(`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence`), which holds only for exponents
close to `2`, the range here is the whole interval `1 < p ≤ 2`, at the price of a `C¹` boundary and
coefficients continuous up to the boundary.

## The argument

The estimate is the dual of the regularity statement above `2`, applied to the adjoint problem.
For a bounded field `g` vanishing off a set of finite measure, let `v ∈ H¹₀(Ω)` solve
`-∂ⱼ(aⁱʲ ∂ᵢv) = ∂ᵢgⁱ`. Its coefficient `aᵀ` satisfies the same hypotheses as `a`, so for `q > 2` the
regularity statement gives `∇v ∈ L^q(Ω)` with `‖∇v‖_{L^q} ≤ C ‖g‖_{L^q}`; for `q = 2` this is the
energy estimate. So `v` is an admissible test function for `u`, and the equation of `v` holds
against `u`, which gives `∫_Ω ⟪∇u, g⟫ = ∫_Ω ⟪F, ∇v⟫`. Hölder's inequality bounds this by
`C ‖F‖_{Lᵖ} ‖g‖_{L^q}`, and such fields `g` norm `Lᵖ`. This duality argument is
`TauCeti.PDE.eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose`, shared with Meyers'
estimate below `2` on general domains.

Existence follows by density
(`TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le`): the estimate
applies to the `H¹₀(Ω)` solutions for square integrable data, and these converge in `W^{1,p}_0(Ω)`
when the data converge in `Lᵖ(Ω)`.

## References

* N. G. Meyers, *An `Lᵖ`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa **17** (1963), 189–206, Theorem 1 (the
  duality argument below `2`).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Matrix Distributions Gradient

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The adjoint estimate.** Under the hypotheses of the global `W^{1,p}` regularity statement on
a bounded `C¹` domain, and for `2 ≤ q < ∞`, the solution `v ∈ H¹₀(Ω)` of the adjoint problem
`-∂ⱼ(aⁱʲ ∂ᵢv) = ∂ᵢgⁱ` with `g ∈ L² ∩ L^q` has `∇v ∈ L^q(Ω)` and `‖∇v‖_{L^q} ≤ C ‖g‖_{L^q}`. -/
private theorem exists_memLp_gradient_and_eLpNorm_le_of_forall_energyFormH1_transpose_eq
    {q : ℝ≥0∞} (hq : 2 ≤ q) (hq_top : q ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) :
    ∃ C : ℝ≥0, ∀ (v : W1p0 volume Ω 2) (g : E → E), MemLp g 2 (volume.restrict Ω) →
      MemLp g q (volume.restrict Ω) →
      (∀ w : W1p0 volume Ω 2, energyFormH1 (fun x => (a x)ᵀ) 0 0 (v : W1p volume Ω 2)
        (w : W1p volume Ω 2) = -∫ x in Ω, ⟪g x, W1p.gradient (w : W1p volume Ω 2) x⟫_ℝ) →
      MemLp (W1p.gradient (v : W1p volume Ω 2)) q (volume.restrict Ω) ∧
        eLpNorm (W1p.gradient (v : W1p volume Ω 2)) q (volume.restrict Ω) ≤
          C * eLpNorm g q (volume.restrict Ω) := by
  have hha : AEStronglyMeasurable (fun x => (a x)ᵀ) (volume.restrict Ω) :=
    continuous_id.matrix_transpose.comp_aestronglyMeasurable ha
  -- The adjoint equation against test functions, in the form `-div (-g)`.
  have htest (v : W1p0 volume Ω 2) (g : E → E)
      (hv : ∀ w : W1p0 volume Ω 2, energyFormH1 (fun x => (a x)ᵀ) 0 0 (v : W1p volume Ω 2)
        (w : W1p volume Ω 2) = -∫ x in Ω, ⟪g x, W1p.gradient (w : W1p volume Ω 2) x⟫_ℝ)
      (φ : 𝓓(Ω, ℝ)) : energyFormH1 (fun x => (a x)ᵀ) 0 0 (v : W1p volume Ω 2)
        (W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, ⟪(-g) x, ∇ (φ : E → ℝ) x⟫_ℝ := by
    have hφ := hv ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule (p := 2) φ⟩
    rw [Submodule.coe_mk, W1p.gradient_ofTestFunctionₗ] at hφ
    rw [hφ, ← integral_neg]
    refine integral_congr_ae ((gradientTestFunctionLp_apply_ae 2 φ).mono fun x hx => ?_)
    dsimp only
    rw [hx, Pi.neg_apply, inner_neg_left]
  rcases hq.eq_or_lt with rfl | hq2
  · -- For `q = 2` this is the energy estimate `‖∇v‖_{L²} ≤ ‖g‖_{L²} / λ`.
    refine ⟨(ENNReal.ofReal lam)⁻¹.toNNReal, fun v g hg2 _ hv => ⟨Lp.memLp _, ?_⟩⟩
    have hE := (hell.mono_set subset_closure).transpose.eLpNorm_gradient_two_le_of_mem_w1p0Submodule
      hha v.property (htest v g hv) hg2.neg
    rw [eLpNorm_neg, div_eq_mul_inv, mul_comm] at hE
    rwa [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hell.pos).ne')]
  · -- For `q > 2` this is global `W^{1,q}` regularity for the coefficient `aᵀ`.
    obtain ⟨C, hC⟩ := exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph
      hq2 hq_top hΩ hbdry hha
      (fun x hx => continuous_id.matrix_transpose.continuousAt.comp_continuousWithinAt (hcont x hx))
      hell.transpose
    refine ⟨C, fun v g _ hgq hv => ?_⟩
    simpa only [eLpNorm_neg] using hC v (-g) v.property (htest v g hv) hgq.neg

/-- **The global `W^{1,p}` estimate on a bounded `C¹` domain for `1 < p ≤ 2`.** Let `1 < p ≤ 2`
with conjugate exponent `q`, and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary
(`Set.HasC1GraphBoundary`). Let `a` be measurable on `Ω`, uniformly elliptic with constants `λ, Λ`
on `closure Ω`, not necessarily symmetric, and continuous within `Ω` at every point of
`closure Ω`. There is a constant `C` such that every `u ∈ W^{1,p}_0(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`
with `∇v ∈ L^q(Ω)` satisfies

`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`.

The constant depends on `Ω`, its boundary charts, `p`, `λ`, `Λ` and `a`, but not on `u` or `F`.
The test functions include `C_c^∞(Ω)`, and every `u ∈ H¹₀(Ω)` solving the equation against all of
`H¹₀(Ω)` is such a solution (`TauCeti.W1p0.ofExponentLEL`). -/
theorem exists_eLpNorm_gradient_le_of_continuousWithinAt_of_contDiff_graph_of_le_two
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p0 volume Ω p) (F : E → E),
      (∀ v : W1p0 volume Ω 2,
        MemLp (W1p.gradient (v : W1p volume Ω 2)) q (volume.restrict Ω) →
        ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Ω 2) x)
          (W1p.gradient (u : W1p volume Ω p) x) =
            -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
        C * eLpNorm F p (volume.restrict Ω) := by
  have hq : 2 ≤ q :=
    not_lt.1 fun h => (ENNReal.HolderConjugate.two_lt (p := q) (q := p) h).not_ge hp2
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  obtain ⟨C, hC⟩ := exists_memLp_gradient_and_eLpNorm_le_of_forall_energyFormH1_transpose_eq hq
    hq_top hΩ hbdry ha hcont hell
  exact ⟨C, fun u F hu => eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose
    (hell.mono_set subset_closure) ha hΩ.measure_lt_top.ne hC hu⟩

/-- **The Dirichlet problem on a bounded `C¹` domain with `Lᵖ` divergence data, `1 < p ≤ 2`.** Let
`1 < p ≤ 2` with conjugate exponent `q`, and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹`
graph boundary (`Set.HasC1GraphBoundary`). Let `a` be measurable on `Ω`, uniformly elliptic with
constants `λ, Λ` on `closure Ω`, not necessarily symmetric, and continuous within `Ω` at every
point of `closure Ω`. There is a constant `C` such that for every `F ∈ Lᵖ(Ω; ℝ^{n+1})`, which need
not be square integrable, the problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`, has a
solution `u ∈ W^{1,p}_0(Ω)` in the sense that `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every
`v ∈ W^{1,q}_0(Ω)`, with

`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`. -/
theorem exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) :
    ∃ C : ℝ≥0, ∀ F : E → E, MemLp F p (volume.restrict Ω) →
      ∃ u : W1p0 volume Ω p,
        (∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
            (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
          -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) ∧
        eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
          C * eLpNorm F p (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_gradient_le_of_continuousWithinAt_of_contDiff_graph_of_le_two
    (q := q) hp hp2 hΩ hbdry ha hcont hell
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  refine ⟨C, fun F hF => exists_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le
    (q := q) hp2 (hell.mono_set subset_closure) ha hΩ.measure_lt_top.ne ENNReal.coe_ne_top
    (fun {G w} _ hw => ?_) hF⟩
  -- The `H¹₀(Ω)` solution `w`, read in `W^{1,p}_0(Ω)`, satisfies the estimate.
  have hle := hC (W1p0.ofExponentLEL hp2 w) G fun v _ => by
    rw [W1p0.coe_ofExponentLEL, W1p.coeFn_gradient_ofExponentLE, ← hw v,
      energyFormH1_zero_zero_eq_setIntegral]
  rwa [W1p0.coe_ofExponentLEL, W1p.coeFn_gradient_ofExponentLE] at hle

/-! ### The `W^{1,q}_0` test class -/

section TestClass

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

/-- The drift- and mass-free energy form of `u ∈ W^{1,p}(Ω)` against `v ∈ W^{1,q}(Ω)` is the
integral of `⟪∇v, a ∇u⟫` over `Ω`. -/
private theorem energyFormIntegral_jetField_eq_setIntegral {Ω : Opens (EuclideanSpace ℝ ι)}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : W1p mu Ω p) (v : W1p mu Ω q) :
    energyFormIntegral (mu.restrict Ω) a 0 0 (jetField u) (jetField v) =
      ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu := by
  rw [energyFormIntegral_zero_zero_eq_integral]
  simp only [jetField_apply]

/-- For Hölder conjugate `p` and `q` and a uniformly elliptic `a`, the energy form
`a(u, v) = ∫_Ω ⟪∇v, a ∇u⟫` of `u ∈ W^{1,p}(Ω)` against `v ∈ W^{1,q}(Ω)` is additive in `u`: both
densities are integrable, by Hölder's inequality. -/
private theorem energyFormIntegral_jetField_sub_left [DecidableEq ι]
    {Ω : Opens (EuclideanSpace ℝ ι)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Ω)) (u₁ u₂ : W1p mu Ω p) (v : W1p mu Ω q) :
    energyFormIntegral (mu.restrict Ω) a 0 0 (jetField (u₁ - u₂)) (jetField v) =
      energyFormIntegral (mu.restrict Ω) a 0 0 (jetField u₁) (jetField v) -
        energyFormIntegral (mu.restrict Ω) a 0 0 (jetField u₂) (jetField v) := by
  have hG := h.memLp_matrixBilinearForm_gradient ha v
  have hint (u : W1p mu Ω p) : Integrable
      (fun x => matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x)) (mu.restrict Ω) :=
    memLp_one_iff_integrable.1 <| (ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ ι →L[ℝ] ℝ)).memLp_of_bilin 1 hG (Lp.memLp (W1p.gradient u))
  simp only [energyFormIntegral_jetField_eq_setIntegral]
  rw [← integral_sub (hint u₁) (hint u₂)]
  refine integral_congr_ae ((W1p.gradient_sub_ae u₁ u₂).mono fun x hx => ?_)
  simp only [hx, Pi.sub_apply, map_sub]

/-- **The `W^{1,q}_0(Ω)` test class on a bounded Lipschitz domain.** Let `Ω` be a bounded
Lipschitz domain of `ℝⁿ`, `n ≥ 1`, with an additive Haar measure, and let `2 ≤ q < ∞`. A function
`u ∈ W^{1,p}(Ω)` satisfies `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)` exactly when it
satisfies `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)`: the two
classes of test functions are the same
(`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_isLipschitzDomain`). Below the
exponent `2`, the first is the weak formulation in which solutions are constructed by density, the
second the one in which the duality argument estimates them. -/
theorem forall_energyFormIntegral_eq_iff_of_isLipschitzDomain [Nonempty ι] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Ω : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (h2q : 2 ≤ q) (hq : q ≠ ∞) (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : W1p mu Ω p) :
    (∀ v : W1p0 mu Ω q, energyFormIntegral (mu.restrict Ω) a 0 0 (jetField u)
        (jetField (v : W1p mu Ω q)) = -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p mu Ω q) x⟫_ℝ ∂mu) ↔
      ∀ v : W1p0 mu Ω 2, MemLp (W1p.gradient (v : W1p mu Ω 2)) q (mu.restrict Ω) →
        ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Ω 2) x)
          (W1p.gradient u x) ∂mu = -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu := by
  -- Two test functions with the same gradient give the same equation.
  have key {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] (v : W1p mu Ω r) (w : W1p mu Ω s)
      (hvw : W1p.gradient v =ᵐ[mu.restrict Ω] W1p.gradient w)
      (hw : ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient u x) ∂mu =
        -∫ x in Ω, ⟪F x, W1p.gradient w x⟫_ℝ ∂mu) :
      ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu =
        -∫ x in Ω, ⟪F x, W1p.gradient v x⟫_ℝ ∂mu := by
    have h1 : ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu =
        ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient u x) ∂mu :=
      integral_congr_ae (hvw.mono fun x hx => by simp only [hx])
    have h2 : ∫ x in Ω, ⟪F x, W1p.gradient v x⟫_ℝ ∂mu = ∫ x in Ω, ⟪F x, W1p.gradient w x⟫_ℝ ∂mu :=
      integral_congr_ae (hvw.mono fun x hx => by simp only [hx])
    rw [h1, h2, hw]
  simp only [energyFormIntegral_jetField_eq_setIntegral]
  refine ⟨fun hu v hvq => ?_, fun hu v => ?_⟩
  · -- `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)` is an element of `W^{1,q}_0(Ω)`.
    obtain ⟨w, hw0, -, hwg⟩ :=
      W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_isLipschitzDomain hq hΩ hb v.property hvq
    exact key _ _ hwg.symm (hu ⟨w, hw0⟩)
  · -- `v ∈ W^{1,q}_0(Ω)` lies in `H¹₀(Ω)`, with the same gradient.
    have : IsFiniteMeasure (mu.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
      isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
    have hv2 := hu ⟨_, W1p.ofExponentLE_mem_w1p0Submodule h2q v.property⟩
      (by rw [W1p.coeFn_gradient_ofExponentLE]; exact Lp.memLp _)
    exact key _ (W1p.ofExponentLE h2q (v : W1p mu Ω q))
      (by rw [W1p.coeFn_gradient_ofExponentLE]) hv2

end TestClass

/-- A set with `C¹` graph boundary is a Lipschitz domain: a `C¹` function whose derivative is
bounded by `G` is `G`-Lipschitz. -/
private theorem isLipschitzDomain_of_hasC1GraphBoundary {Ω : Set E} (h : Ω.HasC1GraphBoundary) :
    Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) := by
  refine Set.HasLipschitzGraphBoundary.isLipschitzDomain (by simp)
    (Set.hasLipschitzGraphBoundary_iff.2 fun x hx => ?_)
  obtain ⟨ν, γ, G, r, hν, hγ, hγν, hG, hr, hpatch⟩ := Set.hasC1GraphBoundary_iff.1 h x hx
  exact ⟨ν, γ, G, r, hν, lipschitzWith_of_nnNorm_fderiv_le (hγ.differentiable one_ne_zero)
    fun z => by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hG z, hγν, hr, hpatch⟩

/-- **The global `W^{1,p}` estimate on a bounded `C¹` domain for `1 < p ≤ 2`, against `W^{1,q}_0`
test functions.** Let `1 < p ≤ 2` with conjugate exponent `q`, and let `Ω ⊆ ℝ^{n+1}` be a bounded
open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`). Let `a` be measurable on `Ω`,
uniformly elliptic with constants `λ, Λ` on `closure Ω`, not necessarily symmetric, and
continuous within `Ω` at every point of `closure Ω`. There is a constant `C` such that every
`u ∈ W^{1,p}_0(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for
every `v ∈ W^{1,q}_0(Ω)` satisfies `‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`. This is the solution class in
which the solutions are constructed, and its test functions are those of the estimate
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_continuousWithinAt_of_contDiff_graph_of_le_two`
(`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_isLipschitzDomain`). -/
theorem exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p0 volume Ω p) (F : E → E),
      (∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
          (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
        -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
        C * eLpNorm F p (volume.restrict Ω) := by
  have hq : 2 ≤ q :=
    not_lt.1 fun h => (ENNReal.HolderConjugate.two_lt (p := q) (q := p) h).not_ge hp2
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  obtain ⟨C, hC⟩ := exists_eLpNorm_gradient_le_of_continuousWithinAt_of_contDiff_graph_of_le_two
    (q := q) hp hp2 hΩ hbdry ha hcont hell
  exact ⟨C, fun u F hu => hC u F ((forall_energyFormIntegral_eq_iff_of_isLipschitzDomain
    (isLipschitzDomain_of_hasC1GraphBoundary (n := n) hbdry) hΩ hq hq_top a F _).1 hu)⟩

/-- **Well-posedness of the Dirichlet problem on a bounded `C¹` domain with `Lᵖ` divergence data,
`1 < p ≤ 2`.** Let `1 < p ≤ 2` with conjugate exponent `q`, and let `Ω ⊆ ℝ^{n+1}` be a bounded
open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`). Let `a` be measurable on `Ω`,
uniformly elliptic with constants `λ, Λ` on `closure Ω`, not necessarily symmetric, and
continuous within `Ω` at every point of `closure Ω`. For every `F ∈ Lᵖ(Ω; ℝ^{n+1})`, which need
not be square integrable, the problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`, has exactly
one solution `u ∈ W^{1,p}_0(Ω)` in the sense that `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every
`v ∈ W^{1,q}_0(Ω)`. It obeys the estimate
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_contDiff_graph`. -/
theorem existsUnique_forall_energyFormIntegral_eq_divergence_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) {F : E → E}
    (hF : MemLp F p (volume.restrict Ω)) :
    ∃! u : W1p0 volume Ω p, ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ := by
  obtain ⟨_, hex⟩ :=
    exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le_of_contDiff_graph
      (q := q) hp hp2 hΩ hbdry ha hcont hell
  obtain ⟨u, hu, -⟩ := hex F hF
  refine ⟨u, hu, fun w hw => ?_⟩
  -- The difference `w - u` solves the problem with datum `0`, so its gradient vanishes.
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_contDiff_graph (q := q) hp hp2 hΩ
      hbdry ha hcont hell
  have h0 := hC (w - u) 0 fun v => by
    rw [Submodule.coe_sub, energyFormIntegral_jetField_sub_left (hell.mono_set subset_closure) ha,
      hw v, hu v, sub_self]
    simp
  rw [eLpNorm_zero, mul_zero, nonpos_iff_eq_zero] at h0
  -- The Poincaré inequality on `W^{1,p}_0(Ω)` then gives `w - u = 0`.
  obtain ⟨P, hP⟩ := W1p.exists_forall_enorm_le_mul_enorm_gradient_of_measure_ne_top
    (mu := volume) (Omega := Ω) (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2)
    hΩ.measure_lt_top.ne
  have hwu := hP _ (w - u).property
  rw [Lp.eNorm_def, h0, mul_zero, nonpos_iff_eq_zero, eNorm_eq_nnNorm, ENNReal.coe_eq_zero,
    nnNorm_eq_zero, Submodule.coe_eq_zero, sub_eq_zero] at hwu
  exact hwu

end PDE

end TauCeti
