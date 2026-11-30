/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp
import TauCeti.Analysis.PDE.Regularity.Boundary.Meyers
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.MeasureTheory.Function.Lp.Duality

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

The two solution classes are not compared here: that would need every `v ∈ H¹₀(Ω)` with
`∇v ∈ L^q(Ω)` to lie in `W^{1,q}_0(Ω)`, so uniqueness of the solution in the second class is not
claimed.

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
against `u` (`TauCeti.PDE.setIntegral_matrixBilinearForm_eq_of_forall_energyFormH1_eq`), which
gives `∫_Ω ⟪∇u, g⟫ = ∫_Ω ⟪F, ∇v⟫`. Hölder's inequality bounds this by `C ‖F‖_{Lᵖ} ‖g‖_{L^q}`, and
such fields `g` norm `Lᵖ`
(`MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le`).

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
  have hq : 2 ≤ q := ENNReal.inv_le_inv.1 <| ENNReal.HolderConjugate.one_sub_inv p q ▸
    ENNReal.one_sub_inv_two ▸ tsub_le_tsub_left (ENNReal.inv_le_inv.2 hp2) 1
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  obtain ⟨C, hC⟩ := exists_memLp_gradient_and_eLpNorm_le_of_forall_energyFormH1_transpose_eq hq
    hq_top hΩ hbdry ha hcont hell
  refine ⟨C, fun u F hu => ?_⟩
  have hfin : volume (Ω : Set E) ≠ ∞ := hΩ.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hfin
  have hΩell := hell.mono_set subset_closure
  -- Norm `∇u` in `Lᵖ` against bounded test fields `g`, which lie in `L²(Ω)` and `L^q(Ω)`.
  refine (Lp.aestronglyMeasurable _).eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℝ)
    (q' := q) fun g s _ _ hg => ?_
  have hg2 : MemLp g 2 (volume.restrict Ω) := hg.mono_exponent le_top
  have hgq : MemLp g q (volume.restrict Ω) := hg.mono_exponent le_top
  -- Test the equation of `u` with the solution `v` of the adjoint problem with datum `g`.
  obtain ⟨v, hv⟩ := hΩell.transpose.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top
    (continuous_id.matrix_transpose.comp_aestronglyMeasurable ha) hfin hg2
  obtain ⟨hvQ, hvq⟩ := hC v g hg2 hgq hv
  have hid : ∫ x in Ω, ⟪W1p.gradient (u : W1p volume Ω p) x, g x⟫_ℝ =
      ∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ := by
    have hvu := setIntegral_matrixBilinearForm_eq_of_forall_energyFormH1_eq hΩell ha hgq hvQ hv u
    rw [hu v hvQ, neg_inj] at hvu
    simp_rw [real_inner_comm (g _) (W1p.gradient (u : W1p volume Ω p) _)]
    exact hvu.symm
  -- Hölder's inequality and the adjoint estimate.
  rw [hid]
  refine (enorm_integral_inner_le (p := p) (q := q)).trans ?_
  calc eLpNorm F p (volume.restrict Ω) *
        eLpNorm (W1p.gradient (v : W1p volume Ω 2)) q (volume.restrict Ω)
      ≤ eLpNorm F p (volume.restrict Ω) * (C * eLpNorm g q (volume.restrict Ω)) := by gcongr
    _ = C * eLpNorm F p (volume.restrict Ω) * eLpNorm g q (volume.restrict Ω) := by ring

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

end PDE

end TauCeti
