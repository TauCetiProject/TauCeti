/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp
import TauCeti.Analysis.PDE.Regularity.Boundary.Meyers
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Exponent
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Data.ENNReal.Holder

/-!
# `W^{1,p}` well-posedness of the Dirichlet problem on a bounded `C¹` domain for `1 < p ≤ 2`

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`): near
each frontier point, `Ω` is the region above the graph of a `C¹` function with bounded derivative.
Let `a` be measurable on `Ω`, uniformly elliptic with constants `λ, Λ` on `closure Ω`, not
necessarily symmetric, and continuous within `Ω` at every point of `closure Ω`. Let `1 < p ≤ 2`, and
let `q ≥ 2` be the conjugate exponent. This file proves the `W^{1,p}` estimate, existence and
uniqueness for the Dirichlet problem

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

* **The estimate for these solutions.** Every `u ∈ W^{1,p}_0(Ω)` with `a(u, v) = -∫_Ω ⟪F, ∇v⟫`
  for every `v ∈ W^{1,q}_0(Ω)` satisfies `‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`
  (`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_divergence_of_contDiff_graph`, in
  the `TauCeti.PDE` namespace).
* **Uniqueness.** Two such solutions with the same datum `F` are equal
  (`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_contDiff_graph`), so the problem
  is well posed in `W^{1,p}_0(Ω)`: for every `F ∈ Lᵖ(Ω; ℝ^{n+1})` it has exactly one solution
  (`existsUnique_forall_energyFormIntegral_eq_divergence_of_contDiff_graph`, in the
  `TauCeti.PDE` namespace), and that solution satisfies the estimate.

The two solution classes agree: an element `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)` lies in `W^{1,q}_0(Ω)`
(`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_memLp_gradient`; a `C¹` graph
boundary is a Lipschitz boundary), so a solution tested against `W^{1,q}_0(Ω)` is also tested
against these `v`.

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

Uniqueness follows from the estimate: the difference of two solutions with the same datum is a
solution with datum `0`, so its gradient vanishes, and the Poincaré inequality on `W^{1,p}_0(Ω)`
(`TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball`) makes it vanish.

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

/-- A solution tested against `W^{1,q}_0(Ω)`, `q ≥ 2`, is tested against every `v ∈ H¹₀(Ω)` with
`∇v ∈ L^q(Ω)`, on a bounded domain with `C¹` graph boundary: such a `v` lies in `W^{1,q}_0(Ω)`. -/
private theorem setIntegral_matrixBilinearForm_eq_of_forall_energyFormIntegral_eq
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq : 2 ≤ q) (hq_top : q ≠ ⊤) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u : W1p0 volume Ω p} {F : E → E}
    (hu : ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ)
    (v : W1p0 volume Ω 2) (hv : MemLp (W1p.gradient (v : W1p volume Ω 2)) q (volume.restrict Ω)) :
    ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Ω 2) x)
        (W1p.gradient (u : W1p volume Ω p) x) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ := by
  -- A derivative bounded by `G` makes each height function `G`-Lipschitz, so `Ω` is a Lipschitz
  -- domain.
  have hU : (Ω : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
    isLipschitzDomain_of_forall_ball_inter_eq finrank_euclideanSpace_fin fun x hx => by
      obtain ⟨ν, γ, G, r, hν, hγ, hγν, hG, hr, hΩx⟩ := Set.hasC1GraphBoundary_iff.1 hbdry x hx
      refine ⟨ν, γ, G, r, norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero),
        lipschitzWith_of_nnNorm_fderiv_le (hγ.differentiable one_ne_zero) fun z => ?_, hγν, hr,
        hΩx⟩
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact hG z
  obtain ⟨w, hw0, -, hwg⟩ := W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_memLp_gradient
    hq_top hq hU hΩ v.property hv
  have h := hu ⟨w, hw0⟩
  rw [energyFormIntegral_zero_zero_eq_integral] at h
  calc ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Ω 2) x)
        (W1p.gradient (u : W1p volume Ω p) x)
      = ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient w x)
          (W1p.gradient (u : W1p volume Ω p) x) :=
        integral_congr_ae (hwg.mono fun x hx => by dsimp only; rw [hx])
    _ = -∫ x in Ω, ⟪F x, W1p.gradient w x⟫_ℝ := by simpa only [jetField_apply] using h
    _ = -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ :=
        congrArg _ (integral_congr_ae (hwg.mono fun x hx => by dsimp only; rw [hx]))

/-- **The `W^{1,p}` estimate for solutions tested against `W^{1,q}_0(Ω)`, `1 < p ≤ 2`.** Let
`1 < p ≤ 2` with conjugate exponent `q`, and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹`
graph boundary (`Set.HasC1GraphBoundary`). Let `a` be measurable on `Ω`, uniformly elliptic with
constants `λ, Λ` on `closure Ω`, not necessarily symmetric, and continuous within `Ω` at every
point of `closure Ω`. There is a constant `C` such that every `u ∈ W^{1,p}_0(Ω)` with
`a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)` satisfies

`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`.

These are the solutions given by
`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le_of_contDiff_graph`. -/
theorem exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_divergence_of_contDiff_graph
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
  exact ⟨C, fun u F hu => hC u F fun v hv =>
    setIntegral_matrixBilinearForm_eq_of_forall_energyFormIntegral_eq hq hq_top hΩ hbdry hu v hv⟩

/-- **Uniqueness for the Dirichlet problem on a bounded `C¹` domain with `Lᵖ` divergence data,
`1 < p ≤ 2`.** Let `1 < p ≤ 2` with conjugate exponent `q`, and let `Ω ⊆ ℝ^{n+1}` be a bounded open
set with `C¹` graph boundary (`Set.HasC1GraphBoundary`). Let `a` be measurable on `Ω`, uniformly
elliptic on `closure Ω`, not necessarily symmetric, and continuous within `Ω` at every point of
`closure Ω`. If `u₁, u₂ ∈ W^{1,p}_0(Ω)` both solve `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that
`a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)`, then `u₁ = u₂`. -/
theorem eq_of_forall_energyFormIntegral_eq_divergence_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) {F : E → E}
    {u₁ u₂ : W1p0 volume Ω p}
    (hu₁ : ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u₁ : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ)
    (hu₂ : ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u₂ : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) :
    u₁ = u₂ := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_divergence_of_contDiff_graph
      (q := q) hp hp2 hΩ hbdry ha hcont hell
  have hell' := hell.mono_set subset_closure
  -- The difference `d = u₁ - u₂` solves the problem with datum `0`.
  set d := u₁ - u₂
  have hd : ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
      (jetField (d : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
        -∫ x in Ω, ⟪(0 : E → E) x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ := fun v => by
    have h₁ := hu₁ v
    have h₂ := hu₂ v
    simp only [energyFormIntegral_zero_zero_eq_integral, jetField_apply] at h₁ h₂ ⊢
    calc ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Ω q) x)
          (W1p.gradient (d : W1p volume Ω p) x)
        = ∫ x in Ω, (matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Ω q) x)
            (W1p.gradient (u₁ : W1p volume Ω p) x) -
          matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Ω q) x)
            (W1p.gradient (u₂ : W1p volume Ω p) x)) := by
          refine integral_congr_ae ?_
          filter_upwards [W1p.gradient_sub_ae (u₁ : W1p volume Ω p) u₂] with x hx
          rw [Submodule.coe_sub, hx, Pi.sub_apply, map_sub]
      _ = 0 := by
          rw [integral_sub (hell'.integrable_matrixBilinearForm_gradient_of_holderConjugate ha _ _)
            (hell'.integrable_matrixBilinearForm_gradient_of_holderConjugate ha _ _), h₁, h₂,
            sub_self]
      _ = _ := by simp
  -- Its gradient vanishes, and then so does its value, by the Poincaré inequality.
  have hgrad : W1p.gradient (d : W1p volume Ω p) = 0 := by
    have h0 := hC d 0 hd
    rw [eLpNorm_zero, mul_zero, nonpos_iff_eq_zero, ← Lp.eNorm_def] at h0
    exact eNorm_eq_zero.1 h0
  obtain ⟨R, hR⟩ := hΩ.subset_ball 0
  have hval := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 d.property)
  rw [hgrad, norm_zero, mul_zero] at hval
  have hd0 : d = 0 := Subtype.ext <| W1p.ext_value <| by
    rw [norm_le_zero_iff.1 hval, ZeroMemClass.coe_zero, W1p.value_zero]
  exact sub_eq_zero.1 hd0

/-- **`W^{1,p}` well-posedness of the Dirichlet problem on a bounded `C¹` domain, `1 < p ≤ 2`.**
Let `1 < p ≤ 2` with conjugate exponent `q`, and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹`
graph boundary (`Set.HasC1GraphBoundary`). Let `a` be measurable on `Ω`, uniformly elliptic on
`closure Ω`, not necessarily symmetric, and continuous within `Ω` at every point of `closure Ω`.
For every `F ∈ Lᵖ(Ω; ℝ^{n+1})` the problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`, has
exactly one solution `u ∈ W^{1,p}_0(Ω)` in the sense that `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every
`v ∈ W^{1,q}_0(Ω)`. Its gradient is bounded by
`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_divergence_of_contDiff_graph`. -/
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
  obtain ⟨C, hex⟩ :=
    exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le_of_contDiff_graph
      (q := q) hp hp2 hΩ hbdry ha hcont hell
  obtain ⟨u, hu, -⟩ := hex F hF
  exact ⟨u, hu, fun w hw =>
    eq_of_forall_energyFormIntegral_eq_divergence_of_contDiff_graph hp hp2 hΩ hbdry ha hcont hell
      hw hu⟩

end PDE

end TauCeti
