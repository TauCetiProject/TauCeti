/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp
import TauCeti.Analysis.PDE.EnergyForm.HolderConjugate
public import TauCeti.Analysis.PDE.Regularity.Boundary.Meyers
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Exponent
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents
import TauCeti.Data.ENNReal.Holder

/-!
# Well-posedness of the `W^{1,p}` Dirichlet problem below the exponent `2`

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
* **The two solution classes agree.** On a bounded Lipschitz domain every `v ∈ H¹₀(Ω)` with
  `∇v ∈ L^q(Ω)` is an element of `W^{1,q}_0(Ω)`, and conversely, so the two weak formulations
  above are the same (`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_isLipschitzDomain`). Hence
  every solution in the second class obeys the estimate
  (`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_contDiff_graph`, in the
  `TauCeti.PDE` namespace).
* **Well-posedness.** Two solutions in the second class with the same datum `F` are equal
  (`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_contDiff_graph`): their
  difference solves the problem with datum `0`, so its gradient vanishes by the estimate, and an
  element of `W^{1,p}_0(Ω)` with vanishing gradient is zero. So for every `F ∈ Lᵖ(Ω; ℝ^{n+1})` the
  problem has exactly one solution in the second class
  (`existsUnique_forall_energyFormIntegral_eq_divergence_of_contDiff_graph`, in the
  `TauCeti.PDE` namespace).

Together with global `W^{1,p}` regularity for `2 < p < ∞`
(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`), this
gives the gradient estimate for the Dirichlet problem on a bounded `C¹` domain at every exponent
`1 < p < ∞`. Unlike Meyers' estimate below `2` on general domains
(`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence`), which holds only for exponents
close to `2`, the range here is the whole interval `1 < p ≤ 2`, at the price of a `C¹` boundary and
coefficients continuous up to the boundary.

For coefficients that are only measurable, the same conclusions hold on a bounded Lipschitz domain
in Meyers' range `(2+ε)/(1+ε) ≤ p < 2`, for the exponent `ε > 0` of Meyers' estimate, and for the
usual weak solutions. A solution `u ∈ W^{1,p}(Ω)` tested against `C_c^∞(Ω)` is tested against all
of `W^{1,q}_0(Ω)`
(`TauCeti.PDE.UniformlyEllipticOn.forall_energyFormIntegral_eq_iff_forall_testFunction`), so on a
bounded Lipschitz domain the usual weak solutions are the solutions of both classes above. Meyers'
estimate below `2` therefore holds for every weak solution
(`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence_of_isLipschitzDomain`), and for
every `F ∈ Lᵖ(Ω; ℝⁿ)` the problem has exactly one weak solution in `W^{1,p}_0(Ω)`
(`exists_existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence_of_isLipschitzDomain`, in
the `TauCeti.PDE` namespace).

## The argument

The estimate is the dual of the regularity statement above `2`, applied to the adjoint problem.
For a bounded field `g` vanishing off a set of finite measure, let `v ∈ H¹₀(Ω)` solve
`-∂ⱼ(aⁱʲ ∂ᵢv) = ∂ᵢgⁱ`. Its coefficient `aᵀ` satisfies the same hypotheses as `a`, so for `q > 2` the
regularity statement gives `∇v ∈ L^q(Ω)` with `‖∇v‖_{L^q} ≤ C ‖g‖_{L^q}`; for `q = 2` this is the
energy estimate. So `v` is an admissible test function for `u`, and the equation of `v` holds
against `u`, which gives `∫_Ω ⟪∇u, g⟫ = ∫_Ω ⟪F, ∇v⟫`. Hölder's inequality bounds this by
`C ‖F‖_{Lᵖ} ‖g‖_{L^q}`, and such fields `g` norm `Lᵖ`. This duality argument is
`TauCeti.PDE.eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose`, shared with Meyers'
estimate below `2` on general domains. On any domain of finite measure, it turns regularity of the
adjoint problem above `2` into the estimate below `2`
(`TauCeti.PDE.exists_eLpNorm_gradient_le_of_le_two_of_forall_memLp_gradient_transpose`), and the
estimate gives uniqueness
(`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le`); these serve
every class of coefficients whose adjoint problem is regular, such as those of vanishing mean
oscillation
(`TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.LowerRange`).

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

/-! ### Duality below the exponent `2` -/

section Duality

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- **The `W^{1,p}` estimate below `2` from regularity of the adjoint problem above `2`.** Let
`1 < p ≤ 2` with conjugate exponent `q`, let `Ω` have finite measure, and let `a` be measurable and
uniformly elliptic on `Ω`, not necessarily symmetric. Suppose that, if `q > 2`, the adjoint problem
is regular in `W^{1,q}`: there is a constant `C` such that every `v ∈ H¹₀(Ω)` solving
`-∂ⱼ(aⁱʲ ∂ᵢv) = -div G` against test functions, with `G ∈ L^q(Ω)`, has `∇v ∈ L^q(Ω)` and
`‖∇v‖_{L^q} ≤ C ‖G‖_{L^q}`. Then there is a constant `C'` such that every `u ∈ W^{1,p}_0(Ω)` with
`∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)` satisfies

`‖∇u‖_{Lᵖ(Ω)} ≤ C' ‖F‖_{Lᵖ(Ω)}`.

For `q = 2` no regularity is needed: the adjoint estimate is the energy estimate. -/
theorem exists_eLpNorm_gradient_le_of_le_two_of_forall_memLp_gradient_transpose [Nonempty ι]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] (hp2 : p ≤ 2)
    {Omega : Opens (EuclideanSpace ℝ ι)} (hfin : mu Omega ≠ ∞)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hreg : 2 < q → ∃ C : ℝ≥0, ∀ (v : W1p mu Omega 2)
      (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι), v ∈ w1p0Submodule mu Omega 2 →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun x => (a x)ᵀ) 0 0 v (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      MemLp G q (mu.restrict Omega) →
      MemLp (W1p.gradient v) q (mu.restrict Omega) ∧
        eLpNorm (W1p.gradient v) q (mu.restrict Omega) ≤ C * eLpNorm G q (mu.restrict Omega)) :
    ∃ C : ℝ≥0, ∀ (u : W1p0 mu Omega p) (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      (∀ v : W1p0 mu Omega 2,
        MemLp (W1p.gradient (v : W1p mu Omega 2)) q (mu.restrict Omega) →
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
          (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) ≤
        C * eLpNorm F p (mu.restrict Omega) := by
  have hq : 2 ≤ q :=
    not_lt.1 fun h => (ENNReal.HolderConjugate.two_lt (p := q) (q := p) h).not_ge hp2
  have hha : AEStronglyMeasurable (fun x => (a x)ᵀ) (mu.restrict Omega) :=
    continuous_id.matrix_transpose.comp_aestronglyMeasurable ha
  -- The adjoint equation against test functions, in the form `-div (-g)`.
  have htest (v : W1p0 mu Omega 2) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (hv : ∀ w : W1p0 mu Omega 2, energyFormH1 (fun x => (a x)ᵀ) 0 0 (v : W1p mu Omega 2)
        (w : W1p mu Omega 2) = -∫ x in Omega, ⟪g x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu)
      (φ : 𝓓(Omega, ℝ)) : energyFormH1 (fun x => (a x)ᵀ) 0 0 (v : W1p mu Omega 2)
        (W1p.ofTestFunctionₗ mu Omega 2 φ) =
          ∫ x in Omega, ⟪(-g) x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
    have hφ := hv ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule (p := 2) φ⟩
    rw [Submodule.coe_mk, W1p.gradient_ofTestFunctionₗ] at hφ
    rw [hφ, ← integral_neg]
    refine integral_congr_ae ((gradientTestFunctionLp_apply_ae 2 φ).mono fun x hx => ?_)
    dsimp only
    rw [hx, Pi.neg_apply, inner_neg_left]
  -- The adjoint estimate: the solution `v ∈ H¹₀(Ω)` of `-∂ⱼ(aⁱʲ ∂ᵢv) = ∂ᵢgⁱ` has
  -- `‖∇v‖_{L^q} ≤ C ‖g‖_{L^q}`.
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ (v : W1p0 mu Omega 2) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      MemLp g 2 (mu.restrict Omega) → MemLp g q (mu.restrict Omega) →
      (∀ w : W1p0 mu Omega 2, energyFormH1 (fun x => (a x)ᵀ) 0 0 (v : W1p mu Omega 2)
        (w : W1p mu Omega 2) = -∫ x in Omega, ⟪g x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      MemLp (W1p.gradient (v : W1p mu Omega 2)) q (mu.restrict Omega) ∧
        eLpNorm (W1p.gradient (v : W1p mu Omega 2)) q (mu.restrict Omega) ≤
          C * eLpNorm g q (mu.restrict Omega) := by
    rcases hq.eq_or_lt with rfl | hq2
    · -- For `q = 2` this is the energy estimate `‖∇v‖_{L²} ≤ ‖g‖_{L²} / λ`.
      refine ⟨(ENNReal.ofReal lam)⁻¹.toNNReal, fun v g hg2 _ hv => ⟨Lp.memLp _, ?_⟩⟩
      have hE := h.transpose.eLpNorm_gradient_two_le_of_mem_w1p0Submodule hha v.property
        (htest v g hv) hg2.neg
      rw [eLpNorm_neg, div_eq_mul_inv, mul_comm] at hE
      rwa [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 h.pos).ne')]
    · -- For `q > 2` this is the assumed regularity of the adjoint problem.
      obtain ⟨C, hC⟩ := hreg hq2
      refine ⟨C, fun v g _ hgq hv => ?_⟩
      simpa only [eLpNorm_neg] using hC v (-g) v.property (htest v g hv) hgq.neg
  exact ⟨C, fun u F hu =>
    eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose h ha hfin hC hu⟩

/-- **Uniqueness from the `W^{1,p}` estimate.** Let `p` and `q` be Hölder conjugate with `p < ∞`,
and let `a` be measurable and uniformly elliptic on `Ω`. Suppose that every `u ∈ W^{1,p}_0(Ω)`
solving `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every
`v ∈ W^{1,q}_0(Ω)` satisfies `‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`. Then two such solutions with the
same datum `F` are equal. -/
theorem eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le [Nonempty ι]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp_top : p ≠ ∞)
    {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {C : ℝ≥0}
    (hest : ∀ (u : W1p0 mu Omega p) (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      (∀ v : W1p0 mu Omega q, energyFormIntegral (mu.restrict Omega) a 0 0
          (jetField (u : W1p mu Omega p)) (jetField (v : W1p mu Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu) →
      eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) ≤
        C * eLpNorm F p (mu.restrict Omega))
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u₁ u₂ : W1p0 mu Omega p}
    (hu₁ : ∀ v : W1p0 mu Omega q, energyFormIntegral (mu.restrict Omega) a 0 0
        (jetField (u₁ : W1p mu Omega p)) (jetField (v : W1p mu Omega q)) =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu)
    (hu₂ : ∀ v : W1p0 mu Omega q, energyFormIntegral (mu.restrict Omega) a 0 0
        (jetField (u₂ : W1p mu Omega p)) (jetField (v : W1p mu Omega q)) =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu) :
    u₁ = u₂ := by
  -- The difference `u₁ - u₂` solves the problem with datum `0`, so its gradient vanishes.
  have h0 := hest (u₁ - u₂) 0 fun v => by
    rw [Submodule.coe_sub, h.energyFormIntegral_jetField_sub_left ha, hu₁ v, hu₂ v, sub_self]
    simp
  rw [eLpNorm_zero, mul_zero, nonpos_iff_eq_zero] at h0
  -- An element of `W^{1,p}_0(Ω)` with zero gradient vanishes, so `u₁ - u₂ = 0`.
  exact sub_eq_zero.1 (W1p0.eq_zero_of_gradient_eq_zero hp_top
    (Lp.eq_zero_iff_ae_eq_zero.2 ((eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne').1 h0)))

end Duality

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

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
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  exact exists_eLpNorm_gradient_le_of_le_two_of_forall_memLp_gradient_transpose hp2
    hΩ.measure_lt_top.ne (hell.mono_set subset_closure) ha fun hq2 =>
      exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph hq2 hq_top hΩ
        hbdry (continuous_id.matrix_transpose.comp_aestronglyMeasurable ha)
        (fun x hx => continuous_id.matrix_transpose.continuousAt.comp_continuousWithinAt
          (hcont x hx)) hell.transpose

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
    (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain (n := n) (by simp)) hΩ hq hq_top a F _).1
      hu)⟩

/-- **Uniqueness for the Dirichlet problem on a bounded `C¹` domain with divergence data,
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
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_contDiff_graph (q := q) hp hp2 hΩ
      hbdry ha hcont hell
  exact eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2) (hell.mono_set subset_closure) ha hC hu₁ hu₂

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
  exact ⟨u, hu, fun w hw =>
    eq_of_forall_energyFormIntegral_eq_divergence_of_contDiff_graph hp hp2 hΩ hbdry ha hcont hell
      hw hu⟩

/-! ### Meyers' range on bounded Lipschitz domains -/

section MeyersLipschitz

open Metric Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- On a bounded Lipschitz domain, for `ε > 0` and the conjugate exponent `p` of `2 + ε`, a weak
solution `u ∈ W^{1,p}(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` tested against `C_c^∞(Ω)` is one tested against
every `v ∈ H¹₀(Ω)` with `∇v ∈ L^{2+ε}(Ω)`, the solution class of Meyers' estimates below `2`, and
conversely. -/
private theorem forall_setIntegral_matrixBilinearForm_eq_iff_forall_testFunction [Nonempty ι]
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate (ENNReal.ofReal (2 + ε))]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : MemLp F p (mu.restrict Omega)) (u : W1p mu Omega p) :
    (∀ v : W1p0 mu Omega 2,
      MemLp (W1p.gradient (v : W1p mu Omega 2)) (ENNReal.ofReal (2 + ε)) (mu.restrict Omega) →
      ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
        (W1p.gradient u x) ∂mu = -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) ↔
      ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient u x) ∂mu =
        -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + ε) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have : Fact (1 ≤ ENNReal.ofReal (2 + ε)) := ⟨one_le_two.trans h2⟩
  exact (forall_energyFormIntegral_eq_iff_of_isLipschitzDomain hΩ hb h2 ENNReal.ofReal_ne_top a F
    u).symm.trans (h.forall_energyFormIntegral_eq_iff_forall_testFunction ha hF u)

/-- **Meyers' global estimate below `2` on a bounded Lipschitz domain, for weak solutions.** Let
`K` bound the ellipticity ratio and let `θ > 0`. There is a constant `A`, depending only on the
dimension and the normalization of `mu`, and for each `0 < ε ≤ meyersGain n (A (1 + K²) (1 + θ⁻¹))`
a constant `C`, depending only on the dimension, `K`, `θ` and `ε`, with the following property for
the exponent `p = (2+ε)/(1+ε)`, the conjugate of `2 + ε`. Let `Ω ⊆ ℝⁿ` be a bounded Lipschitz
domain whose complement has density at least `θ` at its points up to a scale `r₀ > 0`, as every
bounded Lipschitz domain does for some `θ` and `r₀`
(`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`). Let `a` be
measurable and uniformly elliptic on `Ω` with constants `0 < λ ≤ Λ ≤ K λ`, let `F ∈ Lᵖ(Ω; ℝⁿ)`, and
let `u ∈ W^{1,p}_0(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the usual sense:
`∫_Ω ⟪∇φ, a ∇u⟫ = -∫_Ω ⟪F, ∇φ⟫` for every `φ ∈ C_c^∞(Ω)`. Then

`‖∇u‖_{Lᵖ(Ω)} ≤ (C (1 + (|Ω| / |B_{r₀}|)^(ε/2)))^(1/(2+ε)) ‖F‖_{Lᵖ(Ω)} / λ`,

where `B_{r₀}` is a ball of radius `r₀`. This is
`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence` for every weak solution: on a
bounded Lipschitz domain the solutions tested against `C_c^∞(Ω)` are those tested against every
`v ∈ H¹₀(Ω)` with `∇v ∈ L^{2+ε}(Ω)`. -/
theorem exists_eLpNorm_gradient_conjExponent_le_divergence_of_isLipschitzDomain [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) → ∃ C : ℝ≥0,
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate (ENNReal.ofReal (2 + ε))]
        {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
        {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega p}
        {r₀ : ℝ},
      (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E' →
      Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)) →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F p (mu.restrict Omega) →
      (∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
        -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ →
      eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) ≤
        (C * (1 + (mu Omega / mu (ball 0 r₀)) ^ (ε / 2))) ^ (2 + ε)⁻¹ *
          eLpNorm F p (mu.restrict Omega) / ENNReal.ofReal lam := by
  obtain ⟨A, hM⟩ := exists_eLpNorm_gradient_conjExponent_le_divergence (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM K hθ ε hε hεle
  exact ⟨C, fun hΩ hb h hK ha hF hu hdens hr₀ => hC h hK ha
    ((forall_setIntegral_matrixBilinearForm_eq_iff_forall_testFunction hε hΩ hb h ha hF _).2 hu)
    hdens hr₀ hb.measure_lt_top.ne⟩

/-- **Well-posedness of the Dirichlet problem in `W^{1,p}_0` below `2` on a bounded Lipschitz
domain.** Let `K` bound the ellipticity ratio and let `θ > 0`. There is a constant `A`, depending
only on the dimension and the normalization of `mu`, with the following property for every
`0 < ε ≤ meyersGain n (A (1 + K²) (1 + θ⁻¹))` and the conjugate exponent `p = (2+ε)/(1+ε)` of
`2 + ε`. Let `Ω ⊆ ℝⁿ` be a bounded Lipschitz domain whose complement has density at least `θ` at
its points up to a scale `r₀ > 0`, as every bounded Lipschitz domain does for some `θ` and `r₀`
(`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`). Let `a` be
measurable and uniformly elliptic on `Ω` with constants `0 < λ ≤ Λ ≤ K λ`. Then for every
`F ∈ Lᵖ(Ω; ℝⁿ)` the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`

has exactly one weak solution `u ∈ W^{1,p}_0(Ω)` in the usual sense:
`∫_Ω ⟪∇φ, a ∇u⟫ = -∫_Ω ⟪F, ∇φ⟫` for every `φ ∈ C_c^∞(Ω)`. Its gradient obeys
`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence_of_isLipschitzDomain`. For
`F ∈ L²(Ω)` it is the `H¹₀(Ω)` solution, read in `W^{1,p}_0(Ω)` by `TauCeti.W1p0.ofExponentLEL`.
Uniqueness is a property of exponents near `2`: far below
`2` it fails in general, by Serrin's pathological solutions. -/
theorem exists_existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence_of_isLipschitzDomain
    [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate (ENNReal.ofReal (2 + ε))]
        {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
        {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {r₀ : ℝ},
      (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E' →
      Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)) →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F p (mu.restrict Omega) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ →
      ∃! u : W1p0 mu Omega p, ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
        -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  obtain ⟨A, hM⟩ := exists_existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence
    (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle {p _ _ E' _ _ Omega a lam Lam F r₀} hΩ hb h hK ha hF hdens
    hr₀ => ?_⟩
  exact (existsUnique_congr fun u =>
    forall_setIntegral_matrixBilinearForm_eq_iff_forall_testFunction hε hΩ hb h ha hF _).1
      (hM K hθ ε hε hεle h hK ha hF hdens hr₀ hb.measure_lt_top.ne)

end MeyersLipschitz

end PDE

end TauCeti
