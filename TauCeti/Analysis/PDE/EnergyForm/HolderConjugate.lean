/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.EnergyForm.Integrated.Symmetry
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# The energy form across Hölder conjugate exponents

For `u ∈ W^{1,p}(Ω)` and `v ∈ W^{1,q}(Ω)` the drift- and mass-free energy form
`a(u, v) = ∫_Ω ⟪∇v, a ∇u⟫` is defined for any exponents. When `p` and `q` are Hölder conjugate and
`a` is uniformly elliptic, its density is integrable, so the form is additive in `u` and continuous
in `v ∈ W^{1,q}(Ω)`.

Continuity in `v` lets an equation `a(u, v) = -∫_Ω ⟪F, ∇v⟫` with `F ∈ Lᵖ(Ω)` pass from the test
functions `v ∈ C_c^∞(Ω)` to their closure `W^{1,q}_0(Ω)`: a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the usual sense, tested against `C_c^∞(Ω)`, is a solution tested against
all of `W^{1,q}_0(Ω)`. This is how the `W^{1,p}` theory of the Dirichlet problem below the exponent
`2`, where `u` need not lie in `H¹(Ω)`, compares its solutions with the usual weak solutions.

## Main declarations

* `TauCeti.PDE.energyFormIntegral_jetField_eq_setIntegral`: the drift- and mass-free energy form
  of `u ∈ W^{1,p}(Ω)` against `v ∈ W^{1,q}(Ω)` is the set integral of `⟪∇v, a ∇u⟫`.
* `TauCeti.PDE.UniformlyEllipticOn.energyFormIntegral_jetField_sub_left`: for Hölder conjugate `p`
  and `q` and uniformly elliptic `a`, the form is additive in `u`.
* `TauCeti.PDE.UniformlyEllipticOn.continuous_energyFormIntegral_jetField_right`: it is continuous
  in `v ∈ W^{1,q}(Ω)`.
* `TauCeti.PDE.UniformlyEllipticOn.forall_energyFormIntegral_eq_iff_forall_testFunction`: the
  equation `a(u, v) = -∫_Ω ⟪F, ∇v⟫` holds for every `v ∈ W^{1,q}_0(Ω)` exactly when it holds for
  every `v ∈ C_c^∞(Ω)`.
* `TauCeti.PDE.UniformlyEllipticOn.forall_energyFormIntegral_ofExponentLEL_eq`: on a domain of
  finite measure, a weak solution in `W^{1,p}_0(Ω)`, tested against `C_c^∞(Ω)`, is for `s ≤ p` a
  solution in `W^{1,s}_0(Ω)`, tested against `W^{1,t}_0(Ω)` for the exponent `t` conjugate to `s`.
* `TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_forall_exists_gradient_ae_eq`: for `2 ≤ q`, on
  a domain of finite measure, it holds for every `v ∈ W^{1,q}_0(Ω)` exactly when it holds for every
  `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)`, provided every such `v` has the gradient of an element of
  `W^{1,q}_0(Ω)`.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace Distributions Gradient

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The drift- and mass-free energy form of `u ∈ W^{1,p}(Ω)` against `v ∈ W^{1,q}(Ω)` is the
integral of `⟪∇v, a ∇u⟫` over `Ω`. -/
theorem energyFormIntegral_jetField_eq_setIntegral (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : W1p mu Omega p) (v : W1p mu Omega q) :
    energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u) (jetField v) =
      ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu := by
  rw [energyFormIntegral_zero_zero_eq_integral]
  simp only [jetField_apply]

/-- **Additivity of the energy form across Hölder conjugate exponents.** For Hölder conjugate `p`
and `q` and a measurable uniformly elliptic `a`, the drift- and mass-free energy form
`a(u, v) = ∫_Ω ⟪∇v, a ∇u⟫` of `u ∈ W^{1,p}(Ω)` against `v ∈ W^{1,q}(Ω)` satisfies
`a(u₁ - u₂, v) = a(u₁, v) - a(u₂, v)`. -/
theorem UniformlyEllipticOn.energyFormIntegral_jetField_sub_left [DecidableEq ι]
    [p.HolderConjugate q] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (u₁ u₂ : W1p mu Omega p)
    (v : W1p mu Omega q) :
    energyFormIntegral (mu.restrict Omega) a 0 0 (jetField (u₁ - u₂)) (jetField v) =
      energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u₁) (jetField v) -
        energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u₂) (jetField v) := by
  have hG := h.memLp_matrixBilinearForm_gradient ha v
  have hint (u : W1p mu Omega p) : Integrable
      (fun x => matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x))
      (mu.restrict Omega) :=
    memLp_one_iff_integrable.1 <| (ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ ι →L[ℝ] ℝ)).memLp_of_bilin 1 hG (Lp.memLp (W1p.gradient u))
  simp only [energyFormIntegral_jetField_eq_setIntegral]
  rw [← integral_sub (hint u₁) (hint u₂)]
  refine integral_congr_ae ((W1p.gradient_sub_ae u₁ u₂).mono fun x hx => ?_)
  dsimp only
  rw [hx]
  simp only [Pi.sub_apply, map_sub]

/-- **Continuity of the energy form in the test function.** For Hölder conjugate `p` and `q`, a
measurable uniformly elliptic `a` and `u ∈ W^{1,p}(Ω)`, the drift- and mass-free energy form
`v ↦ a(u, v) = ∫_Ω ⟪∇v, a ∇u⟫` is continuous on `W^{1,q}(Ω)`: it is the form of the transposed
coefficient with its arguments exchanged, continuous in its first argument
(`TauCeti.PDE.UniformlyEllipticOn.continuous_energyFormIntegral_jetField_left`). -/
theorem UniformlyEllipticOn.continuous_energyFormIntegral_jetField_right [DecidableEq ι]
    [p.HolderConjugate q] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (u : W1p mu Omega p) :
    Continuous fun v : W1p mu Omega q =>
      energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u) (jetField v) := by
  have hcont := h.transpose.continuous_energyFormIntegral_jetField_left (p := q) (q := p)
    (continuous_id.matrix_transpose.comp_aestronglyMeasurable ha) u
  refine hcont.congr fun v => ?_
  exact energyFormIntegral_zero_drift_transpose_apply (μ := mu.restrict Omega) (a := a)
    (c := 0) (U := jetField v) (V := jetField u)

/-- **Weak solutions tested against `C_c^∞(Ω)` are tested against `W^{1,q}_0(Ω)`.** Let `p` and `q`
be Hölder conjugate, let `a` be measurable and uniformly elliptic on `Ω`, let `F ∈ Lᵖ(Ω; ℝⁿ)` and
`u ∈ W^{1,p}(Ω)`. Then `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)` exactly when

`∫_Ω ⟪∇φ, a ∇u⟫ = -∫_Ω ⟪F, ∇φ⟫` for every `φ ∈ C_c^∞(Ω)`,

that is, when `u` is a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the usual sense. Both sides of
the equation are continuous in `v ∈ W^{1,q}(Ω)`, and `W^{1,q}_0(Ω)` is the closure of `C_c^∞(Ω)`. -/
theorem UniformlyEllipticOn.forall_energyFormIntegral_eq_iff_forall_testFunction
    [DecidableEq ι] [p.HolderConjugate q] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : MemLp F p (mu.restrict Omega)) (u : W1p mu Omega p) :
    (∀ v : W1p0 mu Omega q, energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u)
        (jetField (v : W1p mu Omega q)) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu) ↔
      ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient u x) ∂mu =
        -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  -- On the jet of a test function, the two sides are the integrals against its gradient.
  have hφ (φ : 𝓓(Omega, ℝ)) :
      energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u)
          (jetField (W1p.ofTestFunctionₗ mu Omega q φ)) =
        ∫ x in Omega, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
          (W1p.gradient u x) ∂mu ∧
      ∫ x in Omega, ⟪F x, W1p.gradient (W1p.ofTestFunctionₗ mu Omega q φ) x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
    have hgrad := gradientTestFunctionLp_apply_ae (mu := mu) q φ
    rw [energyFormIntegral_jetField_eq_setIntegral, W1p.gradient_ofTestFunctionₗ]
    exact ⟨integral_congr_ae (hgrad.mono fun x hx => by simp only [hx]),
      integral_congr_ae (hgrad.mono fun x hx => by simp only [hx])⟩
  refine ⟨fun hu φ => ?_, fun hu v => ?_⟩
  · rw [← (hφ φ).1, ← (hφ φ).2]
    exact hu ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  · -- The equation defines a closed set of `W^{1,q}(Ω)` containing the test functions.
    have hR : Continuous fun w : W1p mu Omega q =>
        -∫ x in Omega, ⟪F x, W1p.gradient w x⟫_ℝ ∂mu := by
      refine (-((hF.innerLpCLM ℝ (q' := q)).comp W1p.gradient)).continuous.congr fun w => ?_
      simp only [neg_apply, ContinuousLinearMap.comp_apply,
        MemLp.innerLpCLM_apply]
    have hsub := w1p0Submodule_subset_of_isClosed
      (isClosed_eq (h.continuous_energyFormIntegral_jetField_right ha u) hR) fun φ => by
        simp only [Set.mem_ofPred_eq, (hφ φ).1, (hφ φ).2]
        exact hu φ
    exact hsub v.property

/-- **Lowering the exponent of a weak solution.** On a set of finite measure, let `a` be
measurable and uniformly elliptic on `Ω`, let `s ≤ p`, let `t` be the exponent conjugate to `s` and
let `F ∈ Lˢ(Ω; ℝⁿ)`. A weak solution `u ∈ W^{1,p}_0(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ`, tested against
`C_c^∞(Ω)`, is a solution in `W^{1,s}_0(Ω)`, tested against `W^{1,t}_0(Ω)`: the exponent-lowered
function has the same gradient, so it solves the same equation against test functions, and
`TauCeti.PDE.UniformlyEllipticOn.forall_energyFormIntegral_eq_iff_forall_testFunction` applies. -/
theorem UniformlyEllipticOn.forall_energyFormIntegral_ofExponentLEL_eq [DecidableEq ι]
    [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))] {s t : ℝ≥0∞}
    [Fact (1 ≤ s)] [Fact (1 ≤ t)] [s.HolderConjugate t] (hsp : s ≤ p)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : MemLp F s (mu.restrict Omega)) {u : W1p0 mu Omega p}
    (hu : ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
        (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
      -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    (v : W1p0 mu Omega t) :
    energyFormIntegral (mu.restrict Omega) a 0 0
        (jetField (W1p0.ofExponentLEL hsp u : W1p mu Omega s))
        (jetField (v : W1p mu Omega t)) =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega t) x⟫_ℝ ∂mu :=
  (h.forall_energyFormIntegral_eq_iff_forall_testFunction ha hF _).2 (fun φ => by
    rw [W1p0.coe_ofExponentLEL, W1p.coeFn_gradient_ofExponentLE, hu φ]) v

/-- **The `W^{1,q}_0(Ω)` test class.** Let `Ω` have finite measure and `2 ≤ q`, and suppose that
every `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)` has the gradient of an element of `W^{1,q}_0(Ω)`. A function
`u ∈ W^{1,p}(Ω)` satisfies `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)` exactly when it
satisfies `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)`. The first is
the usual weak formulation; below the exponent `2`, the second is the one in which solutions are
constructed by density and estimated by duality. -/
theorem forall_energyFormIntegral_eq_iff_of_forall_exists_gradient_ae_eq
    (hfin : mu Omega ≠ ∞) (h2q : 2 ≤ q)
    (hW : ∀ v : W1p0 mu Omega 2, MemLp (W1p.gradient (v : W1p mu Omega 2)) q (mu.restrict Omega) →
      ∃ w : W1p0 mu Omega q, W1p.gradient (w : W1p mu Omega q) =ᵐ[mu.restrict Omega]
        W1p.gradient (v : W1p mu Omega 2))
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (u : W1p mu Omega p) :
    (∀ v : W1p0 mu Omega q, energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u)
        (jetField (v : W1p mu Omega q)) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu) ↔
      ∀ v : W1p0 mu Omega 2, MemLp (W1p.gradient (v : W1p mu Omega 2)) q (mu.restrict Omega) →
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
          (W1p.gradient u x) ∂mu =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hfin
  -- Two test functions with the same gradient give the same equation.
  have key {r t : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ t)] (v : W1p mu Omega r) (w : W1p mu Omega t)
      (hvw : W1p.gradient v =ᵐ[mu.restrict Omega] W1p.gradient w)
      (hw : ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient u x) ∂mu =
        -∫ x in Omega, ⟪F x, W1p.gradient w x⟫_ℝ ∂mu) :
      ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu =
        -∫ x in Omega, ⟪F x, W1p.gradient v x⟫_ℝ ∂mu := by
    have h1 : ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu =
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient u x) ∂mu :=
      integral_congr_ae (hvw.mono fun x hx => by simp only [hx])
    have h2 : ∫ x in Omega, ⟪F x, W1p.gradient v x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪F x, W1p.gradient w x⟫_ℝ ∂mu :=
      integral_congr_ae (hvw.mono fun x hx => by simp only [hx])
    rw [h1, h2, hw]
  simp only [energyFormIntegral_jetField_eq_setIntegral]
  refine ⟨fun hu v hvq => ?_, fun hu v => ?_⟩
  · obtain ⟨w, hw⟩ := hW v hvq
    exact key _ _ hw.symm (hu w)
  · -- `v ∈ W^{1,q}_0(Ω)` lies in `H¹₀(Ω)`, with the same gradient.
    have hv2 := hu ⟨_, W1p.ofExponentLE_mem_w1p0Submodule h2q v.property⟩
      (by rw [W1p.coeFn_gradient_ofExponentLE]; exact Lp.memLp _)
    exact key _ (W1p.ofExponentLE h2q (v : W1p mu Omega q))
      (by rw [W1p.coeFn_gradient_ofExponentLE]) hv2

end PDE

end TauCeti
