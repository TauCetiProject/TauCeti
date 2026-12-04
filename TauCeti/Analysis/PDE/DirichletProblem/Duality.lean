/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Regularity of the Dirichlet problem by duality

Let `a` be measurable and uniformly elliptic on an open set `Ω ⊆ ℝⁿ` of finite measure, not
necessarily symmetric, and let `p ≤ 2` and `q ≥ 2` be conjugate exponents. This file shows that an
`Lᵖ` estimate for the gradient of the solutions of the Dirichlet problem for the transposed field
`aᵀ` is an `L^q` estimate for the gradient of the solutions for `a`:

`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}` for the `H¹₀(Ω)` solutions of `-∂ⱼ(aⁱʲ ∂ᵢu) = ∂ᵢFⁱ`

implies, for every `v ∈ H¹₀(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼv) = f - ∂ᵢGⁱ`,

`‖∇v‖_{L^q(Ω)} ≤ C (P ‖f‖_{L^q(Ω)} + ‖G‖_{L^q(Ω)})`,

with `P` the constant of Poincaré's inequality in `W^{1,p}_0(Ω)`
(`TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose`). In particular a
failure of `L^q` regularity above `2` for `a` is a failure of the `Lᵖ` estimate below `2` for
`aᵀ`, which is how the range of exponents in Meyers' theorem below `2` is bounded.

## The argument

The `L^q` norm of `∇v` is the supremum of `|∫ ⟪∇v, g⟫|` over bounded fields `g` with support of
finite measure and `‖g‖_{Lᵖ} ≤ 1`
(`MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le`).
Let `u ∈ H¹₀(Ω)` solve the adjoint problem `-∂ⱼ(aⁱʲ ∂ᵢu) = ∂ᵢgⁱ`. Testing its equation with `v`
and the equation of `v` with `u` gives

`∫ ⟪∇v, g⟫ = -(∫ f u + ∫ ⟪G, ∇u⟫)`,

which Hölder's inequality bounds by `‖f‖_q ‖u‖_p + ‖G‖_q ‖∇u‖_p`. Poincaré's inequality in
`W^{1,p}_0(Ω)`, which contains `H¹₀(Ω)` since `p ≤ 2` and `Ω` has finite measure, and the
hypothesis bound both by `‖g‖_p`.

The file also records that with no drift the energy form of the transposed field is the energy
form of `a` with its arguments exchanged, `aᵀ(u, v) = a(v, u)`
(`TauCeti.PDE.energyFormH1_zero_drift_transpose_apply`), so that the weak form of the adjoint
problem `-∂ⱼ(aⁱʲ ∂ᵢz) = g` reads `a(v, z) = ∫_Ω g v`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

omit [DecidableEq ι] in
/-- **The energy form of the transposed field.** With no drift, the energy form of the transposed
principal coefficient `aᵀ` is the energy form of `a` with its arguments exchanged:
`aᵀ(u, v) = a(v, u)` on `H¹(Ω)`, for any mass coefficient `c`. So `z` solves the adjoint
problem `-∂ⱼ(aⁱʲ ∂ᵢz) + c z = g` weakly exactly when `a(v, z) = ∫_Ω g v` for every test
function `v`. -/
theorem energyFormH1_zero_drift_transpose_apply {Omega : Opens (EuclideanSpace ℝ ι)}
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι → ℝ)
    (u v : W1p mu Omega 2) :
    energyFormH1 (fun x => (a x)ᵀ) 0 c u v = energyFormH1 a 0 c v u := by
  simp only [energyFormH1_def, Pi.zero_apply, energyIntegrand_zero_drift_transpose_apply]

/-- **Regularity by duality.** Let `Ω ⊆ ℝⁿ` be open of finite measure, let `p ≤ 2` and `q` be
conjugate exponents, and let `a` be measurable and uniformly elliptic on `Ω`. Suppose that the
`H¹₀(Ω)` solutions of the Dirichlet problem for the transposed field,
`-∂ⱼ(aⁱʲ ∂ᵢu) = ∂ᵢFⁱ` with `F ∈ L²(Ω)`, satisfy the a priori estimate
`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`. Then every `v ∈ H¹₀(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼv) = f - ∂ᵢGⁱ`, that is `a(v, w) = ∫_Ω f w + ∫_Ω ⟪G, ∇w⟫` for every `w ∈ H¹₀(Ω)`,
satisfies

`‖∇v‖_{L^q(Ω)} ≤ C (P ‖f‖_{L^q(Ω)} + ‖G‖_{L^q(Ω)})`,

where `P` is the constant of Poincaré's inequality in `W^{1,p}_0(Ω)`, depending only on `Ω` and
`p`. So an estimate below `2` for `aᵀ` is regularity above `2` for `a`. -/
theorem exists_eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose [Nonempty ι]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] (hp2 : p ≤ 2)
    {Omega : Opens (EuclideanSpace ℝ ι)} (hfin : mu Omega ≠ ∞) :
    ∃ P : ℝ≥0, ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {C : ℝ≥0∞}
      {f : EuclideanSpace ℝ ι → ℝ} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {v : W1p0 mu Omega 2},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : W1p0 mu Omega 2),
        MemLp F 2 (mu.restrict Omega) →
        (∀ w : W1p0 mu Omega 2, energyFormH1 (fun x => (a x)ᵀ) 0 0 (u : W1p mu Omega 2)
          (w : W1p mu Omega 2) =
            -∫ x in Omega, ⟪F x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu) →
        eLpNorm (W1p.gradient (u : W1p mu Omega 2)) p (mu.restrict Omega) ≤
          C * eLpNorm F p (mu.restrict Omega)) →
      (∀ w : W1p0 mu Omega 2, energyFormH1 a 0 0 (v : W1p mu Omega 2) (w : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (w : W1p mu Omega 2) x ∂mu +
          ∫ x in Omega, ⟪G x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      eLpNorm (W1p.gradient (v : W1p mu Omega 2)) q (mu.restrict Omega) ≤
        C * (P * eLpNorm f q (mu.restrict Omega) + eLpNorm G q (mu.restrict Omega)) := by
  have hp : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  obtain ⟨P, hP⟩ := W1p.exists_forall_enorm_le_mul_enorm_gradient_of_measure_ne_top
    (mu := mu) (Omega := Omega) hp hfin
  refine ⟨P, fun {a lam Lam C f G v} h ha hest hv => ?_⟩
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hfin
  refine (Lp.aestronglyMeasurable _).eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℝ)
    (q' := p) fun g s _ _ hg => ?_
  have hg2 : MemLp g 2 (mu.restrict Omega) := hg.mono_exponent le_top
  -- The solution `u` of the adjoint problem with datum `g`.
  obtain ⟨u, hu⟩ := h.transpose.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top
    (continuous_id.matrix_transpose.comp_aestronglyMeasurable ha) hfin hg2
  have hgu := hest g u hg2 hu
  -- Poincaré's inequality in `W^{1,p}_0(Ω)` for `u`.
  have hval : eLpNorm (W1p.value (u : W1p mu Omega 2)) p (mu.restrict Omega) ≤
      P * eLpNorm (W1p.gradient (u : W1p mu Omega 2)) p (mu.restrict Omega) := by
    simpa only [W1p0.coe_ofExponentLEL, Lp.eNorm_def, W1p.coeFn_value_ofExponentLE,
      W1p.coeFn_gradient_ofExponentLE] using (W1p.enorm_value_le _).trans
        (hP _ (W1p0.ofExponentLEL hp2 u).property)
  -- Testing the equation of `v` with `u` and the equation of `u` with `v`.
  have hid : ∫ x in Omega, ⟪W1p.gradient (v : W1p mu Omega 2) x, g x⟫_ℝ ∂mu =
      -(∫ x in Omega, f x * W1p.value (u : W1p mu Omega 2) x ∂mu +
        ∫ x in Omega, ⟪G x, W1p.gradient (u : W1p mu Omega 2) x⟫_ℝ ∂mu) := by
    have h1 := hu v
    have h2 := hv u
    rw [energyFormH1_zero_zero_eq_setIntegral] at h1 h2
    simp only [matrixBilinearForm_transpose_apply] at h1
    rw [← h2, h1, neg_neg]
    simp_rw [real_inner_comm (g _)]
  rw [hid, eNorm_neg]
  have hf : ‖∫ x in Omega, f x * W1p.value (u : W1p mu Omega 2) x ∂mu‖ₑ ≤
      eLpNorm f q (mu.restrict Omega) *
        eLpNorm (W1p.value (u : W1p mu Omega 2)) p (mu.restrict Omega) := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using enorm_integral_inner_le (𝕜 := ℝ)
      (μ := mu.restrict Omega) (p := q) (q := p) (u := f)
      (v := fun x => W1p.value (u : W1p mu Omega 2) x)
  refine ((eNorm_add_le _ _).trans
    (add_le_add hf (enorm_integral_inner_le (p := q) (q := p)))).trans ?_
  calc eLpNorm f q (mu.restrict Omega) *
        eLpNorm (W1p.value (u : W1p mu Omega 2)) p (mu.restrict Omega) +
      eLpNorm G q (mu.restrict Omega) *
        eLpNorm (W1p.gradient (u : W1p mu Omega 2)) p (mu.restrict Omega)
      ≤ (P * eLpNorm f q (mu.restrict Omega) + eLpNorm G q (mu.restrict Omega)) *
        eLpNorm (W1p.gradient (u : W1p mu Omega 2)) p (mu.restrict Omega) := by
        rw [add_mul, mul_comm (P : ℝ≥0∞), mul_assoc]
        gcongr
    _ ≤ _ := by
        rw [mul_comm (C : ℝ≥0∞), mul_assoc]
        gcongr

end PDE

end TauCeti
