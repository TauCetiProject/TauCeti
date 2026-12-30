/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.PDE.Parabolic.SolutionOperator
import TauCeti.Analysis.PDE.Parabolic.EnergyEstimate.Basic
import TauCeti.Analysis.PDE.Parabolic.Existence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The parabolic Dirichlet problem under a uniform Gårding inequality

Let `Ω ⊆ ℝⁿ` be open and let `L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u` have bounded
coefficients, jointly measurable in `(t, x)`, whose energy forms `a_t` on `H¹₀(Ω)` satisfy
**Gårding's inequality** uniformly in time,

`α ‖v‖²_{H¹} - κ ‖v‖²_{L²} ≤ a_t(v, v)` for all `v ∈ H¹₀(Ω)`, for almost every `t ∈ (t₀, t₁)`,

with `α > 0`. No ellipticity condition on `a` is imposed beyond this inequality. The
initial-boundary value problem

`∂ₜu + L(t) u = f` in `(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, `u(t₀) = u₀`,

has, for every `u₀ ∈ L²(Ω)` and `f ∈ L²(t₀, t₁; H⁻¹(Ω))`, exactly one weak solution `u` in the
energy space `L²(t₀, t₁; H¹₀(Ω)) ∩ H¹(t₀, t₁; H⁻¹(Ω))`, which is
`TauCeti.EvolutionSpace W1p0.valueL t₀ t₁`. It satisfies the energy estimate

`‖u(t)‖²_{L²} + α ∫_{t₀}^t ‖u‖²_{H¹} ≤ e^{2κ(t - t₀)} (‖u₀‖²_{L²} + α⁻¹ ∫_{t₀}^t ‖f‖²_{H⁻¹})`,

and the solution map `(u₀, f) ↦ u` is a bounded linear operator into the energy space. The boundary
condition is membership in `H¹₀(Ω)`, so `∂Ω` is arbitrary, and `Ω` need not be bounded. A forcing
`F ∈ L²(t₀, t₁; L²(Ω))` is included as `f(t)(v) = ⟪F(t), v⟫_{L²(Ω)}`, that is
`f(t) = W1p0.valueL.gelfandDual (F t)`.

Inverse-coercive coefficients, `λ ‖ξ‖² ≤ ξ ⬝ a ξ` and `Λ⁻¹ ‖a ξ‖² ≤ ξ ⬝ a ξ` almost everywhere, with
`‖b‖ ≤ β` and `|c| ≤ γ` almost everywhere and no sign condition on `c`, satisfy these hypotheses
with `α = λ/2` and `κ = λ/2 + γ + β²/(2λ)`. Coefficients that are elliptic at every point of `Ω`
are treated in `TauCeti/Analysis/PDE/Parabolic/DirichletProblem.lean`.

## Main declarations

* `TauCeti.PDE.exists_memLp_forall_setIntegral_energyFormH1_eq_add_inner_of_garding` and
  `TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_garding`: existence of a
  variational solution and of a weak solution.
* `TauCeti.PDE.eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_garding` and
  `TauCeti.PDE.ae_eq_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_garding`: uniqueness, for the
  continuous `L²(Ω)`-valued representative and for the `H¹₀(Ω)`-valued solution.
* `TauCeti.PDE.norm_sq_add_mul_integral_le_of_ae_add_energyFormH1_eq_of_garding`: the energy
  estimate.
* `TauCeti.PDE.exists_operator_energyFormH1_of_garding`: the bounded operators `H¹₀(Ω) → H⁻¹(Ω)`
  representing the energy forms, for the abstract theorems on `u' + A(t) u = f`.
* `TauCeti.PDE.parabolicDirichletSolutionL`: the solution operator `(u₀, f) ↦ u`, characterized by
  `TauCeti.PDE.eq_parabolicDirichletSolutionL_iff`, with the operator norm bound
  `TauCeti.PDE.norm_parabolicDirichletSolutionL_le`.
* `TauCeti.PDE.existsUnique_ae_timeDeriv_add_energyFormH1_eq_of_garding` and
  `TauCeti.PDE.existsUnique_ae_timeDeriv_add_energyFormH1_eq_of_isUniformlyEllipticAE`:
  well-posedness in the energy space, under Gårding's inequality and for inverse-coercive
  coefficients.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §7.1.1 and §7.1.2, Theorems 2, 3 and 4.
* J.-L. Lions, *Équations différentielles opérationnelles et problèmes aux limites*,
  Grundlehren **111**, Springer, 1961.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}
  {t₀ t₁ α κ M : ℝ}

/-! ### The operators of the energy forms -/

variable (mu Omega a b c) in
open Classical in
/-- The energy form of `L(t)` as a bounded operator `H¹₀(Ω) → H⁻¹(Ω)`, and `0` at the times `t` at
which the energy density of `L(t)` is not essentially bounded. -/
private def energyOperator (t : ℝ) : W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2) :=
  if h : MemLp (fun x => energyIntegrand (a t x) (b t x) (c t x)) ⊤ (mu.restrict Omega) then
    energyFormH1L0 h else 0

private theorem ae_energyOperator_apply {ν : Measure ℝ} (hcoeff : ∀ᵐ t ∂ν,
      MemLp (fun x => energyIntegrand (a t x) (b t x) (c t x)) ⊤ (mu.restrict Omega)) :
    ∀ᵐ t ∂ν, ∀ u v : W1p0 mu Omega 2, energyOperator mu Omega a b c t u v =
      energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2) := by
  filter_upwards [hcoeff] with t h u v
  simp only [energyOperator, h, ↓reduceDIte, energyFormH1L0_apply]

/-- Wherever the energy densities of `L(t)` are essentially bounded, the energy forms of `L(t)`
are the values of a single family of bounded operators `H¹₀(Ω) → H⁻¹(Ω)`. -/
theorem exists_ae_apply_eq_energyFormH1 {ν : Measure ℝ} (hcoeff : ∀ᵐ t ∂ν,
      MemLp (fun x => energyIntegrand (a t x) (b t x) (c t x)) ⊤ (mu.restrict Omega)) :
    ∃ A : ℝ → W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2),
      ∀ᵐ t ∂ν, ∀ u v : W1p0 mu Omega 2,
        A t u v = energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2) :=
  ⟨energyOperator mu Omega a b c, ae_energyOperator_apply hcoeff⟩

/-- If the operators `A(t)` represent the energy forms of `L(t)` for almost every `t`, then the
weak form `u'(t)(v) + a_t(u(t), v) = f(t)(v)` of `∂ₜu + L(t) u = f` is the operator equation
`u'(t) + A(t) u(t) = f(t)` for almost every `t`. -/
theorem ae_add_apply_eq_iff_of_energyFormH1 {ν : Measure ℝ}
    {A : ℝ → W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2)}
    {f u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u : ℝ → W1p0 mu Omega 2}
    (hA : ∀ᵐ t ∂ν, ∀ u v : W1p0 mu Omega 2,
      A t u v = energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2)) :
    (∀ᵐ t ∂ν, u' t + A t (u t) = f t) ↔ ∀ᵐ t ∂ν, ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v := by
  refine Filter.eventually_congr ?_
  filter_upwards [hA] with t hAt
  simp only [ContinuousLinearMap.ext_iff, add_apply, hAt]

section Garding

attribute [local instance] W1p0.instStrongDualNormedAddCommGroup W1p0.instStrongDualNormedSpace

private theorem aestronglyMeasurable_energyOperator {ν : Measure ℝ}
    (ha : AEStronglyMeasurable (Function.uncurry a) (ν.prod (mu.restrict Omega)))
    (hb : AEStronglyMeasurable (Function.uncurry b) (ν.prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c) (ν.prod (mu.restrict Omega)))
    (hcoeff : ∀ᵐ t ∂ν,
      MemLp (fun x => energyIntegrand (a t x) (b t x) (c t x)) ⊤ (mu.restrict Omega))
    (u v : W1p0 mu Omega 2) :
    AEStronglyMeasurable (fun t => energyOperator mu Omega a b c t u v) ν :=
  (aestronglyMeasurable_energyFormH1 ha hb hc _ _).congr
    ((ae_energyOperator_apply hcoeff).mono fun _ h => (h u v).symm)

private theorem ae_norm_energyOperator_le {ν : Measure ℝ} (hcoeff : ∀ᵐ t ∂ν,
      MemLp (fun x => energyIntegrand (a t x) (b t x) (c t x)) ⊤ (mu.restrict Omega))
    (hbound : ∀ᵐ t ∂ν, ∀ u v : W1p0 mu Omega 2,
      ‖energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2)‖ ≤
        M * (‖u‖ * ‖v‖))
    (hM : 0 ≤ M) :
    ∀ᵐ t ∂ν, ‖energyOperator mu Omega a b c t‖ ≤ M := by
  filter_upwards [ae_energyOperator_apply hcoeff, hbound] with t hAt hbd
  refine ContinuousLinearMap.opNorm_le_bound₂ _ hM fun u v ↦ ?_
  rw [hAt, mul_assoc]
  exact hbd u v

private theorem ae_garding_energyOperator {ν : Measure ℝ} (hcoeff : ∀ᵐ t ∂ν,
      MemLp (fun x => energyIntegrand (a t x) (b t x) (c t x)) ⊤ (mu.restrict Omega))
    (hgarding : ∀ᵐ t ∂ν, ∀ v : W1p0 mu Omega 2,
      α * ‖v‖ ^ 2 - κ * ‖W1p0.valueL v‖ ^ 2 ≤
        energyFormH1 (a t) (b t) (c t) (v : W1p mu Omega 2) (v : W1p mu Omega 2)) :
    ∀ᵐ t ∂ν, ∀ v : W1p0 mu Omega 2,
      α * ‖v‖ ^ 2 - κ * ‖W1p0.valueL v‖ ^ 2 ≤ energyOperator mu Omega a b c t v v := by
  filter_upwards [ae_energyOperator_apply hcoeff, hgarding] with t hAt hGt v
  exact (hGt v).trans_eq (hAt v v).symm

/-- Let the coefficients of `L(t)` be jointly a.e. strongly measurable in `(t, x)`, and for almost
every `t` let its energy density be essentially bounded and its energy form `a_t` be bounded by
`M ≥ 0` and satisfy Gårding's inequality `α ‖v‖²_{H¹} - κ ‖v‖²_{L²} ≤ a_t(v, v)` on `H¹₀(Ω)`. Then
the energy forms are represented by operators `A(t) : H¹₀(Ω) → H⁻¹(Ω)` satisfying the hypotheses of
the abstract theorems on `u' + A(t) u = f`: `t ↦ A(t) u v` is a.e. strongly measurable for all
`u, v`, and for almost every `t`, `‖A(t)‖ ≤ M` and `A(t)` satisfies Gårding's inequality with the
same constants. -/
theorem exists_operator_energyFormH1_of_garding {ν : Measure ℝ}
    (ha : AEStronglyMeasurable (Function.uncurry a) (ν.prod (mu.restrict Omega)))
    (hb : AEStronglyMeasurable (Function.uncurry b) (ν.prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c) (ν.prod (mu.restrict Omega)))
    (hcoeff : ∀ᵐ t ∂ν,
      MemLp (fun x => energyIntegrand (a t x) (b t x) (c t x)) ⊤ (mu.restrict Omega))
    (hbound : ∀ᵐ t ∂ν, ∀ u v : W1p0 mu Omega 2,
      ‖energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2)‖ ≤
        M * (‖u‖ * ‖v‖))
    (hM : 0 ≤ M)
    (hgarding : ∀ᵐ t ∂ν, ∀ v : W1p0 mu Omega 2,
      α * ‖v‖ ^ 2 - κ * ‖W1p0.valueL v‖ ^ 2 ≤
        energyFormH1 (a t) (b t) (c t) (v : W1p mu Omega 2) (v : W1p mu Omega 2)) :
    ∃ A : ℝ → W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2),
      (∀ᵐ t ∂ν, ∀ u v : W1p0 mu Omega 2,
        A t u v = energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2)) ∧
      (∀ u v : W1p0 mu Omega 2, AEStronglyMeasurable (fun t ↦ A t u v) ν) ∧
      (∀ᵐ t ∂ν, ‖A t‖ ≤ M) ∧
      ∀ᵐ t ∂ν, ∀ v : W1p0 mu Omega 2,
        α * ‖v‖ ^ 2 - κ * ‖W1p0.valueL v‖ ^ 2 ≤ A t v v :=
  ⟨energyOperator mu Omega a b c, ae_energyOperator_apply hcoeff,
    aestronglyMeasurable_energyOperator ha hb hc hcoeff,
    ae_norm_energyOperator_le hcoeff hbound hM, ae_garding_energyOperator hcoeff hgarding⟩

/-! ### Uniqueness and the energy estimate -/

section Uniqueness

variable (hcoeff : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
    MemLp (fun x => energyIntegrand (a t x) (b t x) (c t x)) ⊤ (mu.restrict Omega))
  (hα : 0 < α)
  (hgarding : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
    α * ‖v‖ ^ 2 - κ * ‖W1p0.valueL v‖ ^ 2 ≤
      energyFormH1 (a t) (b t) (c t) (v : W1p mu Omega 2) (v : W1p mu Omega 2))

include hcoeff hgarding

/-- Under Gårding's inequality for the energy forms, the operators representing them satisfy it,
with any larger constant in front of the `L²` norm. -/
private theorem exists_operator_garding {κ' : ℝ} (hκ : κ ≤ κ') :
    ∃ A : ℝ → W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2),
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ u v : W1p0 mu Omega 2,
        A t u v = energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        α * ‖v‖ ^ 2 - κ' * ‖W1p0.valueL v‖ ^ 2 ≤ A t v v :=
  ⟨energyOperator mu Omega a b c, ae_energyOperator_apply hcoeff,
    ae_garding_mono (ae_garding_energyOperator hcoeff hgarding) hκ⟩

include hα

/-- **Uniqueness for the parabolic Dirichlet problem, at every time.** Let the energy densities of
`L(t)` be essentially bounded and its energy forms satisfy Gårding's inequality
`α ‖v‖²_{H¹} - κ ‖v‖²_{L²} ≤ a_t(v, v)` on `H¹₀(Ω)`, `α > 0`, for almost every `t ∈ (t₀, t₁)`. Two
weak solutions of `∂ₜu + L(t) u = f`, `u = 0` on `(t₀, t₁) × ∂Ω`, whose continuous `L²(Ω)`-valued
representatives agree at `t₀` have the same continuous representative on all of `[t₀, t₁]`. No
measurability of the coefficients in time and no bound uniform in time is needed. -/
theorem eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_garding
    {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u₁ u₂ : ℝ → W1p0 mu Omega 2}
    {u₁' u₂' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w₁ w₂ : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u₁' t v + energyFormH1 (a t) (b t) (c t) (u₁ t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u₂' t v + energyFormH1 (a t) (b t) (c t) (u₂ t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v)
    (hw₁ : ContinuousOn w₁ (Icc t₀ t₁))
    (hae₁ : (fun t => W1p0.valueL (u₁ t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc t₀ t₁))
    (hae₂ : (fun t => W1p0.valueL (u₂ t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w₂)
    (h₀ : w₁ t₀ = w₂ t₀) :
    EqOn w₁ w₂ (Icc t₀ t₁) := by
  obtain ⟨A, hA, hG⟩ := exists_operator_garding hcoeff hgarding (le_max_left κ 0)
  exact h₁.eqOn_of_gelfandDual h₂ hu₁ hu₁' hu₂ hu₂' hα (le_max_right κ 0) hG
    ((ae_add_apply_eq_iff_of_energyFormH1 hA).2 heq₁)
    ((ae_add_apply_eq_iff_of_energyFormH1 hA).2 heq₂) hw₁ hae₁ hw₂ hae₂ h₀

/-- **Uniqueness for the parabolic Dirichlet problem.** Under the hypotheses on the energy forms of
`TauCeti.PDE.eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_garding`, two weak solutions of
`∂ₜu + L(t) u = f`, `u = 0` on `(t₀, t₁) × ∂Ω`, whose continuous `L²(Ω)`-valued representatives
agree at `t₀` agree as elements of `H¹₀(Ω)` for almost every `t ∈ (t₀, t₁)`. -/
theorem ae_eq_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_garding
    {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u₁ u₂ : ℝ → W1p0 mu Omega 2}
    {u₁' u₂' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w₁ w₂ : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u₁' t v + energyFormH1 (a t) (b t) (c t) (u₁ t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u₂' t v + energyFormH1 (a t) (b t) (c t) (u₂ t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v)
    (hw₁ : ContinuousOn w₁ (Icc t₀ t₁))
    (hae₁ : (fun t => W1p0.valueL (u₁ t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc t₀ t₁))
    (hae₂ : (fun t => W1p0.valueL (u₂ t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w₂)
    (h₀ : w₁ t₀ = w₂ t₀) :
    u₁ =ᵐ[volume.restrict (Ioo t₀ t₁)] u₂ := by
  obtain ⟨A, hA, hG⟩ := exists_operator_garding hcoeff hgarding (le_max_left κ 0)
  exact h₁.ae_eq_of_gelfandDual h₂ hu₁ hu₁' hu₂ hu₂' hα (le_max_right κ 0) hG
    ((ae_add_apply_eq_iff_of_energyFormH1 hA).2 heq₁)
    ((ae_add_apply_eq_iff_of_energyFormH1 hA).2 heq₂) hw₁ hae₁ hw₂ hae₂ h₀

/-- **The energy estimate for the parabolic Dirichlet problem.** Let the energy densities of `L(t)`
be essentially bounded and its energy forms satisfy Gårding's inequality
`α ‖v‖²_{H¹} - κ ‖v‖²_{L²} ≤ a_t(v, v)` on `H¹₀(Ω)`, with `α > 0` and `κ ≥ 0`, for almost every
`t ∈ (t₀, t₁)`. Every weak solution `u` of `∂ₜu + L(t) u = f`, `u = 0` on `(t₀, t₁) × ∂Ω`, with
`f ∈ L²(t₀, t₁; H⁻¹(Ω))` and continuous `L²(Ω)`-valued representative `w`, satisfies

`‖w(t)‖²_{L²} + α ∫_{t₀}^t ‖u‖²_{H¹} ≤ e^{2κ(t - t₀)} (‖w(t₀)‖²_{L²} + α⁻¹ ∫_{t₀}^t ‖f‖²_{H⁻¹})`

for every `t ∈ [t₀, t₁]`. The initial value `w(t₀)` is an arbitrary element of `L²(Ω)`. -/
theorem norm_sq_add_mul_integral_le_of_ae_add_energyFormH1_eq_of_garding (hκ : 0 ≤ κ)
    {f u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u : ℝ → W1p0 mu Omega 2}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hf : MemLp f 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖w t‖ ^ 2 + α * ∫ s in t₀..t, ‖u s‖ ^ 2 ≤
      Real.exp (2 * κ * (t - t₀)) * (‖w t₀‖ ^ 2 + α⁻¹ * ∫ s in t₀..t, ‖f s‖ ^ 2) := by
  obtain ⟨A, hA, hG⟩ := exists_operator_garding hcoeff hgarding le_rfl
  refine h.norm_sq_add_mul_integral_le_of_gelfandDual hu hu' hf hα hκ hG ?_ hw hae ht
  filter_upwards [heq, hA] with s hs hAs
  exact (congrArg (u' s (u s) + ·) (hAs _ _)).trans_le (hs (u s)).le

end Uniqueness

/-! ### Existence -/

section Existence

variable
  (ha : AEStronglyMeasurable (Function.uncurry a)
    ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
  (hb : AEStronglyMeasurable (Function.uncurry b)
    ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
  (hc : AEStronglyMeasurable (Function.uncurry c)
    ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
  (hcoeff : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
    MemLp (fun x => energyIntegrand (a t x) (b t x) (c t x)) ⊤ (mu.restrict Omega))
  (hbound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ u v : W1p0 mu Omega 2,
    ‖energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2)‖ ≤
      M * (‖u‖ * ‖v‖))
  (hα : 0 < α)
  (hgarding : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
    α * ‖v‖ ^ 2 - κ * ‖W1p0.valueL v‖ ^ 2 ≤
      energyFormH1 (a t) (b t) (c t) (v : W1p mu Omega 2) (v : W1p mu Omega 2))

section Curves

variable (ht : t₀ ≤ t₁) {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
  (hf : MemLp f 2 (volume.restrict (Ioo t₀ t₁))) (u₀ : Lp ℝ 2 (mu.restrict Omega))
include ha hb hc hcoeff hbound hα hgarding ht hf

/-- **Existence for the parabolic Dirichlet problem.** Let the coefficients `a, b, c` of
`L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u` be jointly a.e. strongly measurable on
`(t₀, t₁) × Ω`. For almost every `t ∈ (t₀, t₁)` let the energy density of `L(t)` be essentially
bounded and let its energy form `a_t` be bounded by `M` on `H¹₀(Ω)` and satisfy Gårding's inequality
`α ‖v‖²_{H¹} - κ ‖v‖²_{L²} ≤ a_t(v, v)`, with `α > 0` and `M, α, κ` independent of `t`. Then for
every `f ∈ L²(t₀, t₁; H⁻¹(Ω))` and `u₀ ∈ L²(Ω)` there is `u ∈ L²(t₀, t₁; H¹₀(Ω))` with

`∫_{t₀}^{t₁} (a_t(u(t), φ(t)) - ⟪u(t), ∂ₜφ(t)⟫_{L²(Ω)}) dt
  = ∫_{t₀}^{t₁} f(t)(φ(t)) dt + ⟪u₀, φ(t₀)⟫_{L²(Ω)}`

for every `C¹` curve `φ` in `H¹₀(Ω)` with `φ(t₁) = 0`. This is the variational form of
`∂ₜu + L(t) u = f` in `(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, `u(t₀) = u₀`. -/
theorem exists_memLp_forall_setIntegral_energyFormH1_eq_add_inner_of_garding :
    ∃ u : ℝ → W1p0 mu Omega 2, MemLp u 2 (volume.restrict (Ioo t₀ t₁)) ∧
      ∀ φ : ℝ → W1p0 mu Omega 2, ContDiff ℝ 1 φ → φ t₁ = 0 →
        ∫ t in Ioo t₀ t₁, (energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2)
            (φ t : W1p mu Omega 2) -
          ⟪W1p0.valueL (u t), W1p0.valueL (deriv φ t)⟫_ℝ) =
        (∫ t in Ioo t₀ t₁, f t (φ t)) + ⟪u₀, W1p0.valueL (φ t₀)⟫_ℝ := by
  obtain ⟨A, hA⟩ := exists_ae_apply_eq_energyFormH1 hcoeff
  -- `by exact` postpones Gårding's inequality until the other arguments have fixed `B`, `α`
  -- and `ι`; elaborated eagerly as a plain term, it times out in unification.
  exact exists_memLp_forall_setIntegral_eq_add_inner_of_ae_eq W1p0.valueL ht hA
    (fun u v => aestronglyMeasurable_energyFormH1 ha hb hc _ _) hbound hα (by exact hgarding) hf u₀

/-- **Weak solutions of the parabolic Dirichlet problem.** Under the hypotheses of
`TauCeti.PDE.exists_memLp_forall_setIntegral_energyFormH1_eq_add_inner_of_garding`, for every
`f ∈ L²(t₀, t₁; H⁻¹(Ω))` and `u₀ ∈ L²(Ω)` there is a weak solution of `∂ₜu + L(t) u = f` in
`(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, `u(t₀) = u₀`: a function `u ∈ L²(t₀, t₁; H¹₀(Ω))` whose
image in `H⁻¹(Ω)` has a weak time derivative `u' ∈ L²(t₀, t₁; H⁻¹(Ω))` with

`u'(t)(v) + a_t(u(t), v) = f(t)(v)` for all `v ∈ H¹₀(Ω)`, for almost every `t`,

and such that `t ↦ u(t) ∈ L²(Ω)` has a representative `w` continuous on `[t₀, t₁]` with
`w(t₀) = u₀`. It is unique by
`TauCeti.PDE.ae_eq_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_garding`. -/
theorem exists_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_garding :
    ∃ u : ℝ → W1p0 mu Omega 2, ∃ u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2),
      ∃ w : ℝ → Lp ℝ 2 (mu.restrict Omega),
      MemLp u 2 (volume.restrict (Ioo t₀ t₁)) ∧ MemLp u' 2 (volume.restrict (Ioo t₀ t₁)) ∧
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
        (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
          (W1p0.valueL (u t))) u' 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
          f t v) ∧
      ContinuousOn w (Icc t₀ t₁) ∧
      (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w ∧ w t₀ = u₀ := by
  obtain ⟨A, hA⟩ := exists_ae_apply_eq_energyFormH1 hcoeff
  -- With `2 ≠ ∞` registered, instance search finds that `H¹₀(Ω)` is separable, as a subspace
  -- of a second-countable `L²` space.
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact exists_hasWeakLineDerivOn_gelfandDual_of_ae_eq W1p0.denseRange_valueL_two ht hA
    (fun u v => aestronglyMeasurable_energyFormH1 ha hb hc _ _) hbound hα hgarding hf u₀

end Curves

/-! ### The solution operator -/

section SolutionOperator

open EvolutionSpace

/-- `H¹₀(Ω)` is separable, as a subspace of a second-countable `L²` space of jets. -/
private theorem separableSpace_w1p0 : SeparableSpace (W1p0 mu Omega 2) :=
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  inferInstance

variable (ht : t₀ < t₁) (hM : 0 ≤ M) (hκ : 0 ≤ κ)

/-- **The solution operator of the parabolic Dirichlet problem.** Let the coefficients of
`L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u` be jointly a.e. strongly measurable on
`(t₀, t₁) × Ω`, with energy forms bounded by `M ≥ 0` and satisfying Gårding's inequality
`α ‖v‖²_{H¹} - κ ‖v‖²_{L²} ≤ a_t(v, v)` on `H¹₀(Ω)`, `α > 0`, `κ ≥ 0`, for almost every `t`. This is
the bounded linear map sending `(u₀, f) ∈ L²(Ω) × L²(t₀, t₁; H⁻¹(Ω))` to the unique weak solution
`u` of `∂ₜu + L(t) u = f` in `(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, `u(t₀) = u₀`, in the energy
space `L²(t₀, t₁; H¹₀(Ω)) ∩ H¹(t₀, t₁; H⁻¹(Ω))`; see
`TauCeti.PDE.eq_parabolicDirichletSolutionL_iff`. -/
def parabolicDirichletSolutionL :
    (Lp ℝ 2 (mu.restrict Omega) ×
      Lp (StrongDual ℝ (W1p0 mu Omega 2)) 2 (volume.restrict (Ioo t₀ t₁))) →L[ℝ]
      EvolutionSpace (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) t₀ t₁ :=
  have := separableSpace_w1p0 (mu := mu) (Omega := Omega)
  parabolicSolutionL W1p0.denseRange_valueL_two ht
    (aestronglyMeasurable_energyOperator ha hb hc hcoeff)
    (ae_norm_energyOperator_le hcoeff hbound hM) hα hκ
    (ae_garding_energyOperator hcoeff hgarding)

/-- **Characterization of the solution operator.** An element `u` of the energy space is the image
of `(u₀, f)` under the solution operator exactly when it is a weak solution,
`u'(t)(v) + a_t(u(t), v) = f(t)(v)` for all `v ∈ H¹₀(Ω)` and almost every `t ∈ (t₀, t₁)`, with
`u(t₀) = u₀`. -/
theorem eq_parabolicDirichletSolutionL_iff
    (p : Lp ℝ 2 (mu.restrict Omega) ×
      Lp (StrongDual ℝ (W1p0 mu Omega 2)) 2 (volume.restrict (Ioo t₀ t₁)))
    (u : EvolutionSpace (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) t₀ t₁) :
    u = parabolicDirichletSolutionL ha hb hc hcoeff hbound hα hgarding ht hM hκ p ↔
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        timeDeriv u t v + energyFormH1 (a t) (b t) (c t) (value u t : W1p mu Omega 2)
          (v : W1p mu Omega 2) = p.2 t v) ∧
        toContinuousMap ht u ⟨t₀, left_mem_Icc.2 ht.le⟩ = p.1 := by
  have := separableSpace_w1p0 (mu := mu) (Omega := Omega)
  rw [parabolicDirichletSolutionL, eq_parabolicSolutionL_iff,
    ae_add_apply_eq_iff_of_energyFormH1 (ae_energyOperator_apply hcoeff)]

/-- The image of `(u₀, f)` under the solution operator is a weak solution of `∂ₜu + L(t) u = f`. -/
theorem ae_timeDeriv_parabolicDirichletSolutionL_add_energyFormH1_eq
    (p : Lp ℝ 2 (mu.restrict Omega) ×
      Lp (StrongDual ℝ (W1p0 mu Omega 2)) 2 (volume.restrict (Ioo t₀ t₁))) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      timeDeriv (parabolicDirichletSolutionL ha hb hc hcoeff hbound hα hgarding ht hM hκ p) t v +
        energyFormH1 (a t) (b t) (c t)
          (value (parabolicDirichletSolutionL ha hb hc hcoeff hbound hα hgarding ht hM hκ p) t :
            W1p mu Omega 2) (v : W1p mu Omega 2) = p.2 t v :=
  ((eq_parabolicDirichletSolutionL_iff ha hb hc hcoeff hbound hα hgarding ht hM hκ p _).1 rfl).1

/-- The image of `(u₀, f)` under the solution operator starts at `u₀`. -/
@[simp]
theorem toContinuousMap_parabolicDirichletSolutionL_left
    (p : Lp ℝ 2 (mu.restrict Omega) ×
      Lp (StrongDual ℝ (W1p0 mu Omega 2)) 2 (volume.restrict (Ioo t₀ t₁))) :
    toContinuousMap ht (parabolicDirichletSolutionL ha hb hc hcoeff hbound hα hgarding ht hM hκ p)
      ⟨t₀, left_mem_Icc.2 ht.le⟩ = p.1 :=
  ((eq_parabolicDirichletSolutionL_iff ha hb hc hcoeff hbound hα hgarding ht hM hκ p _).1 rfl).2

/-- **The solution operator is bounded**, with operator norm at most
`1 + (1 + M) √(e^{2κ(t₁ - t₀)} (1 + α⁻¹) / α)`, where the data space `L²(Ω) × L²(t₀, t₁; H⁻¹(Ω))`
carries the maximum of the two norms and the energy space its graph norm. -/
theorem norm_parabolicDirichletSolutionL_le :
    ‖parabolicDirichletSolutionL ha hb hc hcoeff hbound hα hgarding ht hM hκ‖ ≤
      1 + (1 + M) * √(Real.exp (2 * κ * (t₁ - t₀)) * (1 + α⁻¹) / α) := by
  have := separableSpace_w1p0 (mu := mu) (Omega := Omega)
  rw [parabolicDirichletSolutionL]
  exact norm_parabolicSolutionL_le W1p0.denseRange_valueL_two ht
    (aestronglyMeasurable_energyOperator ha hb hc hcoeff)
    (ae_norm_energyOperator_le hcoeff hbound hM) hα hκ
    (ae_garding_energyOperator hcoeff hgarding)

include ha hb hc hcoeff hbound hα hgarding in
/-- **Well-posedness of the parabolic Dirichlet problem under Gårding's inequality.** Under the
hypotheses of `TauCeti.PDE.exists_memLp_forall_setIntegral_energyFormH1_eq_add_inner_of_garding`,
for every `u₀ ∈ L²(Ω)` and `f ∈ L²(t₀, t₁; H⁻¹(Ω))` the problem `∂ₜu + L(t) u = f` in
`(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, `u(t₀) = u₀`, has exactly one weak solution in the
energy space `L²(t₀, t₁; H¹₀(Ω)) ∩ H¹(t₀, t₁; H⁻¹(Ω))`. The constants `M` and `κ` may have either
sign. -/
theorem existsUnique_ae_timeDeriv_add_energyFormH1_eq_of_garding
    (u₀ : Lp ℝ 2 (mu.restrict Omega))
    (f : Lp (StrongDual ℝ (W1p0 mu Omega 2)) 2 (volume.restrict (Ioo t₀ t₁))) :
    ∃! u : EvolutionSpace (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) t₀ t₁,
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        timeDeriv u t v + energyFormH1 (a t) (b t) (c t) (value u t : W1p mu Omega 2)
          (v : W1p mu Omega 2) = f t v) ∧
        toContinuousMap ht u ⟨t₀, left_mem_Icc.2 ht.le⟩ = u₀ := by
  have hbound' : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ u v : W1p0 mu Omega 2,
      ‖energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2)‖ ≤
        max M 0 * (‖u‖ * ‖v‖) :=
    hbound.mono fun t h u v => (h u v).trans (by gcongr; exact le_max_left _ _)
  have hgarding' : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      α * ‖v‖ ^ 2 - max κ 0 * ‖W1p0.valueL v‖ ^ 2 ≤
        energyFormH1 (a t) (b t) (c t) (v : W1p mu Omega 2) (v : W1p mu Omega 2) :=
    hgarding.mono fun t h v => (by gcongr; exact le_max_left _ _ : _ ≤ _).trans (h v)
  have hiff := eq_parabolicDirichletSolutionL_iff ha hb hc hcoeff hbound' hα hgarding' ht
    (le_max_right M 0) (le_max_right κ 0) (u₀, f)
  exact ⟨_, (hiff _).1 rfl, fun u hu => (hiff u).2 hu⟩

end SolutionOperator

end Existence

/-! ### Inverse-coercive coefficients -/

section InverseCoercive

variable [DecidableEq ι] {lam Lam beta gamma : ℝ}
  (hell : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
    IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
  (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, ‖b t x‖ ≤ beta)
  (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, ‖c t x‖ ≤ gamma)

include hell hb_bound hc_bound

section Slices

variable
  (ha : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), AEStronglyMeasurable (a t) (mu.restrict Omega))
  (hb : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), AEStronglyMeasurable (b t) (mu.restrict Omega))
  (hc : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), AEStronglyMeasurable (c t) (mu.restrict Omega))

include ha hb hc

omit [mu.IsAddHaarMeasure] in
/-- For almost every `t`, let the coefficients of `L(t)` be measurable in `x`, with `a(t, ·)`
inverse-coercive and `‖b(t, ·)‖ ≤ β`, `|c(t, ·)| ≤ γ` almost everywhere on `Ω`. Then the energy
density of `L(t)` is essentially bounded for almost every `t`. -/
theorem ae_memLp_energyIntegrand_of_isUniformlyEllipticAE :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      MemLp (fun x => energyIntegrand (a t x) (b t x) (c t x)) ⊤ (mu.restrict Omega) := by
  filter_upwards [hell, hb_bound, hc_bound, ha, hb, hc] with t h hbt hct hat hbt' hct'
  exact h.memLp_energyIntegrand hat hbt' hct' hbt hct

/-- For almost every `t`, let the coefficients of `L(t)` be measurable in `x`, with `a(t, ·)`
inverse-coercive with constants `λ, Λ` and `‖b(t, ·)‖ ≤ β`, `|c(t, ·)| ≤ γ` almost everywhere on
`Ω`. Then the energy forms of `L(t)` satisfy Gårding's inequality on `H¹₀(Ω)` with the constants
`λ/2` and `λ/2 + γ + β²/(2λ)` for almost every `t`. -/
theorem ae_garding_energyFormH1_of_isUniformlyEllipticAE :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      lam / 2 * ‖v‖ ^ 2 - (lam / 2 + gamma + beta ^ 2 / (2 * lam)) * ‖W1p0.valueL v‖ ^ 2 ≤
        energyFormH1 (a t) (b t) (c t) (v : W1p mu Omega 2) (v : W1p mu Omega 2) := by
  filter_upwards [hell, hb_bound, hc_bound, ha, hb, hc] with t h hbt hct hat hbt' hct' v
  rw [W1p0.valueL_apply]
  exact h.garding_energyFormH1_self_norm_of_norm_le hat hbt' hct' hbt hct _

/-- **The energy estimate for inverse-coercive coefficients.** For almost every `t ∈ (t₀, t₁)` let
the coefficients of `L(t)` be measurable in `x`, with `a(t, ·)` inverse-coercive with constants
`λ, Λ`, not necessarily symmetric, and `‖b(t, ·)‖ ≤ β`, `|c(t, ·)| ≤ γ` almost everywhere on `Ω`.
Every weak solution `u` of `∂ₜu + L(t) u = f`, `u = 0` on `(t₀, t₁) × ∂Ω`, with
`f ∈ L²(t₀, t₁; H⁻¹(Ω))` and continuous `L²(Ω)`-valued representative `w`, satisfies

`‖w(t)‖² + (λ/2) ∫_{t₀}^t ‖u‖²_{H¹} ≤ e^{2κ(t - t₀)} (‖w(t₀)‖² + (λ/2)⁻¹ ∫_{t₀}^t ‖f‖²_{H⁻¹})`

for every `t ∈ [t₀, t₁]`, where `κ = λ/2 + |γ| + β²/(2λ)`. The upper constant `Λ` does not
enter. -/
theorem norm_sq_add_mul_integral_le_of_ae_add_energyFormH1_eq_of_isUniformlyEllipticAE
    (hlam : 0 < lam)
    {f u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u : ℝ → W1p0 mu Omega 2}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hf : MemLp f 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖w t‖ ^ 2 + lam / 2 * ∫ s in t₀..t, ‖u s‖ ^ 2 ≤
      Real.exp (2 * (lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) * (t - t₀)) *
        (‖w t₀‖ ^ 2 + (lam / 2)⁻¹ * ∫ s in t₀..t, ‖f s‖ ^ 2) :=
  norm_sq_add_mul_integral_le_of_ae_add_energyFormH1_eq_of_garding
    (ae_memLp_energyIntegrand_of_isUniformlyEllipticAE hell hb_bound hc_bound ha hb hc)
    (half_pos hlam)
    (ae_garding_energyFormH1_of_isUniformlyEllipticAE hell hb_bound
      (hc_bound.mono fun _ h => h.mono fun _ hx => hx.trans (le_abs_self _)) ha hb hc)
    (by positivity) h hu hu' hf heq hw hae ht

end Slices

/-- **Well-posedness of the parabolic Dirichlet problem for inverse-coercive coefficients.** Let the
coefficients of `L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u` be jointly a.e. strongly
measurable on `(t₀, t₁) × Ω`, and for almost every `t` let `a(t, ·)` be inverse-coercive on `Ω` with
constants `λ, Λ` independent of `t`, not necessarily symmetric, and `‖b(t, ·)‖ ≤ β`,
`|c(t, ·)| ≤ γ` almost everywhere on `Ω`. Then for every `u₀ ∈ L²(Ω)` and
`f ∈ L²(t₀, t₁; H⁻¹(Ω))` the problem `∂ₜu + L(t) u = f` in `(t₀, t₁) × Ω`, `u = 0` on
`(t₀, t₁) × ∂Ω`, `u(t₀) = u₀`, has exactly one weak solution in the energy space
`L²(t₀, t₁; H¹₀(Ω)) ∩ H¹(t₀, t₁; H⁻¹(Ω))`. -/
theorem existsUnique_ae_timeDeriv_add_energyFormH1_eq_of_isUniformlyEllipticAE (ht : t₀ < t₁)
    (ha : AEStronglyMeasurable (Function.uncurry a)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hb : AEStronglyMeasurable (Function.uncurry b)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (u₀ : Lp ℝ 2 (mu.restrict Omega))
    (f : Lp (StrongDual ℝ (W1p0 mu Omega 2)) 2 (volume.restrict (Ioo t₀ t₁))) :
    ∃! u : EvolutionSpace (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) t₀ t₁,
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        EvolutionSpace.timeDeriv u t v + energyFormH1 (a t) (b t) (c t)
          (EvolutionSpace.value u t : W1p mu Omega 2) (v : W1p mu Omega 2) = f t v) ∧
        EvolutionSpace.toContinuousMap ht u ⟨t₀, left_mem_Icc.2 ht.le⟩ = u₀ := by
  have : (ae (volume.restrict (Ioo t₀ t₁))).NeBot := ae_restrict_neBot.2 (by simpa using ht)
  obtain ⟨t, h⟩ := hell.exists
  refine existsUnique_ae_timeDeriv_add_energyFormH1_eq_of_garding ha hb hc
    (ae_memLp_energyIntegrand_of_isUniformlyEllipticAE hell hb_bound hc_bound ha.prodMk_left
      hb.prodMk_left hc.prodMk_left) (M := Lam + beta + gamma) ?_ (half_pos h.pos)
    (ae_garding_energyFormH1_of_isUniformlyEllipticAE hell hb_bound hc_bound ha.prodMk_left
      hb.prodMk_left hc.prodMk_left) ht u₀ f
  filter_upwards [hell, hb_bound, hc_bound] with t h hbt hct u v
  exact h.norm_energyFormH1_le hbt hct _ _

end InverseCoercive

end Garding

end PDE

end TauCeti
