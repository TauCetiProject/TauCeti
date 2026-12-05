/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

/-!
# Gårding's inequality and coercivity lower bounds for the `H¹` energy form

This file proves **Gårding's inequality** `a(u, u) ≥ α‖u‖²_{H¹} - β‖u‖²_{L²}` and the diagonal
lower bounds used to establish coercivity of the divergence-form energy form
`TauCeti.PDE.energyFormH1` from `TauCeti/Analysis/PDE/EnergyForm/Sobolev.lean` on `H¹(Ω)` and
`H¹₀(Ω)` under suitable hypotheses.

## Gårding, and what coercivity needs

The pointwise Gårding bound absorbs the drift by Young's inequality, paying for it out of half
of the ellipticity floor, and integrating it gives

`a(u, u) ≥ (λ/2)‖∇u‖²_{L²} - (β²/2λ)‖u‖²_{L²}`

for every `u ∈ H¹(Ω)`, with `λ` the lower ellipticity constant, `β` a bound for the drift and
`c ≥ 0` (`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self`). This is *not yet*
coercivity, and under the hypotheses assumed here the negative `L²` term cannot be dropped:
`c ≥ 0` allows `c = 0`, and then on a domain of finite measure a nonzero constant lies in
`H¹(Ω)` with zero gradient, so no lower bound by a positive multiple of `‖u‖²_{H¹}` holds. It
is the weakness of `c ≥ 0` that is responsible, not `H¹(Ω)` itself: a mass coefficient bounded
below by a constant `δ` satisfying `β² < 4λδ` controls constants too. A positive Young
parameter `ε` between `β²/(4δ)` and `λ` makes both coefficients in
`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_of_mass_lower_bound_with_parameter`
positive, giving coercivity on all of `H¹(Ω)` with explicit constant
`min (λ - ε) (δ - β²/(4ε))`, independently of the domain.

A **Poincaré inequality** `‖u‖_{L²} ≤ P‖∇u‖_{L²}` closes the gap, and
`TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab` supplies one on `H¹₀(Ω)` for a
domain trapped in a slab (instantiated in `TauCeti/Analysis/PDE/EnergyForm/Poincare.lean`). The
resulting bound

`a(u, u) ≥ (λ² - β²P²)/(2λ(P² + 1)) · ‖u‖²_{H¹}`

holds outright (`TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_poincare`),
and it *is* coercivity once its constant is positive, for which
`TauCeti.PDE.energyFormH1_poincare_constant_pos` supplies the sufficient smallness condition
`βP < λ` relating the drift to the ellipticity and the domain; with no drift there is no
smallness condition at all. The condition is what this estimate needs, not a proof that
coercivity fails without it; when coercivity is genuinely unavailable, the Fredholm alternative
(`TauCeti/Analysis/PDE/FredholmAlternative.lean`) takes the place of Lax--Milgram.

This file supplies both lower bounds and does not package an `IsCoercive` proof; that packaging is
`TauCeti.PDE.isCoercive_energyFormH1L0` in `TauCeti/Analysis/PDE/DirichletProblem.lean`. No
boundary regularity of `Ω` is used anywhere: the Poincaré hypothesis is carried explicitly, and
the interior estimates do not see the boundary.

## Main declarations

* `TauCeti.PDE.energyFormH1_poincare_constant_pos`: the smallness condition `βP < λ` under which
  the Poincaré lower-bound constant is positive, together with the nonnegative-part wrappers
  `TauCeti.PDE.max_mul_max_lt_of_mul_lt` and `TauCeti.PDE.max_mul_two_mul_max_lt_of_mul_two_mul_lt`.
* `TauCeti.PDE.mul_norm_sq_le_of_gradient_sub_value_bound`: a Poincaré inequality turns a
  lower bound `A ‖∇u‖² - B ‖u‖² ≤ q` into `(A - BP²)/(P² + 1) · ‖u‖²_{H¹} ≤ q`.
* `TauCeti.PDE.mul_norm_gradient_sq_le_energyFormH1_self`: `λ‖∇u‖² ≤ a(u, u)` if `b = 0` a.e., and
  `TauCeti.PDE.garding_energyFormH1_self_of_mass_lower_bound_with_parameter`: the Gårding bound
  `(λ - ε)‖∇u‖² + (δ - β²/(4ε))‖u‖² ≤ a(u, u)`, `ε > 0`, from a.e. bounds `λ‖ξ‖² ≤ ξ ⬝ a ξ`,
  `‖b‖ ≤ β`, `δ ≤ c` (`0 ≤ c` in the first); the uniformly elliptic versions follow.
* `TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self`: Gårding's inequality on `H¹(Ω)`.
* `TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_norm`: the equivalent form with an
  `H¹` norm and a negative `L²` term.
* `TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_norm_of_norm_le`, in
  `TauCeti/Analysis/PDE/EnergyForm/InverseCoercive.lean`: the same form with no sign condition on
  the mass coefficient, only a bound `‖c‖ ≤ γ`.
* `TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_of_mass_lower_bound`: the bound
  retaining an arbitrary mass floor `δ` with the half split.
* `TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_of_mass_lower_bound_with_parameter`:
  the mass-floor bound with any positive Young parameter.
* `TauCeti.PDE.UniformlyEllipticOn.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound` and
  `UniformlyEllipticOn.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound_with_parameter`:
  the `H¹`-norm lower bounds with constants `min (λ/2) (δ - β²/(2λ))` and
  `min (λ - ε) (δ - β²/(4ε))`.
* `TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_poincare`: the lower bound
  by `‖u‖²_{H¹}` obtained from a Poincaré inequality.
* `TauCeti.PDE.UniformlyEllipticOn.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift`: the
  lower bound `λ‖∇u‖²_{L²} ≤ a(u, u)` when the drift vanishes, and
  `TauCeti.PDE.UniformlyEllipticOn.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift`: the
  corresponding `H¹`-norm lower bound for any function satisfying a Poincaré inequality.

## References

L. C. Evans, *Partial Differential Equations*, Section 6.2 (energy estimates and Gårding's
inequality); D. Gilbarg and N. Trudinger, *Elliptic Partial Differential Equations of Second
Order*, Chapter 8.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Matrix

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
  {lam Lam beta gamma P : ℝ}

variable [mu.IsAddHaarMeasure]

/-- The coefficient in
`TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_poincare` is positive under the
smallness condition `βP < λ` relating the drift bound, the Poincaré constant and the ellipticity;
that is the sufficient condition under which the estimate is coercivity. -/
theorem energyFormH1_poincare_constant_pos (hbeta : 0 ≤ beta) (hP : 0 ≤ P)
    (hsmall : beta * P < lam) :
    0 < (lam ^ 2 - beta ^ 2 * P ^ 2) / (2 * lam * (P ^ 2 + 1)) := by
  have hlam : 0 < lam := (mul_nonneg hbeta hP).trans_lt hsmall
  have hD : 0 < 2 * lam * (P ^ 2 + 1) := by positivity
  refine div_pos ?_ hD
  nlinarith [mul_nonneg hbeta hP]

/-- The smallness condition `βP < λ` survives replacing the drift bound `β` and the Poincaré
constant `P` by their nonnegative parts, so the hypotheses `0 ≤ β` and `0 ≤ P` of
`TauCeti.PDE.energyFormH1_poincare_constant_pos` may be dropped from its users. -/
theorem max_mul_max_lt_of_mul_lt (hlam : 0 < lam) (hsmall : beta * P < lam) :
    max beta 0 * max P 0 < lam := by
  rcases max_choice beta 0 with hb | hb <;> rcases max_choice P 0 with hP | hP <;>
    rw [hb, hP] <;> linarith

/-- The ball form of `TauCeti.PDE.max_mul_max_lt_of_mul_lt`: `β(2R) < λ` gives
`max β 0 * (2 * max R 0) < λ`. -/
theorem max_mul_two_mul_max_lt_of_mul_two_mul_lt {R : ℝ} (hlam : 0 < lam)
    (hsmall : beta * (2 * R) < lam) : max beta 0 * (2 * max R 0) < lam := by
  have := max_mul_max_lt_of_mul_lt hlam hsmall
  rwa [show max (2 * R) 0 = 2 * max R 0 by
    rw [mul_max_of_nonneg _ _ zero_le_two, mul_zero]] at this

/-- **From a gradient-minus-value lower bound to an `H¹`-norm lower bound.** If
`A ‖∇u‖²_{L²} - B ‖u‖²_{L²} ≤ q` with `0 ≤ A + B` and `u` satisfies the Poincaré inequality
`‖u‖_{L²} ≤ P ‖∇u‖_{L²}`, then

`(A - B P²)/(P² + 1) · ‖u‖²_{H¹} ≤ q`.

This is the `H¹` algebra shared by the Poincaré lower bounds for the energy form. -/
theorem mul_norm_sq_le_of_gradient_sub_value_bound {A B q : ℝ}
    {u : W1p mu Omega 2} (hAB : 0 ≤ A + B)
    (hlower : A * ‖W1p.gradient u‖ ^ 2 - B * ‖W1p.value u‖ ^ 2 ≤ q)
    (hu : ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    (A - B * P ^ 2) / (P ^ 2 + 1) * ‖u‖ ^ 2 ≤ q := by
  have hP : 0 < P ^ 2 + 1 := by positivity
  have hnorm := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hsq : ‖W1p.value u‖ ^ 2 ≤ P ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg (W1p.value u)) hu
    nlinarith [this]
  refine le_trans ?_ hlower
  rw [div_mul_eq_mul_div, div_le_iff₀ hP, hnorm]
  nlinarith [mul_nonneg hAB (sub_nonneg.2 hsq)]

/-- **The drift-free energy dominates the Dirichlet energy.** If the drift vanishes almost
everywhere on `Ω`, the principal coefficient satisfies `λ‖ξ‖² ≤ ξ ⬝ a(x) ξ` and the mass
coefficient satisfies `0 ≤ c(x)` for almost every `x ∈ Ω`, and the energy density is essentially
bounded, then `λ‖∇u‖²_{L²} ≤ a(u, u)` for every `u ∈ H¹(Ω)`. Only the lower quadratic bound on
`a` enters, with no symmetry; for an inverse-coercive `a` it is part of
`TauCeti.PDE.IsUniformlyEllipticAE.ae_bounds`. -/
theorem mul_norm_gradient_sq_le_energyFormH1_self
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hb : b =ᵐ[mu.restrict Omega] 0)
    (ha : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (hc : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x) (u : W1p mu Omega 2) :
    lam * ‖W1p.gradient u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have hcoeff0 : MemLp (fun x => energyIntegrand (a x) ((0 : EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι) x) (c x)) ⊤ (mu.restrict Omega) :=
    hcoeff.ae_eq (hb.mono fun x hx => by rw [hx])
  have key := integral_mul_norm_snd_sq_le_energyFormIntegral_zero_drift_self
    (μ := mu.restrict Omega) (a := a) (c := c) (U := jetField u) ha hc
    ((integrable_norm_jetField_snd_sq u).const_mul lam)
    (integrable_energyIntegrand_jetField hcoeff0 u u)
  rw [energyFormH1_congr_ae .rfl hb .rfl, ← integral_norm_jetField_snd_sq_eq_norm_gradient_sq u,
    ← integral_const_mul, energyFormH1_def]
  exact key.trans_eq (energyFormIntegral_def _ _ _ _ _ _)

/-- **Gårding's inequality** with a Young parameter `ε > 0`, from an essentially bounded energy
density and the bounds `λ‖ξ‖² ≤ ξ ⬝ a ξ`, `‖b‖ ≤ β` and `δ ≤ c` almost everywhere on `Ω`. -/
theorem garding_energyFormH1_self_of_mass_lower_bound_with_parameter {delta eps : ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (ha : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_lower : ∀ᵐ x ∂mu.restrict Omega, delta ≤ c x) (heps : 0 < eps) (u : W1p mu Omega 2) :
    (lam - eps) * ‖W1p.gradient u‖ ^ 2 +
        (delta - beta ^ 2 / (4 * eps)) * ‖W1p.value u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have hgrad := integrable_norm_jetField_snd_sq u
  have hval := integrable_jetField_fst_sq u
  have key := garding_energyFormIntegral_self_of_mass_lower_bound_of_bounds_with_parameter
    (mu.restrict Omega) a b c (jetField u) (mu := delta) heps ha hb_bound hc_lower
    ((hgrad.const_mul _).add (hval.const_mul _)) (integrable_energyIntegrand_jetField hcoeff u u)
  rwa [integral_add (hgrad.const_mul _) (hval.const_mul _), integral_const_mul, integral_const_mul,
    integral_norm_jetField_snd_sq_eq_norm_gradient_sq, integral_jetField_fst_sq_eq_norm_value_sq,
    energyFormIntegral_def, ← energyFormH1_def] at key

namespace UniformlyEllipticOn

variable [DecidableEq ι]

/-- Gårding's inequality with a mass floor and any positive Young parameter `ε`. The
coefficients `λ - ε` and `δ - β²/(4ε)` can both be positive exactly when `β² < 4λδ`.
The estimate itself also holds when either coefficient is nonpositive. -/
theorem garding_energyFormH1_self_of_mass_lower_bound_with_parameter {delta eps : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (heps : 0 < eps) (u : W1p mu Omega 2) :
    (lam - eps) * ‖W1p.gradient u‖ ^ 2 +
        (delta - beta ^ 2 / (4 * eps)) * ‖W1p.value u‖ ^ 2 ≤ energyFormH1 a b c u u :=
  have hmem := ae_restrict_mem Omega.isOpen.measurableSet (μ := mu)
  PDE.garding_energyFormH1_self_of_mass_lower_bound_with_parameter
    (memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
      (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound)
    (hmem.mono fun _x hx ξ => by
      simpa only [Matrix.toQuadraticForm'_apply] using h.lower_bound hx ξ)
    (hmem.mono hb_bound) (hmem.mono hc_lower) heps u

/-- Gårding's inequality with a lower bound `δ` for the mass coefficient. The gradient
coefficient is `λ/2` and the value coefficient is `δ - β²/(2λ)`. The estimate holds for
arbitrary `δ`, including negative lower bounds. -/
theorem garding_energyFormH1_self_of_mass_lower_bound {delta : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (u : W1p mu Omega 2) :
    lam / 2 * ‖W1p.gradient u‖ ^ 2 +
        (delta - beta ^ 2 / (2 * lam)) * ‖W1p.value u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  convert h.garding_energyFormH1_self_of_mass_lower_bound_with_parameter ha hb hc
    hb_bound hc_bound hc_lower (half_pos h.pos) u using 1
  ring

/-- **Gårding's inequality on `H¹(Ω)`.** For a uniformly elliptic principal coefficient with
lower constant `λ`, a drift bounded by `β` and a nonnegative mass coefficient,

`(λ/2)‖∇u‖²_{L²} - (β²/2λ)‖u‖²_{L²} ≤ a(u, u)`

for every `u ∈ H¹(Ω)`. The drift is absorbed by Young's inequality at the cost of half of the
ellipticity floor, which is where the negative `L²` term comes from. Under the stated general
assumption `c ≥ 0`, either a Poincaré inequality or a sufficiently positive mass lower bound is
needed to eliminate that term. -/
theorem garding_energyFormH1_self
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (u : W1p mu Omega 2) :
    lam / 2 * ‖W1p.gradient u‖ ^ 2 - beta ^ 2 / (2 * lam) * ‖W1p.value u‖ ^ 2
      ≤ energyFormH1 a b c u u := by
  simpa only [sub_eq_add_neg, zero_add, neg_mul] using
    garding_energyFormH1_self_of_mass_lower_bound h ha hb hc hb_bound hc_bound hc_nonneg u

/-- **Gårding's inequality in `H¹`-norm form.** This is the equivalent restatement

`(λ/2)‖u‖²_{H¹} - (λ/2 + β²/2λ)‖u‖²_{L²} ≤ a(u,u)`.
-/
theorem garding_energyFormH1_self_norm
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (u : W1p mu Omega 2) :
    lam / 2 * ‖u‖ ^ 2 - (lam / 2 + beta ^ 2 / (2 * lam)) * ‖W1p.value u‖ ^ 2
      ≤ energyFormH1 a b c u u := by
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  convert garding_energyFormH1_self h ha hb hc hb_bound hc_bound hc_nonneg u using 1
  ring

/-- A lower bound in the full Sobolev norm with constant `min (λ - ε) (δ - β²/(4ε))`.
Positive coefficients give coercivity on all of `H¹(Ω)`, independently of the domain. -/
theorem min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound_with_parameter {delta eps : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (heps : 0 < eps) (u : W1p mu Omega 2) :
    min (lam - eps) (delta - beta ^ 2 / (4 * eps)) * ‖u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  refine le_trans ?_ (garding_energyFormH1_self_of_mass_lower_bound_with_parameter h ha hb hc
    hb_bound hc_bound hc_lower heps u)
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_add, add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

/-- A lower bound for the energy form in the full `H¹` norm, with constant
`min (λ/2) (δ - β²/(2λ))`. This gives coercivity on all of `H¹(Ω)` when `δ > β²/(2λ)`,
without a Poincaré inequality or a boundary condition. -/
theorem min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound {delta : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (u : W1p mu Omega 2) :
    min (lam / 2) (delta - beta ^ 2 / (2 * lam)) * ‖u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have hgrad : lam - lam / 2 = lam / 2 := by ring
  have hden : 4 * (lam / 2) = 2 * lam := by ring
  simpa only [hgrad, hden] using
    h.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound_with_parameter ha hb hc
      hb_bound hc_bound hc_lower (half_pos h.pos) u

/-- **An energy-form lower bound from a Poincaré inequality.** If `u ∈ H¹(Ω)` satisfies
`‖u‖_{L²} ≤ P‖∇u‖_{L²}` then

`(λ² - β²P²)/(2λ(P² + 1)) · ‖u‖²_{H¹} ≤ a(u, u)`.

The estimate holds for every `P` for which the Poincaré bound is available; it *is* coercivity once
its constant is positive, for which `TauCeti.PDE.energyFormH1_poincare_constant_pos` supplies the
sufficient smallness condition `βP < λ` relating the drift to the ellipticity and the domain. The
Poincaré hypothesis is carried on the single vector `u`, so a caller may supply it from membership
in `W^{1,2}_0(Ω)`, as the slab and ball corollaries in
`TauCeti.Analysis.PDE.EnergyForm.Poincare` do, or from any other source. -/
theorem mul_norm_sq_le_energyFormH1_self_of_poincare
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) {u : W1p mu Omega 2}
    (hu : ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    (lam ^ 2 - beta ^ 2 * P ^ 2) / (2 * lam * (P ^ 2 + 1)) * ‖u‖ ^ 2
      ≤ energyFormH1 a b c u u := by
  have hlam : 0 < lam := h.pos
  have hAB : 0 ≤ lam / 2 + beta ^ 2 / (2 * lam) := by positivity
  have key := mul_norm_sq_le_of_gradient_sub_value_bound (P := P) hAB
    (garding_energyFormH1_self h ha hb hc hb_bound hc_bound hc_nonneg u) hu
  convert key using 1
  field_simp

/-- **The drift-free energy dominates the Dirichlet energy.** When the drift vanishes on `Ω`
and the mass coefficient is nonnegative, uniform ellipticity integrates to

`λ‖∇u‖²_{L²} ≤ a(u, u)`

for every `u ∈ H¹(Ω)`. With no drift there is nothing for Young's inequality to absorb, so this
keeps the full ellipticity constant where `garding_energyFormH1_self` is left with `λ/2`. -/
theorem mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_zero : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), b x = 0)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (u : W1p mu Omega 2) :
    lam * ‖W1p.gradient u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have hmem := ae_restrict_mem Omega.isOpen.measurableSet (μ := mu)
  rw [energyFormH1_congr_ae .rfl (hmem.mono hb_zero) .rfl]
  exact mul_norm_gradient_sq_le_energyFormH1_self
    (h.memLp_energyIntegrand_zero_drift ha hc hc_bound) .rfl
    (hmem.mono fun x hx xi => by
      simpa [Matrix.toQuadraticForm'_apply] using h.lower_bound hx xi)
    (hmem.mono hc_nonneg) u

/-- **An `H¹`-norm lower bound with no drift.** When the drift vanishes on `Ω` there is no
condition: a Poincaré inequality alone gives

`λ/(P² + 1) · ‖u‖²_{H¹} ≤ a(u, u)`.

This is the case of a divergence-form operator `-∂ᵢ(aⁱʲ ∂ⱼu) + c u`. The constant is the one
the ellipticity floor gives directly, without the factor `2` that Young's inequality costs when
a drift has to be absorbed. -/
theorem div_mul_norm_sq_le_energyFormH1_self_of_zero_drift
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_zero : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), b x = 0)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) {u : W1p mu Omega 2}
    (hu : ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    lam / (P ^ 2 + 1) * ‖u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have key := mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift h ha hc hb_zero
    hc_bound hc_nonneg u
  simpa using mul_norm_sq_le_of_gradient_sub_value_bound (P := P) (by simpa using h.pos.le)
    (A := lam) (B := 0) (by simpa using key) hu

end UniformlyEllipticOn

end Domain

end PDE

end TauCeti
