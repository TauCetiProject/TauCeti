/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Integrability
public import TauCeti.Analysis.PDE.EnergyForm.Integrated.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Integrated.Symmetry
public import TauCeti.Analysis.PDE.EnergyForm.VariableLp
public import TauCeti.Analysis.Sobolev.Poincare.W1p0
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.Instances.Matrix

/-!
# The divergence-form energy form on `H¹(Ω)`, and Gårding's inequality

This file defines the weak energy form

`a(u, v) = ∫_Ω aⁱʲ ∂ⱼu ∂ᵢv + bⁱ ∂ᵢu v + c u v`

of a divergence-form operator `L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u`, and proves **Gårding's
inequality** `a(u, u) ≥ α‖u‖²_{H¹} - β‖u‖²_{L²}` and the lower bounds used to establish
coercivity on `H¹₀(Ω)` under suitable hypotheses. `TauCeti.PDE.energyIntegrand` is the
pointwise jet form and `TauCeti.PDE.energyFormIntegral` its integral against a measure, stated
for raw jet fields `X → ℝ × EuclideanSpace ℝ ι`; this file joins them with the Sobolev space
`TauCeti.W1p`.

## The energy form on Sobolev functions

`TauCeti.PDE.jetField u` is the raw value-gradient jet field `x ↦ (u x, ∇u x)` of a Sobolev
function, and `TauCeti.PDE.energyFormH1 a b c u v` integrates the pointwise energy density
against it. Both components of the jet are `L²` on `Ω`, so the energy density of two Sobolev
functions is integrable as soon as their pointwise bilinear form is essentially bounded
(`TauCeti.PDE.integrable_energyIntegrand_jetField`). The bounds-based wrapper
`TauCeti.PDE.UniformlyEllipticOn.integrable_energyIntegrand_jetField` constructs that hypothesis
from measurable bounded coefficients.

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
positive.

A **Poincaré inequality** `‖u‖_{L²} ≤ P‖∇u‖_{L²}` closes the gap, and
`TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab` supplies one on `H¹₀(Ω)` for a
domain trapped in a slab. The resulting bound

`a(u, u) ≥ (λ² - β²P²)/(2λ(P² + 1)) · ‖u‖²_{H¹}`

holds outright (`TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_poincare`),
and it *is* coercivity once its constant is positive, for which
`TauCeti.PDE.energyFormH1_poincare_constant_pos` supplies the sufficient smallness condition
`βP < λ` relating the drift to the ellipticity and the domain; with no drift there is no
smallness condition at all. The condition is what this estimate needs, not a proof that
coercivity fails without it; when coercivity is genuinely unavailable, the Fredholm alternative
(`TauCeti/Analysis/PDE/FredholmAlternative.lean`) takes the place of Lax--Milgram.

Boundedness is the other half of the pair the energy method needs, and it comes from the
pointwise operator-norm bound `Λ + β + γ` on the energy integrand together with Cauchy--Schwarz
(`TauCeti.PDE.UniformlyEllipticOn.norm_energyFormH1_le`). Bilinearity and that bound package the
form as a bundled continuous bilinear map on `H¹(Ω)`
(`TauCeti.PDE.energyFormH1L`), by restricting the existing
`TauCeti.PDE.energyFormLpVariable` along the Sobolev jet inclusion. Restricting further along the
closed-subspace inclusion gives `TauCeti.PDE.energyFormH1L0` on `H¹₀(Ω)`. These forms have the
shape required by Lax--Milgram. The Poincaré route gives coercivity on `H¹₀(Ω)` when `βP < λ`.
The mass condition `β² < 4λδ` instead gives coercivity on all of `H¹(Ω)`, with explicit
constant `min (λ - ε) (δ - β²/(4ε))` for a suitable `ε`, independently of the domain. This file
supplies both lower bounds and does not package an `IsCoercive` proof; that packaging is
`TauCeti.PDE.isCoercive_energyFormH1L0` in `TauCeti/Analysis/PDE/DirichletProblem.lean`.

Everything is stated with explicit constants `λ, Λ, β, γ, P`, and coefficient bounds are
inline hypotheses `∀ x ∈ Ω, ‖b x‖ ≤ β` rather than a bespoke predicate. No boundary regularity
of `Ω` is used anywhere: the Poincaré hypothesis is carried explicitly, and the interior
estimates do not see the boundary.

## Main declarations

* `TauCeti.PDE.jetField`: the value-gradient jet field of a Sobolev function.
* `TauCeti.PDE.energyFormH1`: the divergence-form energy form on `H¹(Ω) = W^{1,2}(Ω)`.
* `TauCeti.PDE.energyFormH1_eq_of_eqOn_of_ae_gradient_eq_zero`: the energy form only sees the
  principal coefficients where `∇u` does not vanish.
* `TauCeti.PDE.energyFormH1_eq_of_ae_jetField_eq`: the energy form only sees its second argument
  through its jet where the coefficients do not all vanish.
* `TauCeti.PDE.aestronglyMeasurable_energyFormH1`: for coefficients jointly measurable in a
  parameter and in space, the energy form is a.e. strongly measurable in the parameter.
* `TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral`: the energy form with no lower-order
  terms is the integral of `⟨a ∇u, ∇v⟩`.
* `TauCeti.PDE.energyFormH1_eq_zero_of_gradient_eq_zero`: with no mass term, a left argument
  with vanishing gradient has zero energy against everything.
* `TauCeti.PDE.energyFormH1_add_const_left`: with no mass term, shifting the left argument by a
  constant does not change the form.
* `TauCeti.PDE.energyFormH1_const_right`: with no drift and no mass term, the form vanishes on a
  constant right argument.
* `TauCeti.PDE.energyFormH1_comm_of_isSymm_ae`: symmetry of the drift-free energy form under an
  almost everywhere symmetric principal coefficient, and
  `TauCeti.PDE.energyFormH1_zero_drift_transpose_apply`: with no drift, `aᵀ(u, v) = a(v, u)`.
* `TauCeti.PDE.energyFormH1L` and `TauCeti.PDE.energyFormH1L0`: the energy form bundled as a
  continuous bilinear map on `H¹(Ω)` and on `H¹₀(Ω)`, built from
  `TauCeti.PDE.energyFormLpVariable`, and
  `TauCeti.PDE.abs_energyFormH1_le_norm_energyFormH1L_mul`: `|B(u, v)| ≤ ‖B‖ ‖u‖ ‖v‖`.
* `TauCeti.PDE.energyFormH1L0_comm`: symmetry of the bundled `H¹₀` energy form, from symmetry of
  the energy form at the functions of `H¹₀(Ω)`.
* `TauCeti.PDE.UniformlyEllipticOn.integrable_energyIntegrand_jetField`: the energy density of
  two Sobolev functions is integrable.
* `TauCeti.PDE.UniformlyEllipticOn.memLp_energyIntegrand_zero_drift`: without drift, the energy
  density of uniformly elliptic coefficients with a bounded mass coefficient is bounded.
* `TauCeti.PDE.UniformlyEllipticOn.memLp_energyIntegrand_zero_zero`: the energy density of a
  uniformly elliptic principal part is essentially bounded.
* `TauCeti.PDE.integrable_value_mul_inner_gradient`: the density `u ⟪e, ∇w⟫` of a bounded
  lower-order term in divergence form is integrable, and
  `TauCeti.PDE.integral_value_sub_mul_inner_gradient`: its integral is linear in `u`.
* `TauCeti.PDE.energyFormH1_le_energyFormH1_of_mass_nonneg_ae`: an almost everywhere
  nonnegative mass coefficient increases the energy on the diagonal.
* `TauCeti.PDE.UniformlyEllipticOn.integrable_matrixBilinearForm_gradient`: the principal
  density `⟨a ∇u, ∇w⟩` of `u ∈ W^{1,p}(Ω)`, `w ∈ W^{1,q}(Ω)`, `p`, `q` Hölder conjugate, is
  integrable.
* `TauCeti.PDE.UniformlyEllipticOn.continuous_energyFormIntegral_jetField_left`: for
  `v ∈ W^{1,q}(Ω)` the drift- and mass-free form `u ↦ a(u, v)` is continuous on `W^{1,p}(Ω)`.
* `TauCeti.PDE.UniformlyEllipticOn.norm_energyFormH1_le`: boundedness of the energy form, with
  explicit constant `Λ + β + γ`.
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
* `TauCeti.PDE.UniformlyEllipticOn.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound`:
  the `H¹`-norm lower bound with constant `min (λ/2) (δ - β²/(2λ))`.
* `TauCeti.PDE.mul_norm_sq_le_of_gradient_sub_value_bound`: a Poincaré inequality turns a
  lower bound `A ‖∇u‖² - B ‖u‖² ≤ q` into `(A - BP²)/(P² + 1) · ‖u‖²_{H¹} ≤ q`.
* `TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_poincare`: the lower bound
  by `‖u‖²_{H¹}` obtained from a Poincaré inequality, and
  `TauCeti.PDE.energyFormH1_poincare_constant_pos`,
  the smallness condition `βP < λ` under which it is coercivity.
* `TauCeti.PDE.UniformlyEllipticOn.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift`: the
  lower bound `λ‖∇u‖²_{L²} ≤ a(u, u)` when the drift vanishes, and
  `TauCeti.PDE.UniformlyEllipticOn.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift`: the
  corresponding `H¹`-norm lower bound for any function satisfying a Poincaré inequality.
* `TauCeti.PDE.mul_norm_gradient_sq_le_energyFormH1_self`: `λ‖∇u‖² ≤ a(u, u)` if `b = 0` a.e., and
  `TauCeti.PDE.garding_energyFormH1_self_of_mass_lower_bound_with_parameter`: the Gårding bound
  `(λ - ε)‖∇u‖² + (δ - β²/(4ε))‖u‖² ≤ a(u, u)`, `ε > 0`, from a.e. bounds `λ‖ξ‖² ≤ ξ ⬝ a ξ`,
  `‖b‖ ≤ β`, `δ ≤ c` (`0 ≤ c` in the first); the uniformly elliptic versions follow.
* `TauCeti.PDE.abs_energyFormH1_sub_energyFormH1_le`: `|B(u, v) - B'(u, v)| ≤ (Λ + β + γ) ‖u‖ ‖v‖`
  when the coefficient differences are bounded by `Λ, β, γ`.
* `TauCeti.PDE.norm_energyFormH1L_le_of_bounds`: the bundled form's operator-norm bound, stated
  from almost-everywhere upper coefficient bounds without requiring lower ellipticity.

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
open scoped Distributions InnerProductSpace Matrix

/-! ### The jet field of a Sobolev function -/

section JetField

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- The **value-gradient jet field** `x ↦ (u x, ∇u x)` of a first-order Sobolev function.

This is the raw jet field that `TauCeti.PDE.energyFormIntegral` expects; the two components
are the `Lᵖ` classes `TauCeti.W1p.value` and `TauCeti.W1p.gradient`, so the jet field is only
determined almost everywhere on `Ω`, which is all an integrated energy form sees.

Its application theorem exposes the componentwise fact needed downstream. -/
def jetField (u : W1p mu Omega p) : E → ℝ × E := fun x => (W1p.value u x, W1p.gradient u x)

/-- The value-gradient jet field evaluated at a point. -/
@[simp]
theorem jetField_apply (u : W1p mu Omega p) (x : E) :
    jetField u x = (W1p.value u x, W1p.gradient u x) :=
  by
    unfold jetField
    rfl

open scoped Gradient in
/-- The jet of a test function, as an element of `W^{1,p}(Ω)`, is its value and gradient. -/
theorem jetField_ofTestFunctionₗ_ae [FiniteDimensional ℝ E] (φ : 𝓓(Omega, ℝ)) :
    ∀ᵐ x ∂mu.restrict Omega,
      jetField (W1p.ofTestFunctionₗ mu Omega p φ) x = (φ x, ∇ (φ : E → ℝ) x) := by
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) φ,
    gradientTestFunctionLp_apply_ae (mu := mu) p φ] with x h1 h2
  rw [jetField_apply, h1, W1p.gradient_ofTestFunctionₗ, h2]

private theorem jetField_zero_ae : jetField (0 : W1p mu Omega p) =ᵐ[mu.restrict Omega] 0 := by
  have hval : W1p.value (0 : W1p mu Omega p) = 0 := by
    rw [← W1p.valueL_apply]
    exact map_zero (W1p.valueL (mu := mu) (Omega := Omega) (p := p))
  have hgrad : W1p.gradient (0 : W1p mu Omega p) = 0 := by
    rw [← W1p.gradientL_apply]
    exact map_zero (W1p.gradientL (mu := mu) (Omega := Omega) (p := p))
  filter_upwards [Lp.coeFn_zero (E := ℝ) (p := p) (μ := mu.restrict Omega),
    Lp.coeFn_zero (E := E) (p := p) (μ := mu.restrict Omega)] with x hx hy
  rw [jetField_apply, hval, hgrad]
  exact Prod.ext hx hy

private theorem jetField_add_ae (u v : W1p mu Omega p) :
    jetField (u + v) =ᵐ[mu.restrict Omega] fun x => jetField u x + jetField v x := by
  filter_upwards [W1p.value_add_ae u v, W1p.gradient_add_ae u v] with x hx hy
  simp only [jetField_apply]
  exact Prod.ext hx hy

private theorem jetField_smul_ae (r : ℝ) (u : W1p mu Omega p) :
    jetField (r • u) =ᵐ[mu.restrict Omega] fun x => r • jetField u x := by
  filter_upwards [W1p.value_smul_ae r u, W1p.gradient_smul_ae r u] with x hx hy
  simp only [jetField_apply]
  exact Prod.ext hx hy

/-- The jet field of a Sobolev function belongs to `Lᵖ(Ω)`: both of its components do, by the
construction of `W^{1,p}(Ω)`. -/
theorem memLp_jetField (u : W1p mu Omega p) : MemLp (jetField u) p (mu.restrict Omega) :=
  MemLp.of_fst_snd ⟨Lp.memLp (W1p.value u), Lp.memLp (W1p.gradient u)⟩

end JetField

private theorem ae_mem_restrict {alpha : Type*} [TopologicalSpace alpha] [MeasurableSpace alpha]
    [OpensMeasurableSpace alpha] {mu : Measure alpha} {Omega : Opens alpha} :
    ∀ᵐ x ∂mu.restrict (Omega : Set alpha), x ∈ (Omega : Set alpha) :=
  ae_restrict_mem Omega.isOpen.measurableSet

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
  {lam Lam beta gamma P : ℝ}

/-- Measurable coefficients bounded almost everywhere on `Ω` define an essentially bounded field
of pointwise energy forms. Only the displayed upper bound on the principal part is needed;
ellipticity is not. -/
theorem memLp_energyIntegrand_of_ae_bounds
    (hLam : 0 ≤ Lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (ha_bound : ∀ᵐ x ∂mu.restrict Omega,
      ∀ eta xi : EuclideanSpace ℝ ι,
        |dotProduct eta (Matrix.mulVec (a x) xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma) :
    MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) := by
  refine memLp_top_of_bound (f := fun x => energyIntegrand (a x) (b x) (c x))
    (aestronglyMeasurable_energyIntegrand ha hb hc) (Lam + beta + gamma) ?_
  filter_upwards [ha_bound, hb_bound, hc_bound] with x hax hbx hcx
  exact opNorm_energyIntegrand_le_of_bounds hLam hax hbx hcx

/-- Bounded measurable coefficients define an essentially bounded field of pointwise energy
forms. Only the displayed upper bound on the principal part is needed; ellipticity is not. -/
theorem memLp_energyIntegrand_of_bounds
    (hLam : 0 ≤ Lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
      ∀ eta xi : EuclideanSpace ℝ ι,
        |dotProduct eta (Matrix.mulVec (a x) xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) :
    MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_ae_bounds hLam ha hb hc (ae_mem_restrict.mono ha_bound)
    (ae_mem_restrict.mono hb_bound) (ae_mem_restrict.mono hc_bound)

/-- An essentially bounded field of pointwise energy forms has an essentially bounded principal
part: almost everywhere on `Ω`, `|ηᵀ a(x) ξ| ≤ K ‖η‖ ‖ξ‖` for some `K ≥ 0`, whatever the drift
and the mass coefficient. -/
theorem exists_ae_abs_dotProduct_mulVec_le_of_memLp_energyIntegrand
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ x ∂mu.restrict Omega, ∀ eta xi : EuclideanSpace ℝ ι,
      |dotProduct eta (Matrix.mulVec (a x) xi)| ≤ K * ‖eta‖ * ‖xi‖ := by
  have hfin := eLpNormEssSup_le_eLpNorm_top.trans_lt hcoeff.eLpNorm_lt_top
  refine ⟨(eLpNormEssSup (fun x => energyIntegrand (a x) (b x) (c x)) (mu.restrict Omega)).toReal,
    ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (μ := mu.restrict Omega)
    (f := fun x => energyIntegrand (a x) (b x) (c x))] with x hx eta xi
  refine (abs_dotProduct_mulVec_le_norm_energyIntegrand (a x) (b x) (c x) eta xi).trans ?_
  gcongr
  simpa only [toReal_eNorm] using ENNReal.toReal_mono hfin.ne hx

/-- Bounded measurable principal coefficients and essentially bounded lower-order coefficients
define an essentially bounded field of pointwise energy forms. This is
`memLp_energyIntegrand_of_bounds` with the pointwise bounds on `b` and `c` replaced by
membership in `L^∞(Ω)`. -/
theorem memLp_energyIntegrand_of_memLp_top
    (hLam : 0 ≤ Lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
      ∀ eta xi : EuclideanSpace ℝ ι,
        |dotProduct eta (Matrix.mulVec (a x) xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega)) :
    MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) := by
  refine memLp_top_of_bound (f := fun x => energyIntegrand (a x) (b x) (c x))
    (aestronglyMeasurable_energyIntegrand ha hb.aestronglyMeasurable hc.aestronglyMeasurable)
    (Lam + lpNorm b ⊤ (mu.restrict Omega) + lpNorm c ⊤ (mu.restrict Omega)) ?_
  filter_upwards [ae_mem_restrict (mu := mu) (Omega := Omega), ae_le_lpNorm_exponent_top hb,
    ae_le_lpNorm_exponent_top hc] with x hx hbx hcx
  exact opNorm_energyIntegrand_le_of_bounds hLam (ha_bound x hx) hbx hcx

/-- Constant principal coefficients without drift or mass define an essentially bounded field of
pointwise energy forms. -/
theorem memLp_energyIntegrand_const_zero_zero (A : Matrix ι ι ℝ) :
    MemLp (fun x => energyIntegrand ((fun _ => A) x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict Omega) := by
  simpa using memLp_top_const (μ := mu.restrict Omega) (energyIntegrand A 0 0)

/-- Subtracting a constant from the mass coefficient preserves essential boundedness of the
pointwise energy forms. -/
theorem memLp_energyIntegrand_mass_sub_const
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (kappa : ℝ) :
    MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x - kappa)) ⊤ (mu.restrict Omega) := by
  let : NormedAddCommGroup
      ((ℝ × EuclideanSpace ℝ ι) →L[ℝ] (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ) := inferInstance
  have hconst :
      MemLp (fun _ : EuclideanSpace ℝ ι ↦ energyIntegrand (0 : Matrix ι ι ℝ) 0 kappa)
        ⊤ (mu.restrict Omega) :=
    memLp_top_const
      (E := (ℝ × EuclideanSpace ℝ ι) →L[ℝ] (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ)
      (μ := mu.restrict Omega) (energyIntegrand (0 : Matrix ι ι ℝ) 0 kappa)
  have hsub := hcoeff.sub hconst
  apply MemLp.ae_eq (hf_Lp := hsub)
  filter_upwards with x
  simp only [Pi.sub_apply]
  simpa only [sub_zero] using (energyIntegrand_sub (a x) 0 (b x) 0 (c x) kappa).symm

/-- Measurable coefficients whose matrix bilinear forms have norm at most `Λ` on `Ω` define an
essentially bounded field of drift- and mass-free energy integrands on `Ω`. -/
theorem memLp_energyIntegrand_zero_zero_of_norm_le (hLam : 0 ≤ Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hbd : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖matrixBilinearForm (a x)‖ ≤ Lam) :
    MemLp (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict Omega) :=
  memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) hLam ha
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x hx eta xi => by
      simpa [Real.norm_eq_abs] using
        (matrixBilinearForm (a x)).le_of_opNorm₂_le_of_le (hbd x hx) le_rfl le_rfl)
    (fun _ _ => by simp) (fun _ _ => by simp)

/-- A bounded coefficient field with continuously varying matrix bilinear forms has an essentially
bounded field of drift- and mass-free energy integrands on every open set. -/
theorem memLp_energyIntegrand_of_continuous (hLam : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (ha : Continuous fun x => matrixBilinearForm (a x)) (U : Opens (EuclideanSpace ℝ ι)) :
    MemLp (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict U) :=
  memLp_energyIntegrand_zero_zero_of_norm_le
    ((norm_nonneg (matrixBilinearForm (a 0))).trans (hLam 0))
    (continuous_of_continuous_matrixBilinearForm ha).aestronglyMeasurable fun x _ => hLam x

/-- Coefficient fields continuous on the compact closure of `Ω` define an essentially bounded field
of pointwise energy forms on `Ω`. No bound on the coefficients is assumed: compactness supplies
one. -/
theorem memLp_energyIntegrand_of_continuousOn
    (hΩ : IsCompact (closure (Omega : Set (EuclideanSpace ℝ ι))))
    (ha : ContinuousOn a (closure Omega)) (hb : ContinuousOn b (closure Omega))
    (hc : ContinuousOn c (closure Omega)) :
    MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) :=
  -- The codomain is named explicitly: elaboration does not infer it by unification with the goal.
  ContinuousOn.memLp_top_restrict_of_subset_isCompact
    (E := (ℝ × EuclideanSpace ℝ ι) →L[ℝ] (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ)
    (ContinuousOn.energyIntegrand ha hb hc) hΩ Omega.isOpen.measurableSet subset_closure

/-- Coefficient fields continuous on `Ω` and bounded there, `‖a‖ ≤ Λ`, `‖b‖ ≤ β` and `‖c‖ ≤ γ`,
define an essentially bounded field of pointwise energy forms on `Ω`. Unlike
`memLp_energyIntegrand_of_continuousOn`, nothing is asked of the coefficients near the boundary
of `Ω`. -/
theorem memLp_energyIntegrand_of_continuousOn_of_norm_le
    (ha : ContinuousOn a Omega) (hb : ContinuousOn b Omega) (hc : ContinuousOn c Omega)
    (hLam : ∀ x ∈ Omega, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (hbeta : ∀ x ∈ Omega, ‖b x‖ ≤ beta) (hgamma : ∀ x ∈ Omega, ‖c x‖ ≤ gamma) :
    MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_bounds (Lam := max Lam 0) (le_max_right _ _)
    -- `Matrix ι ι ℝ` has the product topology, hidden from instance search; name the codomain.
    (ContinuousOn.aestronglyMeasurable (β := ι → ι → ℝ) ha Omega.isOpen.measurableSet)
    (hb.aestronglyMeasurable Omega.isOpen.measurableSet)
    (hc.aestronglyMeasurable Omega.isOpen.measurableSet)
    (fun x hx eta xi => by
      simpa [Real.norm_eq_abs] using (matrixBilinearForm (a x)).le_of_opNorm₂_le_of_le
        ((hLam x hx).trans (le_max_left _ _)) le_rfl le_rfl)
    hbeta hgamma

/-- A matrix field with continuous entries bounded by `M` on `Ω`, as a principal coefficient
alone, has an essentially bounded field of pointwise energy forms on `Ω`. -/
theorem memLp_energyIntegrand_of_abs_apply_le
    (ha : ∀ i j, ContinuousOn (fun x ↦ a x i j) Omega) {M : ℝ}
    (haM : ∀ i j, ∀ x ∈ Omega, |a x i j| ≤ M) :
    MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_continuousOn_of_norm_le (b := 0) (c := 0)
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ha i j)
    continuousOn_const continuousOn_const (Lam := ∑ _i : ι, ∑ _j : ι, M)
    (fun x hx ↦ (norm_matrixBilinearForm_le_sum_abs (a x)).trans
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ haM i j x hx))
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)

variable [mu.IsAddHaarMeasure]

/-- The continuous linear inclusion that forgets the `W^{1,2}` weak-derivative constraint and
views a Sobolev function as its square-integrable value-gradient jet. -/
def jetLpL : W1p mu Omega 2 →L[ℝ] Lp (ℝ × EuclideanSpace ℝ ι) 2 (mu.restrict Omega) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ ι)).toContinuousLinearMap.compLpL
      2 (mu.restrict Omega)).comp
    (w1pSubmodule mu Omega 2).toSubmodule.subtypeL

/-- The `L²` jet inclusion agrees almost everywhere with `jetField`. -/
theorem jetLpL_apply_ae (u : W1p mu Omega 2) : jetLpL u =ᵐ[mu.restrict Omega] jetField u := by
  filter_upwards [
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ ι)).toContinuousLinearMap.coeFn_compLpL (u : Sobolev1JetLp mu Omega 2),
    W1p.value_apply_ae u, W1p.gradient_apply_ae u] with x hjet hvalue hgradient
  rw [jetField_apply]
  -- `jetLpL` is the ambient jet inclusion followed by the `Lᵖ` action of the product
  -- identification; name that equation so the pointwise `compLpL` lemma applies.
  have hcomp : jetLpL u =
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ ι)).toContinuousLinearMap.compLpL 2 (mu.restrict Omega))
        (u : Sobolev1JetLp mu Omega 2) := (rfl)
  rw [hcomp, hjet]
  simpa only [WithLp.prodContinuousLinearEquiv_apply] using Prod.ext hvalue.symm hgradient.symm

/-- The squared gradient component of the Sobolev jet field is integrable. -/
theorem integrable_norm_jetField_snd_sq (u : W1p mu Omega 2) :
    Integrable (fun x => ‖(jetField u x).2‖ ^ 2) (mu.restrict Omega) := by
  simpa only [jetField_apply] using (Lp.memLp (W1p.gradient u)).norm.integrable_sq

/-- The squared value component of the Sobolev jet field is integrable. -/
theorem integrable_jetField_fst_sq (u : W1p mu Omega 2) :
    Integrable (fun x => (jetField u x).1 ^ 2) (mu.restrict Omega) := by
  simpa only [jetField_apply] using (Lp.memLp (W1p.value u)).integrable_sq

/-- The integral of the squared gradient component of a Sobolev jet is the squared `L²`
gradient norm. -/
theorem integral_norm_jetField_snd_sq_eq_norm_gradient_sq (u : W1p mu Omega 2) :
    ∫ x in Omega, ‖(jetField u x).2‖ ^ 2 ∂mu = ‖W1p.gradient u‖ ^ 2 := by
  simpa only [jetField_apply] using W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u

/-- The integral of the squared value component of a Sobolev jet is the squared `L²` value norm. -/
theorem integral_jetField_fst_sq_eq_norm_value_sq (u : W1p mu Omega 2) :
    ∫ x in Omega, (jetField u x).1 ^ 2 ∂mu = ‖W1p.value u‖ ^ 2 := by
  simpa only [jetField_apply] using W1p.integral_value_sq_eq_norm_value_sq u

/-- The `L²` norm of the jet field of a Sobolev function is at most its `W^{1,2}` norm: the jet
fibre `ℝ × EuclideanSpace ℝ ι` of the energy integrand carries the product sup norm, which is
dominated by the Hilbert graph norm of `W^{1,2}(Ω)`. -/
theorem integral_norm_jetField_sq_le (u : W1p mu Omega 2) :
    ∫ x in Omega, ‖jetField u x‖ ^ 2 ∂mu ≤ ‖u‖ ^ 2 := by
  have hgrad := integrable_norm_jetField_snd_sq u
  have hval := integrable_jetField_fst_sq u
  have hjet : Integrable (fun x => ‖jetField u x‖ ^ 2) (mu.restrict Omega) :=
    (memLp_two_iff_integrable_sq_norm (memLp_jetField u).aestronglyMeasurable).1
      (memLp_jetField u)
  have hpoint : ∀ x, ‖jetField u x‖ ^ 2
      ≤ (jetField u x).1 ^ 2 + ‖(jetField u x).2‖ ^ 2 := fun x => by
    rw [Prod.norm_def, ← sq_abs (jetField u x).1, ← Real.norm_eq_abs]
    rcases le_total ‖(jetField u x).1‖ ‖(jetField u x).2‖ with hle | hle
    · rw [max_eq_right hle]
      nlinarith [sq_nonneg ‖(jetField u x).1‖]
    · rw [max_eq_left hle]
      nlinarith [sq_nonneg ‖(jetField u x).2‖]
  calc ∫ x in Omega, ‖jetField u x‖ ^ 2 ∂mu
      ≤ ∫ x in Omega, ((jetField u x).1 ^ 2 + ‖(jetField u x).2‖ ^ 2) ∂mu :=
        integral_mono hjet (hval.add hgrad) hpoint
    _ = ‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2 := by
        rw [integral_add hval hgrad, integral_jetField_fst_sq_eq_norm_value_sq,
          integral_norm_jetField_snd_sq_eq_norm_gradient_sq]
    _ = ‖u‖ ^ 2 := (W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u).symm

/-- **Cauchy--Schwarz for jet fields.** The integral of the product of the jet norms of two Sobolev
functions is at most the product of their `W^{1,2}` norms. This is the estimate that turns the
pointwise operator-norm bound on the energy integrand into boundedness of the energy form. -/
theorem integral_norm_jetField_mul_le (u v : W1p mu Omega 2) :
    ∫ x in Omega, ‖jetField u x‖ * ‖jetField v x‖ ∂mu ≤ ‖u‖ * ‖v‖ := by
  have hholder : ∫ x in Omega, ‖jetField u x‖ * ‖jetField v x‖ ∂mu
      ≤ √(∫ x in Omega, ‖jetField u x‖ ^ 2 ∂mu) *
        √(∫ x in Omega, ‖jetField v x‖ ^ 2 ∂mu) := by
    have hu : MemLp (jetField u) (ENNReal.ofReal (2 : ℝ)) (mu.restrict Omega) := by
      simpa using memLp_jetField u
    have hv : MemLp (jetField v) (ENNReal.ofReal (2 : ℝ)) (mu.restrict Omega) := by
      simpa using memLp_jetField v
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
      (integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hu hv)
  refine hholder.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (norm_nonneg u))
  · exact Real.sqrt_le_iff.mpr ⟨norm_nonneg u, integral_norm_jetField_sq_le u⟩
  · exact Real.sqrt_le_iff.mpr ⟨norm_nonneg v, integral_norm_jetField_sq_le v⟩

/-! ### The energy form on `H¹(Ω)` -/

/-- The **divergence-form energy form on `H¹(Ω) = W^{1,2}(Ω)`**,

`a(u, v) = ∫_Ω aⁱʲ ∂ⱼu ∂ᵢv + bⁱ ∂ᵢu v + c u v`,

obtained by integrating the pointwise jet form `TauCeti.PDE.energyIntegrand` against the jet fields
of two Sobolev functions. The coefficients stay separate, explicit data: no boundedness, ellipticity
or measurability is assumed here, and each estimate below names the hypotheses it needs. -/
def energyFormH1 (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (u v : W1p mu Omega 2) : ℝ :=
  energyFormIntegral (mu.restrict Omega) a b c (jetField u) (jetField v)

/-- The energy form on `H¹(Ω)` is the integral of the pointwise energy density over `Ω`. -/
theorem energyFormH1_def (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (u v : W1p mu Omega 2) :
    energyFormH1 a b c u v =
      ∫ x in Omega, energyIntegrand (a x) (b x) (c x) (jetField u x) (jetField v x) ∂mu :=
  energyFormIntegral_def _ _ _ _ _ _

/-- The energy form on `H¹(Ω)` only sees the coefficients almost everywhere on `Ω`. -/
theorem energyFormH1_congr_ae {a a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b b' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c c' : EuclideanSpace ℝ ι → ℝ}
    (ha : a =ᵐ[mu.restrict Omega] a') (hb : b =ᵐ[mu.restrict Omega] b')
    (hc : c =ᵐ[mu.restrict Omega] c') (u v : W1p mu Omega 2) :
    energyFormH1 a b c u v = energyFormH1 a' b' c' u v :=
  energyFormIntegral_congr_ae _ _ _ _ _ _ ha hb hc .rfl .rfl

/-- The energy form `a(u, v)` only sees the principal coefficients where `∇u` does not vanish: it
is unchanged when `a` is replaced by a field agreeing with it on a set `s` outside of which `∇u = 0`
almost everywhere on `Ω`, keeping the lower-order coefficients `b, c`. -/
theorem energyFormH1_eq_of_eqOn_of_ae_gradient_eq_zero {a a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {s : Set (EuclideanSpace ℝ ι)} (ha : Set.EqOn a a' s)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ) {u : W1p mu Omega 2}
    (hu : ∀ᵐ x ∂mu.restrict Omega, x ∉ s → W1p.gradient u x = 0) (v : W1p mu Omega 2) :
    energyFormH1 a b c u v = energyFormH1 a' b c u v := by
  rw [energyFormH1_def, energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards [hu] with x hx
  by_cases hxs : x ∈ s
  · rw [ha hxs]
  · simp [hx hxs]

/-- The energy form `a(u, v)` only sees its second argument through its jet where the coefficients
do not all vanish: if `a, b, c` all vanish on `Ω \ s`, it is unchanged when `v` is replaced by a
function `w` with the same jet almost everywhere on `s ∩ Ω`. -/
theorem energyFormH1_eq_of_ae_jetField_eq {s : Set (EuclideanSpace ℝ ι)}
    (hs : ∀ x ∈ Omega, x ∉ s → a x = 0 ∧ b x = 0 ∧ c x = 0) {u v w : W1p mu Omega 2}
    (h : ∀ᵐ x ∂mu.restrict Omega, x ∈ s → jetField v x = jetField w x) :
    energyFormH1 a b c u v = energyFormH1 a b c u w := by
  rw [energyFormH1_def, energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards [h, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
  by_cases hxs : x ∈ s
  · rw [hx hxs]
  · obtain ⟨ha, hb, hc⟩ := hs x hxΩ hxs
    simp [ha, hb, hc]

/-- The energy form on `H¹(Ω)` is homogeneous in the coefficient triple `(a, b, c)`. -/
theorem energyFormH1_smul_coefficients (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ) (r : ℝ)
    (u v : W1p mu Omega 2) :
    energyFormH1 (r • a) (r • b) (r • c) u v = r * energyFormH1 a b c u v :=
  energyFormIntegral_smul _ _ _ _ _ _ r

/-- **Measurability of the energy form in a parameter.** If the coefficients of a divergence-form
operator depend on a parameter `t` and are jointly a.e. strongly measurable in `(t, x)`, then for
fixed `u, v ∈ H¹(Ω)` the energy form `t ↦ a_t(u, v)` is a.e. strongly measurable in `t`. -/
theorem aestronglyMeasurable_energyFormH1 {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {a : α → EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : α → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : α → EuclideanSpace ℝ ι → ℝ}
    (ha : AEStronglyMeasurable (Function.uncurry a) (ν.prod (mu.restrict Omega)))
    (hb : AEStronglyMeasurable (Function.uncurry b) (ν.prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c) (ν.prod (mu.restrict Omega)))
    (u v : W1p mu Omega 2) :
    AEStronglyMeasurable (fun t => energyFormH1 (a t) (b t) (c t) u v) ν := by
  simp only [energyFormH1_def]
  exact (aestronglyMeasurable_energyIntegrand_apply₂ ha hb hc
    (memLp_jetField u).aestronglyMeasurable.comp_snd
    (memLp_jetField v).aestronglyMeasurable.comp_snd).integral_prod_right'

/-- Essential boundedness of the drift- and mass-free energy densities is preserved by
translations that map the domain onto itself. -/
theorem memLp_energyIntegrand_comp_add_right {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (h : EuclideanSpace ℝ ι) (hOmega : (Omega : Set _) = (· + h) ⁻¹' Omega) :
    MemLp (fun x => energyIntegrand (a (x + h)) 0 0) ⊤ (mu.restrict Omega) := by
  let : NormedAddCommGroup
      ((ℝ × EuclideanSpace ℝ ι) →L[ℝ] (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ) := inferInstance
  have hres : MeasurePreserving (· + h) (mu.restrict Omega) (mu.restrict Omega) :=
    by simpa only [← hOmega] using
      (measurePreserving_add_right mu h).restrict_preimage Omega.isOpen.measurableSet
  exact hcoeff.comp_measurePreserving hres

/-- **The drift- and mass-free energy form.** With no drift or mass term, the energy form on
`H¹(Ω)` is the integral of `⟨a ∇u, ∇v⟩` over `Ω`. This is the shape the difference-quotient
arguments of elliptic regularity work with. -/
theorem energyFormH1_zero_zero_eq_setIntegral (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u v : W1p mu Omega 2) :
    energyFormH1 a 0 0 u v
      = ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu := by
  rw [energyFormH1_def]
  simp

/-- The constant-coefficient energy form of `w ∈ H¹(Ω)` against a test function `ψ` is
`∑ⱼ ∫ (∂_{cⱼ} ψ) ∂ⱼw`, where `cⱼ = Aᵀ j` is the `j`-th column of `A`. -/
theorem energyFormH1_ofTestFunctionₗ_eq_sum {A : Matrix ι ι ℝ} (w : W1p mu Omega 2)
    (ψ : 𝓓(Omega, ℝ)) :
    energyFormH1 (fun _ => A) 0 0 w (W1p.ofTestFunctionₗ mu Omega 2 ψ) =
      ∑ j, ∫ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x (WithLp.toLp 2 (Aᵀ j)) •
        innerSL ℝ (W1p.gradient w x) (EuclideanSpace.basisFun ι ℝ j) ∂mu := by
  set b := EuclideanSpace.basisFun ι ℝ
  have hloc : ∀ j, LocallyIntegrableOn (fun x => innerSL ℝ (W1p.gradient w x) (b j)) Omega mu :=
    fun j => ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc ∫ x in Omega, matrixBilinearForm A
        (W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ) x) (W1p.gradient w x) ∂mu
      = ∫ x in Omega, ∑ j, lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x (WithLp.toLp 2 (Aᵀ j)) •
          innerSL ℝ (W1p.gradient w x) (b j) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 ψ] with x hx
        -- Pointwise, `⟨η, A ξ⟩ = ∑ⱼ ⟨η, cⱼ⟩ ξⱼ`.
        rw [W1p.gradient_ofTestFunctionₗ, hx, matrixBilinearForm_eq_sum_inner_transpose]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_eq_mul, (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
          inner_gradient_left, innerSL_apply_apply]
    _ = ∑ j, ∫ x in Omega, lineDeriv ℝ (ψ : EuclideanSpace ℝ ι → ℝ) x (WithLp.toLp 2 (Aᵀ j)) •
          innerSL ℝ (W1p.gradient w x) (b j) ∂mu :=
        integral_finsetSum _ fun j _ =>
          (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc j) ψ
            (WithLp.toLp 2 (Aᵀ j))).restrict
    _ = _ := Finset.sum_congr rfl fun j _ =>
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ψ (WithLp.toLp 2 (Aᵀ j))

open scoped Gradient in
/-- An equation tested against `H¹₀(Ω)`, `B(u, φ) = ∫_Ω f φ - ∫_Ω ⟨F, ∇φ⟩`, holds in particular
for test functions, where it reads `B(u, φ) = ∫_Ω ⟨-F, ∇φ⟩ + ∫_Ω f φ`. This converts the
`f + div F` convention of weak solutions tested against `H¹₀(Ω)` to the `f - div G` convention,
with `G = -F`, of equations tested against test functions. -/
theorem energyFormH1_ofTestFunctionₗ_eq_of_forall_w1p0 {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f : EuclideanSpace ℝ ι → ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
    (hu : ∀ φ : W1p0 mu Omega 2, energyFormH1 a b c u (φ : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (φ : W1p mu Omega 2) x ∂mu -
        ∫ x in Omega, ⟪F x, W1p.gradient (φ : W1p mu Omega 2) x⟫_ℝ ∂mu) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      (∫ x in Omega, ⟪(-F) x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) +
        ∫ x in Omega, f x * φ x ∂mu := by
  refine (hu ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans ?_
  have h₁ : ∫ x in Omega, f x * W1p.value (W1p.ofTestFunctionₗ mu Omega 2 φ) x ∂mu =
      ∫ x in Omega, f x * φ x ∂mu :=
    integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (p := 2) φ).mono fun x hx => by
      simp only [hx])
  have h₂ : ∫ x in Omega, ⟪F x, W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) x⟫_ℝ ∂mu =
      ∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact integral_congr_ae ((gradientTestFunctionLp_apply_ae 2 φ).mono fun x hx => by
      simp only [hx])
  dsimp only
  rw [h₁, h₂]
  simp only [Pi.neg_apply, inner_neg_left, integral_neg]
  ring

/-- The Sobolev energy form vanishes at zero in its left argument. -/
@[simp]
theorem energyFormH1_zero_left (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (v : W1p mu Omega 2) : energyFormH1 a b c 0 v = 0 := by
  calc
    energyFormH1 a b c 0 v =
        energyFormIntegral (mu.restrict Omega) a b c 0 (jetField v) :=
      energyFormIntegral_congr_ae (mu.restrict Omega) a b c (jetField 0) (jetField v)
        .rfl .rfl .rfl jetField_zero_ae .rfl
    _ = 0 := energyFormIntegral_zero_left _ _ _ _ _

/-- The Sobolev energy form vanishes at zero in its right argument. -/
@[simp]
theorem energyFormH1_zero_right (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (u : W1p mu Omega 2) : energyFormH1 a b c u 0 = 0 := by
  calc
    energyFormH1 a b c u 0 =
        energyFormIntegral (mu.restrict Omega) a b c (jetField u) 0 :=
      energyFormIntegral_congr_ae (mu.restrict Omega) a b c (jetField u) (jetField 0)
        .rfl .rfl .rfl .rfl jetField_zero_ae
    _ = 0 := energyFormIntegral_zero_right _ _ _ _ _

/-- Homogeneity of the Sobolev energy form in its left argument. -/
@[simp]
theorem energyFormH1_smul_left (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (r : ℝ) (u v : W1p mu Omega 2) :
    energyFormH1 a b c (r • u) v = r * energyFormH1 a b c u v := by
  calc
    energyFormH1 a b c (r • u) v =
        energyFormIntegral (mu.restrict Omega) a b c (fun x => r • jetField u x) (jetField v) :=
      energyFormIntegral_congr_ae (mu.restrict Omega) a b c (jetField (r • u)) (jetField v)
        .rfl .rfl .rfl (jetField_smul_ae r u) .rfl
    _ = r * energyFormH1 a b c u v := energyFormIntegral_smul_left _ _ _ _ _ _ r

/-- The Sobolev energy form changes sign under negation of its left argument. -/
@[simp]
theorem energyFormH1_neg_left (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (u v : W1p mu Omega 2) : energyFormH1 a b c (-u) v = -energyFormH1 a b c u v := by
  rw [← neg_one_smul ℝ u, energyFormH1_smul_left, neg_one_mul]

/-- **Functions with vanishing gradient have no energy.** With no mass term, the left argument
enters the energy form only through its gradient, so `a(u, v) = 0` for every `v` once `∇u = 0`:
for instance when `u` is constant on each connected component of `Ω`. -/
theorem energyFormH1_eq_zero_of_gradient_eq_zero (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {u : W1p mu Omega 2}
    (hu : W1p.gradient u = 0) (v : W1p mu Omega 2) : energyFormH1 a b 0 u v = 0 := by
  have hu' : ⇑(W1p.gradient u) =ᵐ[mu.restrict Omega] 0 := by
    rw [hu]
    exact Lp.coeFn_zero _ _ _
  rw [energyFormH1_def]
  refine (integral_congr_ae ?_).trans (integral_zero _ ℝ)
  filter_upwards [hu'] with x hx
  simp [hx]

/-- **Shifting by a constant.** On a domain of finite measure, an energy form with no mass term
does not see constants: `a(u + δ, v) = a(u, v)` for every constant `δ`, since adding a constant
does not change the gradient, and the gradient is the only part of the left argument that the
principal and drift terms involve. -/
@[simp]
theorem energyFormH1_add_const_left [IsFiniteMeasure (mu.restrict Omega)]
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (u v : W1p mu Omega 2) (δ : ℝ) :
    energyFormH1 a b 0 (u + W1p.const δ) v = energyFormH1 a b 0 u v := by
  simp [energyFormH1_def, driftForm_apply, massForm_apply]

/-- **Constants are invisible to the form `∫_Ω ⟨a ∇u, ∇v⟩`.** On a domain of finite measure, the
energy form with no drift and no mass vanishes when its right argument is a constant, since that
argument enters only through its gradient. This is what makes the Neumann problem for
`-∂ᵢ(aⁱʲ ∂ⱼu)` require the compatibility condition that the datum vanishes on constants. -/
@[simp]
theorem energyFormH1_const_right [IsFiniteMeasure (mu.restrict Omega)]
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (u : W1p mu Omega 2) (δ : ℝ) :
    energyFormH1 a 0 0 u (W1p.const δ) = 0 := by
  rw [energyFormH1_zero_zero_eq_setIntegral, W1p.gradient_const]
  refine (integral_congr_ae ?_).trans (integral_zero _ ℝ)
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)] with x hx
  rw [hx, Pi.zero_apply, map_zero, zero_apply]

/-- Homogeneity of the Sobolev energy form in its right argument. -/
@[simp]
theorem energyFormH1_smul_right (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (r : ℝ) (u v : W1p mu Omega 2) :
    energyFormH1 a b c u (r • v) = r * energyFormH1 a b c u v := by
  calc
    energyFormH1 a b c u (r • v) =
        energyFormIntegral (mu.restrict Omega) a b c (jetField u) (fun x => r • jetField v x) :=
      energyFormIntegral_congr_ae (mu.restrict Omega) a b c (jetField u) (jetField (r • v))
        .rfl .rfl .rfl .rfl (jetField_smul_ae r v)
    _ = r * energyFormH1 a b c u v := energyFormIntegral_smul_right _ _ _ _ _ _ r

/-- **Symmetry of the energy form on `H¹(Ω)`.** With no drift and an almost everywhere symmetric
principal coefficient the divergence-form energy form is symmetric, which is what makes the
associated eigenvalue problem a self-adjoint one. The mass coefficient is unrestricted: it
enters the form through the symmetric term `c u v`. -/
theorem energyFormH1_comm_of_isSymm_ae
    (ha : ∀ᵐ x ∂mu.restrict (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    (u v : W1p mu Omega 2) :
    energyFormH1 a 0 c u v = energyFormH1 a 0 c v u :=
  energyFormIntegral_zero_drift_comm_of_isSymm_ae ha

/-- **The energy form of the transposed field.** With no drift, `aᵀ(u, v) = a(v, u)` on `H¹(Ω)`
for any `c`: `z` solves `-∂ⱼ(aⁱʲ ∂ᵢz) + c z = g` weakly iff `a(v, z) = ∫_Ω g v` for all `v`. -/
theorem energyFormH1_zero_drift_transpose_apply (u v : W1p mu Omega 2) :
    energyFormH1 (fun x => (a x)ᵀ) 0 c u v = energyFormH1 a 0 c v u :=
  energyFormIntegral_zero_drift_transpose_apply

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

/-- Shortcut seminormed group instance on `W^{1,2}(Ω)` to aid instance search for continuous
bilinear forms. -/
noncomputable local instance instSeminormedAddCommGroupW1p :
    SeminormedAddCommGroup (W1p mu Omega 2) := inferInstance

/-- Shortcut normed space instance on `W^{1,2}(Ω)` to aid instance search for continuous
bilinear forms. -/
noncomputable local instance instNormedSpaceW1p :
    NormedSpace ℝ (W1p mu Omega 2) := inferInstance

/-- The energy density of two Sobolev functions is integrable whenever its pointwise bilinear
coefficient field is essentially bounded. -/
theorem integrable_energyIntegrand_jetField
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u v : W1p mu Omega 2) :
    Integrable (fun x => energyIntegrand (a x) (b x) (c x) (jetField u x) (jetField v x))
      (mu.restrict Omega) := by
  refine (hcoeff.integrable_bilinear_apply (Lp.memLp (jetLpL u)) (Lp.memLp (jetLpL v))).congr ?_
  filter_upwards [jetLpL_apply_ae u, jetLpL_apply_ae v] with x hu hv
  rw [hu, hv]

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

/-- Adding an essentially bounded function `c'` to the mass coefficient adds the weighted `L²`
pairing `∫_Ω c' u v` to the Sobolev energy form. No boundary or coercivity assumption is needed. -/
theorem energyFormH1_mass_add
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    {c' : EuclideanSpace ℝ ι → ℝ} (hc' : MemLp c' ⊤ (mu.restrict Omega)) (u v : W1p mu Omega 2) :
    energyFormH1 a b (fun x ↦ c x + c' x) u v =
      energyFormH1 a b c u v + ∫ x in Omega, c' x * W1p.value u x * W1p.value v x ∂mu := by
  have hcu : MemLp (fun x ↦ c' x * W1p.value u x) 2 (mu.restrict Omega) := hc'.fun_mul (Lp.memLp _)
  have hmass : Integrable (fun x ↦ c' x * W1p.value u x * W1p.value v x) (mu.restrict Omega) :=
    hcu.integrable_mul (Lp.memLp (W1p.value v))
  rw [energyFormH1_def, energyFormH1_def, ← integral_add
    (integrable_energyIntegrand_jetField hcoeff u v) hmass]
  apply integral_congr_ae
  filter_upwards with x
  simp only [energyIntegrand_apply, massForm_apply, jetField_apply]
  ring

/-- For a bounded measurable vector field `e`, the density `u ⟪e, ∇w⟫` of the lower-order
divergence-form term `∫ u ⟪e, ∇w⟫` is integrable for `u, w ∈ H¹(Ω)`. -/
theorem integrable_value_mul_inner_gradient {e : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {sigma : ℝ} (he : AEStronglyMeasurable e (mu.restrict Omega))
    (he_bound : ∀ x ∈ Omega, ‖e x‖ ≤ sigma) (u w : W1p mu Omega 2) :
    Integrable (fun x ↦ W1p.value u x * ⟪e x, W1p.gradient w x⟫_ℝ) (mu.restrict Omega) := by
  refine Integrable.mono' (((Lp.memLp (W1p.gradient w)).norm.integrable_mul
    (Lp.memLp (W1p.value u)).norm).const_mul sigma)
    ((Lp.aestronglyMeasurable _).mul (he.inner (Lp.aestronglyMeasurable _))) ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  calc |W1p.value u x| * |⟪e x, W1p.gradient w x⟫_ℝ|
      ≤ |W1p.value u x| * (sigma * ‖W1p.gradient w x‖) :=
        mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (he_bound x hx) (norm_nonneg _))) (abs_nonneg _)
    _ = sigma * (‖W1p.gradient w x‖ * ‖W1p.value u x‖) := by rw [Real.norm_eq_abs]; ring

/-- For a bounded measurable vector field `e`, the divergence-form lower-order term is linear in
the function: `∫ (u - v) ⟪e, ∇w⟫ = ∫ u ⟪e, ∇w⟫ - ∫ v ⟪e, ∇w⟫` for `u, v, w ∈ H¹(Ω)`. -/
theorem integral_value_sub_mul_inner_gradient {e : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {sigma : ℝ} (he : AEStronglyMeasurable e (mu.restrict Omega))
    (he_bound : ∀ x ∈ Omega, ‖e x‖ ≤ sigma) (u v w : W1p mu Omega 2) :
    ∫ x in Omega, W1p.value (u - v) x * ⟪e x, W1p.gradient w x⟫_ℝ ∂mu =
      (∫ x in Omega, W1p.value u x * ⟪e x, W1p.gradient w x⟫_ℝ ∂mu) -
        ∫ x in Omega, W1p.value v x * ⟪e x, W1p.gradient w x⟫_ℝ ∂mu := by
  rw [← integral_sub (integrable_value_mul_inner_gradient he he_bound u w)
    (integrable_value_mul_inner_gradient he he_bound v w)]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_sub_ae u v] with x hx
  rw [hx, Pi.sub_apply, sub_mul]

/-- Subtracting a constant from the mass coefficient subtracts the corresponding `L²` mass pairing
from the Sobolev energy form. No boundary or coercivity assumption is needed. -/
theorem energyFormH1_mass_sub_const
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (kappa : ℝ) (u v : W1p mu Omega 2) :
    energyFormH1 a b (fun x ↦ c x - kappa) u v =
      energyFormH1 a b c u v - kappa * ⟪W1p.value u, W1p.value v⟫_ℝ := by
  simp only [sub_eq_add_neg]
  rw [energyFormH1_mass_add hcoeff (memLp_top_const (-kappa)) u v,
    W1p.inner_value_eq_setIntegral, ← integral_const_mul]
  simp only [neg_mul, integral_neg, mul_assoc]

/-- **A nonnegative mass coefficient increases the energy on the diagonal**: if `c ≥ 0` almost
everywhere on `Ω`, then `B_{a,b,0}(u, u) ≤ B_{a,b,c}(u, u)` for every `u ∈ H¹(Ω)`, the difference
being the weighted mass `∫_Ω c u²`. -/
theorem energyFormH1_le_energyFormH1_of_mass_nonneg_ae
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (u : W1p mu Omega 2) :
    energyFormH1 a b 0 u u ≤ energyFormH1 a b c u u := by
  have hmass := energyFormH1_mass_add hcoeff hc.neg u u
  rw [show (fun x ↦ c x + (-c) x) = 0 from funext fun x ↦ add_neg_cancel (c x)] at hmass
  have hint : 0 ≤ ∫ x in Omega, c x * W1p.value u x * W1p.value u x ∂mu :=
    integral_nonneg_of_ae <| hc_nonneg.mono fun x hx ↦ by
      simpa only [Pi.zero_apply, mul_assoc] using mul_nonneg hx (mul_self_nonneg (W1p.value u x))
  simp only [Pi.neg_apply, neg_mul, integral_neg] at hmass
  linarith

/-- The energy form on `H¹(Ω)` as a continuous bilinear form, obtained by restricting the
existing variable-coefficient `L²` energy form along the continuous Sobolev jet inclusion. -/
def energyFormH1L
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    W1p mu Omega 2 →L[ℝ] W1p mu Omega 2 →L[ℝ] ℝ :=
  (energyFormLpVariable (mu.restrict Omega) a b c hcoeff).bilinearComp jetLpL jetLpL

/-- The bundled Sobolev energy form evaluates to `energyFormH1`. -/
@[simp]
theorem energyFormH1L_apply
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u v : W1p mu Omega 2) :
    energyFormH1L hcoeff u v = energyFormH1 a b c u v := by
  rw [energyFormH1L, ContinuousLinearMap.bilinearComp_apply, energyFormLpVariable_apply,
    energyFormH1_def]
  apply integral_congr_ae
  filter_upwards [jetLpL_apply_ae u, jetLpL_apply_ae v] with x hu hv
  rw [hu, hv]

/-- The Sobolev energy form is bounded by the norm of its bundled continuous bilinear form:
`|B(u, v)| ≤ ‖B‖ ‖u‖ ‖v‖` on `H¹(Ω)`. -/
theorem abs_energyFormH1_le_norm_energyFormH1L_mul
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u v : W1p mu Omega 2) :
    |energyFormH1 a b c u v| ≤ ‖energyFormH1L hcoeff‖ * ‖u‖ * ‖v‖ := by
  rw [← energyFormH1L_apply hcoeff, ← Real.norm_eq_abs]
  exact (energyFormH1L hcoeff).le_opNorm₂ u v

/-- Additivity of the Sobolev energy form in its left argument. -/
theorem energyFormH1_add_left
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u v w : W1p mu Omega 2) :
    energyFormH1 a b c (u + w) v = energyFormH1 a b c u v + energyFormH1 a b c w v := by
  rw [← energyFormH1L_apply hcoeff]
  simp only [map_add, add_apply, energyFormH1L_apply]

/-- Subtractivity of the Sobolev energy form in its left argument. -/
theorem energyFormH1_sub_left
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u v w : W1p mu Omega 2) :
    energyFormH1 a b c (u - w) v = energyFormH1 a b c u v - energyFormH1 a b c w v := by
  rw [← energyFormH1L_apply hcoeff]
  simp only [map_sub, sub_apply, energyFormH1L_apply]

/-- Additivity of the Sobolev energy form in its right argument. -/
theorem energyFormH1_add_right
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u v w : W1p mu Omega 2) :
    energyFormH1 a b c u (v + w) = energyFormH1 a b c u v + energyFormH1 a b c u w := by
  rw [← energyFormH1L_apply hcoeff, map_add]
  simp only [energyFormH1L_apply]

/-- Subtractivity of the Sobolev energy form in its right argument. -/
theorem energyFormH1_sub_right
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u v w : W1p mu Omega 2) :
    energyFormH1 a b c u (v - w) = energyFormH1 a b c u v - energyFormH1 a b c u w := by
  rw [← energyFormH1L_apply hcoeff, map_sub]
  simp only [energyFormH1L_apply]

/-- **Subtractivity of the Sobolev energy form in its coefficients.** For two essentially bounded
coefficient fields, the energy form of the difference of the coefficient triples is the difference
of the energy forms; this is the `H¹` form of `energyFormIntegral_sub`. It turns an `L^∞` bound on
the difference of two sets of coefficients into a bound on the difference of their energy forms. -/
theorem energyFormH1_sub {a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c' : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoeff' : MemLp (fun x => energyIntegrand (a' x) (b' x) (c' x)) ⊤ (mu.restrict Omega))
    (u v : W1p mu Omega 2) :
    energyFormH1 (a - a') (b - b') (c - c') u v =
      energyFormH1 a b c u v - energyFormH1 a' b' c' u v :=
  energyFormIntegral_sub (h := integrable_energyIntegrand_jetField hcoeff u v)
    (h' := integrable_energyIntegrand_jetField hcoeff' u v)

/-- **Additivity of the Sobolev energy form in its coefficients.** For two essentially bounded
coefficient fields, the energy form of the sum of the coefficient triples is the sum of the energy
forms; this is the `H¹` form of `energyFormIntegral_add`. -/
theorem energyFormH1_add {a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c' : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoeff' : MemLp (fun x => energyIntegrand (a' x) (b' x) (c' x)) ⊤ (mu.restrict Omega))
    (u v : W1p mu Omega 2) :
    energyFormH1 (a + a') (b + b') (c + c') u v =
      energyFormH1 a b c u v + energyFormH1 a' b' c' u v :=
  energyFormIntegral_add (h := integrable_energyIntegrand_jetField hcoeff u v)
    (h' := integrable_energyIntegrand_jetField hcoeff' u v)

/-- Boundedness of the Sobolev energy form from almost-everywhere upper bounds on `Ω` alone. No
lower ellipticity hypothesis is needed. -/
theorem norm_energyFormH1_le_of_bounds (hLam : 0 ≤ Lam)
    (ha_bound : ∀ᵐ x ∂mu.restrict Omega,
      ∀ eta xi : EuclideanSpace ℝ ι,
        |dotProduct eta (Matrix.mulVec (a x) xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (u v : W1p mu Omega 2) :
    ‖energyFormH1 a b c u v‖ ≤ (Lam + beta + gamma) * (‖u‖ * ‖v‖) := by
  rcases eq_zero_or_neZero (mu.restrict Omega) with hΩ | hΩ
  · have hnorm : ∀ w : W1p mu Omega 2, ‖w‖ = 0 := fun w => by
      have h0 : ‖W1p.value w‖ = 0 := by simp [Lp.norm_def, hΩ]
      have h1 : ‖W1p.gradient w‖ = 0 := by simp [Lp.norm_def, hΩ]
      nlinarith [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w, norm_nonneg w]
    have hform : energyFormH1 a b c u v = 0 := by simp [energyFormH1_def, hΩ]
    rw [hform, hnorm u, norm_zero, zero_mul, mul_zero]
  obtain ⟨x, hbx, hcx⟩ := (hb_bound.and hc_bound).exists
  have hbeta : 0 ≤ beta := (norm_nonneg _).trans hbx
  have hgamma : 0 ≤ gamma := (norm_nonneg _).trans hcx
  have hconst : 0 ≤ Lam + beta + gamma := by linarith
  have hmul : Integrable (fun x => ‖jetField u x‖ * ‖jetField v x‖) (mu.restrict Omega) :=
    (memLp_jetField u).norm.integrable_mul (memLp_jetField v).norm
  have key := norm_energyFormIntegral_le_of_bounds (μ := mu.restrict Omega)
    (a := a) (b := b) (c := c) (U := jetField u) (V := jetField v)
    hLam ha_bound hb_bound hc_bound (hmul.const_mul (Lam + beta + gamma))
  refine key.trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_jetField_mul_le u v) hconst

/-- **The principal part of the energy form is bounded by the gradients.** If almost everywhere on
`Ω` the principal coefficient satisfies `|ηᵀ a(x) ξ| ≤ Λ ‖η‖ ‖ξ‖`, then the energy form without
drift and mass satisfies `|∫_Ω ⟨a ∇u, ∇v⟩| ≤ Λ ‖∇u‖_{L²} ‖∇v‖_{L²}` on `H¹(Ω)`. Unlike
`TauCeti.PDE.norm_energyFormH1_le_of_bounds`, the right side involves no `L²` norm of the values. -/
theorem abs_energyFormH1_zero_zero_le_of_bounds (hLam : 0 ≤ Lam)
    (ha_bound : ∀ᵐ x ∂mu.restrict Omega,
      ∀ eta xi : EuclideanSpace ℝ ι,
        |dotProduct eta (Matrix.mulVec (a x) xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (u v : W1p mu Omega 2) :
    |energyFormH1 a 0 0 u v| ≤ Lam * (‖W1p.gradient u‖ * ‖W1p.gradient v‖) := by
  have hint : Integrable (fun x => ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) (mu.restrict Omega) :=
    (Lp.memLp (W1p.gradient u)).norm.integrable_mul (Lp.memLp (W1p.gradient v)).norm
  rw [energyFormH1_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hint.const_mul Lam) ?_).trans ?_
  · filter_upwards [ha_bound] with x hx
    rw [Pi.zero_apply, Pi.zero_apply, energyIntegrand_zero_zero_apply, Real.norm_eq_abs,
      jetField_apply, jetField_apply, ← mul_assoc, mul_right_comm]
    exact hx _ _
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (Lp.integral_norm_mul_norm_le _ _) hLam

/-- **The difference of two energy forms.** If both coefficient fields are essentially bounded
and almost everywhere on `Ω` we have `|ηᵀ (a - a') ξ| ≤ Λ ‖η‖ ‖ξ‖`, `‖b - b'‖ ≤ β` and
`|c - c'| ≤ γ`, then the energy forms `B` of `(a, b, c)` and `B'` of `(a', b', c')` satisfy
`|B(u, v) - B'(u, v)| ≤ (Λ + β + γ) ‖u‖ ‖v‖` on `H¹(Ω)`: their difference is the energy form of
the difference of the coefficients. -/
theorem abs_energyFormH1_sub_energyFormH1_le {a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c' : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoeff' : MemLp (fun x => energyIntegrand (a' x) (b' x) (c' x)) ⊤ (mu.restrict Omega))
    (hLam : 0 ≤ Lam)
    (ha : ∀ᵐ x ∂mu.restrict Omega, ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ ((a x - a' x) *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hb : ∀ᵐ x ∂mu.restrict Omega, ‖b x - b' x‖ ≤ beta)
    (hc : ∀ᵐ x ∂mu.restrict Omega, ‖c x - c' x‖ ≤ gamma) (u v : W1p mu Omega 2) :
    |energyFormH1 a b c u v - energyFormH1 a' b' c' u v| ≤ (Lam + beta + gamma) * ‖u‖ * ‖v‖ := by
  rw [← energyFormH1_sub hcoeff hcoeff', ← Real.norm_eq_abs, mul_assoc]
  exact norm_energyFormH1_le_of_bounds (a := a - a') (b := b - b') (c := c - c') hLam ha hb hc u v

/-- The operator norm of the bundled Sobolev energy form is controlled by almost-everywhere
coefficient upper bounds on `Ω`. -/
theorem norm_energyFormH1L_le_of_bounds
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hLam : 0 ≤ Lam)
    (ha_bound : ∀ᵐ x ∂mu.restrict Omega,
      ∀ eta xi : EuclideanSpace ℝ ι,
        |dotProduct eta (Matrix.mulVec (a x) xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma)
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma) :
    ‖energyFormH1L hcoeff‖ ≤ Lam + beta + gamma := by
  refine (energyFormH1L hcoeff).opNorm_le_bound₂ (by linarith) ?_
  intro u v
  rw [energyFormH1L_apply, mul_assoc]
  exact norm_energyFormH1_le_of_bounds hLam ha_bound hb_bound hc_bound u v

/-- The energy form on `H¹₀(Ω)` as a continuous bilinear form, obtained by restricting
`energyFormH1L` along the closed-subspace inclusion. -/
def energyFormH1L0
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    W1p0 mu Omega 2 →L[ℝ] W1p0 mu Omega 2 →L[ℝ] ℝ :=
  (energyFormH1L hcoeff).bilinearComp (w1p0Submodule mu Omega 2).toSubmodule.subtypeL
    (w1p0Submodule mu Omega 2).toSubmodule.subtypeL

/-- The bundled `H¹₀` energy form evaluates to `energyFormH1` on the underlying Sobolev
functions. -/
@[simp]
theorem energyFormH1L0_apply
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u v : W1p0 mu Omega 2) :
    energyFormH1L0 hcoeff u v =
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) := by
  unfold energyFormH1L0
  rw [ContinuousLinearMap.bilinearComp_apply, energyFormH1L_apply]
  simp only [Submodule.subtypeL_apply]

/-- **Symmetry of the bundled `H¹₀` energy form.**  Only symmetry of `energyFormH1` at the
Sobolev functions underlying `H¹₀(Ω)` is needed; with no drift and an almost everywhere symmetric
principal coefficient `TauCeti.PDE.energyFormH1_comm_of_isSymm_ae` supplies it. -/
theorem energyFormH1L0_comm
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (u v : W1p0 mu Omega 2) :
    energyFormH1L0 hcoeff u v = energyFormH1L0 hcoeff v u := by
  rw [energyFormH1L0_apply, energyFormH1L0_apply]
  exact hsymm u v

namespace UniformlyEllipticOn

variable [DecidableEq ι]

/-- The energy density of two Sobolev functions is integrable on `Ω`, for uniformly elliptic
principal coefficients with bounded measurable lower-order terms. Both jets are `L²`, so the
product of their norms, which dominates the density, is integrable by Cauchy--Schwarz. -/
theorem integrable_energyIntegrand_jetField
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (u v : W1p mu Omega 2) :
    Integrable (fun x => energyIntegrand (a x) (b x) (c x) (jetField u x) (jetField v x))
      (mu.restrict Omega) :=
  PDE.integrable_energyIntegrand_jetField (memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
      (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound) u v

omit [mu.IsAddHaarMeasure] in
/-- Uniformly elliptic measurable principal coefficients, no drift and a bounded measurable mass
coefficient define an essentially bounded field of pointwise energy forms: the case `b = 0` of
`TauCeti.PDE.memLp_energyIntegrand_of_bounds`. -/
theorem memLp_energyIntegrand_zero_drift
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) :
    MemLp (fun x => energyIntegrand (a x) ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) (c x))
      ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_bounds h.upper_nonneg ha aestronglyMeasurable_zero hc
    (fun _x hx eta xi => h.upper_bound hx eta xi) (beta := 0) (fun _ _ => by simp) hc_bound

omit [mu.IsAddHaarMeasure] in
/-- A measurable principal coefficient, uniformly elliptic on `Ω`, has an essentially bounded
energy density when there is no drift and no mass. -/
theorem memLp_energyIntegrand_zero_zero
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) :
    MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_bounds (b := fun _ => 0) (c := fun _ => 0) (beta := 0) (gamma := 0)
    h.upper_nonneg ha aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi => h.upper_bound hx eta xi) (fun _ _ => by simp) (fun _ _ => by simp)

/-- The density `⟨a ∇u, ∇w⟩` of the principal energy form is integrable on `Ω` for a measurable
uniformly elliptic `a`, `u ∈ W^{1,p}(Ω)` and `w ∈ W^{1,q}(Ω)`, by Hölder's inequality. -/
theorem integrable_matrixBilinearForm_gradient {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (u : W1p mu Omega p) (w : W1p mu Omega q) :
    Integrable (fun x => matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient u x))
      (mu.restrict Omega) :=
  (memLp_top_matrixBilinearForm ha (ae_restrict_of_forall_mem Omega.isOpen.measurableSet
    fun _ hx => h.opNorm_matrixBilinearForm_le hx)).integrable_bilinear_apply
      (Lp.memLp (W1p.gradient w)) (Lp.memLp (W1p.gradient u))

/-- For uniformly elliptic `a` and `v ∈ W^{1,q}(Ω)`, the field `x ↦ ⟨a(x) ·, ∇v(x)⟩` is `L^q`. -/
theorem memLp_matrixBilinearForm_gradient {q : ENNReal} [Fact (1 ≤ q)]
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (v : W1p mu Omega q) :
    MemLp (fun x => matrixBilinearForm (a x) (W1p.gradient v x)) q (mu.restrict Omega) := by
  refine (Lp.memLp (W1p.gradient v)).of_le_mul (c := Lam)
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((continuous_matrixBilinearForm.comp_aestronglyMeasurable ha).prodMk
        (Lp.aestronglyMeasurable _))) ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  exact ((matrixBilinearForm (a x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h.opNorm_matrixBilinearForm_le hx) (norm_nonneg _))

open scoped ENNReal in
/-- **Continuity of the energy form across Hölder conjugate exponents.** For a measurable
uniformly elliptic `a` and `v ∈ W^{1,q}(Ω)`, the energy form `u ↦ a(u, v)` with no drift and no
mass is continuous on `W^{1,p}(Ω)` for Hölder conjugate `p` and `q`: it is integration of `∇u`
against the field `aᵀ ∇v ∈ L^q(Ω)`. -/
theorem continuous_energyFormIntegral_jetField_left {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [q.HolderConjugate p] (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (v : W1p mu Omega q) :
    Continuous fun u : W1p mu Omega p =>
      energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u) (jetField v) := by
  set G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    fun x => matrixBilinearForm (a x) (W1p.gradient v x)
  have hG : MemLp G q (mu.restrict Omega) := h.memLp_matrixBilinearForm_gradient ha v
  -- Integration against it is a continuous linear functional of the gradient.
  set L := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ)).lpPairing
    (mu.restrict Omega) q p (hG.toLp G)
  have hL : (fun u : W1p mu Omega p =>
      energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u) (jetField v)) =
      fun u => L (W1p.gradientL u) := funext fun u => by
    rw [energyFormIntegral_zero_zero_eq_integral, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hG.coeFn_toLp] with x hx
    simp only [ContinuousLinearMap.id_apply, hx, W1p.gradientL_apply, jetField_apply, G]
  rw [hL]
  exact L.continuous.comp W1p.gradientL.continuous

/-- **Boundedness of the energy form on `H¹(Ω)`.** For a uniformly elliptic principal coefficient
with upper constant `Λ`, a drift bounded by `β` and a mass coefficient bounded by `γ`,

`|a(u, v)| ≤ (Λ + β + γ) ‖u‖_{H¹} ‖v‖_{H¹}`.

The constant is the sum of the three coefficient bounds, an explicit pointwise operator-norm
bound for the energy integrand; the passage from the pointwise bound to the integrated one is
Cauchy--Schwarz. Together with `garding_energyFormH1_self` this is the pair of estimates the
energy method needs. -/
theorem norm_energyFormH1_le (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (u v : W1p mu Omega 2) :
    ‖energyFormH1 a b c u v‖ ≤ (Lam + beta + gamma) * (‖u‖ * ‖v‖) :=
  norm_energyFormH1_le_of_bounds h.upper_nonneg
    (ae_mem_restrict.mono fun _x hx eta xi => h.upper_bound hx eta xi)
    (ae_mem_restrict.mono hb_bound) (ae_mem_restrict.mono hc_bound) u v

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
  PDE.garding_energyFormH1_self_of_mass_lower_bound_with_parameter
    (memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
      (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound)
    (ae_mem_restrict.mono fun _x hx ξ => by
      simpa only [Matrix.toQuadraticForm'_apply] using h.lower_bound hx ξ)
    (ae_mem_restrict.mono hb_bound) (ae_mem_restrict.mono hc_lower) heps u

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
  have hmem := ae_mem_restrict (mu := mu) (Omega := Omega)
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
