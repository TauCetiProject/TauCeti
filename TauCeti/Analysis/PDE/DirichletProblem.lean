/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.PDE.EnergyForm.Poincare
public import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space.Pairing
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# The Dirichlet problem: existence and uniqueness of a weak solution

For a divergence-form operator

`L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u`

whose energy form is coercive on `H¹₀(Ω)`, the homogeneous Dirichlet problem `L u = f` in `Ω`,
`u = 0` on `∂Ω`, has a unique weak solution. This file assembles that theorem out of pieces
that are already in place: the bundled energy form `TauCeti.PDE.energyFormH1L0` from
`TauCeti/Analysis/PDE/EnergyForm/Sobolev.lean`, its lower bounds from
`TauCeti/Analysis/PDE/EnergyForm/Garding.lean`, and the variational form of
Lax--Milgram `IsCoercive.existsUnique_forall_eq` from
`TauCeti/Analysis/InnerProductSpace/LaxMilgram.lean`.

## The weak formulation

A weak solution is a function `u ∈ H¹₀(Ω)` satisfying

`a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`,

which is `TauCeti.PDE.IsWeakSolutionDirichlet`. Two hypotheses are hidden in that sentence and
neither is a boundary-regularity assumption. The homogeneous boundary condition is carried by
membership in `H¹₀(Ω) = W^{1,2}_0(Ω)`, the closure of `C_c^∞(Ω)`, so no trace operator and no
regularity of `∂Ω` is needed to state it. The right-hand side is an `L²(Ω)` function paired
against the *value* component of the test function, which is what makes it a continuous linear
functional on `H¹₀(Ω)`: `TauCeti.PDE.dirichletForcing`, of norm at most `‖f‖_{L²}` because the
value component of a Sobolev jet is dominated by the graph norm.

## Where coercivity comes from

Lax--Milgram needs `IsCoercive`, that is `∃ C > 0, ∀ u, C‖u‖‖u‖ ≤ a(u, u)`, and the energy-form
file supplies exactly such diagonal lower bounds without packaging them.
`TauCeti.PDE.isCoercive_energyFormH1L0` converts any of them, and the two geometric routes of
that file are instantiated here: a domain trapped between two hyperplanes and a domain contained
in a ball, whose Poincaré constants are the slab width `t - s` and the diameter bound `2R`; the
ball case is `TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball`. In
both cases the drift smallness condition `βP < λ` is what makes the resulting constant positive,
and with no drift it is vacuous.

A mass floor `δ` satisfying `β² < 4λδ` gives another route. Choose `0 < ε < λ` with
`β² < 4εδ`; the coercivity constant is `min (λ - ε) (δ - β²/(4ε))`, on any open domain,
including all of Euclidean space. The theorem
`TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound`
therefore needs no geometric or Poincaré hypothesis. These are sufficient conditions; when
coercivity is unavailable the Fredholm alternative
(`TauCeti/Analysis/PDE/FredholmAlternative.lean`) replaces Lax--Milgram.

## The `-Δ` payoff

Specialising to `a = 1`, `b = 0`, `c = 0` on a ball gives
`TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball`: the Poisson problem
`-Δu = f` in `Ω`, `u = 0` on `∂Ω`, has a unique weak solution whenever `Ω` is contained in a
ball. Unfolded through `TauCeti.PDE.isWeakSolutionDirichlet_one_zero_zero_iff` the variational
equation reads `∫_Ω ∇v · ∇u = ∫_Ω f v`, the classical weak form of Poisson's equation.

## Prescribed boundary values

The inhomogeneous boundary condition `u = g` on `∂Ω`, for boundary values given by a function
`g ∈ H¹(Ω)`, is again carried by `H¹₀(Ω)`: it means `u - g ∈ H¹₀(Ω)`.
`TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq` solves the resulting
problem for a forcing `ℓ ∈ H⁻¹(Ω) = (H¹₀(Ω))*` by applying Lax--Milgram to `u - g`, with
right-hand side `v ↦ ℓ v - a(g, v)`. The reduction itself, for existence and for unique
existence, holds for every bounded form and is, in the namespace `TauCeti.PDE`,
`exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_iff_exists_w1p0` and
`existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_iff_existsUnique_w1p0`.
The solution obeys the estimate `‖u - g‖ ≤ (‖ℓ‖ + ‖a‖ ‖g‖) / C`, and for a symmetric form it
minimizes the Dirichlet energy `a(v, v) / 2 - ℓ (v - g)` over `g + H¹₀(Ω)`. For `L = -Δ` and
`ℓ = 0` the solution is the *harmonic replacement* of `g`, the comparison function of the
Campanato approach to regularity (`TauCeti/Analysis/PDE/Regularity/HarmonicReplacement.lean`).
On a bounded Lipschitz domain the condition `u - g ∈ H¹₀(Ω)` is the trace condition `u = g` on
`∂Ω` (`TauCeti/Analysis/PDE/DirichletProblem/Trace.lean`).

## A priori bound

`TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet` records the energy estimate `‖u‖_{H¹} ≤ ‖f‖/C`
attached to a coercivity constant `C`. It is proved for *every* weak solution rather than for
the constructed one, so it is available before, and independently of, uniqueness.

## Main declarations

* `TauCeti.PDE.dirichletForcing`: the `L²` right-hand side as a continuous linear functional on
  `H¹₀(Ω)`, with `TauCeti.PDE.norm_dirichletForcing_le`.
* `TauCeti.PDE.divergenceForcing`: the divergence-form right-hand side `∂ᵢFⁱ`, `F ∈ L²(Ω; ℝⁿ)`,
  as the continuous linear functional `v ↦ -∫_Ω ⟪F, ∇v⟫` on `H¹₀(Ω)`, with
  `TauCeti.PDE.norm_divergenceForcing_le`.
* `TauCeti.PDE.IsWeakSolutionDirichlet`: the weak formulation of `L u = f` in `Ω`, `u = 0` on
  `∂Ω`.
* `TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction` and
  `TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction`: for bounded coefficients it is
  enough to test the weak formulation against `C_c^∞(Ω)`; conversely
  `TauCeti.PDE.IsWeakSolutionDirichlet.energyFormH1_ofTestFunctionₗ` tests a weak solution against
  `C_c^∞(Ω)` with no hypothesis on the coefficients.
* `TauCeti.PDE.isCoercive_energyFormH1L0`: a diagonal lower bound packaged as `IsCoercive`, and
  `TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_mass_lower_bound`: coercivity
  when the potential absorbs the drift.
* `TauCeti.PDE.weakSolutionDirichlet` and
  `TauCeti.PDE.existsUnique_isWeakSolutionDirichlet`: the Lax--Milgram solution and the
  existence-and-uniqueness theorem.
* `TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet`: the energy estimate `‖u‖ ≤ ‖f‖/C`.
* `TauCeti.PDE.UniformlyEllipticOn.norm_le_of_isWeakSolutionDirichlet_of_norm_le`: the energy
  estimate `‖u‖_{H¹} ≤ (2/λ) (‖f‖ + κ ‖u‖_{L²})` from Gårding's inequality, with no coercivity.
* `TauCeti.PDE.weakEquationGraph` and `TauCeti.PDE.isClosed_weakEquationGraph`: the pairs
  `(u, f)` with `L u = f` weakly and no boundary condition form a closed subspace of
  `H¹(Ω) × L²(Ω)`.
* `TauCeti.PDE.dirichletGraph` and `TauCeti.PDE.isClosed_dirichletGraph`: the pairs `(u, f)` of
  a weak solution and its datum form a closed subspace of `H¹(Ω) × L²(Ω)`;
  `TauCeti.PDE.mk_mem_dirichletGraph_iff` identifies membership with
  `TauCeti.PDE.IsWeakSolutionDirichlet`.
* `TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq`: existence and
  uniqueness for prescribed boundary values `u = g` on `∂Ω`, `g ∈ H¹(Ω)`, and forcing
  `ℓ ∈ H⁻¹(Ω)`, with its case of a ball-contained domain
  `UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball`
  and, for a bounded domain with a nonnegative mass coefficient and forcing `f - div G`,
  `UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_isBounded`.
* `TauCeti.PDE.norm_sub_sub_le_of_sub_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`: the
  energy estimate comparing two problems with different coefficients, data and boundary values,
  and its case `TauCeti.PDE.norm_sub_le_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`, the
  energy estimate with boundary values.
* `TauCeti.PDE.energyFormH1_self_div_two_le_of_forall_energyFormH1_eq`: Dirichlet's principle
  for symmetric forms.
* `TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound`:
  existence and uniqueness on an arbitrary open domain when the potential absorbs the drift.
* `TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_measure_ne_top`:
  existence and uniqueness for `-∂ᵢ(aⁱʲ ∂ⱼu) + c u = ℓ`, `c ≥ 0`, on a domain of finite measure
  for every `ℓ ∈ H⁻¹(Ω)`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top`:
  a weak solution in `H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼv) = ∂ᵢHⁱ`, `H ∈ L²(Ω; ℝⁿ)`, on a domain of finite
  measure.
* `TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_ball`: existence and
  uniqueness for `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = ℓ`, `c ≥ 0`, on a ball `B(x₀, ρ)` with `2βρ ≤ λ`,
  for every `ℓ ∈ H⁻¹`.
* `TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_setIntegral_of_memLp`:
  existence and uniqueness for `-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f`, `c ≥ 0`, on a domain of finite measure
  with data `f ∈ Lʳ(Ω)`, `r > max 1 (2n/(n+2))`, which need not be square integrable.
* `TauCeti.PDE.UniformlyEllipticOn.forall_energyFormH1_sub_eq_divergence`: the difference of the
  weak solutions in `H¹₀(Ω)` for divergence data `G₁, G₂` is the weak solution for `G₁ - G₂`.
* `TauCeti.PDE.energyFormIntegral_jetField_ofExponentLEL_eq_divergence`: such a weak solution,
  read in `W^{1,p}_0(Ω)` for `p ≤ 2`, satisfies the equation against `W^{1,q}_0(Ω)` for `q ≥ 2`.
* `TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le`: an
  estimate `‖∇u‖_{Lᵖ} ≤ D ‖G‖_{Lᵖ}` for square integrable divergence data `G`, `p ≤ 2`, gives
  solutions in `W^{1,p}_0(Ω)` with the same estimate for all data `F ∈ Lᵖ(Ω; ℝⁿ)`.
* `TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_of_subset_slab` and
  `TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_of_subset_ball`: existence and uniqueness
  under the geometric hypotheses that make the energy form coercive.
* `TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball`: the Poisson
  problem `-Δu = f` on a ball-contained domain.
* `TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded`: the energy form of `-Δ` is coercive on
  `H¹₀(Ω)` for every bounded `Ω`.

## References

L. C. Evans, *Partial Differential Equations*, Section 6.2.2 (existence of weak solutions);
D. Gilbarg and N. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
Chapter 8, Theorem 8.3.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix NNReal

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {C : ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
-- The shortcut instances of the energy-form file, so that the operator norm of the bundled
-- energy form `TauCeti.PDE.energyFormH1L` is found by instance search.
attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

/-! ### The forcing functional -/

/-- The **right-hand side of the Dirichlet problem** as a continuous linear functional on
`H¹₀(Ω)`: an `L²(Ω)` function `f` acts by `v ↦ ∫_Ω f v`, pairing against the value component of
the Sobolev jet. Continuity is automatic from the construction, the value map
`TauCeti.W1p0.valueL` being continuous and the pairing `MeasureTheory.Lp.pairingL` being the `L²`
inner product. -/
def dirichletForcing (f : Lp ℝ 2 (mu.restrict Omega)) : StrongDual ℝ (W1p0 mu Omega 2) :=
  Lp.pairingL f W1p0.valueL

/-- The forcing functional written as the integral `∫_Ω f v` it names. -/
theorem dirichletForcing_apply_eq_setIntegral (f : Lp ℝ 2 (mu.restrict Omega))
    (v : W1p0 mu Omega 2) :
    dirichletForcing f v = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  rw [dirichletForcing, Lp.pairingL_apply, W1p0.valueL_apply]

/-- The forcing functional is the `L²` inner product against the value component. -/
@[simp] theorem dirichletForcing_apply (f : Lp ℝ 2 (mu.restrict Omega)) (v : W1p0 mu Omega 2) :
    dirichletForcing f v = ⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  rw [dirichletForcing_apply_eq_setIntegral, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp [RCLike.inner_apply, mul_comm])

/-- The forcing functional is bounded by the `L²` norm of its density, because the value
component of a Sobolev jet is dominated by the graph norm. -/
theorem norm_dirichletForcing_apply_le (f : Lp ℝ 2 (mu.restrict Omega))
    (v : W1p0 mu Omega 2) : ‖dirichletForcing f v‖ ≤ ‖f‖ * ‖v‖ := by
  rw [dirichletForcing_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (W1p.norm_value_le (v : W1p mu Omega 2)) (norm_nonneg f)

/-- The operator norm of the forcing functional is at most `‖f‖_{L²(Ω)}`. -/
theorem norm_dirichletForcing_le (f : Lp ℝ 2 (mu.restrict Omega)) :
    ‖dirichletForcing f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (norm_dirichletForcing_apply_le f)

/-- The **divergence-form right-hand side of the Dirichlet problem** as a continuous linear
functional on `H¹₀(Ω)`: a vector field `F ∈ L²(Ω; ℝⁿ)` acts by `v ↦ -∫_Ω ⟪F, ∇v⟫`, the weak form
of the datum `∂ᵢFⁱ`, pairing against the gradient component of the Sobolev jet. -/
def divergenceForcing (F : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    StrongDual ℝ (W1p0 mu Omega 2) :=
  -((innerSL ℝ F).comp (W1p.gradientL.comp (w1p0Submodule mu Omega 2).toSubmodule.subtypeL))

/-- The divergence-form forcing functional is minus the `L²` inner product against the gradient
component. -/
@[simp] theorem divergenceForcing_apply (F : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega))
    (v : W1p0 mu Omega 2) :
    divergenceForcing F v = -⟪F, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ := by
  rw [divergenceForcing, neg_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    W1p.gradientL_apply]

/-- The divergence-form forcing functional written as the integral `-∫_Ω ⟪F, ∇v⟫` it names. -/
theorem divergenceForcing_apply_eq_neg_setIntegral
    (F : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) (v : W1p0 mu Omega 2) :
    divergenceForcing F v = -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  rw [divergenceForcing_apply, L2.inner_def]

/-- The divergence-form forcing functional of a vector field `F ∈ L²(Ω; ℝⁿ)`, given as a function,
is `v ↦ -∫_Ω ⟪F, ∇v⟫`. -/
theorem divergenceForcing_toLp_apply {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : MemLp F 2 (mu.restrict Omega)) (v : W1p0 mu Omega 2) :
    divergenceForcing (hF.toLp F) v =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  rw [divergenceForcing_apply_eq_neg_setIntegral, neg_inj]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx]

/-- The divergence-form forcing functional is bounded by the `L²` norm of its vector field,
because the gradient component of a Sobolev jet is dominated by the graph norm. -/
theorem norm_divergenceForcing_apply_le (F : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega))
    (v : W1p0 mu Omega 2) : ‖divergenceForcing F v‖ ≤ ‖F‖ * ‖v‖ := by
  rw [divergenceForcing_apply, norm_neg]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (W1p.norm_gradient_le (v : W1p mu Omega 2)) (norm_nonneg F)

/-- The operator norm of the divergence-form forcing functional is at most `‖F‖_{L²(Ω)}`. -/
theorem norm_divergenceForcing_le (F : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)) :
    ‖divergenceForcing F‖ ≤ ‖F‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) (norm_divergenceForcing_apply_le F)

/-! ### The weak formulation -/

/-- **The weak formulation of the homogeneous Dirichlet problem.** `u ∈ H¹₀(Ω)` is a weak
solution of `L u = f` in `Ω`, `u = 0` on `∂Ω`, for
`L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u`, when

`a(u, v) = ∫_Ω f v` for every test function `v ∈ H¹₀(Ω)`.

The boundary condition is not a side condition here: it is membership of `u` in `H¹₀(Ω)`, the
closure of `C_c^∞(Ω)`, so no regularity of `∂Ω` and no trace operator enters the statement.
Nothing is assumed about the coefficients; each theorem below names the hypotheses it uses. -/
def IsWeakSolutionDirichlet (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p0 mu Omega 2) : Prop :=
  ∀ v : W1p0 mu Omega 2,
    energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) = dirichletForcing f v

/-- Being a weak solution, written out as the integral identity `a(u, v) = ∫_Ω f v`. -/
@[simp] theorem isWeakSolutionDirichlet_iff (f : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p0 mu Omega 2) :
    IsWeakSolutionDirichlet a b c f u ↔
      ∀ v : W1p0 mu Omega 2,
        energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2)
          = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  simp only [IsWeakSolutionDirichlet, dirichletForcing_apply_eq_setIntegral]

/-- Being a weak solution, written with the `L²(Ω)` inner product: `a(u, v) = ⟪f, v⟫_{L²(Ω)}`
for every `v ∈ H¹₀(Ω)`. -/
theorem isWeakSolutionDirichlet_iff_inner (f : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p0 mu Omega 2) :
    IsWeakSolutionDirichlet a b c f u ↔
      ∀ v : W1p0 mu Omega 2,
        energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
          ⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  simp only [IsWeakSolutionDirichlet, dirichletForcing_apply]

/-- A weak solution satisfies its weak equation against every `v ∈ H¹₀(Ω)`, with the right-hand
side read as the forcing functional. -/
theorem IsWeakSolutionDirichlet.energyFormH1_eq_dirichletForcing {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (hu : IsWeakSolutionDirichlet a b c f u) (v : W1p0 mu Omega 2) :
    energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) = dirichletForcing f v :=
  hu v

/-- **Testing against test functions suffices.** When the energy density is essentially bounded,
so that the energy form is continuous on `H¹(Ω)`, a function `u ∈ H¹(Ω)` satisfies the weak
equation `a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)` as soon as it does for every test function
`v ∈ C_c^∞(Ω)`: both sides are continuous in `v`, and `H¹₀(Ω)` is the closure of `C_c^∞(Ω)`.
No boundary condition is imposed on `u`. -/
theorem forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2) :
    (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2)
        = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ↔
      ∀ φ : 𝓓(Omega, ℝ),
        energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ)
          = ∫ x in Omega, f x * φ x ∂mu := by
  -- On `H¹₀(Ω)`, the integral against `f` is the `L²` inner product with `f`.
  have hforce : ∀ v : W1p0 mu Omega 2, ⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ
      = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := fun v =>
    (dirichletForcing_apply f v).symm.trans (dirichletForcing_apply_eq_setIntegral f v)
  have htest : ∀ φ : 𝓓(Omega, ℝ),
      ∫ x in Omega, f x * W1p.value (W1p.ofTestFunctionₗ mu Omega 2 φ) x ∂mu
        = ∫ x in Omega, f x * φ x ∂mu := fun φ =>
    integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (p := 2) φ).mono fun x hx =>
      congrArg (f x * ·) hx)
  refine ⟨fun h φ => (h ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans (htest φ),
    fun h v => ?_⟩
  have hclosed : IsClosed {v : W1p mu Omega 2 |
      energyFormH1L hcoeff u v = ⟪f, W1p.value v⟫_ℝ} :=
    isClosed_eq (energyFormH1L hcoeff u).continuous
      (((innerSL ℝ f).continuous.comp W1p.valueL.continuous).congr fun v => by
        simp only [Function.comp_apply, innerSL_apply_apply]
        exact congrArg _ (W1p.valueL_apply v))
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun φ =>
    ((energyFormH1L_apply hcoeff _ _).trans ((h φ).trans (htest φ).symm)).trans
      (hforce ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).symm) v.property
  rw [← energyFormH1L_apply hcoeff, ← hforce v]
  exact hmem

/-- **Testing against test functions suffices, for `Lʳ` data.** Let `n ≥ 1` be the dimension, let
`Ω` have finite measure, and let `r > 1` with `n (2 - r) < 2 r`, that is `r > 2n/(n + 2)`. When
the energy density is essentially bounded, a function `u ∈ H¹(Ω)` satisfies the weak equation
`a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`, with a datum `f ∈ Lʳ(Ω)` that need not be square
integrable, as soon as it does for every test function `v ∈ C_c^∞(Ω)`: both sides are continuous
in `v ∈ H¹₀(Ω)` (`TauCeti.W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp`), and `H¹₀(Ω)` is
the closure of `C_c^∞(Ω)`. No boundary condition is imposed on `u`. For `f ∈ L²(Ω)` and every
domain see `TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction`. -/
theorem forall_energyFormH1_eq_setIntegral_iff_forall_testFunction_of_memLp [Nonempty ι]
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hOmega : mu Omega ≠ ∞) {r : ℝ≥0} (hr : 1 < r)
    (hrn : (Fintype.card ι : ℝ) * (2 - r) < 2 * r) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f r (mu.restrict Omega)) (u : W1p mu Omega 2) :
    (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2)
        = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ↔
      ∀ φ : 𝓓(Omega, ℝ),
        energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ)
          = ∫ x in Omega, f x * φ x ∂mu := by
  obtain ⟨ℓ, hℓ⟩ := W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp hOmega hr
    (by rwa [finrank_euclideanSpace]) hf
  -- The test functions, as elements of `H¹₀(Ω)`.
  set T : 𝓓(Omega, ℝ) → W1p0 mu Omega 2 :=
    fun φ => ⟨W1p.ofTestFunctionₗ mu Omega 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have htest : ∀ φ : 𝓓(Omega, ℝ), ℓ (T φ) = ∫ x in Omega, f x * φ x ∂mu := fun φ =>
    (hℓ (T φ)).trans (integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (p := 2) φ).mono
      fun x hx => congrArg (f x * ·) hx))
  simp only [← hℓ, ← htest]
  refine ⟨fun h φ => h (T φ), fun h v => ?_⟩
  -- The set where the two functionals agree is closed in `H¹₀(Ω)`, hence in `H¹(Ω)`, and
  -- contains the test functions.
  have hclosed : IsClosed {w : W1p0 mu Omega 2 | energyFormH1L hcoeff u w = ℓ w} :=
    isClosed_eq ((energyFormH1L hcoeff u).continuous.comp continuous_subtypeVal) ℓ.continuous
  obtain ⟨w, hw, hwv⟩ := w1p0Submodule_subset_of_isClosed
    (hclosed.trans (w1p0Submodule mu Omega 2).isClosed)
    (fun φ => ⟨T φ, (energyFormH1L_apply hcoeff u _).trans (h φ), rfl⟩) v.property
  rw [← energyFormH1L_apply hcoeff, ← Subtype.ext hwv]
  exact hw

/-- A homogeneous weak equation holding for smooth compactly supported tests holds for every
`H¹₀` test when the energy density is essentially bounded. No boundary condition is imposed on
the solution. -/
theorem forall_energyFormH1_eq_zero_of_forall_testFunction
    {U : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {u : W1p mu U 2}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict U))
    (htest : ∀ φ : 𝓓(U, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ mu U 2 φ) = 0) :
    ∀ w : W1p0 mu U 2, energyFormH1 a b c u (w : W1p mu U 2) = 0 := by
  have hzero (f : EuclideanSpace ℝ ι → ℝ) :
      ∫ x in U, (0 : Lp ℝ 2 (mu.restrict U)) x * f x ∂mu = 0 :=
    integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 (mu.restrict U)).mono fun _ hx ↦ by
      simp only [hx, Pi.zero_apply, zero_mul])
  have h := forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff 0 u
  simp only [hzero] at h
  exact h.mpr htest

/-- A weak solution satisfies the weak equation `a(u, φ) = ∫_Ω f φ` against every test function
`φ ∈ C_c^∞(Ω)`. Unlike the converse in
`TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction`, this needs no bound on the
coefficients. -/
theorem IsWeakSolutionDirichlet.energyFormH1_ofTestFunctionₗ {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (hu : IsWeakSolutionDirichlet a b c f u) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a b c (u : W1p mu Omega 2) (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu :=
  ((isWeakSolutionDirichlet_iff f u).1 hu ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans
    (integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (p := 2) φ).mono fun x hx =>
      congrArg (f x * ·) hx))

/-- **Testing against test functions suffices.** When the energy density is essentially bounded,
so that the energy form is continuous on `H¹(Ω)`, `u` is a weak solution as soon as the weak
equation `a(u, φ) = ∫_Ω f φ` holds for every test function `φ ∈ C_c^∞(Ω)`: both sides are
continuous in the test function, and `H¹₀(Ω)` is the closure of `C_c^∞(Ω)`. -/
theorem isWeakSolutionDirichlet_iff_forall_testFunction
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p0 mu Omega 2) :
    IsWeakSolutionDirichlet a b c f u ↔
      ∀ φ : 𝓓(Omega, ℝ),
        energyFormH1 a b c (u : W1p mu Omega 2) (W1p.ofTestFunctionₗ mu Omega 2 φ)
          = ∫ x in Omega, f x * φ x ∂mu :=
  (isWeakSolutionDirichlet_iff f u).trans
    (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff f u)

/-- **The energy estimate.** Any weak solution is bounded in `H¹` by the `L²` norm of the data,
with the coercivity constant as the only other ingredient. The estimate is stated for every
weak solution, so it does not presuppose uniqueness. -/
theorem norm_le_of_isWeakSolutionDirichlet (hC : 0 < C)
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a b c f u) : ‖u‖ ≤ ‖f‖ / C :=
  le_div_of_mul_sq_le_mul hC (norm_nonneg f) (norm_nonneg u)
    (((hlower u).trans_eq (hu u)).trans
      ((le_abs_self _).trans (norm_dirichletForcing_apply_le f u)))

/-- **The energy estimate without coercivity.** Let `a` be uniformly elliptic with lower constant
`λ`, and let `‖b‖ ≤ β` and `|c| ≤ γ` almost everywhere on `Ω`, with no sign condition on `c`.
Gårding's inequality and the equation tested against a weak solution `u` itself give

`‖u‖_{H¹} ≤ (2/λ) (‖f‖_{L²} + (λ/2 + |γ| + β²/2λ) ‖u‖_{L²})`.

No boundedness or regularity of `Ω` is assumed, and `u` need not be unique. -/
theorem UniformlyEllipticOn.norm_le_of_isWeakSolutionDirichlet_of_norm_le [DecidableEq ι]
    {lam Lam beta gamma : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a b c f u) :
    ‖(u : W1p mu Omega 2)‖ ≤ 2 / lam *
      (‖f‖ + (lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) * ‖W1p.value (u : W1p mu Omega 2)‖) := by
  classical
  have hlam : 0 < lam := h.pos
  set κ := lam / 2 + |gamma| + beta ^ 2 / (2 * lam) with hκ_def
  have hκ : 0 ≤ κ := by positivity
  -- Redefining `b` and `c` as `0` off the full-measure set where the bounds hold changes neither
  -- the energy form nor measurability, and gives the bounds `max β 0` and `max γ 0` everywhere.
  have hbb : b =ᵐ[mu.restrict Omega] fun x => if ‖b x‖ ≤ beta then b x else 0 :=
    hb_bound.mono fun x hx => (ite_eq_left hx).symm
  have hcc : c =ᵐ[mu.restrict Omega] fun x => if ‖c x‖ ≤ gamma then c x else 0 :=
    hc_bound.mono fun x hx => (ite_eq_left hx).symm
  have hβ : (max beta 0) ^ 2 ≤ beta ^ 2 := by
    rcases le_total beta 0 with hb0 | hb0 <;> simp [hb0, sq_nonneg]
  have hγ : lam / 2 + max gamma 0 + (max beta 0) ^ 2 / (2 * lam) ≤ κ := by
    rw [hκ_def]
    linarith [max_le (le_abs_self gamma) (abs_nonneg gamma),
      div_le_div_of_nonneg_right hβ (by positivity : (0 : ℝ) ≤ 2 * lam)]
  have hgar := h.garding_energyFormH1_self_norm_of_norm_le (beta := max beta 0)
    (gamma := max gamma 0) ha (hb.congr hbb) (hc.congr hcc)
    (fun x _ => by
      split_ifs with hx
      exacts [hx.trans (le_max_left _ _), norm_zero.trans_le (le_max_right _ _)])
    (fun x _ => by
      split_ifs with hx
      exacts [hx.trans (le_max_left _ _), norm_zero.trans_le (le_max_right _ _)])
    (u : W1p mu Omega 2)
  rw [← energyFormH1_congr_ae .rfl hbb hcc] at hgar
  have hV := W1p.norm_value_le (u : W1p mu Omega 2)
  have heq : energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2) ≤
      ‖f‖ * ‖(u : W1p mu Omega 2)‖ := by
    rw [hu u, dirichletForcing_apply]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg f))
  -- Since `‖u‖_{L²} ≤ ‖u‖_{H¹}`, this is `λ ‖u‖² / 2 ≤ (‖f‖ + κ ‖u‖_{L²}) ‖u‖`; divide by `‖u‖`.
  have hkey : lam / 2 * ‖(u : W1p mu Omega 2)‖ ^ 2 ≤
      (‖f‖ + κ * ‖W1p.value (u : W1p mu Omega 2)‖) * ‖(u : W1p mu Omega 2)‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hV
      (mul_nonneg hκ (norm_nonneg (W1p.value (u : W1p mu Omega 2)))),
      sq_nonneg ‖W1p.value (u : W1p mu Omega 2)‖]
  rcases (norm_nonneg (u : W1p mu Omega 2)).eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
    nlinarith

/-! ### The graph of the Dirichlet problem -/

/-- The **graph of the weak equation**: the pairs `(u, f)` with `u ∈ H¹(Ω)` a weak solution of
`L u = f` for `f ∈ L²(Ω)`, tested against `H¹₀(Ω)`, with no boundary condition on `u`, as a
subspace of `H¹(Ω) × L²(Ω)`. For essentially bounded coefficients it is closed
(`TauCeti.PDE.isClosed_weakEquationGraph`); its intersection with the boundary condition
`u ∈ H¹₀(Ω)` is `TauCeti.PDE.dirichletGraph`. -/
def weakEquationGraph
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    Submodule ℝ (W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega)) where
  carrier := {p | ∀ v : W1p0 mu Omega 2, energyFormH1L hcoeff p.1 v = dirichletForcing p.2 v}
  add_mem' {p q} hp hq v := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply, hp v, hq v,
      dirichletForcing_apply, inner_add_left]
  zero_mem' v := by simp
  smul_mem' r p hp v := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply, hp v,
      dirichletForcing_apply, real_inner_smul_left, smul_eq_mul]

/-- The graph of the weak equation as a set: the pairs `(u, f)` with
`a(u, v) = ⟪f, v⟫_{L²(Ω)}` for every `v ∈ H¹₀(Ω)`. -/
theorem coe_weakEquationGraph
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    (weakEquationGraph hcoeff : Set (W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega))) =
      {p | ∀ v : W1p0 mu Omega 2, energyFormH1L hcoeff p.1 v = dirichletForcing p.2 v} :=
  (rfl)

/-- A pair `(u, f)` lies in the graph of the weak equation exactly when
`a(u, v) = ⟪f, v⟫_{L²(Ω)}` for every `v ∈ H¹₀(Ω)`. -/
@[simp] theorem mem_weakEquationGraph_iff
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    {p : W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega)} :
    p ∈ weakEquationGraph hcoeff ↔ ∀ v : W1p0 mu Omega 2,
      energyFormH1 a b c p.1 (v : W1p mu Omega 2) = dirichletForcing p.2 v := by
  rw [← SetLike.mem_coe, coe_weakEquationGraph, Set.mem_ofPred_eq]
  simp only [energyFormH1L_apply]

/-- The graph of the weak equation is closed in `H¹(Ω) × L²(Ω)`. -/
theorem isClosed_weakEquationGraph
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsClosed (weakEquationGraph hcoeff : Set (W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega))) := by
  rw [coe_weakEquationGraph]
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun v => isClosed_eq ?_ ?_
  · exact ((energyFormH1L hcoeff).continuous.comp continuous_fst).clm_apply continuous_const
  · simp only [dirichletForcing_apply]
    exact continuous_snd.inner continuous_const

/-- The **graph of the weak Dirichlet problem**: the pairs `(u, f)` with `u ∈ H¹₀(Ω)` a weak
solution of `L u = f` for `f ∈ L²(Ω)`, as a subspace of `H¹(Ω) × L²(Ω)`: the graph of the weak
equation cut down by the boundary condition. For essentially bounded coefficients it is closed
(`TauCeti.PDE.isClosed_dirichletGraph`), hence a Banach space, the setting of open-mapping
arguments for a priori estimates. -/
def dirichletGraph
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    Submodule ℝ (W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega)) :=
  (w1p0Submodule mu Omega 2).toSubmodule.comap (LinearMap.fst ℝ _ _) ⊓ weakEquationGraph hcoeff

/-- A pair `(u, f)` lies in the graph of the weak Dirichlet problem exactly when `u ∈ H¹₀(Ω)`
and `a(u, v) = ⟪f, v⟫_{L²(Ω)}` for every `v ∈ H¹₀(Ω)`. -/
@[simp] theorem mem_dirichletGraph_iff
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    {p : W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega)} :
    p ∈ dirichletGraph hcoeff ↔ p.1 ∈ w1p0Submodule mu Omega 2 ∧
      ∀ v : W1p0 mu Omega 2,
        energyFormH1 a b c p.1 (v : W1p mu Omega 2) = dirichletForcing p.2 v := by
  simp [dirichletGraph]

/-- The graph of the weak Dirichlet problem as a set: the boundary condition `u ∈ H¹₀(Ω)` and the
weak equation, each a closed condition. -/
theorem coe_dirichletGraph
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    (dirichletGraph hcoeff : Set (W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega))) =
      {p | p.1 ∈ w1p0Submodule mu Omega 2} ∩ weakEquationGraph hcoeff := by
  ext p
  simp [mem_dirichletGraph_iff]

/-- For `u ∈ H¹₀(Ω)`, the pair `(u, f)` lies in the graph of the weak Dirichlet problem exactly
when `u` is a weak solution of `L u = f`. -/
theorem mk_mem_dirichletGraph_iff
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u : W1p0 mu Omega 2) (f : Lp ℝ 2 (mu.restrict Omega)) :
    ((u : W1p mu Omega 2), f) ∈ dirichletGraph hcoeff ↔ IsWeakSolutionDirichlet a b c f u :=
  (mem_dirichletGraph_iff hcoeff).trans (and_iff_right u.property)

/-- The graph of the weak Dirichlet problem is closed in `H¹(Ω) × L²(Ω)`. -/
theorem isClosed_dirichletGraph
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsClosed (dirichletGraph hcoeff : Set (W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega))) := by
  rw [coe_dirichletGraph]
  exact ((w1p0Submodule mu Omega 2).isClosed.preimage
    (continuous_fst (X := W1p mu Omega 2) (Y := Lp ℝ 2 (mu.restrict Omega)))).inter
    (isClosed_weakEquationGraph hcoeff)

/-! ### Coercivity and Lax--Milgram -/

/-- **A diagonal lower bound is coercivity.** The energy-form file proves bounds of the shape
`C‖u‖² ≤ a(u, u)`; this packages one, together with positivity of its constant, as the
`IsCoercive` hypothesis of Mathlib's Lax--Milgram theorem. -/
theorem isCoercive_energyFormH1L0
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hC : 0 < C)
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2)) :
    IsCoercive (energyFormH1L0 hcoeff) := by
  refine ⟨C, hC, fun w => ?_⟩
  rw [energyFormH1L0_apply]
  calc C * ‖w‖ * ‖w‖ = C * ‖w‖ ^ 2 := by ring
    _ ≤ _ := hlower w

/-- **The weak solution of the Dirichlet problem**, produced by Lax--Milgram from coercivity of
the energy form. It is characterised by
`TauCeti.PDE.isWeakSolutionDirichlet_weakSolutionDirichlet` together with
`TauCeti.PDE.eq_weakSolutionDirichlet`. -/
def weakSolutionDirichlet
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (f : Lp ℝ 2 (mu.restrict Omega)) :
    W1p0 mu Omega 2 :=
  hcoercive.solutionOfFunctional (dirichletForcing f)

/-- The Lax--Milgram solution is a weak solution of the Dirichlet problem. -/
theorem isWeakSolutionDirichlet_weakSolutionDirichlet
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (f : Lp ℝ 2 (mu.restrict Omega)) :
    IsWeakSolutionDirichlet a b c f (weakSolutionDirichlet hcoeff hcoercive f) := by
  intro v
  rw [← energyFormH1L0_apply hcoeff]
  exact hcoercive.apply_solutionOfFunctional_eq (dirichletForcing f) v

/-- A weak solution of the Dirichlet problem is *the* Lax--Milgram solution. -/
theorem eq_weakSolutionDirichlet
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (hu : IsWeakSolutionDirichlet a b c f u) :
    u = weakSolutionDirichlet hcoeff hcoercive f :=
  hcoercive.eq_solutionOfFunctional fun v => by
    rw [energyFormH1L0_apply hcoeff]; exact hu v

/-- **Existence and uniqueness of the weak solution of the Dirichlet problem.** For a
divergence-form operator whose energy form is bounded and coercive on `H¹₀(Ω)`, and for every
`f ∈ L²(Ω)`, there is exactly one `u ∈ H¹₀(Ω)` with

`a(u, v) = ∫_Ω f v` for all `v ∈ H¹₀(Ω)`.

This is the energy method's existence theorem, obtained by consuming Mathlib's Lax--Milgram
theorem through the variational interface. -/
theorem existsUnique_isWeakSolutionDirichlet
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega 2, IsWeakSolutionDirichlet a b c f u :=
  ⟨weakSolutionDirichlet hcoeff hcoercive f,
    isWeakSolutionDirichlet_weakSolutionDirichlet hcoeff hcoercive f,
    fun _ hu => eq_weakSolutionDirichlet hcoeff hcoercive hu⟩

/-- Existence and uniqueness of the weak solution, stated from a diagonal lower bound on the
energy form instead of a packaged `IsCoercive` hypothesis. -/
theorem existsUnique_isWeakSolutionDirichlet_of_mul_norm_sq_le
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hC : 0 < C)
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega 2, IsWeakSolutionDirichlet a b c f u :=
  existsUnique_isWeakSolutionDirichlet hcoeff (isCoercive_energyFormH1L0 hcoeff hC hlower) f

/-! ### Prescribed boundary values -/

/-- **Reduction to zero boundary values.** For `u, g ∈ H¹(Ω)` and `ℓ ∈ H⁻¹(Ω)`, the function `u`
satisfies `a(u, v) = ℓ v` for every `v ∈ H¹₀(Ω)` exactly when `u - g` satisfies
`a(u - g, v) = ℓ v - a(g, v)` for every `v ∈ H¹₀(Ω)`. -/
theorem forall_energyFormH1_eq_iff_forall_energyFormH1_sub_eq
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v) ↔
      ∀ v : W1p0 mu Omega 2, energyFormH1 a b c (u - g) (v : W1p mu Omega 2) =
        ℓ v - energyFormH1 a b c g (v : W1p mu Omega 2) :=
  forall_congr' fun v => by rw [energyFormH1_sub_left hcoeff, sub_left_inj]

/-- For `w ∈ H¹₀(Ω)`, the function `g + w` has boundary values `g`. -/
private theorem add_coe_sub_mem_w1p0Submodule (g : W1p mu Omega 2) (w : W1p0 mu Omega 2) :
    g + (w : W1p mu Omega 2) - g ∈ w1p0Submodule mu Omega 2 := by
  rw [add_sub_cancel_left, ← ClosedSubmodule.mem_toSubmodule_iff]
  exact w.property

/-- **The Dirichlet problem with boundary values `g` as a problem in `H¹₀(Ω)`.** For `g ∈ H¹(Ω)` and
`ℓ ∈ H⁻¹(Ω)`, the problem `a(u, ·) = ℓ` on `H¹₀(Ω)` with `u - g ∈ H¹₀(Ω)` has a solution `u` exactly
when the problem `a(w, ·) = ℓ - a(g, ·)` has a solution `w ∈ H¹₀(Ω)`; the two are related by
`u = g + w`. -/
theorem exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_iff_exists_w1p0
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    (∃ u : W1p mu Omega 2, u - g ∈ w1p0Submodule mu Omega 2 ∧
        ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v) ↔
      ∃ w : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
        energyFormH1L0 hcoeff w v = ℓ v - energyFormH1 a b c g (v : W1p mu Omega 2) := by
  constructor
  · rintro ⟨u, hu, hu'⟩
    refine ⟨⟨u - g, hu⟩, fun v => ?_⟩
    rw [energyFormH1L0_apply]
    exact (forall_energyFormH1_eq_iff_forall_energyFormH1_sub_eq hcoeff u g ℓ).1 hu' v
  · rintro ⟨w, hw⟩
    refine ⟨g + w, ?_, (forall_energyFormH1_eq_iff_forall_energyFormH1_sub_eq hcoeff _ g ℓ).2
      fun v => ?_⟩
    · exact add_coe_sub_mem_w1p0Submodule g w
    · rw [add_sub_cancel_left, ← hw v, energyFormH1L0_apply]

/-- **Unique solvability with boundary values `g`, reduced to `H¹₀(Ω)`.** For `g ∈ H¹(Ω)` and
`ℓ ∈ H⁻¹(Ω)`, the problem `a(u, ·) = ℓ` on `H¹₀(Ω)` with `u - g ∈ H¹₀(Ω)` has exactly one solution
`u` exactly when the problem `a(w, ·) = ℓ - a(g, ·)` has exactly one solution `w ∈ H¹₀(Ω)`. -/
theorem existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_iff_existsUnique_w1p0
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    (∃! u : W1p mu Omega 2, u - g ∈ w1p0Submodule mu Omega 2 ∧
        ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v) ↔
      ∃! w : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
        energyFormH1L0 hcoeff w v = ℓ v - energyFormH1 a b c g (v : W1p mu Omega 2) := by
  have hsol := fun u => forall_energyFormH1_eq_iff_forall_energyFormH1_sub_eq hcoeff u g ℓ
  -- `u ↦ u - g` is a bijection from the functions with boundary values `g` onto `H¹₀(Ω)`.
  constructor
  · rintro ⟨u, ⟨hu, hu'⟩, huniq⟩
    refine ⟨⟨u - g, hu⟩, fun v => (energyFormH1L0_apply hcoeff _ v).trans ((hsol u).1 hu' v),
      fun w hw => Subtype.ext ?_⟩
    have hgw : g + (w : W1p mu Omega 2) - g = w := add_sub_cancel_left g _
    exact eq_sub_of_add_eq' <| huniq (g + w) ⟨add_coe_sub_mem_w1p0Submodule g w,
      (hsol _).2 fun v => by rw [hgw, ← energyFormH1L0_apply hcoeff]; exact hw v⟩
  · rintro ⟨w, hw, hwuniq⟩
    have hgw : g + (w : W1p mu Omega 2) - g = w := add_sub_cancel_left g _
    refine ⟨g + w, ⟨add_coe_sub_mem_w1p0Submodule g w, (hsol _).2 fun v => by
      rw [hgw, ← energyFormH1L0_apply hcoeff]; exact hw v⟩, fun u ⟨hu, hu'⟩ => ?_⟩
    have := hwuniq ⟨u - g, hu⟩
      fun v => (energyFormH1L0_apply hcoeff _ v).trans ((hsol u).1 hu' v)
    rw [← this, Submodule.coe_mk, add_sub_cancel]

/-- **The Dirichlet problem with boundary values in `H¹(Ω)` and forcing in `H⁻¹(Ω)`.** For a
divergence-form operator whose energy form is bounded and coercive on `H¹₀(Ω)`, every
`g ∈ H¹(Ω)` and every `ℓ ∈ H⁻¹(Ω) = (H¹₀(Ω))*`, there is exactly one `u ∈ H¹(Ω)` with
`u - g ∈ H¹₀(Ω)` and

`a(u, v) = ℓ v` for all `v ∈ H¹₀(Ω)`.

This is the weak form of `L u = ℓ` in `Ω`, `u = g` on `∂Ω`: the boundary condition is carried
by membership of `u - g` in `H¹₀(Ω)`, so neither a trace operator nor any regularity of `∂Ω`
enters. For `g = 0` it is Lax--Milgram on `H¹₀(Ω)`, and the general case reduces to it: `u - g`
is the Lax--Milgram solution for the functional `v ↦ ℓ v - a(g, v)`. -/
theorem existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (g : W1p mu Omega 2)
    (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1p0Submodule mu Omega 2 ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v :=
  (existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_iff_existsUnique_w1p0
    hcoeff g ℓ).2 <| by
    simpa using hcoercive.existsUnique_forall_eq
      (ℓ - (energyFormH1L hcoeff g).comp (w1p0Submodule mu Omega 2).toSubmodule.subtypeL)

/-- **The energy estimate for two problems.** Let `u ∈ H¹(Ω)` satisfy `B(u, v) = ℓ(v)` for every
`v ∈ H¹₀(Ω)`, where `B` is the energy form of the coefficients `(a, b, c)` and satisfies
`C ‖w‖² ≤ B(w, w)` on `H¹₀(Ω)` with `0 < C`, and let `u' ∈ H¹(Ω)` satisfy `B'(u', v) = ℓ'(v)` for
the energy form `B'` of `(a', b', c')`. Let `u - u' - h ∈ H¹₀(Ω)` for some `h ∈ H¹(Ω)`. If `N ≥ 0`
bounds the functional `B(h, ·)` and `D ≥ 0` bounds the functional `B(u', ·) - B'(u', ·)` on
`H¹₀(Ω)`, then

`‖u - u' - h‖ ≤ (‖ℓ - ℓ'‖ + N + D) / C`.

One may take `N = ‖B‖ ‖h‖` (`TauCeti.PDE.abs_energyFormH1_le_norm_energyFormH1L_mul`). The second
energy form need not be coercive. With `u' = 0`, `ℓ' = 0` and `B' = B` this is the energy estimate
with boundary values `norm_sub_le_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`; for
perturbed coefficients, data and boundary values see
`TauCeti/Analysis/PDE/DirichletProblem/ContinuousDependence.lean`. -/
theorem norm_sub_sub_le_of_sub_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq
    {a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c' : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hC : 0 < C)
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    {ℓ ℓ' : StrongDual ℝ (W1p0 mu Omega 2)} {u u' h : W1p mu Omega 2} {N D : ℝ} (hN0 : 0 ≤ N)
    (hN : ∀ w : W1p0 mu Omega 2, |energyFormH1 a b c h (w : W1p mu Omega 2)| ≤ N * ‖w‖)
    (hD0 : 0 ≤ D)
    (hD : ∀ w : W1p0 mu Omega 2, |energyFormH1 a b c u' (w : W1p mu Omega 2) -
      energyFormH1 a' b' c' u' (w : W1p mu Omega 2)| ≤ D * ‖w‖)
    (huh : u - u' - h ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v)
    (hu' : ∀ v : W1p0 mu Omega 2, energyFormH1 a' b' c' u' (v : W1p mu Omega 2) = ℓ' v) :
    ‖u - u' - h‖ ≤ (‖ℓ - ℓ'‖ + N + D) / C := by
  -- Test both equations against `w = u - u' - h ∈ H¹₀(Ω)`:
  -- `B(w, w) = (ℓ - ℓ') w - (B(u', w) - B'(u', w)) - B(h, w)`.
  obtain ⟨w, hwu⟩ : ∃ w : W1p0 mu Omega 2, (w : W1p mu Omega 2) = u - u' - h :=
    ⟨⟨u - u' - h, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 huh⟩, rfl⟩
  have hw : energyFormH1 a b c (w : W1p mu Omega 2) w =
      (ℓ - ℓ') w - (energyFormH1 a b c u' w - energyFormH1 a' b' c' u' w) -
        energyFormH1 a b c h w := by
    rw [congrArg (fun z => energyFormH1 a b c z (w : W1p mu Omega 2)) hwu,
      energyFormH1_sub_left hcoeff, energyFormH1_sub_left hcoeff, sub_apply, ← hu w, ← hu' w]
    ring
  have hkey : C * ‖w‖ ^ 2 ≤ (‖ℓ - ℓ'‖ + N + D) * ‖w‖ := by
    have h₁ := hlower w
    rw [hw] at h₁
    linarith [(le_abs_self _).trans ((ℓ - ℓ').le_opNorm w), neg_abs_le
      (energyFormH1 a b c u' w - energyFormH1 a' b' c' u' w), hD w,
      neg_abs_le (energyFormH1 a b c h w), hN w]
  -- `C ‖w‖² ≤ K ‖w‖` with `0 ≤ K` gives `‖w‖ ≤ K / C`. The norm of `w` is taken through its
  -- coercion to `H¹(Ω)`, since `norm_nonneg w` at the `H¹₀(Ω)` instance is slow to unify.
  have hdiv : ∀ x K : ℝ, 0 ≤ x → 0 ≤ K → C * x ^ 2 ≤ K * x → x ≤ K / C := fun x K hx hK hxK =>
    (le_div_iff₀ hC).2 (by nlinarith only [hxK, hC, hK, hx])
  have hnorm : ‖(w : W1p mu Omega 2)‖ = ‖w‖ := Submodule.norm_coe w
  have hw0 : 0 ≤ ‖w‖ := by
    rw [← hnorm]
    exact norm_nonneg _
  have hK0 : 0 ≤ ‖ℓ - ℓ'‖ + N + D := add_nonneg (add_nonneg ((ℓ - ℓ').opNorm_nonneg) hN0) hD0
  calc ‖u - u' - h‖ = ‖w‖ := by rw [← hwu, hnorm]
    _ ≤ (‖ℓ - ℓ'‖ + N + D) / C := hdiv _ _ hw0 hK0 hkey

/-- **The energy estimate with boundary values.** Let the energy form satisfy `C ‖w‖² ≤ a(w, w)`
on `H¹₀(Ω)` with `C > 0`. If `u - g ∈ H¹₀(Ω)` and `a(u, v) = ℓ v` for every `v ∈ H¹₀(Ω)`, then

`‖u - g‖ ≤ (‖ℓ‖ + ‖a‖ ‖g‖) / C`,

where `‖a‖` is the norm of the energy form as a bounded bilinear form on `H¹(Ω)`. Hence
`‖u‖ ≤ ‖g‖ + (‖ℓ‖ + ‖a‖ ‖g‖) / C`: the solution depends boundedly on the boundary values and the
forcing, with a constant depending only on `C` and `‖a‖`. The estimate is stated for every
solution, so it does not presuppose uniqueness. It is the case `u' = 0` of
`norm_sub_sub_le_of_sub_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`. -/
theorem norm_sub_le_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hC : 0 < C)
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    {ℓ : StrongDual ℝ (W1p0 mu Omega 2)} {g u : W1p mu Omega 2}
    (hug : u - g ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v) :
    ‖u - g‖ ≤ (‖ℓ‖ + ‖energyFormH1L hcoeff‖ * ‖g‖) / C := by
  have hN (w : W1p0 mu Omega 2) :
      |energyFormH1 a b c g (w : W1p mu Omega 2)| ≤ ‖energyFormH1L hcoeff‖ * ‖g‖ * ‖w‖ := by
    rw [← Submodule.norm_coe w]
    exact abs_energyFormH1_le_norm_energyFormH1L_mul hcoeff g w
  have h := norm_sub_sub_le_of_sub_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq
    (a' := a) (b' := b) (c' := c) (u' := 0) (ℓ' := 0) hcoeff hC hlower
    (mul_nonneg (energyFormH1L hcoeff).opNorm_nonneg (norm_nonneg g)) hN le_rfl
    (fun w => by rw [sub_self, abs_zero, zero_mul]) (by rwa [sub_zero]) hu
    (fun v => by rw [energyFormH1_zero_left, zero_apply])
  -- Stated separately: `rw [sub_zero]` does not find the zero of the dual space in `‖ℓ - 0‖`.
  have hℓ : ℓ - 0 = ℓ := sub_zero ℓ
  rwa [sub_zero, hℓ, add_zero] at h

/-- **Dirichlet's principle.** Let the energy form be symmetric on `H¹(Ω)` and nonnegative on
`H¹₀(Ω)`, and let `u` solve `a(u, v) = ℓ v` for every `v ∈ H¹₀(Ω)`. Then for every
`w ∈ H¹₀(Ω)`,

`a(u, u) / 2 ≤ a(u + w, u + w) / 2 - ℓ w`.

If `u - g ∈ H¹₀(Ω)`, the functions `u + w` run over the affine space `g + H¹₀(Ω)` and
`ℓ ((u + w) - g) = ℓ (u - g) + ℓ w`, so this says that `u` minimizes the Dirichlet energy
`J(v) = a(v, v) / 2 - ℓ (v - g)` over `g + H¹₀(Ω)`. With no drift and an almost everywhere
symmetric principal coefficient the symmetry hypothesis is
`TauCeti.PDE.energyFormH1_comm_of_isSymm_ae`, and coercivity gives the nonnegativity. -/
theorem energyFormH1_self_div_two_le_of_forall_energyFormH1_eq
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hsymm : ∀ v w : W1p mu Omega 2, energyFormH1 a b c v w = energyFormH1 a b c w v)
    (hnonneg : ∀ w : W1p0 mu Omega 2,
      0 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    {ℓ : StrongDual ℝ (W1p0 mu Omega 2)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v)
    (w : W1p0 mu Omega 2) :
    energyFormH1 a b c u u / 2 ≤
      energyFormH1 a b c (u + (w : W1p mu Omega 2)) (u + (w : W1p mu Omega 2)) / 2 - ℓ w := by
  -- `a(u + w, u + w) = a(u, u) + 2 a(u, w) + a(w, w)` and `a(u, w) = ℓ w`.
  have hexp : energyFormH1 a b c (u + (w : W1p mu Omega 2)) (u + (w : W1p mu Omega 2)) =
      energyFormH1 a b c u u + 2 * ℓ w +
        energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2) := by
    rw [energyFormH1_add_left hcoeff, energyFormH1_add_right hcoeff,
      energyFormH1_add_right hcoeff, hsymm (w : W1p mu Omega 2) u, hu w]
    ring
  rw [hexp]
  linarith [hnonneg w]

/-- **Coercivity under the mass-floor condition** `β² < 4λδ`. A Young parameter between
`β²/(4δ)` and `λ` makes the gradient and value coefficients of Gårding's inequality positive, so
the energy form of a uniformly elliptic operator whose potential is at least `δ` is coercive on
`H¹₀(Ω)`. No domain boundedness, Poincaré inequality, or symmetry of the principal coefficient
is required. -/
theorem UniformlyEllipticOn.isCoercive_energyFormH1L0_of_mass_lower_bound
    [DecidableEq ι] {lam Lam beta gamma delta : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (hmass : beta ^ 2 < 4 * lam * delta)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsCoercive (energyFormH1L0 hcoeff) := by
  have hdelta : 0 < delta := by
    have : 0 < 4 * lam * delta := lt_of_le_of_lt (sq_nonneg beta) hmass
    exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num) h.pos)).mp this
  have hquot : beta ^ 2 / (4 * delta) < lam := by
    apply (div_lt_iff₀ (mul_pos (by norm_num) hdelta)).mpr
    nlinarith [hmass]
  obtain ⟨eps, hlo, hhi⟩ := exists_between hquot
  have heps : 0 < eps := lt_of_le_of_lt (by positivity) hlo
  have hdefect : beta ^ 2 / (4 * eps) < delta := by
    apply (div_lt_iff₀ (mul_pos (by norm_num) heps)).mpr
    have hmul := (div_lt_iff₀ (mul_pos (by norm_num) hdelta)).mp hlo
    nlinarith [hmul]
  exact isCoercive_energyFormH1L0 hcoeff (lt_min (sub_pos.mpr hhi) (sub_pos.mpr hdefect))
    (fun w => h.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound_with_parameter ha hb hc
      hb_bound hc_bound hc_lower heps w)

/-- Existence and uniqueness on an arbitrary open domain under the mass-floor condition
`β² < 4λδ`, which makes the energy form coercive
(`TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_mass_lower_bound`). No domain
boundedness, Poincaré inequality, or symmetry of the principal coefficient is required. -/
theorem UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound
    [DecidableEq ι] {lam Lam beta gamma delta : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (hmass : beta ^ 2 < 4 * lam * delta) (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega 2, IsWeakSolutionDirichlet a b c f u := by
  have hcoeff := memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
    (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound
  exact existsUnique_isWeakSolutionDirichlet hcoeff
    (h.isCoercive_energyFormH1L0_of_mass_lower_bound ha hb hc hb_bound hc_bound hc_lower hmass
      hcoeff) f

/-! ### Domains of finite measure -/

/-- **Weak solvability of the Dirichlet problem on a domain of finite measure.** On a domain `Ω`
of finite measure, let `a` be measurable and uniformly elliptic, and let `c` be measurable, bounded
and nonnegative. For every `ℓ ∈ H⁻¹(Ω)` there is exactly one `w ∈ H¹₀(Ω)` with

`a(w, v) = ℓ v` for every `v ∈ H¹₀(Ω)`,

the weak solution of `-∂ᵢ(aⁱʲ ∂ⱼw) + c w = ℓ` in `Ω`, `w = 0` on `∂Ω`. The energy form is
coercive on `H¹₀(Ω)` by the Poincaré inequality, so this is Lax--Milgram. For example `ℓ` may be
the divergence-form datum `TauCeti.PDE.divergenceForcing F`. -/
theorem UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_measure_ne_top
    [DecidableEq ι] [Nonempty ι] {lam Lam gamma : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (hOmega : mu Omega ≠ ∞)
    (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    ∃! w : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 c (w : W1p mu Omega 2) (v : W1p mu Omega 2) = ℓ v := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  set ν := mu.restrict (Omega : Set (EuclideanSpace ℝ ι))
  obtain ⟨P, hPfin, hP⟩ : ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ v : W1p0 mu Omega 2,
      eLpNorm (W1p.value (v : W1p mu Omega 2)) 2 ν ≤ P * ‖W1p.gradient (v : W1p mu Omega 2)‖ₑ :=
    ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hfin, sub_zero]; positivity) hOmega), fun v =>
      W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (mu := mu) (p := 2) (q := 2)
        hOmega le_rfl (δ := 0) (by simp) (by rw [hfin]; positivity) v.property⟩
  have hPR : ∀ v : W1p0 mu Omega 2,
      ‖W1p.value (v : W1p mu Omega 2)‖ ≤ P.toReal * ‖W1p.gradient (v : W1p mu Omega 2)‖ :=
    fun v => by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top hPfin eNorm_ne_top) (hP v)
      rwa [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_def] at this
  -- The energy form is coercive on `H¹₀(Ω)`, by the Poincaré inequality.
  have hcoeff := h.memLp_energyIntegrand_zero_drift ha hc hc_bound
  have hlower : ∀ w : W1p0 mu Omega 2, lam / (P.toReal ^ 2 + 1) * ‖w‖ ^ 2 ≤
      energyFormH1 a 0 c (w : W1p mu Omega 2) (w : W1p mu Omega 2) := fun w =>
    h.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (b := 0) ha hc (fun _ _ => rfl)
      hc_bound hc_nonneg (hPR w)
  have hcoer : IsCoercive (energyFormH1L0 hcoeff) :=
    isCoercive_energyFormH1L0 hcoeff (by have := h.pos; positivity) hlower
  simpa only [energyFormH1L0_apply] using hcoer.existsUnique_forall_eq ℓ

/-- **The Dirichlet problem with a divergence datum on a domain of finite measure.** Let `a` be
measurable and uniformly elliptic on a domain `Ω` of finite measure. For every
`H ∈ L²(Ω; ℝⁿ)` the problem `-∂ᵢ(aⁱʲ ∂ⱼv) = ∂ᵢHⁱ` in `Ω`, `v = 0` on `∂Ω`, has a weak solution
`v ∈ H¹₀(Ω)`: `a(v, w) = -∫_Ω ⟪H, ∇w⟫` for every `w ∈ H¹₀(Ω)`. This is the case
`ℓ = TauCeti.PDE.divergenceForcing H` of
`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_measure_ne_top`. -/
theorem UniformlyEllipticOn.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top
    [DecidableEq ι] [Nonempty ι] {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (hOmega : mu Omega ≠ ∞)
    {H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hH : MemLp H 2 (mu.restrict Omega)) :
    ∃ v : W1p0 mu Omega 2, ∀ w : W1p0 mu Omega 2,
      energyFormH1 a 0 0 (v : W1p mu Omega 2) (w : W1p mu Omega 2) =
        -∫ x in Omega, ⟪H x, W1p.gradient (w : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  obtain ⟨v, hv, -⟩ := h.existsUnique_forall_energyFormH1_eq_of_measure_ne_top (c := 0)
    (gamma := 0) ha aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => le_rfl) hOmega
    (divergenceForcing (hH.toLp H))
  exact ⟨v, fun w => (hv w).trans (divergenceForcing_toLp_apply hH w)⟩

open Metric in
/-- **The Dirichlet problem with a small drift on a ball.** Let `a` be measurable and uniformly
elliptic on `B = B(x₀, ρ)` with constants `λ, Λ`, let `b` be measurable with `‖b‖ ≤ β` on `B` and
`2βρ ≤ λ`, and let `c` be measurable, bounded and nonnegative on `B`. For every `ℓ ∈ H⁻¹(B)`
there is exactly one `w ∈ H¹₀(B)` with `a(w, v) = ℓ v` for every `v ∈ H¹₀(B)`, the weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw + c w = ℓ` in `B`, `w = 0` on `∂B`.

The Poincaré inequality `‖v‖_{L²} ≤ ρ ‖∇v‖_{L²}` on `H¹₀(B)`
(`TauCeti.W1p.norm_value_le_mul_norm_gradient_of_eq_ball`) makes the drift small, so the energy form
is coercive on `H¹₀(B)`
(`TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_poincare`), and this is
Lax--Milgram. For example `ℓ` may be `v ↦ ∫_B f v` for `f ∈ Lʳ(B)`
(`TauCeti.W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp`) or the divergence-form datum
`TauCeti.PDE.divergenceForcing F`. -/
theorem UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_ball [DecidableEq ι] [Nonempty ι]
    {lam Lam beta gamma : ℝ} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ}
    (h : UniformlyEllipticOn (ball x₀ ρ) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict (ball x₀ ρ)))
    (hb : AEStronglyMeasurable b (mu.restrict (ball x₀ ρ)))
    (hc : AEStronglyMeasurable c (mu.restrict (ball x₀ ρ)))
    (hb_bound : ∀ x ∈ ball x₀ ρ, ‖b x‖ ≤ beta) (hc_bound : ∀ x ∈ ball x₀ ρ, ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ ball x₀ ρ, 0 ≤ c x) (hsmall : 2 * beta * ρ ≤ lam) (hρ : 0 < ρ)
    (ℓ : StrongDual ℝ (W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)) :
    ∃! w : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2, ∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
      energyFormH1 a b c (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)
        (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = ℓ v := by
  have hbeta : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ (mem_ball_self hρ))
  have hcoeff := memLp_energyIntegrand_of_bounds (Omega := ⟨ball x₀ ρ, isOpen_ball⟩)
    h.upper_nonneg ha hb hc (fun x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound
  have hcoer : IsCoercive (energyFormH1L0 hcoeff) :=
    isCoercive_energyFormH1L0 hcoeff
      (energyFormH1_poincare_constant_pos hbeta hρ.le (by linarith [h.pos])) fun w =>
        h.mul_norm_sq_le_energyFormH1_self_of_poincare (Omega := ⟨ball x₀ ρ, isOpen_ball⟩) ha hb
          hc hb_bound hc_bound hc_nonneg
          (W1p.norm_value_le_mul_norm_gradient_of_eq_ball hρ rfl w.property)
  simpa only [energyFormH1L0_apply] using hcoer.existsUnique_forall_eq ℓ

/-- **Weak solvability of the Dirichlet problem with `Lʳ` data.** Let `n ≥ 1` be the dimension
and let `r > 1` with `n (2 - r) < 2 r`, that is `r > 2n/(n + 2)`. On a domain `Ω` of finite
measure, let `a` be measurable and uniformly elliptic, and let `c` be measurable, bounded and
nonnegative. For every `f ∈ Lʳ(Ω)` there is exactly one `w ∈ H¹₀(Ω)` with

`a(w, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`,

the weak solution of `-∂ᵢ(aⁱʲ ∂ⱼw) + c w = f` in `Ω`, `w = 0` on `∂Ω`. Unlike
`TauCeti.PDE.existsUnique_isWeakSolutionDirichlet`, the data need not be square integrable. The
range `r > max 1 (2n/(n + 2))` is the one in which `v ↦ ∫_Ω f v` is continuous on `H¹₀(Ω)`
(`TauCeti.W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp`). -/
theorem UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_setIntegral_of_memLp
    [DecidableEq ι] [Nonempty ι] {lam Lam gamma : ℝ} {r : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (hOmega : mu Omega ≠ ∞)
    (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) * (2 - r) < 2 * r)
    (hf : MemLp f r (mu.restrict Omega)) :
    ∃! w : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 c (w : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  obtain ⟨ℓ, hℓ⟩ := W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp hOmega hr
    (by rwa [finrank_euclideanSpace]) hf
  simpa only [hℓ] using
    h.existsUnique_forall_energyFormH1_eq_of_measure_ne_top ha hc hc_bound hc_nonneg hOmega ℓ

/-! ### Solutions for `Lᵖ` divergence data -/

/-- The difference of two weak solutions in `H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢGⁱ` with data
`G₁, G₂ ∈ L²(Ω; ℝⁿ)` is the weak solution with datum `G₁ - G₂`. -/
theorem UniformlyEllipticOn.forall_energyFormH1_sub_eq_divergence [DecidableEq ι] {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {G₁ G₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hG₁ : MemLp G₁ 2 (mu.restrict Omega))
    (hG₂ : MemLp G₂ 2 (mu.restrict Omega)) {u₁ u₂ : W1p0 mu Omega 2}
    (hu₁ : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u₁ : W1p mu Omega 2) (v : W1p mu Omega 2) =
      -∫ x in Omega, ⟪G₁ x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu)
    (hu₂ : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u₂ : W1p mu Omega 2) (v : W1p mu Omega 2) =
      -∫ x in Omega, ⟪G₂ x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) :
    ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 ((u₁ - u₂ : W1p0 mu Omega 2) : W1p mu Omega 2) (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪(G₁ - G₂) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := fun v => by
  have hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega) := by
    simpa using memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
      h.upper_nonneg ha aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx eta xi => h.upper_bound hx eta xi) (fun _ _ => by simp) (fun _ _ => by simp)
  rw [Submodule.coe_sub, energyFormH1_sub_left (b := 0) (c := 0) hcoeff, hu₁ v, hu₂ v,
    neg_sub_neg, ← integral_sub (hG₂.integrable_inner_of_holderConjugate (Lp.memLp _))
      (hG₁.integrable_inner_of_holderConjugate (Lp.memLp _)), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply, inner_sub_left, neg_sub]

/-- A weak solution in `H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢGⁱ`, read in `W^{1,p}_0(Ω)` for `p ≤ 2`,
satisfies the equation against every `v ∈ W^{1,q}_0(Ω)` with `q ≥ 2`. -/
theorem energyFormIntegral_jetField_ofExponentLEL_eq_divergence
    [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))]
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp2 : p ≤ 2) (h2q : 2 ≤ q) {u : W1p0 mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      -∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu)
    (v : W1p0 mu Omega q) :
    energyFormIntegral (mu.restrict Omega) a 0 0
        (jetField (W1p.ofExponentLEL hp2 (u : W1p mu Omega 2))) (jetField (v : W1p mu Omega q)) =
      -∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu := by
  have huv := hu ⟨_, W1p.ofExponentLE_mem_w1p0Submodule h2q v.property⟩
  have hjv : jetField (W1p.ofExponentLE h2q (v : W1p mu Omega q)) =
      jetField (v : W1p mu Omega q) := funext fun x => by
    simp only [jetField_apply, W1p.coeFn_value_ofExponentLE, W1p.coeFn_gradient_ofExponentLE]
  have hju : jetField (W1p.ofExponentLEL hp2 (u : W1p mu Omega 2)) =
      jetField (u : W1p mu Omega 2) := funext fun x => by
    simp only [jetField_apply, W1p.ofExponentLEL_apply, W1p.coeFn_value_ofExponentLE,
      W1p.coeFn_gradient_ofExponentLE]
  rw [energyFormH1_def, ← energyFormIntegral_def, W1p.coeFn_gradient_ofExponentLE] at huv
  rw [hju, ← hjv]
  exact huv

open Filter Topology in
/-- **Extension of an `Lᵖ` estimate from square integrable data.** Let `p ≤ 2` and `q` be Hölder
conjugate exponents, so that `q ≥ 2`, and let `Ω` have finite measure. If every weak solution in
`H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢGⁱ` with `G ∈ L²(Ω; ℝⁿ)` satisfies `‖∇u‖_{Lᵖ} ≤ D ‖G‖_{Lᵖ}`,
then for every `F ∈ Lᵖ(Ω; ℝⁿ)` there is `u ∈ W^{1,p}_0(Ω)` with `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every
`v ∈ W^{1,q}_0(Ω)` and `‖∇u‖_{Lᵖ} ≤ D ‖F‖_{Lᵖ}`: the limit of the solutions for simple data
`Gₙ → F`. -/
theorem exists_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le
    [DecidableEq ι] [Nonempty ι] {lam Lam : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp2 : p ≤ 2)
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (hOmega : mu Omega ≠ ∞) {D : ℝ≥0∞}
    (hD : D ≠ ∞)
    (hest : ∀ {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega 2},
      MemLp G 2 (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪G x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      eLpNorm (W1p.gradient (u : W1p mu Omega 2)) p (mu.restrict Omega) ≤
        D * eLpNorm G p (mu.restrict Omega))
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hF : MemLp F p (mu.restrict Omega)) :
    ∃ u : W1p0 mu Omega p,
      (∀ v : W1p0 mu Omega q, energyFormIntegral (mu.restrict Omega) a 0 0
          (jetField (u : W1p mu Omega p)) (jetField (v : W1p mu Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu) ∧
      eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) ≤
        D * eLpNorm F p (mu.restrict Omega) := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set _)) := isFiniteMeasure_restrict.2 hOmega
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  have h2q : 2 ≤ q := ENNReal.inv_le_inv.1 <| ENNReal.HolderConjugate.one_sub_inv p q ▸
    ENNReal.one_sub_inv_two ▸ tsub_le_tsub_left (ENNReal.inv_le_inv.2 hp2) 1
  -- Solve for simple, hence square integrable, data `Gₙ → F`; read the solutions in `W^{1,p}`.
  choose G hGF hGp using fun n : ℕ => hF.exists_simpleFunc_eLpNorm_sub_lt hp_top
    (ε := (n : ℝ≥0∞)⁻¹) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  have hG2 : ∀ n, MemLp (G n) 2 (mu.restrict Omega) := fun n => (G n).memLp_of_isFiniteMeasure ..
  have hGF' : ∀ {n N : ℕ}, N ≤ n → eLpNorm (F - ⇑(G n)) p (mu.restrict Omega) ≤ (N : ℝ≥0∞)⁻¹ :=
    fun hn => (hGF _).le.trans (ENNReal.inv_le_inv.2 (Nat.cast_le.2 hn))
  have hinv : Tendsto (fun N : ℕ => (N : ℝ≥0∞)⁻¹) atTop (𝓝 0) := ENNReal.tendsto_inv_nat_nhds_zero
  choose U hU using fun n => h.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top ha hOmega
    (hG2 n)
  set W : ℕ → W1p mu Omega p := fun n => W1p.ofExponentLEL hp2 (U n : W1p mu Omega 2)
  have hWgrad : ∀ u : W1p mu Omega 2, eLpNorm (W1p.gradient (W1p.ofExponentLEL hp2 u)) p
      (mu.restrict Omega) = eLpNorm (W1p.gradient u) p (mu.restrict Omega) := fun u => by
    rw [W1p.ofExponentLEL_apply, W1p.coeFn_gradient_ofExponentLE]
  -- The gradients of the `Wₙ` are Cauchy in `Lᵖ(Ω)`, so the `Wₙ` converge in `W^{1,p}_0(Ω)`.
  have hcau : CauchySeq fun n => W1p.gradient (W n) := by
    refine EMetric.cauchySeq_iff_le_tendsto_0.2 ⟨_, fun n m N hn hm => ?_, by
      simpa only [add_zero, mul_zero] using ENNReal.Tendsto.const_mul (hinv.add hinv) (Or.inr hD)⟩
    rw [eDist_eq_eNorm_sub, ← W1p.gradient_sub, ← map_sub, ← Submodule.coe_sub, Lp.eNorm_def,
      hWgrad]
    refine (hest ((hG2 n).sub (hG2 m)) (h.forall_energyFormH1_sub_eq_divergence ha (hG2 n) (hG2 m)
      (hU n) (hU m))).trans ?_
    rw [← sub_sub_sub_cancel_left _ _ F]
    gcongr
    exact (eLpNorm_sub_le Fact.out).trans (add_le_add (hGF' hm) (hGF' hn))
  obtain ⟨w, hwmem, hw⟩ := W1p.exists_mem_w1p0Submodule_tendsto_of_cauchySeq_gradient hp_top hOmega
    (fun n => by simpa only [W, W1p.ofExponentLEL_apply] using
      W1p.ofExponentLE_mem_w1p0Submodule hp2 (U n).property) hcau
  refine ⟨⟨w, hwmem⟩, fun v => ?_, ?_⟩
  · -- The equation holds for each `Wₙ` with datum `Gₙ`; pass to the limit on both sides.
    refine tendsto_nhds_unique ?_ (TauCeti.tendsto_integral_inner_of_tendsto_eLpNorm_sub hF hGp
      (Lp.memLp _) (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
        (fun _ => zero_le) fun _ => hGF' le_rfl)).neg
    simpa only [W, Function.comp_def,
      energyFormIntegral_jetField_ofExponentLEL_eq_divergence hp2 h2q (hU _) v] using
      ((h.continuous_energyFormIntegral_jetField_left ha (v : W1p mu Omega q)).tendsto w).comp hw
  · -- Pass the bound `‖∇Wₙ‖ ≤ D ‖Gₙ‖ ≤ D (‖F‖ + 1 / n)` to the limit.
    have hgrad := (((W1p.gradientL (p := p)).continuous.tendsto w).comp hw).eNorm
    simp only [Function.comp_def, W1p.gradientL_apply, Lp.eNorm_def] at hgrad
    have h0 := ENNReal.Tendsto.const_mul (hinv.const_add (eLpNorm F p (mu.restrict Omega)))
      (Or.inr hD)
    refine le_of_tendsto_of_tendsto' hgrad (by rwa [add_zero] at h0) fun n => ?_
    rw [hWgrad]
    refine (hest (hG2 n) (hU n)).trans ?_
    rw [← sub_sub_cancel F (G n)]
    gcongr
    exact (eLpNorm_sub_le Fact.out).trans (add_le_add le_rfl (hGF' le_rfl))

/-! ### The Laplacian model -/

/-- The energy form of the Laplacian model `-Δ` (`a = 1`, no drift, no mass) is the Dirichlet
form `∫_Ω ∇v · ∇u`. -/
@[simp] theorem energyFormH1_one_zero_zero_apply [DecidableEq ι] (u v : W1p mu Omega 2) :
    energyFormH1 (fun _ => 1) 0 0 u v =
      ∫ x in Omega, W1p.gradient v x ⬝ᵥ W1p.gradient u x ∂mu := by
  rw [energyFormH1_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp)

open scoped InnerProductSpace in
/-- The energy form of the Laplacian model `-Δ` is the `L²` inner product of the gradients,
`⟪∇u, ∇v⟫_{L²(Ω)}`. -/
theorem energyFormH1_one_zero_zero_eq_inner [DecidableEq ι] (u v : W1p mu Omega 2) :
    energyFormH1 (fun _ => 1) 0 0 u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  rw [energyFormH1_one_zero_zero_apply, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp [EuclideanSpace.inner_eq_star_dotProduct])

/-- The energy form of the Laplacian model `-Δ` is symmetric. -/
theorem energyFormH1_one_zero_zero_comm [DecidableEq ι] (u v : W1p mu Omega 2) :
    energyFormH1 (fun _ => 1) 0 0 u v = energyFormH1 (fun _ => 1) 0 0 v u := by
  rw [energyFormH1_one_zero_zero_eq_inner, energyFormH1_one_zero_zero_eq_inner, real_inner_comm]

/-- The Gårding inequality of the Laplacian model `-Δ`:
`min 1 ω ‖v‖²_{H¹} ≤ ∫_Ω |∇v|² + ω ‖v‖²_{L²}` for every `ω`. -/
theorem min_mul_norm_sq_le_energyFormH1_one_zero_zero_add [DecidableEq ι] (omega : ℝ)
    (v : W1p mu Omega 2) :
    min 1 omega * ‖v‖ ^ 2 ≤
      energyFormH1 (fun _ => 1) 0 0 v v + omega * ‖W1p.value v‖ ^ 2 := by
  rw [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  nlinarith [min_le_left 1 omega, min_le_right 1 omega, sq_nonneg ‖W1p.value v‖,
    sq_nonneg ‖W1p.gradient v‖]

open scoped InnerProductSpace in
/-- The energy form of `-Δ + c` (`a = 1`, no drift, constant mass `c`) is the Dirichlet form of
`-Δ` plus `c` times the `L²` inner product of the values. -/
theorem energyFormH1_one_zero_const [DecidableEq ι] (c : ℝ) (u v : W1p mu Omega 2) :
    energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 (fun _ => c) u v =
      energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 u v + c * ⟪W1p.value u, W1p.value v⟫_ℝ := by
  simpa only [Pi.zero_apply, neg_mul, sub_neg_eq_add, zero_add] using
    energyFormH1_mass_sub_const (c := 0)
      (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega) 1) (-c) u v

/-- The weak formulation of the Laplacian model `-Δ` is the classical one: `u ∈ H¹₀(Ω)` solves
`-Δu = f` weakly exactly when `∫_Ω ∇v · ∇u = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`. -/
theorem isWeakSolutionDirichlet_one_zero_zero_iff [DecidableEq ι]
    (f : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p0 mu Omega 2) :
    IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u ↔
      ∀ v : W1p0 mu Omega 2,
        ∫ x in Omega, W1p.gradient (v : W1p mu Omega 2) x ⬝ᵥ
            W1p.gradient (u : W1p mu Omega 2) x ∂mu
          = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  simp only [isWeakSolutionDirichlet_iff, energyFormH1_one_zero_zero_apply]

end Domain

/-! ### Existence on a slab- or ball-contained domain -/

section Euclidean

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {lam Lam beta gamma : ℝ}

namespace UniformlyEllipticOn

/-- **Existence and uniqueness for a domain trapped in a slab.** If `Ω ⊆ ℝ^{n+1}` lies between
the hyperplanes `xᵢ = s` and `xᵢ = t`, the principal part is uniformly elliptic with constants
`λ ≤ Λ`, the drift is bounded by `β`, the mass coefficient is bounded by `γ` and nonnegative,
and the drift is small in the sense `β(t - s) < λ`, then the Dirichlet problem has exactly one
weak solution for every `f ∈ L²(Ω)`. The Poincaré constant of the slab is its width, and the
domain need not be bounded: boundedness in one direction is enough. Neither `0 ≤ β` nor `s ≤ t`
is assumed, since either failing forces `Ω` to be empty. -/
theorem existsUnique_isWeakSolutionDirichlet_of_subset_slab
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {i : Fin (n + 1)} {s t : ℝ}
    (hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc s t)
    (hsmall : beta * (t - s) < lam)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : W1p0 volume Omega 2, IsWeakSolutionDirichlet a b c f u := by
  -- Run the argument with the drift bound `max β 0` and the slab `Icc s (max s t)`.
  have hsmall' : max beta 0 * (max s t - s) < lam := by
    have := max_mul_max_lt_of_mul_lt h.pos hsmall
    have e : max (t - s) 0 = max s t - s := by
      rcases le_total s t with hst | hst <;> simp [hst]
    rwa [e] at this
  exact existsUnique_isWeakSolutionDirichlet_of_mul_norm_sq_le
    (memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
      (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound)
    (energyFormH1_poincare_constant_pos (le_max_right beta 0)
      (sub_nonneg.2 (le_max_left s t)) hsmall')
    (fun w => mul_norm_sq_le_energyFormH1_self_of_subset_slab h ha hb hc
      (fun x hx => (hb_bound x hx).trans (le_max_left beta 0)) hc_bound hc_nonneg
      (fun x hx => Icc_subset_Icc_right (le_max_right s t) (hslab x hx)) w.property) f

/-- **Coercivity on a domain inside a ball.** For `Ω ⊆ B(z, R) ⊆ ℝ^{n+1}` with a uniformly
elliptic principal part, a drift bounded by `β`, a bounded nonnegative mass coefficient and the
smallness condition `2βR < λ`, the energy form is coercive on `H¹₀(Ω)`. The Poincaré constant
used is the diameter bound `2R`, not the sharp one, so the smallness condition is not sharp
either. Neither `0 ≤ β` nor `0 ≤ R` is assumed, since either failing forces `Ω` to be empty. -/
theorem isCoercive_energyFormH1L0_of_subset_ball
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : beta * (2 * R) < lam)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (volume.restrict Omega)) :
    IsCoercive (energyFormH1L0 hcoeff) := by
  -- Run the argument with the drift bound `max β 0` and the radius `max R 0`.
  have hsmall' : max beta 0 * (2 * max R 0) < lam := by
    exact max_mul_two_mul_max_lt_of_mul_two_mul_lt h.pos hsmall
  exact isCoercive_energyFormH1L0 hcoeff
    (energyFormH1_poincare_constant_pos (le_max_right beta 0) (by positivity) hsmall')
    fun w => mul_norm_sq_le_energyFormH1_self_of_subset_ball h ha hb hc
      (fun x hx => (hb_bound x hx).trans (le_max_left beta 0)) hc_bound hc_nonneg
      (hball.trans (Metric.ball_subset_ball (le_max_left R 0))) w.property

/-- **Existence and uniqueness for a domain inside a ball.** For `Ω ⊆ B(z, R) ⊆ ℝ^{n+1}` with a
uniformly elliptic principal part, a drift bounded by `β`, a bounded nonnegative mass
coefficient and the smallness condition `2βR < λ`, the Dirichlet problem has exactly one weak
solution for every `f ∈ L²(Ω)`. The energy form is coercive by
`TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball`. -/
theorem existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : beta * (2 * R) < lam)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : W1p0 volume Omega 2, IsWeakSolutionDirichlet a b c f u := by
  have hcoeff := memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
    (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound
  exact existsUnique_isWeakSolutionDirichlet hcoeff
    (h.isCoercive_energyFormH1L0_of_subset_ball ha hb hc hb_bound hc_bound hc_nonneg hball hsmall
      hcoeff) f

/-- **The Dirichlet problem with boundary values in `H¹(Ω)`, for a domain inside a ball.** Under
the hypotheses of
`TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball`, for every
`ℓ ∈ H⁻¹(Ω)` and every `g ∈ H¹(Ω)` there is exactly one `u ∈ H¹(Ω)` with `u - g ∈ H¹₀(Ω)` and
`a(u, v) = ℓ v` for every `v ∈ H¹₀(Ω)`: the weak solution of `L u = ℓ` in `Ω`, `u = g` on
`∂Ω`. For `f ∈ L²(Ω)` the forcing `v ↦ ∫_Ω f v` is `TauCeti.PDE.dirichletForcing f`. -/
theorem existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : beta * (2 * R) < lam) (ℓ : StrongDual ℝ (W1p0 volume Omega 2))
    (g : W1p volume Omega 2) :
    ∃! u : W1p volume Omega 2, u - g ∈ w1p0Submodule volume Omega 2 ∧
      ∀ v : W1p0 volume Omega 2, energyFormH1 a b c u (v : W1p volume Omega 2) = ℓ v := by
  have hcoeff := memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
    (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound
  exact existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq hcoeff
    (h.isCoercive_energyFormH1L0_of_subset_ball ha hb hc hb_bound hc_bound hc_nonneg hball hsmall
      hcoeff) g ℓ

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace in
/-- **Weak solvability of the Dirichlet problem with a nonnegative zero-order term on a bounded
domain.** The Dirichlet problem `-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f - div G` in `Ω`, `u = g` on `∂Ω`, with `a`
uniformly elliptic and measurable on `Ω`, `c` measurable with `0 ≤ c ≤ γ`, `f ∈ L²(Ω)` and
`G ∈ L²(Ω; ℝ^{n+1})`, has exactly one weak solution on a bounded `Ω`: exactly one `u ∈ H¹(Ω)` with
`u - g ∈ H¹₀(Ω)` and `∫_Ω ⟨a ∇u, ∇v⟩ + ∫_Ω c u v = ∫_Ω ⟨G, ∇v⟩ + ∫_Ω f v` for every
`v ∈ H¹₀(Ω)`. The energy form is coercive on `H¹₀(Ω)` since `Ω` lies in a ball, and Lax–Milgram
applies, by
`UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball`. -/
theorem existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_isBounded
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    (hf : MemLp f 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (g : W1p volume Omega 2) :
    ∃! u : W1p volume Omega 2, u - g ∈ w1p0Submodule volume Omega 2 ∧
      ∀ v : W1p0 volume Omega 2, energyFormH1 a 0 c u (v : W1p volume Omega 2) =
        (∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) +
          ∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x := by
  -- The right-hand side as a functional on `H¹₀(Ω)`.
  set ℓ := dirichletForcing (hf.toLp f) - divergenceForcing (hG.toLp G)
  have hℓ : ∀ v : W1p0 volume Omega 2, ℓ v =
      (∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) +
        ∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x := fun v => by
    rw [sub_apply, divergenceForcing_toLp_apply hG,
      dirichletForcing_apply_eq_setIntegral, sub_neg_eq_add, add_comm]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  obtain ⟨R, hR⟩ := hOmega.subset_ball 0
  obtain ⟨u, ⟨hu0, hu⟩, huniq⟩ :=
    h.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
      (b := 0) (beta := 0) ha aestronglyMeasurable_const hc (fun _ _ => by simp) hc_bound
      hc_nonneg hR (by simpa using h.pos) ℓ g
  exact ⟨u, ⟨hu0, fun v => (hu v).trans (hℓ v)⟩,
    fun u' hu' => huniq u' ⟨hu'.1, fun v => (hu'.2 v).trans (hℓ v).symm⟩⟩

end UniformlyEllipticOn

/-! ### The Poisson problem -/

/-- **The Poisson problem on a ball-contained domain.** For `Ω ⊆ B(z, R) ⊆ ℝ^{n+1}` and every
`f ∈ L²(Ω)` there is exactly one `u ∈ H¹₀(Ω)` solving `-Δu = f` in `Ω`, `u = 0` on `∂Ω`,
weakly. This is the constant-coefficient case `a = 1`, `b = 0`, `c = 0` of
`TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball`, where the
drift smallness condition is vacuous; unfolded through
`TauCeti.PDE.isWeakSolutionDirichlet_one_zero_zero_iff` the equation reads
`∫_Ω ∇v · ∇u = ∫_Ω f v`. -/
theorem existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : W1p0 volume Omega 2, IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u :=
  UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const aestronglyMeasurable_const
    aestronglyMeasurable_const (beta := 0) (fun _ _ => by simp) (gamma := 0)
    (fun _ _ => by simp) (fun _ _ => le_rfl) hball (by simp) f

/-- **The energy form of `-Δ` is coercive on a bounded domain.** On a bounded open
`Ω ⊆ ℝ^{n+1}` the coefficients of `-Δ` satisfy the integrability condition of the energy form, and
the form is coercive on `H¹₀(Ω)` by the Poincaré inequality on a ball containing `Ω`. -/
theorem exists_isCoercive_laplacian_of_isBounded
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ hcoeff : MemLp (fun x ↦ energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      IsCoercive (energyFormH1L0 hcoeff) := by
  have h1 := uniformlyEllipticOn_const_one_one (n := Fin (n + 1))
    (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hcoeff := memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0) (beta := 0)
    (gamma := 0) h1.upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi ↦ h1.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 0
  exact ⟨hcoeff, UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball h1
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hball
    (by simp) hcoeff⟩

/-- The weak solution in `H¹₀(Ω)` of `-Δw = h`, for a domain `Ω` contained in a ball and a
right-hand side `h` in `L²(Ω)`, tested against `H¹₀(Ω)`. -/
theorem exists_energyFormH1_eq_integral_of_subset_ball
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hh : MemLp h 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃ u : W1p0 volume Omega 2, ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ => 1) 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        ∫ x in Omega, h x * W1p.value (v : W1p volume Omega 2) x := by
  obtain ⟨u, hu, -⟩ := existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hball
    (hh.toLp h)
  refine ⟨u, fun v => ?_⟩
  have h1 := (isWeakSolutionDirichlet_iff _ _).1 hu v
  refine h1.trans (integral_congr_ae ?_)
  filter_upwards [hh.coeFn_toLp] with x hx
  rw [hx]

end Euclidean

end PDE

end TauCeti
