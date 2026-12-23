/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Analysis.Calculus.DifferentialForm.PhaseForm
public import TauCeti.Analysis.Calculus.DifferentialForm.TwistedDifferential
public import TauCeti.LinearAlgebra.Complex.LinearPart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Topology.Algebra.GroupWithZero.DivId
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The cutoff current of an abelian Higgs pair

Let `(a, α)` be a pair consisting of an imaginary connection form `a = i b` on a trivial
Hermitian line and a section `α`, so that the covariant derivative is `∇_a α = dα + i b α`.
Write `s = |α|²`. Away from the zeros of `α` the pair has the gauge-invariant phase form

`τ = Im (conj α ∇_a α) / s = Im (α⁻¹ dα) + b`,

whose first summand is the differential of a local branch of `arg α`. So `b - τ` is the connection
form of the canonical connection of `α`, for which `α / |α|` is parallel; it is flat
(`extDeriv_sub_covariantPhaseForm`), and `|τ| ≤ |∇_a α| / |α|`
(`norm_covariantPhaseForm_le_norm_covariantDeriv_div`). The modulus is governed by
the real part instead: `ds = 2 Re (conj α ∇_a α)`, so `|ds| ≤ 2 |α| |∇_a α|`
(`fderiv_norm_sq_apply_eq_re_conj_mul_covariantDeriv`,
`norm_fderiv_norm_sq_le_mul_norm_covariantDeriv`), while `|dα| ≤ |∇_a α| + |b| |α|`
(`norm_fderiv_le_norm_covariantDeriv_add`). A gauge transformation
`(b, α) ↦ (b - dθ, exp (i θ) α)` by a phase `θ : E → ℝ` multiplies `∇_a α` by `exp (i θ)`
(`covariantDeriv_exp_mul`, `norm_covariantDeriv_exp_mul`). In Taubes's passage from
Seiberg–Witten solutions to pseudoholomorphic curves, `α` is the component of the rescaled
spinor along the canonical unit spinor, its zero set concentrates along the limiting curve, and
the curvature `i F_a = -db` is compared with the current of that curve through the **cutoff
current**

`Θ = i F_a + d(χ(s) τ)`,

where `χ` is a cutoff function vanishing near `0` and equal to `1` above a threshold `c`, and
`χ(s) τ` is extended by zero across the zeros of `α`. This file constructs `Θ` and proves:

* `χ(s) τ` and `Θ` are smooth (`contDiff_cutoffPhaseForm`, `contDiff_cutoffCurrent`);
* `Θ` is closed (`extDeriv_cutoffCurrent`);
* `Θ` vanishes where `s > c`, because there `dτ = db`; hence its support lies in `{s ≤ c}`
  (`tsupport_cutoffCurrent_subset`), and it has compact support when `s > c` outside a compact
  set (`hasCompactSupport_cutoffCurrent`);
* `Θ` and `χ(s) τ` are invariant under gauge transformations
  `(b, α) ↦ (b - Im (u⁻¹ du), u α)` by unit-modulus functions `u`, which is how they are defined
  on a nontrivial line from local trivializations (`cutoffCurrent_sub_phaseForm_mul`);
* `Θ` and `χ(s) τ` are natural under pullback: for a map `f` that is `C²` at a point, the cutoff
  current of the pair `(f^* b, α ∘ f)` there is `f^* Θ` (`cutoffCurrent_comp`), so the integral
  of `Θ` over a smooth disc is the flux of the cutoff current of the pulled-back pair through a
  disc in the plane;
* on a disc in the plane on whose boundary circle `χ(s) = 1`, the integral of `Θ` is the winding
  integral `∮ Im (α⁻¹ dα)` of `α`, with no contribution from `b`
  (`integral_cutoffCurrent_closedBall`). The flux of `i F_a` instead retains the boundary term
  `∮ b`.

Given an almost complex structure `J`, the cutoff phase form also has a modulus potential: with
`d^c_J f = -(1/2) df ∘ J`, `∂bar_a α = (∇_a α + i ∇_a α ∘ J) / 2` and `H` a primitive of
`χ(s) / s`,

`χ(s) τ = d^c_J H(s) + E`,  `E = 2 χ(s) Re (α⁻¹ ∂bar_a α) ∘ J`

(`cutoffPhaseForm_eq_twistedDifferential_add`). The primitive with `H(1) = 0` is
`TauCeti.SeibergWitten.modulusPotential χ` when `χ` is continuous and vanishes near `0`
(`hasDerivAt_modulusPotential`); it is `Cⁿ⁺¹` for a `Cⁿ` cutoff
(`contDiff_modulusPotential_of_contDiff`), and it is `log s` above a threshold `c < 1` beyond which
`χ = 1` (`modulusPotential_eq_log`). Below the threshold the core defect `H(s) - log s` lies
between `0` and `log c - log s`: `log s ≤ H(s)` when `χ ≤ 1` (`log_le_modulusPotential`), and
`H(s) ≤ log c` when `0 ≤ χ ≤ 1` (`modulusPotential_le_log`). If `χ` vanishes on `[0, c)` and
`|χ| ≤ 1`, then `|H(s)| ≤ |s - 1| / c` and `‖E‖ ≤ (2 / √c) ‖∂bar_a α‖` pointwise
(`abs_modulusPotential_le`, `norm_cutoffDBarForm_le`). Since `Θ - i F_a = d(χ(s) τ)`, its pairing
with a test form `ζ` is the pairing of `χ(s) τ = d^c_J H(s) + E` with `dζ`; after an integration
by parts in the first term, these pointwise bounds reduce that pairing to integral bounds on
`1 - |α|²` and on `∂bar_a α`. This reduction is carried out in
`TauCeti.Analysis.PDE.SeibergWitten.CurvatureComparison`. For a holomorphic section,
`∂bar_a α = 0`, the correction vanishes and `τ = d^c_J log |α|²` away from the zeros of `α`
(`covariantPhaseForm_eq_twistedDifferential_log`). The operator `∂bar_a` satisfies the product
rule `∂bar_a (h α) = α ∂bar_(a - a') h + h ∂bar_(a') α` for a second connection form `a' = i b'`
(`covariantDBar_mul`), so the quotient of two holomorphic sections is holomorphic for the
difference of their connections where the denominator does not vanish
(`covariantDBar_sub_eq_zero_of_mul`), and everywhere if the zeros of the denominator have dense
complement (`covariantDBar_sub_eq_zero_of_dense`). The failure of `∇_a α` to intertwine `J` with
`i` is `∇_a α ∘ J - i ∇_a α = -2 i ∂bar_a α` (`covariantDeriv_comp_sub_I_smul_eq`), so for a
real-linear map `L` near `J`, `‖∇_a α ∘ L - i ∇_a α‖ ≤ 2 ‖∂bar_a α‖ + ‖∇_a α‖ ‖L - J‖`
(`norm_covariantDeriv_comp_sub_I_smul_le`).

On a pair of vectors the cutoff current is an explicit combination of the curvature and of the
covariant derivative: with `s = |α|²` and `χ'` the derivative of `χ`,

`Θ(v, w) = (1 - χ(s)) i F_a(v, w) + 2 χ'(s) Im (conj (∇_v α) ∇_w α)`

(`cutoffCurrent_apply_pair`), at every point, including the zeros of `α`. So `Θ(v, w)` is a
continuous function of the one-jet `(α, dα, b, db)`, and pairs converging locally uniformly with
these derivatives have cutoff currents converging locally uniformly on `(v, w)`
(`tendstoLocallyUniformly_cutoffCurrent_apply`). For `χ = id`, which
does not vanish near `0`, the one-form `s τ = Im (conj α ∇_a α)` is still smooth across the zeros
of `α` (`cutoffPhaseForm_id_apply_eq_im`, `contDiff_cutoffPhaseForm_id`), with

`d(s τ)(v, w) = 2 Im (conj (∇_v α) ∇_w α) + s db(v, w)`

(`extDeriv_cutoffPhaseForm_id_apply_pair`). Half of it, `(|α|² / 2) (dθ + b)`, is the primitive
of the coupling form of the connection on the normal line of a pseudoholomorphic curve
(`TauCeti.normalCouplingForm`). Write
`∂_a α = ∇_a α - ∂bar_a α` for the `J`-linear part of `∇_a α`. On a complex line the second term
is `2 χ'(s) (|∂_v α|² - |∂bar_v α|²)` (`cutoffCurrent_apply_pair_apply`), so for a nondecreasing
cutoff

`Θ(v, J v) ≥ (1 - χ(s)) i F_a(v, J v) - 2 χ'(s) |∂bar_v α|²`

(`le_cutoffCurrent_apply_pair_apply`). Hence a lower bound `i F_a(v, J v) ≥ -K |v|²` on the
Hermitian part of the curvature, with `K ≥ 0`, and a bound `|∂bar_a α| ≤ D` give
`Θ(v, J v) ≥ -(K + 2 M D²) |v|²` when `0 ≤ χ ≤ 1` and `0 ≤ χ' ≤ M`
(`neg_mul_le_cutoffCurrent_apply_pair_apply`). On a `J`-holomorphic disc this bounds the negative
part of the slice density of `Θ` by a multiple of `∫ |dσ (1)|²`, which is the area of the disc
when the norm comes from an inner product for which `J` is orthogonal
(`integral_negPart_cutoffCurrent_compContinuousLinearMap_le`). The anti-`J`-invariant part of `Θ`
is that of `(1 - χ(s)) i F_a` up to the mixed products of `∂_a α` with `∂bar_a α`
(`cutoffCurrent_apply_pair_apply_sub`, `abs_cutoffCurrent_apply_pair_apply_sub_add_le`). In
Taubes's analysis these bound the negative mass of the slices of the cutoff current on the normal
discs of a pseudoholomorphic curve, and the distance of the cutoff current to the cone of positive
`(1,1)`-forms.

A circle-valued gauge `u` acts by `(b, α) ↦ (b - Im (u⁻¹ du), u α)`, and the covariant derivative
is covariant, `∇_{b - Im (u⁻¹ du)} (u α) = u ∇_b α` (`covariantDeriv_sub_phaseForm_mul`).

The cutoff phase form, the cutoff current, their regularity, support and gauge invariance are
stated on an arbitrary real normed space, which plays the role of a coordinate chart; the gauge
invariance makes the constructions independent of the trivialization. The flux identity is
stated on the plane `ℂ`, and the modulus-potential decomposition, the bound on the correction
form and the statements on complex lines on a finite-dimensional real normed space carrying an
almost complex structure.

The phase form `Im (α⁻¹ dα)` (`TauCeti.phaseForm`) and the twisted differential `d^c_J`
(`TauCeti.AlmostComplexStructure.twistedDifferential`) are general constructions defined in
`TauCeti.Analysis.Calculus.DifferentialForm.PhaseForm` and
`TauCeti.Analysis.Calculus.DifferentialForm.TwistedDifferential`.

## Main definitions

* `TauCeti.SeibergWitten.covariantDeriv b α`: the covariant derivative `dα + i b α`, for `α`
  valued in any complex normed space.
* `TauCeti.SeibergWitten.covariantPhaseForm b α`: the phase form `τ = Im (α⁻¹ dα) + b`.
* `TauCeti.SeibergWitten.cutoffPhaseForm χ b α`: the one-form `χ(|α|²) τ`.
* `TauCeti.SeibergWitten.cutoffCurrent χ b α`: the two-form `Θ = -db + d(χ(|α|²) τ)`.
* `TauCeti.SeibergWitten.covariantDBar J b α`: the `J`-antilinear part `∂bar_a α`.
* `TauCeti.SeibergWitten.cutoffDBarForm J χ b α`: the one-form `2 χ(|α|²) Re (α⁻¹ ∂bar_a α) ∘ J`.
* `TauCeti.SeibergWitten.modulusPotential χ`: the integral `H(s) = ∫₁ˢ χ(t) / t dt`, a primitive of
  `χ(s) / s` when `χ` is continuous and vanishes near `0`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Seiberg–Witten invariants and pseudo-holomorphic subvarieties for self-dual,
  harmonic 2-forms*, Geom. Topol. 3 (1999), 167–210.
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate Real

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α u : E → ℂ} {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {χ : ℝ → ℝ} {x : E}

/-! ### The covariant derivative and the covariant phase form -/

/-- The covariant derivative `∇_a α = dα + i b α` of a section `α` of the trivial bundle with
fibre a complex normed space `W`, such as the trivial line `W = ℂ` or a spinor bundle, for the
imaginary connection form `a = i b`. -/
def covariantDeriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → W) (x : E) : E →L[ℝ] W :=
  fderiv ℝ α x + ((ofSubsingletonLIE (0 : Fin 1)).symm (b x)).smulRight (I • α x)

/-- The covariant derivative evaluated on a vector: `∇_v α = dα(v) + b(v) i α`. -/
@[simp]
theorem covariantDeriv_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → W) (x v : E) :
    covariantDeriv b α x v = fderiv ℝ α x v + b x (fun _ ↦ v) • I • α x := by
  simp [covariantDeriv, ofSubsingletonLIE_symm_apply]

/-- The covariant derivative of a `C¹` section for a continuous connection form is
continuous. -/
theorem continuous_covariantDeriv (hα : ContDiff ℝ 1 α) (hb : Continuous b) :
    Continuous (covariantDeriv b α) := by
  unfold covariantDeriv
  fun_prop

/-- The covariant derivative at a point depends continuously on the `1`-jet of the section and on
the value of the connection form there: if `α i y`, `fderiv ℝ (α i) y` and `b i y` tend to the
corresponding data of `(b₀, α₀)`, then `∇_{b i} (α i)` at `y` tends to `∇_{b₀} α₀` at `y`. -/
theorem tendsto_covariantDeriv {ι : Type*} {l : Filter ι} {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ}
    {α : ι → E → ℂ} {b₀ : E → E [⋀^Fin 1]→L[ℝ] ℝ} {α₀ : E → ℂ} {y : E}
    (hb : Tendsto (fun i ↦ b i y) l (𝓝 (b₀ y))) (hα : Tendsto (fun i ↦ α i y) l (𝓝 (α₀ y)))
    (hdα : Tendsto (fun i ↦ fderiv ℝ (α i) y) l (𝓝 (fderiv ℝ α₀ y))) :
    Tendsto (fun i ↦ covariantDeriv (b i) (α i) y) l (𝓝 (covariantDeriv b₀ α₀ y)) := by
  have hg : Continuous fun p : (E →L[ℝ] ℂ) × (E [⋀^Fin 1]→L[ℝ] ℝ) × ℂ ↦
      p.1 + ((ofSubsingletonLIE (0 : Fin 1)).symm p.2.1).smulRight (I * p.2.2) := by
    fun_prop
  exact (hg.tendsto _).comp (hdα.prodMk_nhds (hb.prodMk_nhds hα))

/-- The derivative of `|α|²` is `2 Re (conj α ∇_a α)`, for every connection form `a = i b`: the
connection term contributes `Re (conj α · i b α) = Re (i b |α|²) = 0`. This is the modulus
counterpart of `covariantPhaseForm_apply_eq_div`, which reads the phase form off the imaginary
part. -/
theorem fderiv_norm_sq_apply_eq_re_conj_mul_covariantDeriv (hα : DifferentiableAt ℝ α x)
    (v : E) :
    fderiv ℝ (fun y ↦ ‖α y‖ ^ 2) x v = 2 * (conj (α x) * covariantDeriv b α x v).re := by
  rw [hα.hasFDerivAt.norm_sq.fderiv, covariantDeriv_apply]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.inner,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, real_smul, mul_add, add_re, mul_re, mul_im,
    conj_re, conj_im, I_re, I_im, ofReal_re, ofReal_im]
  ring

/-- The derivative of `|α|²` is bounded by `2 |α| |∇_a α|`, for every connection form. -/
theorem norm_fderiv_norm_sq_le_mul_norm_covariantDeriv (hα : DifferentiableAt ℝ α x) :
    ‖fderiv ℝ (fun y ↦ ‖α y‖ ^ 2) x‖ ≤ 2 * ‖α x‖ * ‖covariantDeriv b α x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_norm_sq_apply_eq_re_conj_mul_covariantDeriv (b := b) hα, Real.norm_eq_abs, abs_mul,
    abs_two, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  calc |(conj (α x) * covariantDeriv b α x v).re|
      ≤ ‖conj (α x) * covariantDeriv b α x v‖ := abs_re_le_norm _
    _ = ‖α x‖ * ‖covariantDeriv b α x v‖ := by rw [norm_mul, RCLike.norm_conj]
    _ ≤ ‖α x‖ * (‖covariantDeriv b α x‖ * ‖v‖) := by
      gcongr
      exact ContinuousLinearMap.le_opNorm _ _

/-- **Gauge covariance of the covariant derivative.** If `b' = b - dθ` at `x`, then the covariant
derivative of `exp (i θ) α` for `b'` is `exp (i θ)` times that of `α` for `b`. -/
theorem covariantDeriv_exp_mul {θ : E → ℝ} {b' : E → E [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : DifferentiableAt ℝ θ x) (hα : DifferentiableAt ℝ α x)
    (hb' : b' x = b x - .ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ θ x)) :
    covariantDeriv b' (fun y ↦ cexp (θ y * I) * α y) x = cexp (θ x * I) • covariantDeriv b α x := by
  have hθc : HasFDerivAt (fun y ↦ (θ y : ℂ) * I) (I • (ofRealCLM.comp (fderiv ℝ θ x))) x :=
    HasFDerivAt.mul_const ((ofRealCLM.hasFDerivAt (x := θ x)).comp x hθ.hasFDerivAt) I
  have hd := (HasFDerivAt.fun_mul (HasFDerivAt.cexp hθc) hα.hasFDerivAt).fderiv
  ext v
  simp [covariantDeriv_apply, hd, hb']
  ring

/-- The gauge transformation by a phase preserves the norm of the covariant derivative. -/
theorem norm_covariantDeriv_exp_mul {θ : E → ℝ} {b' : E → E [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : DifferentiableAt ℝ θ x) (hα : DifferentiableAt ℝ α x)
    (hb' : b' x = b x - .ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ θ x)) :
    ‖covariantDeriv b' (fun y ↦ cexp (θ y * I) * α y) x‖ = ‖covariantDeriv b α x‖ := by
  rw [covariantDeriv_exp_mul hθ hα hb', norm_smul, norm_exp_ofReal_mul_I, one_mul]

/-- The derivative of a section is bounded by its covariant derivative and the connection form:
`|dα| ≤ |∇_a α| + |b| |α|`. -/
theorem norm_fderiv_le_norm_covariantDeriv_add (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ)
    (x : E) : ‖fderiv ℝ α x‖ ≤ ‖covariantDeriv b α x‖ + ‖b x‖ * ‖α x‖ := by
  have h : fderiv ℝ α x = covariantDeriv b α x -
      ((ofSubsingletonLIE (0 : Fin 1)).symm (b x)).smulRight (I * α x) := by
    ext v
    simp [covariantDeriv_apply]
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  rw [ContinuousLinearMap.norm_smulRight_apply, LinearIsometryEquiv.norm_map, norm_mul, norm_I,
    one_mul]

/-- The phase form `τ = Im (α⁻¹ dα) + b` of a pair `(a, α)` with `a = i b`. Away from the zeros
of `α` it is `Im (conj α ∇_a α) / |α|²` (`covariantPhaseForm_apply_eq_div`). -/
def covariantPhaseForm (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) : E → E [⋀^Fin 1]→L[ℝ] ℝ :=
  phaseForm α + b

/-- The covariant phase form at a point is `Im (α⁻¹ dα) + b`. -/
@[simp]
theorem covariantPhaseForm_apply (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x : E) :
    covariantPhaseForm b α x = phaseForm α x + b x := (rfl)

/-- Away from the zeros of `α`, the covariant phase form is `Im (conj α ∇_a α) / |α|²`. -/
theorem covariantPhaseForm_apply_eq_div (h : α x ≠ 0) (v : E) :
    covariantPhaseForm b α x (fun _ ↦ v) =
      (conj (α x) * covariantDeriv b α x v).im / normSq (α x) := by
  have hn := (normSq_pos.2 h).ne'
  rw [covariantPhaseForm_apply, add_apply, phaseForm_apply,
    covariantDeriv_apply]
  simp only [smul_eq_mul, real_smul, add_re, add_im, mul_im, mul_re, conj_re, conj_im, ofReal_re,
    ofReal_im, I_re, I_im, inv_re, inv_im]
  field_simp
  rw [normSq_apply]
  ring

/-- **The covariant phase form is bounded by the covariant derivative**: away from the zeros of
`α`, `‖τ‖ ≤ ‖∇_a α‖ / |α|`, since `τ(v) = Im (conj α ∇_v α) / |α|²`. The covariant phase form is
the difference `b - (b - τ)` of the connection form and that of the canonical connection of `α`,
which makes `α / |α|` parallel. -/
theorem norm_covariantPhaseForm_le_norm_covariantDeriv_div (h : α x ≠ 0) :
    ‖covariantPhaseForm b α x‖ ≤ ‖covariantDeriv b α x‖ / ‖α x‖ := by
  have : 0 < ‖α x‖ := norm_pos_iff.2 h
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : v = fun _ ↦ v 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
  rw [Fin.prod_univ_one, hv, covariantPhaseForm_apply_eq_div h, Real.norm_eq_abs, abs_div,
    abs_of_pos (normSq_pos.2 h), normSq_eq_norm_sq]
  calc |(conj (α x) * covariantDeriv b α x (v 0)).im| / ‖α x‖ ^ 2
      ≤ ‖α x‖ * (‖covariantDeriv b α x‖ * ‖v 0‖) / ‖α x‖ ^ 2 := by
        gcongr
        refine (abs_im_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
        gcongr
        exact (covariantDeriv b α x).le_opNorm _
    _ = ‖covariantDeriv b α x‖ / ‖α x‖ * ‖v 0‖ := by
        field_simp

/-- **The canonical connection of a section is flat away from its zeros**: the connection form
`b - τ = -Im (α⁻¹ dα)` of the canonical connection of `α`, for which `α / |α|` is parallel, is
closed at every point where `α` is `C²` and nonzero, whatever `b`. -/
theorem extDeriv_sub_covariantPhaseForm (hα : ContDiffAt ℝ 2 α x) (h : α x ≠ 0) :
    extDeriv (b - covariantPhaseForm b α) x = 0 := by
  have hb : b - covariantPhaseForm b α = -phaseForm α := by
    ext y : 1
    simp only [Pi.sub_apply, covariantPhaseForm_apply, Pi.neg_apply]
    abel
  rw [hb, extDeriv_neg, extDeriv_phaseForm hα h, neg_zero]

/-- The covariant phase form is invariant under gauge transformations
`(b, α) ↦ (b - Im (u⁻¹ du), u α)` at points where `α` does not vanish. -/
theorem covariantPhaseForm_sub_phaseForm_mul (hu : DifferentiableAt ℝ u x)
    (hα : DifferentiableAt ℝ α x) (hu₀ : u x ≠ 0) (hα₀ : α x ≠ 0) :
    covariantPhaseForm (b - phaseForm u) (u * α) x = covariantPhaseForm b α x := by
  rw [covariantPhaseForm_apply, covariantPhaseForm_apply, phaseForm_mul hu hα hu₀ hα₀,
    Pi.sub_apply]
  abel

/-- The covariant derivative is covariant under gauge transformations
`(b, α) ↦ (b - Im (u⁻¹ du), u α)` by a `u` that is circle-valued near `x`:
`∇_{b - Im (u⁻¹ du)} (u α) = u ∇_b α` at `x`.
Unlike `covariantPhaseForm_sub_phaseForm_mul`, no condition on the zeros of `α` is needed. -/
theorem covariantDeriv_sub_phaseForm_mul (hu : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1)
    (hud : DifferentiableAt ℝ u x) (hα : DifferentiableAt ℝ α x) :
    covariantDeriv (b - phaseForm u) (u * α) x = u x • covariantDeriv b α x := by
  ext v
  simp only [covariantDeriv_apply, fderiv_mul hud hα, Pi.sub_apply,
    sub_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, Pi.mul_apply, real_smul, ofReal_sub, fderiv_apply_eq_mul_I_mul_phaseForm hu v]
  ring

/-! ### The cutoff phase form and the cutoff current -/

/-- The cutoff phase form `χ(|α|²) τ`. When `χ` vanishes near `0` this is the extension by zero
of `χ(|α|²) τ` across the zeros of `α`. -/
def cutoffPhaseForm (χ : ℝ → ℝ) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x : E) :
    E [⋀^Fin 1]→L[ℝ] ℝ :=
  χ (normSq (α x)) • covariantPhaseForm b α x

/-- The cutoff phase form at a point is `χ(|α|²) τ`. -/
@[simp]
theorem cutoffPhaseForm_apply (χ : ℝ → ℝ) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x : E) :
    cutoffPhaseForm χ b α x = χ (normSq (α x)) • covariantPhaseForm b α x := (rfl)

/-- The cutoff current `Θ = i F_a + d(χ(|α|²) τ)`, where `i F_a = -db` is `i` times the curvature
of `a = i b`. -/
def cutoffCurrent (χ : ℝ → ℝ) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) :
    E → E [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv (cutoffPhaseForm χ b α) - extDeriv b

/-- The cutoff current at a point is `d(χ(|α|²) τ) - db`. -/
theorem cutoffCurrent_apply (χ : ℝ → ℝ) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x : E) :
    cutoffCurrent χ b α x = extDeriv (cutoffPhaseForm χ b α) x - extDeriv b x := (rfl)

/-- Near a point where `χ` vanishes near `|α|²`, the cutoff phase form vanishes identically. -/
theorem cutoffPhaseForm_eventuallyEq_zero (hα : ContinuousAt α x)
    (hχ : χ =ᶠ[𝓝 (normSq (α x))] 0) : cutoffPhaseForm χ b α =ᶠ[𝓝 x] 0 := by
  filter_upwards [(continuous_normSq.continuousAt.comp hα).tendsto.eventually hχ] with y hy
  rw [Pi.zero_apply, Function.comp_apply] at hy
  simp [hy]

/-- Near a point where `χ` is `1` near `|α|²`, the cutoff phase form is the covariant phase
form. -/
theorem cutoffPhaseForm_eventuallyEq_covariantPhaseForm (hα : ContinuousAt α x)
    (hχ : χ =ᶠ[𝓝 (normSq (α x))] 1) : cutoffPhaseForm χ b α =ᶠ[𝓝 x] covariantPhaseForm b α := by
  filter_upwards [(continuous_normSq.continuousAt.comp hα).tendsto.eventually hχ] with y hy
  rw [Pi.one_apply, Function.comp_apply] at hy
  simp [hy]

/-- The cutoff phase form of a `C^(n+1)` section and a `C^n` connection form is `C^n`, for a
`C^n` cutoff vanishing near `0`. -/
theorem contDiffAt_cutoffPhaseForm {n : WithTop ℕ∞} (hα : ContDiffAt ℝ (n + 1) α x)
    (hb : ContDiffAt ℝ n b x) (hχ : ContDiff ℝ n χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    ContDiffAt ℝ n (cutoffPhaseForm χ b α) x := by
  by_cases h : α x = 0
  · exact contDiffAt_const.congr_of_eventuallyEq
      (cutoffPhaseForm_eventuallyEq_zero hα.continuousAt (by simpa [h] using hχ₀))
  · have hs : ContDiffAt ℝ n (fun y ↦ normSq (α y)) x := by
      simp_rw [normSq_eq_norm_sq]
      exact (contDiff_norm_sq ℝ).contDiffAt.comp x (hα.of_le le_self_add)
    exact (hχ.contDiffAt.comp x hs).fun_smul ((contDiffAt_phaseForm hα h le_rfl).add hb)

/-- The cutoff phase form of a `C^(n+1)` section and a `C^n` connection form is `C^n`, for a
`C^n` cutoff vanishing near `0`. -/
theorem contDiff_cutoffPhaseForm {n : WithTop ℕ∞} (hα : ContDiff ℝ (n + 1) α)
    (hb : ContDiff ℝ n b) (hχ : ContDiff ℝ n χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    ContDiff ℝ n (cutoffPhaseForm χ b α) :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    contDiffAt_cutoffPhaseForm hα.contDiffAt hb.contDiffAt hχ hχ₀

/-- The cutoff current of a `C^(n+1)` section and a `C^n` connection form is `C^m` for
`m + 1 ≤ n`, for a `C^n` cutoff vanishing near `0`. -/
theorem contDiff_cutoffCurrent {m n : WithTop ℕ∞} (hα : ContDiff ℝ (n + 1) α)
    (hb : ContDiff ℝ n b) (hχ : ContDiff ℝ n χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (cutoffCurrent χ b α) :=
  (contDiff_extDeriv (contDiff_cutoffPhaseForm hα hb hχ hχ₀) hmn).sub (contDiff_extDeriv hb hmn)

/-- The cutoff current of a `C²` section and a `C¹` connection form is continuous, for a `C¹`
cutoff vanishing near `0`. -/
theorem continuous_cutoffCurrent (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) : Continuous (cutoffCurrent χ b α) :=
  (contDiff_cutoffCurrent (m := 0) (n := 1) hα hb hχ hχ₀ (by norm_num)).continuous

/-- The cutoff current is closed. -/
theorem extDeriv_cutoffCurrent (hα : ContDiff ℝ 3 α) (hb : ContDiff ℝ 2 b) (hχ : ContDiff ℝ 2 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) : extDeriv (cutoffCurrent χ b α) = 0 := by
  have hτ : ContDiff ℝ 2 (cutoffPhaseForm χ b α) := contDiff_cutoffPhaseForm hα hb hχ hχ₀
  funext x
  rw [cutoffCurrent, extDeriv_sub
      ((contDiff_extDeriv hτ le_rfl).differentiable one_ne_zero x)
      ((contDiff_extDeriv hb le_rfl).differentiable one_ne_zero x),
    extDeriv_extDeriv_apply hτ.contDiffAt (by simp),
    extDeriv_extDeriv_apply hb.contDiffAt (by simp), sub_zero, Pi.zero_apply]

/-- The cutoff current vanishes at a point `x` with `α x ≠ 0` where `χ` is `1` near `|α x|²`:
there `d(χ(|α|²) τ) = dτ = db`. -/
theorem cutoffCurrent_eq_zero (hα : ContDiffAt ℝ 2 α x) (h : α x ≠ 0)
    (hχ : χ =ᶠ[𝓝 (normSq (α x))] 1) : cutoffCurrent χ b α x = 0 := by
  have hτ := (contDiffAt_phaseForm hα h le_rfl).differentiableAt one_ne_zero
  rw [cutoffCurrent_apply,
    (cutoffPhaseForm_eventuallyEq_covariantPhaseForm hα.continuousAt hχ).extDeriv_eq,
    covariantPhaseForm]
  by_cases hb : DifferentiableAt ℝ b x
  · rw [extDeriv_add hτ hb, extDeriv_phaseForm hα h, zero_add, sub_self]
  · have hs : ¬ DifferentiableAt ℝ (phaseForm α + b) x := fun h' ↦ hb (by simpa using h'.sub hτ)
    rw [extDeriv_zero_of_not_differentiableAt hb, extDeriv_zero_of_not_differentiableAt hs,
      sub_zero]

/-- **Support of the cutoff current.** If `χ = 1` on `(c, ∞)` with `c ≥ 0`, the cutoff current is
supported in `{|α|² ≤ c}`. -/
theorem tsupport_cutoffCurrent_subset {c : ℝ} (hc : 0 ≤ c) (hα : ContDiff ℝ 2 α)
    (hχ : EqOn χ 1 (Ioi c)) :
    tsupport (cutoffCurrent χ b α) ⊆ {x | normSq (α x) ≤ c} := by
  refine closure_minimal (fun x hx ↦ ?_)
    (isClosed_le (continuous_normSq.comp hα.continuous) continuous_const)
  by_contra hlt
  have hlt : c < normSq (α x) := not_le.1 hlt
  have h₀ : α x ≠ 0 := by
    rintro h
    rw [h, normSq_zero] at hlt
    exact hlt.not_ge hc
  exact hx (cutoffCurrent_eq_zero hα.contDiffAt h₀
    (eventuallyEq_of_mem (Ioi_mem_nhds hlt) hχ))

/-- The cutoff current vanishes where `|α|² > c`, if `χ` vanishes near `0` and `χ = 1` on
`(c, ∞)`. -/
theorem cutoffCurrent_eq_zero_of_lt (hα : ContDiffAt ℝ 2 α x) (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ}
    (hχ₁ : EqOn χ 1 (Ioi c)) (hx : c < normSq (α x)) : cutoffCurrent χ b α x = 0 := by
  refine cutoffCurrent_eq_zero hα (fun h ↦ ?_) (eventuallyEq_of_mem (Ioi_mem_nhds hx) hχ₁)
  rw [h, normSq_zero] at hx
  exact (nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχ₁).not_gt hx

/-- **Compact support of the cutoff current.** If `χ` vanishes near `0`, `χ = 1` on `(c, ∞)` and
`|α|² > c` outside a compact set, the cutoff current has compact support. -/
theorem hasCompactSupport_cutoffCurrent (hα : ContDiff ℝ 2 α) (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ}
    (hχ₁ : EqOn χ 1 (Ioi c)) (hvac : ∀ᶠ x in cocompact E, c < normSq (α x)) :
    HasCompactSupport (cutoffCurrent χ b α) := by
  obtain ⟨K, hK, hKs⟩ := hasBasis_cocompact.eventually_iff.1 hvac
  exact HasCompactSupport.intro hK fun x hx ↦
    cutoffCurrent_eq_zero_of_lt hα.contDiffAt hχ₀ hχ₁ (hKs hx)

/-! ### Gauge invariance -/

/-- **Gauge invariance of the cutoff phase form** under `(b, α) ↦ (b - Im (u⁻¹ du), u α)` for a
differentiable `u` of unit modulus. -/
theorem cutoffPhaseForm_sub_phaseForm_mul (hu : ∀ y, ‖u y‖ = 1) (hud : Differentiable ℝ u)
    (hα : Differentiable ℝ α) (hχ : χ 0 = 0) :
    cutoffPhaseForm χ (b - phaseForm u) (u * α) = cutoffPhaseForm χ b α := by
  funext y
  have hs : normSq ((u * α) y) = normSq (α y) := by
    rw [Pi.mul_apply, map_mul, normSq_eq_norm_sq (u y), hu y, one_pow, one_mul]
  rw [cutoffPhaseForm_apply, cutoffPhaseForm_apply, hs]
  by_cases h : α y = 0
  · simp [h, hχ]
  · rw [covariantPhaseForm_sub_phaseForm_mul (hud y) (hα y) (norm_ne_zero_iff.1 (by simp [hu y])) h]

/-- **Gauge invariance of the cutoff current** under `(b, α) ↦ (b - Im (u⁻¹ du), u α)` for a `C²`
function `u` of unit modulus. -/
theorem cutoffCurrent_sub_phaseForm_mul (hu : ∀ y, ‖u y‖ = 1) (hu₂ : ContDiff ℝ 2 u)
    (hα : Differentiable ℝ α) (hb : Differentiable ℝ b) (hχ : χ 0 = 0) :
    cutoffCurrent χ (b - phaseForm u) (u * α) = cutoffCurrent χ b α := by
  funext y
  have hu₀ : u y ≠ 0 := norm_ne_zero_iff.1 (by simp [hu y])
  rw [cutoffCurrent_apply, cutoffCurrent_apply, cutoffPhaseForm_sub_phaseForm_mul hu
      (hu₂.differentiable two_ne_zero) hα hχ,
    extDeriv_sub (hb y)
      ((contDiffAt_phaseForm hu₂.contDiffAt hu₀ le_rfl).differentiableAt one_ne_zero),
    extDeriv_phaseForm hu₂.contDiffAt hu₀, sub_zero]

/-! ### Naturality under pullback -/

section Pullback

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → E}

/-- **Naturality of the cutoff phase form.** The cutoff phase form of the pulled-back pair
`(f^* b, α ∘ f)` is the pullback by `f` of the cutoff phase form of `(b, α)`. -/
theorem cutoffPhaseForm_comp {y : F} (hα : DifferentiableAt ℝ α (f y))
    (hf : DifferentiableAt ℝ f y) :
    cutoffPhaseForm χ (fun z ↦ (b (f z)).compContinuousLinearMap (fderiv ℝ f z)) (α ∘ f) y =
      (cutoffPhaseForm χ b α (f y)).compContinuousLinearMap (fderiv ℝ f y) := by
  ext v
  simp [phaseForm_comp hα hf]

/-- **Naturality of the cutoff current.** For a map `f` that is `C²` at `y`, the cutoff current of
the pulled-back pair `(f^* b, α ∘ f)` at `y` is the pullback by `f` of the cutoff current of
`(b, α)` at `f y`. -/
theorem cutoffCurrent_comp {y : F} (hα : ContDiffAt ℝ 2 α (f y)) (hb : ContDiffAt ℝ 1 b (f y))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hf : ContDiffAt ℝ 2 f y) :
    cutoffCurrent χ (fun z ↦ (b (f z)).compContinuousLinearMap (fderiv ℝ f z)) (α ∘ f) y =
      (cutoffCurrent χ b α (f y)).compContinuousLinearMap (fderiv ℝ f y) := by
  have hτ : ContDiffAt ℝ 1 (cutoffPhaseForm χ b α) (f y) :=
    contDiffAt_cutoffPhaseForm hα hb hχ hχ₀
  have hpull : cutoffPhaseForm χ (fun z ↦ (b (f z)).compContinuousLinearMap (fderiv ℝ f z))
      (α ∘ f) =ᶠ[𝓝 y]
        fun z ↦ (cutoffPhaseForm χ b α (f z)).compContinuousLinearMap (fderiv ℝ f z) := by
    filter_upwards [hf.continuousAt.eventually (hα.eventually (by simp)), hf.eventually (by simp)]
      with z hαz hfz
    exact cutoffPhaseForm_comp (hαz.differentiableAt two_ne_zero)
      (hfz.differentiableAt two_ne_zero)
  rw [cutoffCurrent_apply, hpull.extDeriv_eq,
    extDeriv_pullback (hτ.differentiableAt one_ne_zero) hf (by simp),
    extDeriv_pullback (hb.differentiableAt one_ne_zero) hf (by simp),
    cutoffCurrent_apply]
  ext v
  simp

/-- **Naturality of the covariant derivative.** The covariant derivative of the pulled-back pair
`(f^* b, α ∘ f)` at `y` is the covariant derivative of `(b, α)` at `f y` composed with the
derivative of `f`. -/
theorem covariantDeriv_comp {y : F} (hα : DifferentiableAt ℝ α (f y))
    (hf : DifferentiableAt ℝ f y) :
    covariantDeriv (fun z ↦ (b (f z)).compContinuousLinearMap (fderiv ℝ f z)) (α ∘ f) y =
      (covariantDeriv b α (f y)).comp (fderiv ℝ f y) := by
  ext v
  rw [covariantDeriv_apply, fderiv_comp y hα hf]
  simp [Function.comp_def]

/-- **The covariant derivative under an affine dilation.** Pulling a pair `(b, α)` back along
`z ↦ x₀ + c • z`, which turns the connection form into `z ↦ c • b (x₀ + c • z)`, multiplies the
covariant derivative by `c`. The section may take values in any complex normed space, such as a
spinor module. No differentiability is needed. -/
theorem covariantDeriv_comp_add_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (x₀ : E) (c : ℝ) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → W) (y : E) :
    covariantDeriv (fun z ↦ c • b (x₀ + c • z)) (fun z ↦ α (x₀ + c • z)) y =
      c • covariantDeriv b α (x₀ + c • y) := by
  ext v
  simp only [covariantDeriv_apply, fderiv_comp_add_smul,
    smul_apply, smul_eq_mul, smul_add, mul_smul]

end Pullback

/-! ### The flux through a disc -/

/-- **The flux of the cutoff current through a disc.** For fields on the plane such that
`χ(|α|²) = 1` on the boundary circle of a closed disc, the integral of the cutoff current over
the disc is the winding integral `∮ Im (α⁻¹ dα)` of `α` around the circle; the connection form
does not contribute. -/
theorem integral_cutoffCurrent_closedBall {α : ℂ → ℂ} {b : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {z₀ : ℂ}
    {r : ℝ} (hr : 0 ≤ r) (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hbd : ∀ θ, χ (normSq (α (circleMap z₀ r θ))) = 1) :
    (∫ z in Metric.closedBall z₀ r, cutoffCurrent χ b α z ![1, I]) =
      ∫ θ in -π..π, phaseForm α (circleMap z₀ r θ) (fun _ ↦ circleMap 0 r θ * I) := by
  have hτ : ContDiff ℝ 1 (cutoffPhaseForm χ b α) := contDiff_cutoffPhaseForm hα hb hχ hχ₀
  -- The two exterior derivatives are continuous, hence integrable on the closed disc.
  have hint {ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) :
      IntegrableOn (fun z ↦ extDeriv ω z ![1, I]) (Metric.closedBall z₀ r) :=
    (continuousOn_of_forall_continuousAt fun z _ ↦ continuousAt_extDeriv_apply hω.contDiffAt _
      ).integrableOn_compact (isCompact_closedBall z₀ r)
  -- The boundary integrands are continuous along the circle.
  have hcirc {ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (hω : Continuous ω) :
      IntervalIntegrable (fun θ ↦ ω (circleMap z₀ r θ) (fun _ ↦ circleMap 0 r θ * I))
        volume (-π) π :=
    ((hω.comp (continuous_circleMap z₀ r)).eval
      (continuous_pi fun _ ↦ (continuous_circleMap 0 r).mul continuous_const)).intervalIntegrable
      _ _
  simp_rw [cutoffCurrent_apply, sub_apply]
  rw [integral_sub (hint hτ) (hint hb),
    integral_extDeriv_closedBall hr fun z _ ↦ hτ.contDiffAt,
    integral_extDeriv_closedBall hr fun z _ ↦ hb.contDiffAt,
    ← intervalIntegral.integral_sub (hcirc hτ.continuous) (hcirc hb.continuous)]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [hbd θ]

/-! ### The cutoff current on a pair of vectors -/

/-- **The cutoff current on a pair of vectors.** For a cutoff `χ` vanishing near `0` and
differentiable at `s = |α(x)|²`,

`Θ(v, w) = (1 - χ(s)) i F_a(v, w) + 2 χ'(s) Im (conj (∇_v α) ∇_w α)`,

where `i F_a = -db`. Away from the zeros of `α` the second term is `χ'(s) ds ∧ τ`, with
`ds = 2 Re (conj α ∇_a α)` and `τ = Im (conj α ∇_a α) / s`; near the zeros of `α` it vanishes and
`Θ = i F_a`. The identity holds at every point, including the zeros of `α`. -/
theorem cutoffCurrent_apply_pair (hα : ContDiffAt ℝ 2 α x) (hb : DifferentiableAt ℝ b x)
    (hχ : DifferentiableAt ℝ χ (normSq (α x))) (hχ₀ : χ =ᶠ[𝓝 0] 0) (v w : E) :
    cutoffCurrent χ b α x ![v, w] =
      -(1 - χ (normSq (α x))) * extDeriv b x ![v, w] +
        2 * deriv χ (normSq (α x)) *
          (conj (covariantDeriv b α x v) * covariantDeriv b α x w).im := by
  by_cases h : α x = 0
  · -- Near a zero of `α` the cutoff phase form vanishes, and so do `χ(0)` and `χ'(0)`.
    have hz : extDeriv (cutoffPhaseForm χ b α) x = 0 := by
      rw [(cutoffPhaseForm_eventuallyEq_zero hα.continuousAt (by simpa [h] using hχ₀)).extDeriv_eq,
        Pi.zero_def, extDeriv_const, Pi.zero_apply]
    have hd : deriv χ 0 = 0 := by
      rw [hχ₀.deriv_eq]
      simp
    simp [cutoffCurrent_apply, hz, h, hχ₀.self_of_nhds, hd]
  · -- Away from the zeros, `d(χ(s) τ) = χ(s) dτ + χ'(s) ds ∧ τ` and `dτ = db`.
    have hs : HasFDerivAt (fun y ↦ normSq (α y))
        (2 • (innerSL ℝ (α x)).comp (fderiv ℝ α x)) x := by
      simp_rw [normSq_eq_norm_sq]
      exact (hα.differentiableAt (by simp)).hasFDerivAt.norm_sq
    have hc : HasFDerivAt (fun y ↦ χ (normSq (α y)))
        (deriv χ (normSq (α x)) • 2 • (innerSL ℝ (α x)).comp (fderiv ℝ α x)) x :=
      hχ.hasDerivAt.comp_hasFDerivAt x hs
    have hφ : DifferentiableAt ℝ (phaseForm α) x :=
      (contDiffAt_phaseForm hα h le_rfl).differentiableAt one_ne_zero
    have hτ : DifferentiableAt ℝ (covariantPhaseForm b α) x := hφ.add hb
    have hdτ : extDeriv (covariantPhaseForm b α) x = extDeriv b x := by
      rw [covariantPhaseForm, extDeriv_add hφ hb, extDeriv_phaseForm hα h, zero_add]
    have hsplit : cutoffPhaseForm χ b α = (fun y ↦ χ (normSq (α y))) • covariantPhaseForm b α :=
      funext fun y ↦ cutoffPhaseForm_apply χ b α y
    rw [cutoffCurrent_apply, hsplit, extDeriv_function_smul hc.differentiableAt hτ, hdτ,
      hc.fderiv, sub_apply, add_apply,
      alternatizeUncurryFin_apply_pair]
    have hn := (normSq_pos.2 h).ne'
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.inner,
      smul_eq_mul, real_smul, nsmul_eq_mul, Nat.cast_ofNat, covariantPhaseForm_apply_eq_div h,
      covariantDeriv_apply, mul_re, mul_im, add_re, add_im, conj_re, conj_im, ofReal_re,
      ofReal_im, I_re, I_im]
    field_simp
    rw [normSq_apply]
    ring

/-- **Convergence of cutoff currents.** If `C²` sections `α i` and differentiable connection forms
`b i` converge locally uniformly to `α₀` and `b₀`, together with the derivatives `dα i` and the
exterior derivatives `db i`, then their cutoff currents on a fixed pair of vectors converge
locally uniformly, for a `C¹` cutoff vanishing near `0`. -/
theorem tendstoLocallyUniformly_cutoffCurrent_apply {ι : Type*} {l : Filter ι}
    {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : ι → E → ℂ} {b₀ : E → E [⋀^Fin 1]→L[ℝ] ℝ}
    {α₀ : E → ℂ} (hα : ∀ i, ContDiff ℝ 2 (α i))
    (hb : ∀ i, Differentiable ℝ (b i)) (hα₀ : ContDiff ℝ 2 α₀) (hb₀ : ContDiff ℝ 1 b₀)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hαl : TendstoLocallyUniformly α α₀ l)
    (hdαl : TendstoLocallyUniformly (fun i ↦ fderiv ℝ (α i)) (fderiv ℝ α₀) l)
    (hbl : TendstoLocallyUniformly b b₀ l)
    (hdbl : TendstoLocallyUniformly (fun i ↦ extDeriv (b i)) (extDeriv b₀) l) (v w : E) :
    TendstoLocallyUniformly (fun i y ↦ cutoffCurrent χ (b i) (α i) y ![v, w])
      (fun y ↦ cutoffCurrent χ b₀ α₀ y ![v, w]) l := by
  -- The cutoff current on `(v, w)` as a function of the one-jet `(α, dα, b, db)`.
  set Φ : ℂ × (E →L[ℝ] ℂ) × (E [⋀^Fin 1]→L[ℝ] ℝ) × (E [⋀^Fin 2]→L[ℝ] ℝ) → ℝ := fun p ↦
    -(1 - χ (normSq p.1)) * p.2.2.2 ![v, w] + 2 * deriv χ (normSq p.1) *
      (conj (p.2.1 v + p.2.2.1 (fun _ ↦ v) • I • p.1) *
        (p.2.1 w + p.2.2.1 (fun _ ↦ w) • I • p.1)).im
  have hform {c : E → E [⋀^Fin 1]→L[ℝ] ℝ} {β : E → ℂ} (hβ : ContDiff ℝ 2 β)
      (hc : Differentiable ℝ c) (y : E) :
      cutoffCurrent χ c β y ![v, w] = Φ (β y, fderiv ℝ β y, c y, extDeriv c y) := by
    rw [cutoffCurrent_apply_pair hβ.contDiffAt (hc y) ((hχ.differentiable one_ne_zero) _) hχ₀,
      covariantDeriv_apply, covariantDeriv_apply]
  have hΦc : Continuous Φ := by
    have hχc : Continuous χ := hχ.continuous
    fun_prop
  have hcb₀ : Continuous (extDeriv b₀) := (contDiff_extDeriv hb₀ (r := 0) (by simp)).continuous
  have hcont : Continuous fun y ↦ Φ (α₀ y, fderiv ℝ α₀ y, b₀ y, extDeriv b₀ y) :=
    hΦc.comp (hα₀.continuous.prodMk ((hα₀.continuous_fderiv (by simp)).prodMk
      (hb₀.continuous.prodMk hcb₀)))
  have hlim : (fun y ↦ cutoffCurrent χ b₀ α₀ y ![v, w]) =
      fun y ↦ Φ (α₀ y, fderiv ℝ α₀ y, b₀ y, extDeriv b₀ y) :=
    funext (hform hα₀ (hb₀.differentiable one_ne_zero))
  rw [hlim]
  refine tendstoLocallyUniformlyOn_univ.1
    ((isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      hcont.continuousOn).2 fun x _ ↦ ?_)
  -- The one-jets converge jointly in the index and the point.
  refine ((hΦc.tendsto _).comp
    (((hαl.comp_tendsto tendsto_fst).tendsto_comp hα₀.continuous.continuousAt
        tendsto_snd).prodMk_nhds
    (((hdαl.comp_tendsto tendsto_fst).tendsto_comp
        (hα₀.continuous_fderiv (by simp)).continuousAt tendsto_snd).prodMk_nhds
      (((hbl.comp_tendsto tendsto_fst).tendsto_comp hb₀.continuous.continuousAt
          tendsto_snd).prodMk_nhds
        ((hdbl.comp_tendsto tendsto_fst).tendsto_comp hcb₀.continuousAt tendsto_snd))))).congr
    fun p ↦ ?_
  exact (hform (hα p.1) (hb p.1) p.2).symm

/-! ### The phase form weighted by `|α|²` -/

/-- **The cutoff phase form for `χ = id`** is `|α|² τ = Im (conj α ∇_a α)`, at every point,
including the zeros of `α`, where both sides vanish. -/
theorem cutoffPhaseForm_id_apply_eq_im (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x v : E) :
    cutoffPhaseForm id b α x (fun _ ↦ v) = (conj (α x) * covariantDeriv b α x v).im := by
  by_cases h : α x = 0
  · simp [h]
  · rw [cutoffPhaseForm_apply, smul_apply,
      covariantPhaseForm_apply_eq_div h, id, smul_eq_mul]
    field_simp [(normSq_pos.2 h).ne']

/-- `|α|² τ = Im (conj α dα) + |α|² b`: the two summands are as regular as `dα` and `b`, also
across the zeros of `α`. -/
private theorem cutoffPhaseForm_id_eq (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) :
    cutoffPhaseForm id b α =
      (fun y ↦ imOneForm (conj (α y) • fderiv ℝ α y)) + (fun y ↦ normSq (α y)) • b := by
  funext y
  ext v
  have hv : v = fun _ ↦ v 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
  rw [hv, cutoffPhaseForm_id_apply_eq_im]
  simp only [covariantDeriv_apply, Pi.add_apply, Pi.smul_apply', add_apply,
    smul_apply, imOneForm_apply, _root_.smul_apply, smul_eq_mul,
    Complex.real_smul, normSq_apply, mul_add, add_im, mul_im, mul_re, conj_re, conj_im, I_re, I_im,
    ofReal_re, ofReal_im]
  ring

/-- The phase form weighted by `|α|²` is `C^n` at `x` when `α` is `C^(n + 1)` and `b` is `C^n`
at `x`, also at the zeros of `α`. -/
theorem contDiffAt_cutoffPhaseForm_id {n : WithTop ℕ∞} (hα : ContDiffAt ℝ (n + 1) α x)
    (hb : ContDiffAt ℝ n b x) : ContDiffAt ℝ n (cutoffPhaseForm id b α) x := by
  rw [cutoffPhaseForm_id_eq]
  have hα' : ContDiffAt ℝ n α x := hα.of_le le_self_add
  have hc : ContDiffAt ℝ n (fun y ↦ conj (α y)) x :=
    conjCLE.contDiff.contDiffAt.comp x hα'
  have hs : ContDiffAt ℝ n (fun y ↦ normSq (α y)) x := by
    simp_rw [normSq_eq_norm_sq]
    exact (contDiff_norm_sq ℝ).contDiffAt.comp x hα'
  exact (imOneForm.contDiff.contDiffAt.comp x (hc.smul (hα.fderiv_right le_rfl))).add (hs.smul hb)

/-- The phase form weighted by `|α|²` is `C^n` when `α` is `C^(n + 1)` and `b` is `C^n`. -/
theorem contDiff_cutoffPhaseForm_id {n : WithTop ℕ∞} (hα : ContDiff ℝ (n + 1) α)
    (hb : ContDiff ℝ n b) : ContDiff ℝ n (cutoffPhaseForm id b α) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_cutoffPhaseForm_id hα.contDiffAt hb.contDiffAt

/-- **The differential of the phase form weighted by `|α|²`.** For `α` that is `C²` and `b`
differentiable at `x`,

`d(|α|² τ)(v, w) = 2 Im (conj (∇_v α) ∇_w α) + |α|² db(v, w)`,

at every point, including the zeros of `α`. This is the formula of `cutoffCurrent_apply_pair`
for `χ = id`, which does not vanish near `0`. -/
theorem extDeriv_cutoffPhaseForm_id_apply_pair (hα : ContDiffAt ℝ 2 α x)
    (hb : DifferentiableAt ℝ b x) (v w : E) :
    extDeriv (cutoffPhaseForm id b α) x ![v, w] =
      2 * (conj (covariantDeriv b α x v) * covariantDeriv b α x w).im +
        normSq (α x) * extDeriv b x ![v, w] := by
  have hα₁ : DifferentiableAt ℝ α x := hα.differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ α) x :=
    (hα.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hsymm := hα.isSymmSndFDerivAt (by simp)
  have hc : HasFDerivAt (fun y ↦ conj (α y))
      ((conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ α x)) x :=
    (conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp x hα₁.hasFDerivAt
  have h₁ : HasFDerivAt (fun y ↦ imOneForm (conj (α y) • fderiv ℝ α y))
      (imOneForm.comp (conj (α x) • fderiv ℝ (fderiv ℝ α) x +
        ((conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ α x)).smulRight
          (fderiv ℝ α x))) x :=
    imOneForm.hasFDerivAt.comp x (hc.smul hd.hasFDerivAt)
  have hs : HasFDerivAt (fun y ↦ normSq (α y))
      (2 • (innerSL ℝ (α x)).comp (fderiv ℝ α x)) x := by
    simp_rw [normSq_eq_norm_sq]
    exact hα₁.hasFDerivAt.norm_sq
  rw [cutoffPhaseForm_id_eq, extDeriv_add h₁.differentiableAt (hs.differentiableAt.smul hb),
    extDeriv_function_smul hs.differentiableAt hb, add_apply,
    add_apply, extDeriv_apply_pair, h₁.fderiv, hs.fderiv,
    alternatizeUncurryFin_apply_pair]
  -- The `conj α d²α` terms cancel by the symmetry of `d²α`.
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, imOneForm_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearEquiv.coe_coe, conjCLE_apply, innerSL_apply_apply, Complex.inner, smul_eq_mul,
    Complex.real_smul, nsmul_eq_mul, Nat.cast_ofNat, covariantDeriv_apply, hsymm.eq v w]
  simp only [mul_re, mul_im, add_re, add_im, conj_re, conj_im, I_re, I_im, ofReal_re, ofReal_im,
    normSq_apply]
  ring

/-! ### The modulus potential -/

/-- The modulus potential `H(s) = ∫₁ˢ χ(t) / t dt`, normalized by `H(1) = 0`. When `χ` is
continuous and vanishes near `0` it is a primitive of `χ(s) / s`
(`hasDerivAt_modulusPotential`). -/
def modulusPotential (χ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..s, χ t / t

/-- The modulus potential vanishes at `1`. -/
@[simp]
theorem modulusPotential_one (χ : ℝ → ℝ) : modulusPotential χ 1 = 0 :=
  intervalIntegral.integral_same

/-- The modulus potential is a primitive of `χ(s) / s` on all of `ℝ`, for a continuous cutoff
vanishing near `0`. At `s = 0` the derivative is `0`, which is `χ(0) / 0` in Lean. -/
theorem hasDerivAt_modulusPotential (hχ : Continuous χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (s : ℝ) :
    HasDerivAt (modulusPotential χ) (χ s / s) s :=
  let hcont := hχ.div_id_of_eventuallyEq_zero hχ₀
  intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

/-- The modulus potential of a `Cⁿ` cutoff vanishing near `0` is `Cⁿ⁺¹`, since its derivative
`χ(s) / s` is `Cⁿ`. -/
theorem contDiff_modulusPotential_of_contDiff {n : ℕ∞} (hχ : ContDiff ℝ n χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) : ContDiff ℝ (n + 1) (modulusPotential χ) := by
  have hH := hasDerivAt_modulusPotential hχ.continuous hχ₀
  -- `χ(s) / s` vanishes near `0` and is a quotient by a nonvanishing function elsewhere.
  have hq : ContDiff ℝ n fun t ↦ χ t / t := by
    refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
    rcases eq_or_ne t 0 with rfl | ht
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hχ₀.mono fun s hs ↦ by simp [hs.trans (Pi.zero_apply s)])
    · exact hχ.contDiffAt.div contDiffAt_id ht
  refine contDiff_succ_iff_deriv.2 ⟨fun t ↦ (hH t).differentiableAt, by simp, ?_⟩
  rwa [show deriv (modulusPotential χ) = fun t ↦ χ t / t from funext fun t ↦ (hH t).deriv]

/-- The modulus potential of a continuous cutoff vanishing near `0` is `C¹`. -/
theorem contDiff_modulusPotential (hχ : Continuous χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    ContDiff ℝ 1 (modulusPotential χ) := by
  simpa using contDiff_modulusPotential_of_contDiff (n := 0) (contDiff_zero.2 hχ) hχ₀

/-- **The modulus potential above the threshold.** If `c < 1` and `χ = 1` on `(c, ∞)`, then
`H(s) = log s` for every `s > max c 0`. -/
theorem modulusPotential_eq_log {c s : ℝ} (hc : c < 1) (hχ : EqOn χ 1 (Ioi c)) (hs : c < s)
    (hs₀ : 0 < s) : modulusPotential χ s = Real.log s := by
  -- Every point between `1` and `s` lies above `c`, where `χ = 1`.
  have h₁ (t : ℝ) (ht : t ∈ uIcc 1 s) : c < t := (lt_min hc hs).trans_le ht.1
  rw [modulusPotential, intervalIntegral.integral_congr (g := fun t ↦ t⁻¹) fun t ht ↦ by
    simp [hχ (h₁ t ht)], _root_.integral_inv_of_pos one_pos hs₀, div_one]

/-- The modulus potential is constant near `0`, for a cutoff vanishing near `0`. -/
theorem modulusPotential_eventuallyEq (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    modulusPotential χ =ᶠ[𝓝 0] fun _ ↦ modulusPotential χ 0 := by
  obtain ⟨ε, hε, hzero⟩ := (nhds_basis_Ioo_pos (0 : ℝ)).eventually_iff.1 hχ₀
  rw [zero_sub, zero_add] at hzero
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with s hs
  have hsub : uIcc 0 s ⊆ Ioo (-ε) ε := ordConnected_Ioo.uIcc_subset ⟨by linarith, hε⟩ hs
  have hf0 : EqOn (fun t ↦ χ t / t) 0 (uIcc 0 s) := fun t ht ↦ by simp [hzero (hsub ht)]
  have hint : IntervalIntegrable (fun t ↦ χ t / t) volume 0 s :=
    intervalIntegrable_iff.2 (integrableOn_zero.congr_fun
      (fun t ht ↦ (hf0 (uIoc_subset_uIcc ht)).symm) measurableSet_uIoc)
  have h0s : (∫ t in (0 : ℝ)..s, χ t / t) = 0 := by
    rw [intervalIntegral.integral_congr hf0]
    exact intervalIntegral.integral_zero
  by_cases h : IntervalIntegrable (fun t ↦ χ t / t) volume 1 0
  · rw [modulusPotential, modulusPotential,
      ← intervalIntegral.integral_add_adjacent_intervals h hint, h0s, add_zero]
  · have h' : ¬ IntervalIntegrable (fun t ↦ χ t / t) volume 1 s := fun h's ↦ h (h's.trans hint.symm)
    rw [modulusPotential, modulusPotential, intervalIntegral.integral_undef h,
      intervalIntegral.integral_undef h']

/-- **Pointwise bound on the modulus potential.** If `χ` vanishes on `(0, c)` and `|χ| ≤ 1`, then
`|H(s)| ≤ |s - 1| / c` for `s ≥ 0`. -/
theorem abs_modulusPotential_le {c : ℝ} (hc : 0 < c) (hχc : ∀ t, 0 < t → t < c → χ t = 0)
    (hχ₁ : ∀ t, |χ t| ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    |modulusPotential χ s| ≤ |s - 1| / c := by
  rw [div_eq_inv_mul, modulusPotential, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
  have ht₀ : 0 < t := (le_inf zero_le_one hs).trans_lt ht.1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht₀]
  rcases lt_or_ge t c with htc | htc
  · rw [hχc t ht₀ htc, abs_zero, zero_div]
    exact inv_nonneg.2 hc.le
  · calc |χ t| / t ≤ 1 / t := div_le_div_of_nonneg_right (hχ₁ t) ht₀.le
      _ ≤ 1 / c := one_div_le_one_div_of_le hc htc
      _ = c⁻¹ := one_div c

/-- **The modulus potential lies above the logarithm.** If `χ ≤ 1` and `χ = 1` on `(c, ∞)` with
`c < 1`, then `log s ≤ H(s)` for every `s > 0`: the core defect `H(s) - log s` is nonnegative. It
vanishes for `s > c` (`modulusPotential_eq_log`). -/
theorem log_le_modulusPotential {c s : ℝ} (hχ₁ : ∀ t, χ t ≤ 1) (hc : c < 1)
    (hχ : EqOn χ 1 (Ioi c)) (hs : 0 < s) : Real.log s ≤ modulusPotential χ s := by
  rcases lt_or_ge c s with hcs | hsc
  · exact (modulusPotential_eq_log hc hχ hcs hs).ge
  have hs₁ : s ≤ 1 := hsc.trans hc.le
  -- `log s = -∫ₛ¹ t⁻¹` and `H(s) = -∫ₛ¹ χ(t) / t`, with `χ(t) / t ≤ t⁻¹` on `[s, 1]`; if
  -- `χ(t) / t` is not integrable on `[s, 1]`, then `H(s) = 0 ≥ log s`.
  have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume s 1 :=
    intervalIntegral.intervalIntegrable_inv (fun t ht ↦ (hs.trans_le (by
      simpa [hs₁] using ht.1)).ne') continuousOn_id
  rw [modulusPotential, intervalIntegral.integral_symm, ← neg_neg (Real.log s), neg_le_neg_iff,
    ← Real.log_inv, ← one_div, ← integral_inv_of_pos hs one_pos]
  by_cases hint : IntervalIntegrable (fun t ↦ χ t / t) volume s 1
  · refine intervalIntegral.integral_mono_on hs₁ hint hinv fun t ht ↦ ?_
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (hs.trans_le ht.1).le) (hχ₁ t)
  · rw [intervalIntegral.integral_undef hint, integral_inv_of_pos hs one_pos]
    exact Real.log_nonneg ((one_le_div hs).2 hs₁)

/-- **The modulus potential on the core is at most `log c`.** If `χ` is measurable with values in
`[0, 1]` and `χ = 1` on `(c, ∞)`, then `H(s) ≤ log c` for `0 < s ≤ c`: since `χ ≥ 0`, `H` is
nondecreasing, and `H(c) ≤ log c` because `χ ≤ 1`, with equality when `c < 1`. Together with
`log_le_modulusPotential`, the core defect `H(s) - log s` lies between `0` and `log c - log s` on
`(0, c]` when `c < 1`. -/
theorem modulusPotential_le_log {c s : ℝ} (hχm : Measurable χ) (hχ₁ : ∀ t, χ t ∈ Icc 0 1)
    (hχ : EqOn χ 1 (Ioi c)) (hs : 0 < s) (hsc : s ≤ c) :
    modulusPotential χ s ≤ Real.log c := by
  have hc₀ : 0 < c := hs.trans_le hsc
  -- `χ(t) / t` is integrable on every interval of positive numbers, being bounded by `t⁻¹`.
  have hinv {a : ℝ} (ha : 0 < a) : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 1 a :=
    intervalIntegral.intervalIntegrable_inv (fun t ht ↦ ((lt_min one_pos ha).trans_le
      ht.1).ne') continuousOn_id
  have hint {a : ℝ} (ha : 0 < a) : IntervalIntegrable (fun t ↦ χ t / t) volume 1 a := by
    refine (hinv ha).mono_fun (hχm.div measurable_id).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    dsimp only
    rw [norm_div, norm_inv, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (norm_nonneg _))
      (abs_le.2 ⟨by linarith [(hχ₁ t).1], (hχ₁ t).2⟩)
  -- `H(c) ≤ log c = ∫₁ᶜ t⁻¹`: for `c < 1`, `χ = 1` on `(c, 1]`; for `c ≥ 1`, `χ(t) / t ≤ t⁻¹`.
  have hHc : modulusPotential χ c ≤ Real.log c := by
    have hlog : Real.log c = ∫ t in (1 : ℝ)..c, t⁻¹ := by
      rw [integral_inv_of_pos one_pos hc₀, div_one]
    rw [modulusPotential, hlog]
    rcases lt_or_ge c 1 with hc | hc
    · refine (intervalIntegral.integral_congr_ae (.of_forall fun t ht ↦ ?_)).le
      rw [uIoc_of_ge hc.le] at ht
      rw [hχ ht.1, Pi.one_apply, one_div]
    · refine intervalIntegral.integral_mono_on hc (hint hc₀) (hinv hc₀) fun t ht ↦ ?_
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.2 (one_pos.trans_le ht.1).le) (hχ₁ t).2
  -- `H(c) - H(s) = ∫ₛᶜ χ(t) / t ≥ 0`.
  have hsub := intervalIntegral.integral_interval_sub_left (hint hc₀) (hint hs)
  have hnn : 0 ≤ ∫ t in s..c, χ t / t :=
    intervalIntegral.integral_nonneg hsc fun t ht ↦ div_nonneg (hχ₁ t).1 (hs.trans_le ht.1).le
  simp only [modulusPotential] at hsub hHc ⊢
  linarith

/-! ### The modulus-potential decomposition of the cutoff phase form -/

section AlmostComplex

variable [FiniteDimensional ℝ E] (J : AlmostComplexStructure E)

/-- The `J`-antilinear part `∂bar_a α = (∇_a α + i ∇_a α ∘ J) / 2` of the covariant derivative. -/
def covariantDBar (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x : E) : E →L[ℝ] ℂ :=
  (2⁻¹ : ℂ) • (covariantDeriv b α x +
    I • (covariantDeriv b α x).comp (LinearMap.toContinuousLinearMap J.toLinearMap))

/-- `∂bar_a α` evaluated on a vector. -/
@[simp]
theorem covariantDBar_apply (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x v : E) :
    covariantDBar J b α x v = (covariantDeriv b α x v + I * covariantDeriv b α x (J v)) / 2 := by
  simp [covariantDBar, div_eq_inv_mul, mul_add]

/-- `∂bar_a α` is the complex-antilinear part `TauCeti.complexAntilinearPart` of `∇_a α`, for the
structure `J` on `E` and multiplication by `I` on `ℂ`. -/
theorem coe_covariantDBar_eq_complexAntilinearPart (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ)
    (x : E) :
    ⇑(covariantDBar J b α x) =
      complexAntilinearPart J.toLinearMap (DistribSMul.toLinearMap ℝ ℂ I)
        (covariantDeriv b α x : E →ₗ[ℝ] ℂ) := by
  ext v
  simp only [covariantDBar_apply, complexAntilinearPart_apply, ContinuousLinearMap.coe_coe,
    DistribSMul.toLinearMap_apply, smul_eq_mul, real_smul, ofReal_inv, ofReal_ofNat]
  ring

/-- `∂bar_a α` is `J`-antilinear: `∂bar_a α (J v) = -i ∂bar_a α v`. -/
theorem covariantDBar_apply_apply (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x v : E) :
    covariantDBar J b α x (J v) = -I * covariantDBar J b α x v := by
  have hI : DistribSMul.toLinearMap ℝ ℂ I ∘ₗ DistribSMul.toLinearMap ℝ ℂ I = -LinearMap.id := by
    ext z
    simp [← mul_assoc]
  have h := (isComplexAntilinear_complexAntilinearPart J.square_neg hI
    (covariantDeriv b α x : E →ₗ[ℝ] ℂ)).apply v
  rw [← coe_covariantDBar_eq_complexAntilinearPart, DistribSMul.toLinearMap_apply] at h
  rw [h, smul_eq_mul, neg_mul]

/-- `∂_a α = ∇_a α - ∂bar_a α` is the complex-linear part `TauCeti.complexLinearPart` of
`∇_a α`, for the structure `J` on `E` and multiplication by `I` on `ℂ`. -/
theorem coe_covariantDeriv_sub_covariantDBar_eq_complexLinearPart (b : E → E [⋀^Fin 1]→L[ℝ] ℝ)
    (α : E → ℂ) (x : E) :
    ((covariantDeriv b α x - covariantDBar J b α x : E →L[ℝ] ℂ) : E →ₗ[ℝ] ℂ) =
      complexLinearPart J.toLinearMap (DistribSMul.toLinearMap ℝ ℂ I)
        (covariantDeriv b α x : E →ₗ[ℝ] ℂ) := by
  ext v
  simp only [ContinuousLinearMap.coe_coe, _root_.sub_apply, covariantDBar_apply,
    complexLinearPart_apply, DistribSMul.toLinearMap_apply, smul_eq_mul, real_smul, ofReal_inv,
    ofReal_ofNat]
  ring

/-- The `J`-linear part `∂_a α = ∇_a α - ∂bar_a α` of the covariant derivative is `J`-linear:
`∂_a α (J v) = i ∂_a α v`. -/
theorem covariantDeriv_sub_covariantDBar_isComplexLinear (b : E → E [⋀^Fin 1]→L[ℝ] ℝ)
    (α : E → ℂ) (x : E) :
    IsComplexLinear J.toLinearMap (DistribSMul.toLinearMap ℝ ℂ I)
      ((covariantDeriv b α x - covariantDBar J b α x : E →L[ℝ] ℂ) : E →ₗ[ℝ] ℂ) := by
  rw [coe_covariantDeriv_sub_covariantDBar_eq_complexLinearPart]
  exact isComplexLinear_complexLinearPart J.square_neg Complex.toLinearMap_I_comp_toLinearMap_I _

/-- `∂bar_a α` vanishes at `x` exactly when the covariant derivative `∇_a α` is complex linear
there, `∇_a α (J v) = i ∇_a α v`. -/
theorem covariantDBar_eq_zero_iff (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x : E) :
    covariantDBar J b α x = 0 ↔ ∀ v, covariantDeriv b α x (J v) = I * covariantDeriv b α x v := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  · have hv := congrArg (fun L ↦ L v) h
    simp only [covariantDBar_apply, zero_apply] at hv
    linear_combination (-2 * I) * hv + covariantDeriv b α x (J v) * I_sq
  · simp only [covariantDBar_apply, h v, zero_apply]
    linear_combination covariantDeriv b α x v * I_sq / 2

/-- For an almost complex structure `J`, the failure `∇_a α ∘ J - i ∇_a α` of `∇_a α` to intertwine
`J` with `i` is `-2 i ∂bar_a α`. -/
theorem covariantDeriv_comp_sub_I_smul_eq (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x : E) :
    (covariantDeriv b α x).comp (LinearMap.toContinuousLinearMap J.toLinearMap) -
        I • covariantDeriv b α x = (-2 * I) • covariantDBar J b α x := by
  ext v
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', _root_.smul_apply, smul_eq_mul, covariantDBar_apply]
  linear_combination covariantDeriv b α x (J v) * I_sq

/-- **The defect of `∇_a α` for a structure near `J`.** For a continuous real-linear map `L` and an
almost complex structure `J`,

`‖∇_a α ∘ L - i ∇_a α‖ ≤ 2 ‖∂bar_a α‖ + ‖∇_a α‖ ‖L - J‖`. -/
theorem norm_covariantDeriv_comp_sub_I_smul_le (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x : E)
    (L : E →L[ℝ] E) :
    ‖(covariantDeriv b α x).comp L - I • covariantDeriv b α x‖ ≤
      2 * ‖covariantDBar J b α x‖ +
        ‖covariantDeriv b α x‖ * ‖L - LinearMap.toContinuousLinearMap J.toLinearMap‖ := by
  set Jc := LinearMap.toContinuousLinearMap J.toLinearMap
  have h : (covariantDeriv b α x).comp L - I • covariantDeriv b α x =
      ((covariantDeriv b α x).comp Jc - I • covariantDeriv b α x) +
        (covariantDeriv b α x).comp (L - Jc) := by
    rw [ContinuousLinearMap.comp_sub]
    abel
  rw [h, covariantDeriv_comp_sub_I_smul_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (ContinuousLinearMap.opNorm_comp_le _ _))
  rw [norm_smul, norm_mul, norm_neg, Complex.norm_two, norm_I, mul_one]

/-- **Naturality of `∂bar_a α`.** If the derivative of `f` at `y` intertwines a structure `J'` on
`F` with `J`, then `∂bar_a α` of the pulled-back pair `(f^* b, α ∘ f)` at `y` is `∂bar_a α` of
`(b, α)` at `f y` composed with the derivative of `f`. -/
theorem covariantDBar_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (J' : AlmostComplexStructure F) {f : F → E} {y : F}
    (hα : DifferentiableAt ℝ α (f y)) (hf : DifferentiableAt ℝ f y)
    (hJ : ∀ v, fderiv ℝ f y (J' v) = J (fderiv ℝ f y v)) :
    covariantDBar J' (fun z ↦ (b (f z)).compContinuousLinearMap (fderiv ℝ f z)) (α ∘ f) y =
      (covariantDBar J b α (f y)).comp (fderiv ℝ f y) := by
  ext v
  simp [covariantDeriv_comp hα hf, hJ]

/-- If `J` preserves the norm, then `‖∂_a α‖ ≤ ‖∇_a α‖`, since
`∂_v α = (∇_v α - i ∇_{J v} α) / 2`. -/
theorem norm_covariantDeriv_sub_covariantDBar_le (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x : E) :
    ‖covariantDeriv b α x - covariantDBar J b α x‖ ≤ ‖covariantDeriv b α x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hv : (covariantDeriv b α x - covariantDBar J b α x) v =
      (covariantDeriv b α x v - I * covariantDeriv b α x (J v)) / 2 := by
    simp only [_root_.sub_apply, covariantDBar_apply]
    ring
  rw [hv, norm_div, Complex.norm_ofNat]
  calc ‖covariantDeriv b α x v - I * covariantDeriv b α x (J v)‖ / 2
      ≤ (‖covariantDeriv b α x v‖ + ‖covariantDeriv b α x (J v)‖) / 2 := by
        gcongr
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_mul, norm_I, one_mul]
    _ ≤ (‖covariantDeriv b α x‖ * ‖v‖ + ‖covariantDeriv b α x‖ * ‖v‖) / 2 := by
        gcongr
        · exact (covariantDeriv b α x).le_opNorm v
        · exact ((covariantDeriv b α x).le_opNorm (J v)).trans_eq (by rw [hJ])
    _ = ‖covariantDeriv b α x‖ * ‖v‖ := by ring

omit J in
/-- `∂bar_a α` of a `C¹` section for a continuous connection form, taken at each point `x` for the
structure `J x` of a continuous family of almost complex structures, is continuous. -/
theorem continuous_covariantDBar_of_continuous {J : E → AlmostComplexStructure E}
    (hJ : Continuous fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap)
    {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} (hα : ContDiff ℝ 1 α) (hb : Continuous b) :
    Continuous fun x ↦ covariantDBar (J x) b α x := by
  have h := continuous_covariantDeriv hα hb
  unfold covariantDBar
  fun_prop

/-- `∂bar_a α` of a `C¹` section for a continuous connection form is continuous. -/
theorem continuous_covariantDBar {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} (hα : ContDiff ℝ 1 α)
    (hb : Continuous b) : Continuous (covariantDBar J b α) :=
  continuous_covariantDBar_of_continuous (J := fun _ ↦ J) continuous_const hα hb

/-- The correction one-form `E = 2 χ(|α|²) Re (α⁻¹ ∂bar_a α) ∘ J`. -/
def cutoffDBarForm (χ : ℝ → ℝ) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x : E) :
    E [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingletonLIE (0 : Fin 1) ((2 * χ (normSq (α x))) •
    (reCLM.comp ((α x)⁻¹ • covariantDBar J b α x)).comp
      (LinearMap.toContinuousLinearMap J.toLinearMap))

/-- The correction form evaluated on a vector. -/
@[simp]
theorem cutoffDBarForm_apply (χ : ℝ → ℝ) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x : E)
    (v : Fin 1 → E) :
    cutoffDBarForm J χ b α x v =
      2 * χ (normSq (α x)) * ((α x)⁻¹ * covariantDBar J b α x (J (v 0))).re := by
  simp [cutoffDBarForm]

/-- Since `∂bar_a α` is `J`-antilinear, `E = 2 χ(|α|²) Im (α⁻¹ ∂bar_a α)`. -/
theorem cutoffDBarForm_apply_eq_im (χ : ℝ → ℝ) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ)
    (x : E) (v : Fin 1 → E) :
    cutoffDBarForm J χ b α x v =
      2 * χ (normSq (α x)) * ((α x)⁻¹ * covariantDBar J b α x (v 0)).im := by
  rw [cutoffDBarForm_apply, covariantDBar_apply_apply]
  congr 1
  simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im]
  ring

/-- **The modulus-potential decomposition.** If `χ(0) = 0` and `H` has derivative `χ(s) / s` at
`s = |α x|²`, then `χ(|α|²) τ = d^c_J H(|α|²) + 2 χ(|α|²) Re (α⁻¹ ∂bar_a α) ∘ J` at `x`. The modulus
potential `TauCeti.SeibergWitten.modulusPotential χ` has this derivative at every `s` when `χ` is
continuous and vanishes near `0` (`TauCeti.SeibergWitten.hasDerivAt_modulusPotential`). -/
theorem cutoffPhaseForm_eq_twistedDifferential_add {H : ℝ → ℝ}
    (hH : HasDerivAt H (χ (normSq (α x)) / normSq (α x)) (normSq (α x))) (hχ : χ 0 = 0)
    (hα : DifferentiableAt ℝ α x) :
    cutoffPhaseForm χ b α x =
      J.twistedDifferential (fun y ↦ H (normSq (α y))) x + cutoffDBarForm J χ b α x := by
  -- The derivative of `|α|²` is `2 Re (conj α dα)`.
  have hd : HasFDerivAt (fun y ↦ normSq (α y))
      (2 • (innerSL ℝ (α x)).comp (fderiv ℝ α x)) x := by
    simp_rw [normSq_eq_norm_sq]
    exact hα.hasFDerivAt.norm_sq
  have hc := J.twistedDifferential_comp hH hd.differentiableAt
  rw [Function.comp_def] at hc
  rw [hc]
  ext v
  obtain ⟨w, rfl⟩ : ∃ w, v = fun _ ↦ w := ⟨v 0, funext fun i ↦ by fin_cases i; rfl⟩
  simp only [add_apply, J.twistedDifferential_apply, cutoffDBarForm_apply,
    hd.fderiv, covariantDBar_apply, J.apply_apply, map_neg, cutoffPhaseForm_apply,
    smul_apply, covariantPhaseForm_apply, phaseForm_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.inner,
    covariantDeriv_apply, smul_eq_mul, real_smul, nsmul_eq_mul, Nat.cast_ofNat]
  by_cases h : α x = 0
  · simp [h, hχ]
  · have hn := (normSq_pos.2 h).ne'
    simp only [mul_re, mul_im, add_re, add_im, neg_re, neg_im, conj_re, conj_im, ofReal_re,
      ofReal_im, I_re, I_im, div_ofNat_re, div_ofNat_im, inv_re, inv_im]
    field_simp
    rw [normSq_apply]
    ring

/-- **The phase form of a holomorphic section.** At a point where `α` does not vanish and
`∂bar_a α = 0`, the phase form `τ = Im (α⁻¹ dα) + b` is the twisted differential of `log |α|²`:
`τ = d^c_J log |α|²`. -/
theorem covariantPhaseForm_eq_twistedDifferential_log (hα : DifferentiableAt ℝ α x)
    (h₀ : α x ≠ 0) (hdbar : covariantDBar J b α x = 0) :
    covariantPhaseForm b α x = J.twistedDifferential (fun y ↦ Real.log (‖α y‖ ^ 2)) x := by
  have hn : normSq (α x) ≠ 0 := (normSq_pos.2 h₀).ne'
  -- Specialize the modulus-potential decomposition to `χ = 1` away from `0` and `H = log`.
  have hH : HasDerivAt Real.log ((fun s : ℝ ↦ if s = 0 then (0 : ℝ) else 1) (normSq (α x)) /
      normSq (α x)) (normSq (α x)) := by
    simpa [hn, one_div] using Real.hasDerivAt_log hn
  have h := cutoffPhaseForm_eq_twistedDifferential_add J
    (χ := fun s : ℝ ↦ if s = 0 then (0 : ℝ) else 1) (b := b) hH (by simp) hα
  simp only [cutoffPhaseForm_apply, hn, ite_false, one_smul] at h
  have hE : cutoffDBarForm J (fun s : ℝ ↦ if s = 0 then (0 : ℝ) else 1) b α x = 0 := by
    ext v
    simp [hdbar]
  rw [h, hE, add_zero]
  simp_rw [normSq_eq_norm_sq]

/-- **Product rule for `∂bar_a`.** For a second connection form `a' = i b'`,
`∂bar_a (h α) = α ∂bar_(a - a') h + h ∂bar_(a') α`. -/
theorem covariantDBar_mul {h : E → ℂ} (b' : E → E [⋀^Fin 1]→L[ℝ] ℝ)
    (hh : DifferentiableAt ℝ h x) (hα : DifferentiableAt ℝ α x) :
    covariantDBar J b (h * α) x =
      α x • covariantDBar J (b - b') h x + h x • covariantDBar J b' α x := by
  ext v
  simp only [covariantDBar_apply, covariantDeriv_apply, fderiv_mul hh hα, Pi.mul_apply,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul, real_smul, Pi.sub_apply,
    sub_apply, ofReal_sub]
  ring

/-- **The quotient of two holomorphic sections is holomorphic.** If `∂bar_a (h α') = 0`,
`∂bar_(a') α' = 0` and `α'` does not vanish at `x`, then `∂bar_(a - a') h = 0` at `x`. -/
theorem covariantDBar_sub_eq_zero_of_mul {h α' : E → ℂ} {b' : E → E [⋀^Fin 1]→L[ℝ] ℝ}
    (hh : DifferentiableAt ℝ h x) (hα' : DifferentiableAt ℝ α' x) (hx : α' x ≠ 0)
    (hdbar : covariantDBar J b (h * α') x = 0) (hdbar' : covariantDBar J b' α' x = 0) :
    covariantDBar J (b - b') h x = 0 := by
  ext v
  have hv := congrArg (fun φ : E →L[ℝ] ℂ ↦ φ v) hdbar
  simp only [covariantDBar_mul J b' hh hα', hdbar', _root_.add_apply, _root_.smul_apply,
    zero_apply, smul_eq_mul, mul_zero, add_zero] at hv
  exact (mul_eq_zero.1 hv).resolve_left hx

/-- **The quotient of two holomorphic sections is holomorphic everywhere.** If `α = h α'` with
`h` of class `C¹`, `∂bar_a α = 0` and `∂bar_(a') α' = 0` everywhere, and `α'` is differentiable
and nonzero on a dense set, then `∂bar_(a - a') h = 0` everywhere, including at the zeros of `α'`.
-/
theorem covariantDBar_sub_eq_zero_of_dense {h α' : E → ℂ} {b' : E → E [⋀^Fin 1]→L[ℝ] ℝ}
    (hb : Continuous b) (hb' : Continuous b') (hh : ContDiff ℝ 1 h) (hα' : Differentiable ℝ α')
    (hα : α = h * α') (hdense : Dense {y | α' y ≠ 0}) (hdbar : ∀ y, covariantDBar J b α y = 0)
    (hdbar' : ∀ y, covariantDBar J b' α' y = 0) : covariantDBar J (b - b') h = 0 :=
  (continuous_covariantDBar J hh (hb.sub hb')).ext_on hdense continuous_const fun y hy ↦
    covariantDBar_sub_eq_zero_of_mul J (hh.differentiable one_ne_zero y) (hα' y) hy
      (hα ▸ hdbar y) (hdbar' y)

/-- **Pointwise bound on the correction form.** If `χ` vanishes on `[0, c)` and `|χ| ≤ 1`, then
`‖2 χ(|α|²) Re (α⁻¹ ∂bar_a α) ∘ J‖ ≤ (2 / √c) ‖∂bar_a α‖`. -/
theorem norm_cutoffDBarForm_le {c : ℝ} (hc : 0 < c) (hχc : ∀ t, 0 ≤ t → t < c → χ t = 0)
    (hχ₁ : ∀ t, |χ t| ≤ 1) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) (x : E) :
    ‖cutoffDBarForm J χ b α x‖ ≤ 2 / √c * ‖covariantDBar J b α x‖ := by
  have hB : 0 ≤ 2 / √c * ‖covariantDBar J b α x‖ := by positivity
  refine (cutoffDBarForm J χ b α x).opNorm_le_bound hB fun v ↦ ?_
  rw [Fin.prod_univ_one, cutoffDBarForm_apply_eq_im, Real.norm_eq_abs]
  rcases lt_or_ge (normSq (α x)) c with hlt | hge
  · rw [hχc _ (normSq_nonneg _) hlt]
    simp only [mul_zero, zero_mul, abs_zero]
    positivity
  · have hα : √c ≤ ‖α x‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (α x)), ← normSq_eq_norm_sq]
      exact Real.sqrt_le_sqrt hge
    have hsc : 0 < √c := Real.sqrt_pos.2 hc
    have hα₀ : 0 < ‖α x‖ := hsc.trans_le hα
    calc |2 * χ (normSq (α x)) * ((α x)⁻¹ * covariantDBar J b α x (v 0)).im|
        ≤ 2 * 1 * (‖α x‖⁻¹ * (‖covariantDBar J b α x‖ * ‖v 0‖)) := by
          rw [abs_mul, abs_mul, abs_two]
          gcongr
          · exact hχ₁ _
          · refine (abs_im_le_norm _).trans ?_
            rw [norm_mul, norm_inv]
            gcongr
            exact (covariantDBar J b α x).le_opNorm (v 0)
      _ ≤ 2 / √c * ‖covariantDBar J b α x‖ * ‖v 0‖ := by
          have hinv := inv_anti₀ hsc hα
          have hD := mul_nonneg (norm_nonneg (covariantDBar J b α x)) (norm_nonneg (v 0))
          rw [mul_one, div_eq_mul_inv]
          nlinarith

/-! ### The cutoff current on complex lines -/

/-- On a complex line `(v, J v)`, `Im (conj (∇_v α) ∇_{J v} α) = |∂_v α|² - |∂bar_v α|²`, where
`∂_a α = ∇_a α - ∂bar_a α` is the `J`-linear part of the covariant derivative. -/
theorem im_conj_covariantDeriv_mul_covariantDeriv_apply (b : E → E [⋀^Fin 1]→L[ℝ] ℝ)
    (α : E → ℂ) (x v : E) :
    (conj (covariantDeriv b α x v) * covariantDeriv b α x (J v)).im =
      ‖covariantDeriv b α x v - covariantDBar J b α x v‖ ^ 2 -
        ‖covariantDBar J b α x v‖ ^ 2 := by
  simp only [covariantDBar_apply, ← normSq_eq_norm_sq, normSq_apply, mul_im, mul_re, sub_re,
    sub_im, add_re, add_im, div_ofNat_re, div_ofNat_im, conj_re, conj_im, I_re, I_im]
  ring

/-- **The cutoff current on a complex line.** For a cutoff `χ` vanishing near `0` and
differentiable at `s = |α(x)|²`,

`Θ(v, J v) = (1 - χ(s)) i F_a(v, J v) + 2 χ'(s) (|∂_v α|² - |∂bar_v α|²)`,

where `i F_a = -db` and `∂_a α = ∇_a α - ∂bar_a α`. In particular, where `α` is covariantly
`J`-holomorphic, `∂bar_a α = 0`, and `χ` is nondecreasing, the cutoff current is at least
`(1 - χ(s))` times the curvature on every complex line. -/
theorem cutoffCurrent_apply_pair_apply (hα : ContDiffAt ℝ 2 α x) (hb : DifferentiableAt ℝ b x)
    (hχ : DifferentiableAt ℝ χ (normSq (α x))) (hχ₀ : χ =ᶠ[𝓝 0] 0) (v : E) :
    cutoffCurrent χ b α x ![v, J v] =
      -(1 - χ (normSq (α x))) * extDeriv b x ![v, J v] +
        2 * deriv χ (normSq (α x)) *
          (‖covariantDeriv b α x v - covariantDBar J b α x v‖ ^ 2 -
            ‖covariantDBar J b α x v‖ ^ 2) := by
  rw [cutoffCurrent_apply_pair hα hb hχ hχ₀, im_conj_covariantDeriv_mul_covariantDeriv_apply]

/-- **Lower bound for the cutoff current on a complex line.** For a cutoff `χ` vanishing near `0`
with `χ'(s) ≥ 0` at `s = |α(x)|²`,

`Θ(v, J v) ≥ (1 - χ(s)) i F_a(v, J v) - 2 χ'(s) |∂bar_v α|²`,

where `i F_a = -db`. -/
theorem le_cutoffCurrent_apply_pair_apply (hα : ContDiffAt ℝ 2 α x) (hb : DifferentiableAt ℝ b x)
    (hχ : DifferentiableAt ℝ χ (normSq (α x))) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hχ' : 0 ≤ deriv χ (normSq (α x))) (v : E) :
    -(1 - χ (normSq (α x))) * extDeriv b x ![v, J v] -
        2 * deriv χ (normSq (α x)) * ‖covariantDBar J b α x v‖ ^ 2 ≤
      cutoffCurrent χ b α x ![v, J v] := by
  rw [cutoffCurrent_apply_pair_apply J hα hb hχ hχ₀]
  have := sq_nonneg ‖covariantDeriv b α x v - covariantDBar J b α x v‖
  nlinarith

/-- **Uniform lower bound for the cutoff current on a complex line.** Suppose that
`0 ≤ χ(s) ≤ 1` and `0 ≤ χ'(s) ≤ M` at `s = |α(x)|²`, that the curvature satisfies
`i F_a(v, J v) ≥ -K |v|²` with `K ≥ 0`, where `i F_a = -db`, and that `|∂bar_a α| ≤ D` at `x`. Then

`Θ(v, J v) ≥ -(K + 2 M D²) |v|²`.

In the large-parameter analysis of the Seiberg–Witten equations the curvature bound is the lower
bound on the Hermitian part of `i F_a` and `D` comes from the Dirac equation, so this bounds the
negative part of the slices of the cutoff current on `J`-holomorphic discs. -/
theorem neg_mul_le_cutoffCurrent_apply_pair_apply (hα : ContDiffAt ℝ 2 α x)
    (hb : DifferentiableAt ℝ b x) (hχ : DifferentiableAt ℝ χ (normSq (α x)))
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {K M D : ℝ} (hχ₁ : χ (normSq (α x)) ∈ Icc 0 1)
    (hχ' : deriv χ (normSq (α x)) ∈ Icc 0 M) (hK : 0 ≤ K) {v : E}
    (hF : -K * ‖v‖ ^ 2 ≤ -extDeriv b x ![v, J v]) (hD : ‖covariantDBar J b α x‖ ≤ D) :
    -(K + 2 * M * D ^ 2) * ‖v‖ ^ 2 ≤ cutoffCurrent χ b α x ![v, J v] := by
  refine le_trans ?_ (le_cutoffCurrent_apply_pair_apply J hα hb hχ hχ₀ hχ'.1 v)
  have hv : ‖covariantDBar J b α x v‖ ^ 2 ≤ D ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((covariantDBar J b α x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg v))) 2
  have h₁ : -(K * ‖v‖ ^ 2) ≤ -(1 - χ (normSq (α x))) * extDeriv b x ![v, J v] := by
    have h1χ : 0 ≤ 1 - χ (normSq (α x)) := sub_nonneg.2 hχ₁.2
    have hKv : 0 ≤ K * ‖v‖ ^ 2 := by positivity
    nlinarith [hχ₁.1]
  have h₂ : 2 * deriv χ (normSq (α x)) * ‖covariantDBar J b α x v‖ ^ 2 ≤
      2 * M * (D ^ 2 * ‖v‖ ^ 2) := by
    have := mul_le_mul hχ'.2 hv (sq_nonneg _) (hχ'.1.trans hχ'.2)
    linarith
  linarith

/-- **Lower bound for the slices of the cutoff current on a `J`-holomorphic disc.** If
`σ : ℂ → E` is `J`-holomorphic at `z`, `dσ (i) = J dσ (1)`, then under the bounds of
`TauCeti.SeibergWitten.neg_mul_le_cutoffCurrent_apply_pair_apply` at `σ z` the density of the
pulled-back cutoff current `σ^* Θ` satisfies `(σ^* Θ)(1, i) ≥ -(K + 2 M D²) |dσ (1)|²`. -/
theorem neg_mul_le_cutoffCurrent_compContinuousLinearMap {σ : ℂ → E} {z : ℂ}
    (hσ : fderiv ℝ σ z I = J (fderiv ℝ σ z 1)) (hα : ContDiffAt ℝ 2 α (σ z))
    (hb : DifferentiableAt ℝ b (σ z)) (hχ : DifferentiableAt ℝ χ (normSq (α (σ z))))
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {K M D : ℝ} (hχ₁ : χ (normSq (α (σ z))) ∈ Icc 0 1)
    (hχ' : deriv χ (normSq (α (σ z))) ∈ Icc 0 M) (hK : 0 ≤ K)
    (hF : -K * ‖fderiv ℝ σ z 1‖ ^ 2 ≤
      -extDeriv b (σ z) ![fderiv ℝ σ z 1, J (fderiv ℝ σ z 1)])
    (hD : ‖covariantDBar J b α (σ z)‖ ≤ D) :
    -(K + 2 * M * D ^ 2) * ‖fderiv ℝ σ z 1‖ ^ 2 ≤
      (cutoffCurrent χ b α (σ z)).compContinuousLinearMap (fderiv ℝ σ z) ![1, I] := by
  have hv : fderiv ℝ σ z ∘ ![1, I] = ![fderiv ℝ σ z 1, J (fderiv ℝ σ z 1)] := by
    rw [← hσ]
    funext i
    fin_cases i <;> rfl
  rw [compContinuousLinearMap_apply, hv]
  exact neg_mul_le_cutoffCurrent_apply_pair_apply J hα hb hχ hχ₀ hχ₁ hχ' hK hF hD

/-- **Negative mass of the slices of the cutoff current on a `J`-holomorphic disc.** Let
`σ : ℂ → E` be `J`-holomorphic on a measurable set `s`, and let `χ` be a cutoff vanishing near `0`.
Suppose that at each `z ∈ s`, with `t = |α(σ z)|²` and `v = dσ (1)`, the cutoff is
differentiable at `t` with `0 ≤ χ(t) ≤ 1` and `0 ≤ χ'(t) ≤ M`, the curvature satisfies
`i F_a(v, J v) ≥ -K |v|²` with `K ≥ 0`, where `i F_a = -db`, and `|∂bar_a α| ≤ D` at `σ z`. Then
the negative part of the density `(σ^* Θ)(1, i)` has integral over `s` at most `K + 2 M D²` times
the directional energy `∫_s |dσ (1)|²`. This is the area of `σ` on `s` when the norm comes from an
inner product for which `J` is orthogonal. -/
theorem integral_negPart_cutoffCurrent_compContinuousLinearMap_le {σ : ℂ → E} {s : Set ℂ}
    (hs : MeasurableSet s) (hα : ∀ z ∈ s, ContDiffAt ℝ 2 α (σ z))
    (hb : ∀ z ∈ s, DifferentiableAt ℝ b (σ z))
    (hχ : ∀ z ∈ s, DifferentiableAt ℝ χ (normSq (α (σ z)))) (hχ₀ : χ =ᶠ[𝓝 0] 0) {K M D : ℝ}
    (hχ₁ : ∀ z ∈ s, χ (normSq (α (σ z))) ∈ Icc 0 1)
    (hχ' : ∀ z ∈ s, deriv χ (normSq (α (σ z))) ∈ Icc 0 M) (hK : 0 ≤ K)
    (hσ : ∀ z ∈ s, fderiv ℝ σ z I = J (fderiv ℝ σ z 1))
    (hF : ∀ z ∈ s, -K * ‖fderiv ℝ σ z 1‖ ^ 2 ≤
      -extDeriv b (σ z) ![fderiv ℝ σ z 1, J (fderiv ℝ σ z 1)])
    (hD : ∀ z ∈ s, ‖covariantDBar J b α (σ z)‖ ≤ D)
    (hint : IntegrableOn (fun z ↦ ‖fderiv ℝ σ z 1‖ ^ 2) s) :
    ∫ z in s, ((cutoffCurrent χ b α (σ z)).compContinuousLinearMap (fderiv ℝ σ z) ![1, I])⁻ ≤
      (K + 2 * M * D ^ 2) * ∫ z in s, ‖fderiv ℝ σ z 1‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ negPart_nonneg _)
    (hint.const_mul _) ((ae_restrict_iff' hs).2 (Eventually.of_forall fun z hz ↦ ?_))
  have hM : 0 ≤ M := (hχ' z hz).1.trans (hχ' z hz).2
  have h := neg_mul_le_cutoffCurrent_compContinuousLinearMap J (hσ z hz) (hα z hz) (hb z hz)
    (hχ z hz) hχ₀ (hχ₁ z hz) (hχ' z hz) hK (hF z hz) (hD z hz)
  simp only [negPart_def]
  exact sup_le (by linarith) (by positivity)

/-- `Im (conj (∇_{J v} α) ∇_{J w} α) - Im (conj (∇_v α) ∇_w α)
= -2 Im (conj (∂_v α) ∂bar_w α + conj (∂bar_v α) ∂_w α)`, where `∂_a α = ∇_a α - ∂bar_a α`. The
anti-`J`-invariant part of `Im (conj (∇_a α) ∇_a α)` only involves the mixed products of `∂_a α`
with `∂bar_a α`. -/
theorem im_conj_covariantDeriv_mul_covariantDeriv_apply_sub (b : E → E [⋀^Fin 1]→L[ℝ] ℝ)
    (α : E → ℂ) (x v w : E) :
    (conj (covariantDeriv b α x (J v)) * covariantDeriv b α x (J w)).im -
        (conj (covariantDeriv b α x v) * covariantDeriv b α x w).im =
      -2 * (conj (covariantDeriv b α x v - covariantDBar J b α x v) * covariantDBar J b α x w +
        conj (covariantDBar J b α x v) *
          (covariantDeriv b α x w - covariantDBar J b α x w)).im := by
  simp only [covariantDBar_apply, mul_im, mul_re, sub_re, sub_im, add_re, add_im, div_ofNat_re,
    div_ofNat_im, conj_re, conj_im, I_re, I_im, map_sub]
  ring

/-- **The anti-`J`-invariant part of the cutoff current.** For a cutoff `χ` vanishing near `0` and
differentiable at `s = |α(x)|²`, the defect of `J`-invariance of `Θ` is that of `(1 - χ(s)) i F_a`,
where `i F_a = -db`, up to the mixed products of `∂_a α = ∇_a α - ∂bar_a α` with `∂bar_a α`:

`Θ(J v, J w) - Θ(v, w) = (1 - χ(s)) (i F_a(J v, J w) - i F_a(v, w))
  - 4 χ'(s) Im (conj (∂_v α) ∂bar_w α + conj (∂bar_v α) ∂_w α)`. -/
theorem cutoffCurrent_apply_pair_apply_sub (hα : ContDiffAt ℝ 2 α x)
    (hb : DifferentiableAt ℝ b x) (hχ : DifferentiableAt ℝ χ (normSq (α x)))
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (v w : E) :
    cutoffCurrent χ b α x ![J v, J w] - cutoffCurrent χ b α x ![v, w] =
      -(1 - χ (normSq (α x))) * (extDeriv b x ![J v, J w] - extDeriv b x ![v, w]) -
        4 * deriv χ (normSq (α x)) *
          (conj (covariantDeriv b α x v - covariantDBar J b α x v) * covariantDBar J b α x w +
            conj (covariantDBar J b α x v) *
              (covariantDeriv b α x w - covariantDBar J b α x w)).im := by
  have h := im_conj_covariantDeriv_mul_covariantDeriv_apply_sub J b α x v w
  rw [cutoffCurrent_apply_pair hα hb hχ hχ₀, cutoffCurrent_apply_pair hα hb hχ hχ₀]
  linear_combination 2 * deriv χ (normSq (α x)) * h

/-- **Bound on the anti-`J`-invariant part of the cutoff current.** For a cutoff `χ` vanishing
near `0` and differentiable at `s = |α(x)|²`, with `i F_a = -db` and `∂_a α = ∇_a α - ∂bar_a α`,

`|Θ(J v, J w) - Θ(v, w) - (1 - χ(s)) (i F_a(J v, J w) - i F_a(v, w))|
  ≤ 8 |χ'(s)| |∂_a α| |∂bar_a α| |v| |w|`.

Where the curvature is nearly `J`-invariant and `|χ'(s)| |∂_a α| |∂bar_a α|` is small, so is the
anti-`J`-invariant part of `Θ`. -/
theorem abs_cutoffCurrent_apply_pair_apply_sub_add_le (hα : ContDiffAt ℝ 2 α x)
    (hb : DifferentiableAt ℝ b x) (hχ : DifferentiableAt ℝ χ (normSq (α x)))
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (v w : E) :
    |cutoffCurrent χ b α x ![J v, J w] - cutoffCurrent χ b α x ![v, w] +
        (1 - χ (normSq (α x))) * (extDeriv b x ![J v, J w] - extDeriv b x ![v, w])| ≤
      8 * |deriv χ (normSq (α x))| * ‖covariantDeriv b α x - covariantDBar J b α x‖ *
        ‖covariantDBar J b α x‖ * ‖v‖ * ‖w‖ := by
  have hcancel (a c d m : ℝ) : -a * c - 4 * d * m + a * c = -(4 * d * m) := by ring
  rw [cutoffCurrent_apply_pair_apply_sub J hα hb hχ hχ₀, hcancel, abs_neg, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  set P := covariantDeriv b α x - covariantDBar J b α x
  have hP (u : E) : covariantDeriv b α x u - covariantDBar J b α x u = P u :=
    (_root_.sub_apply _ _ u).symm
  simp only [hP]
  set Q := covariantDBar J b α x
  -- Each mixed product is bounded by `‖P‖ ‖Q‖ ‖v‖ ‖w‖`.
  have hm : ‖conj (P v) * Q w + conj (Q v) * P w‖ ≤ 2 * (‖P‖ * ‖Q‖ * ‖v‖ * ‖w‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have h₁ := mul_le_mul (P.le_opNorm v) (Q.le_opNorm w) (norm_nonneg _) (by positivity)
    have h₂ := mul_le_mul (Q.le_opNorm v) (P.le_opNorm w) (norm_nonneg _) (by positivity)
    linarith
  calc 4 * |deriv χ (normSq (α x))| * |(conj (P v) * Q w + conj (Q v) * P w).im|
      ≤ 4 * |deriv χ (normSq (α x))| * (2 * (‖P‖ * ‖Q‖ * ‖v‖ * ‖w‖)) := by
        gcongr
        exact (abs_im_le_norm _).trans hm
    _ = 8 * |deriv χ (normSq (α x))| * ‖P‖ * ‖Q‖ * ‖v‖ * ‖w‖ := by ring

end AlmostComplex

end TauCeti.SeibergWitten
