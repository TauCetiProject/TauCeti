/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayRegularization.Bounds
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Sobolev
import Mathlib.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.ODE.Gronwall.Quadratic
import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
import TauCeti.Analysis.PDE.Incompressible.HelmholtzWeyl
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Spatial tightness of Leray's regularized solutions

Let `E` be a real inner product space of dimension `d ∈ {2, 3, 4}` with Lebesgue measure. Leray
constructs weak solutions of the Navier–Stokes equations on the whole space as limits of solutions
`uᵢ` of the regularized equations

`∂ₜu + ℙ ((ρᵢ ⋆ u) · ∇) u = ν Δu + ℙf`, `div u = 0`, `u(a) = u₀`,

for mollifiers `ρᵢ` (`TauCeti.IsLerayRegularizedSolution`). The Aubin–Lions theorem gives strong
convergence only on bounded sets, because the embedding of `H¹` in `L²` is not compact on the whole
space. This file supplies the missing ingredient: the regularized solutions do not lose mass to
spatial infinity, uniformly in the kernel. For every `ε > 0` and every large enough radius `R`,

`∫_{‖x‖ ≥ R} ‖uᵢ(t, x)‖² ≤ ε` for every `t ∈ [a, b]`,

for every kernel `ρᵢ ∈ L¹ ∩ L²` with `‖ρᵢ‖₁ ≤ 1`
(`TauCeti.eventually_forall_integral_compl_ball_le`).

## The argument

Test the equations with `ℙ(ψu)`, for a *tail weight* `ψ` (`TauCeti.IsTailWeight`): a smooth
function with values in `[0, 1]` whose derivative is bounded by `L`. The map `v ↦ ℙ(ψv)` is a
bounded operator on `H¹_σ(E)` (`TauCeti.IsTailWeight.cutoffL`), symmetric for the `L²` pairing, so
the product rule in the Gelfand triple `H¹_σ ⊆ L²_σ ⊆ (H¹_σ)*` gives the localized energy identity
(`TauCeti.IsLerayRegularizedSolution.inner_smulL_sub_inner_smulL_eq`)

`∫ ψ ‖u(t)‖² - ∫ ψ ‖u(s)‖² = 2 ∫ₛᵗ (⟪ℙf, ψu⟫ - ⟪ℙ ((ρ ⋆ u) · ∇) u, ℙ(ψu)⟫ - ν ⟪∇u, ∇ℙ(ψu)⟫)`.

The pressure does not appear. The correction `q = ψu - ℙ(ψu)` is curl free, so `‖∇q‖₂` is the
`L²` norm of `div (ψu) = ∇ψ · u`, at most `L ‖u‖₂`. This bounds the viscous and convective terms
from below by `-L` times quantities controlled by the energy, through Ladyzhenskaya's inequality
(`TauCeti.IsTailWeight.neg_mul_gradientForm_sub_lerayConvectiveL_cutoffL_le`). An integral
inequality of Ou-Iang type then gives (`TauCeti.IsLerayRegularizedSolution.inner_smulL_le`)

`(∫ ψ ‖u(t)‖²)^{1/2} ≤ (∫ ψ ‖u₀‖² + 2LK)^{1/2} + ∫ₐᵇ (∫ ψ ‖ℙf‖²)^{1/2}`,

where `K` depends only on `ν`, `‖u₀‖₂`, `∫ₐᵇ ‖f‖₂`, `b - a`, `d` and `‖ρ‖₁`. For the rescaled
weights `x ↦ 1 - χ(x / R)` (`TauCeti.tailWeight`), with `χ` a bump equal to `1` on the unit ball,
`L` is a multiple of `1 / R`, and the right side tends to zero as `R → ∞` by dominated convergence.
The bound keeps the spatial tails of both `u₀` and `ℙf`: a bound through the total size of `f`
could not control the tail of `f`.

## References

* J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. **63**
  (1934), 193–248.
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Section 4 (the construction of weak solutions).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set Filter Topology TopologicalSpace ContinuousLinearMap SolenoidalW1p
open scoped ENNReal NNReal InnerProductSpace ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- A **tail weight** with gradient bound `L`: a smooth function `ψ : E → [0, 1]` whose derivative
has operator norm at most `L` everywhere. Localized energy estimates measure the part of a field
far from the origin through `∫ ψ ‖v‖²`, with `ψ = 0` on a large ball and `ψ = 1` far out. -/
structure IsTailWeight (ψ : E → ℝ) (L : ℝ) : Prop where
  /-- A tail weight is smooth. -/
  contDiff : ContDiff ℝ ∞ ψ
  /-- A tail weight is nonnegative. -/
  nonneg (x : E) : 0 ≤ ψ x
  /-- A tail weight is at most `1`. -/
  le_one (x : E) : ψ x ≤ 1
  /-- The derivative of a tail weight is bounded by `L`. -/
  norm_fderiv_le (x : E) : ‖fderiv ℝ ψ x‖ ≤ L

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pairing with `f ⊗ x`: `⟪A, f.smulRight x⟫_HS = ⟪A ∇f, x⟫`, where `∇f` represents `f`. -/
private theorem hilbertSchmidtInner_smulRight [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    (f : StrongDual ℝ E) (x : E) :
    A.hilbertSchmidtInner (f.smulRight x) =
      ⟪A ((InnerProductSpace.toDual ℝ E).symm f), x⟫_ℝ := by
  have : f.smulRight x = InnerProductSpace.rankOne ℝ x ((InnerProductSpace.toDual ℝ E).symm f) := by
    ext z
    rw [smulRight_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.toDual_symm_apply]
  rw [this, hilbertSchmidtInner_rankOne_right]

namespace IsTailWeight

variable {ψ : E → ℝ} {L : ℝ} (hψ : IsTailWeight ψ L) (μ : Measure E)
include hψ

/-- A tail weight is essentially bounded. -/
theorem memLp_top : MemLp ψ ∞ μ :=
  memLp_top_of_bound hψ.contDiff.continuous.aestronglyMeasurable 1
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hψ.nonneg x)]; exact hψ.le_one x)

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multiplication by a tail weight `ψ`, as a bounded operator on `L²(μ; F)`. -/
def smulL : Lp F 2 μ →L[ℝ] Lp F 2 μ :=
  (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).holderL μ ∞ 2 2 ((hψ.memLp_top μ).toLp ψ)

variable {F}

/-- `TauCeti.IsTailWeight.smulL` multiplies pointwise by `ψ`. -/
theorem coeFn_smulL (g : Lp F 2 μ) : hψ.smulL μ F g =ᵐ[μ] fun x ↦ ψ x • g x := by
  filter_upwards [(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).coeFn_holder (r := 2)
    ((hψ.memLp_top μ).toLp ψ) g, (hψ.memLp_top μ).coeFn_toLp] with x h₁ h₂
  rw [smulL, holderL_apply_apply, h₁, h₂, lsmul_apply]

section Inner

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Multiplication by a tail weight is symmetric on `L²`. -/
theorem inner_smulL_left (f g : Lp G 2 μ) :
    ⟪hψ.smulL μ G f, g⟫_ℝ = ⟪f, hψ.smulL μ G g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_smulL μ f, hψ.coeFn_smulL μ g] with x h₁ h₂
  rw [h₁, h₂, real_inner_smul_left, real_inner_smul_right]

/-- The weighted energy `⟪f, ψ f⟫` is `∫ ψ ‖f‖²`. -/
theorem inner_smulL_self (f : Lp G 2 μ) :
    ⟪f, hψ.smulL μ G f⟫_ℝ = ∫ x, ψ x * ‖f x‖ ^ 2 ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_smulL μ f] with x h
  rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- The weighted energy is nonnegative. -/
theorem inner_smulL_self_nonneg (f : Lp G 2 μ) : 0 ≤ ⟪f, hψ.smulL μ G f⟫_ℝ := by
  rw [hψ.inner_smulL_self]
  exact integral_nonneg fun x ↦ mul_nonneg (hψ.nonneg x) (sq_nonneg _)

/-- The weighted energy is at most the squared norm. -/
theorem inner_smulL_self_le (f : Lp G 2 μ) : ⟪f, hψ.smulL μ G f⟫_ℝ ≤ ‖f‖ ^ 2 := by
  rw [hψ.inner_smulL_self, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ mul_nonneg (hψ.nonneg x) (sq_nonneg _))
    ((Lp.memLp f).integrable_norm_pow two_ne_zero) (.of_forall fun x ↦ ?_)
  exact mul_le_of_le_one_left (sq_nonneg _) (hψ.le_one x)

/-- **The Cauchy–Schwarz inequality for the weighted pairing:**
`⟪f, ψ g⟫ ≤ √⟪f, ψ f⟫ √⟪g, ψ g⟫`. -/
theorem inner_smulL_le (f g : Lp G 2 μ) :
    ⟪f, hψ.smulL μ G g⟫_ℝ ≤
      √⟪f, hψ.smulL μ G f⟫_ℝ * √⟪g, hψ.smulL μ G g⟫_ℝ := by
  set W := hψ.smulL μ G
  have hc : ⟪g, W f⟫_ℝ = ⟪f, W g⟫_ℝ := by rw [← hψ.inner_smulL_left, real_inner_comm]
  -- The quadratic `t ↦ ⟪f + t g, W (f + t g)⟫` is nonnegative, so its discriminant is not positive.
  have hsq : ⟪f, W g⟫_ℝ ^ 2 ≤ ⟪f, W f⟫_ℝ * ⟪g, W g⟫_ℝ := by
    have h := discrim_le_zero (K := ℝ) (a := ⟪g, W g⟫_ℝ) (b := 2 * ⟪f, W g⟫_ℝ)
      (c := ⟪f, W f⟫_ℝ) fun t ↦ by
        have := hψ.inner_smulL_self_nonneg μ (f + t • g)
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, hc] at this
        nlinarith
    rw [discrim] at h
    nlinarith
  calc ⟪f, W g⟫_ℝ ≤ |⟪f, W g⟫_ℝ| := le_abs_self _
    _ = √(⟪f, W g⟫_ℝ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √(⟪f, W f⟫_ℝ * ⟪g, W g⟫_ℝ) := Real.sqrt_le_sqrt hsq
    _ = √⟪f, W f⟫_ℝ * √⟪g, W g⟫_ℝ := Real.sqrt_mul (hψ.inner_smulL_self_nonneg μ f) _

end Inner

/-! ### The localizing operator on `H¹_σ` -/

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

omit [μ.IsAddHaarMeasure] in
/-- The derivative of a tail weight is essentially bounded. -/
theorem memLp_top_fderiv : MemLp (fderiv ℝ ψ) ∞ μ :=
  memLp_top_of_bound (hψ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable L
    (.of_forall hψ.norm_fderiv_le)

/-- The weak derivative `ψ ∇v + ∇ψ ⊗ v` of the weighted field `ψ v`, for `v ∈ H¹_σ(E)`, as a
bounded operator into `L²(μ; E →L[ℝ] E)`. -/
def gradL : SolenoidalW1p E 2 μ →L[ℝ] Lp (E →L[ℝ] E) 2 μ :=
  (hψ.smulL μ (E →L[ℝ] E)).comp (weakFDerivL E 2 μ) +
    ((smulRightL ℝ ℝ ℝ E E).holderL μ ∞ 2 2 ((hψ.memLp_top_fderiv μ).toLp (fderiv ℝ ψ))).comp
      ((solenoidalLp E 2 μ).toSubmodule.subtypeL.comp (toLpL E 2 μ))

/-- `TauCeti.IsTailWeight.gradL` is `ψ ∇v + ∇ψ ⊗ v` almost everywhere. -/
theorem coeFn_gradL (v : SolenoidalW1p E 2 μ) :
    hψ.gradL μ v =ᵐ[μ] fun x ↦
      ψ x • weakFDerivL E 2 μ v x + (fderiv ℝ ψ x).smulRight ((toLpL E 2 μ v : Lp E 2 μ) x) := by
  filter_upwards [Lp.coeFn_add ((hψ.smulL μ (E →L[ℝ] E)) (weakFDerivL E 2 μ v))
      ((smulRightL ℝ ℝ ℝ E E).holder 2 ((hψ.memLp_top_fderiv μ).toLp (fderiv ℝ ψ))
        (toLpL E 2 μ v : Lp E 2 μ)),
    hψ.coeFn_smulL μ (weakFDerivL E 2 μ v),
    (smulRightL ℝ ℝ ℝ E E).coeFn_holder (r := 2) ((hψ.memLp_top_fderiv μ).toLp (fderiv ℝ ψ))
      (toLpL E 2 μ v : Lp E 2 μ), (hψ.memLp_top_fderiv μ).coeFn_toLp] with x h₁ h₂ h₃ h₄
  simp only [gradL, add_apply, comp_apply, holderL_apply_apply, Submodule.subtypeL_apply] at h₁ ⊢
  rw [h₁, Pi.add_apply, h₂, h₃, h₄, smulRightL_apply_apply]

/-- **The Leibniz rule for the weighted field:** `ψ v` has weak derivative `ψ ∇v + ∇ψ ⊗ v`. -/
theorem hasWeakFDerivOn_smulL (v : SolenoidalW1p E 2 μ) :
    HasWeakFDerivOn μ ⊤ (hψ.smulL μ E (toLpL E 2 μ v)) (hψ.gradL μ v) :=
  ((hasWeakFDerivOn v).contDiff_smul hψ.contDiff |>.congr_ae
    (ae_restrict_of_ae (hψ.coeFn_smulL μ _).symm)).congr_ae_deriv
    (ae_restrict_of_ae (hψ.coeFn_gradL μ v).symm)

/-- The Leray projection of the weighted field `ψ v` is the field of an element of `H¹_σ(E)`. -/
private theorem range_lerayProjection_comp_smulL_le :
    ((lerayProjection μ).comp ((hψ.smulL μ E).comp
        ((solenoidalLp E 2 μ).toSubmodule.subtypeL.comp (toLpL E 2 μ)))).range ≤
      ((solenoidalLp E 2 μ).toSubmodule.subtypeL.comp (toLpL E 2 μ)).range := by
  rintro _ ⟨v, rfl⟩
  refine ⟨lerayProjectionL μ (WeakDerivStep.mkTop _ _ (hψ.hasWeakFDerivOn_smulL μ v)), ?_⟩
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  rw [coe_toLpL_apply, topBaseL_subtypeₗᵢ_lerayProjectionL, WeakDerivStep.topBaseL_mkTop]

/-- **The localizing operator** `v ↦ ℙ (ψ v)` on `H¹_σ(E)`, for a tail weight `ψ`. The weighted
field `ψ v` is not solenoidal, so it cannot test the regularized equations; its Leray projection
can. Boundedness follows from the closed graph theorem
(`ContinuousLinearMap.exists_comp_eq_of_range_le_range`). -/
def cutoffL : SolenoidalW1p E 2 μ →L[ℝ] SolenoidalW1p E 2 μ :=
  (exists_comp_eq_of_range_le_range _ _ (Subtype.val_injective.comp toLpL_injective)
    (hψ.range_lerayProjection_comp_smulL_le μ)).choose

/-- The field of `TauCeti.IsTailWeight.cutoffL ψ v` is `ℙ (ψ v)`. -/
theorem coe_toLpL_cutoffL (v : SolenoidalW1p E 2 μ) :
    (toLpL E 2 μ (hψ.cutoffL μ v) : Lp E 2 μ) =
      lerayProjection μ (hψ.smulL μ E (toLpL E 2 μ v)) :=
  DFunLike.congr_fun (exists_comp_eq_of_range_le_range _ _
    (Subtype.val_injective.comp toLpL_injective)
    (hψ.range_lerayProjection_comp_smulL_le μ)).choose_spec v

/-- `ℙ (ψ v)` is the Leray projection, on `H¹`, of the element `ψ v` of `H¹(E; E)`. -/
theorem cutoffL_eq (v : SolenoidalW1p E 2 μ) :
    hψ.cutoffL μ v =
      lerayProjectionL μ (WeakDerivStep.mkTop _ _ (hψ.hasWeakFDerivOn_smulL μ v)) := by
  refine toLpL_injective (Subtype.ext ?_)
  rw [coe_toLpL_cutoffL, coe_toLpL_apply (lerayProjectionL μ _),
    topBaseL_subtypeₗᵢ_lerayProjectionL, WeakDerivStep.topBaseL_mkTop]

/-- Pairing with a solenoidal field drops the Leray projection: `⟪v, ℙ (ψ w)⟫ = ⟪v, ψ w⟫`. -/
theorem inner_toLpL_cutoffL (v w : SolenoidalW1p E 2 μ) :
    ⟪(toLpL E 2 μ v : Lp E 2 μ), toLpL E 2 μ (hψ.cutoffL μ w)⟫_ℝ =
      ⟪(toLpL E 2 μ v : Lp E 2 μ), hψ.smulL μ E (toLpL E 2 μ w)⟫_ℝ := by
  rw [coe_toLpL_cutoffL, ← inner_lerayProjection_left_eq_right,
    lerayProjection_eq_self_iff.2 (toLpL E 2 μ v).property]

/-- **The localizing operator is symmetric** in the Gelfand triple
`H¹_σ(E) ↪ L²_σ(E) ↪ (H¹_σ(E))*`: `⟪ℙ (ψ v), w⟫ = ⟪v, ℙ (ψ w)⟫`. -/
theorem gelfandDual_toLpL_cutoffL (v : SolenoidalW1p E 2 μ) :
    (toLpL E 2 μ).gelfandDual (toLpL E 2 μ (hψ.cutoffL μ v)) =
      ((toLpL E 2 μ).gelfandDual (toLpL E 2 μ v)).comp (hψ.cutoffL μ) := by
  ext w
  rw [comp_apply, gelfandDual_apply, gelfandDual_apply, Submodule.coe_inner, Submodule.coe_inner,
    real_inner_comm (toLpL E 2 μ w : Lp E 2 μ), hψ.inner_toLpL_cutoffL, hψ.inner_toLpL_cutoffL,
    ← hψ.inner_smulL_left]
  exact real_inner_comm _ _

/-! ### The curl-free correction -/

/-- The gradient part `ψ v - ℙ (ψ v)` of the weighted field. -/
def correction (v : SolenoidalW1p E 2 μ) : Lp E 2 μ :=
  hψ.smulL μ E (toLpL E 2 μ v) - toLpL E 2 μ (hψ.cutoffL μ v)

/-- The weak derivative of `TauCeti.IsTailWeight.correction`. -/
def correctionDeriv (v : SolenoidalW1p E 2 μ) : Lp (E →L[ℝ] E) 2 μ :=
  hψ.gradL μ v - weakFDerivL E 2 μ (hψ.cutoffL μ v)

/-- The correction has the weak derivative `TauCeti.IsTailWeight.correctionDeriv`. -/
theorem hasWeakFDerivOn_correction (v : SolenoidalW1p E 2 μ) :
    HasWeakFDerivOn μ ⊤ (hψ.correction μ v) (hψ.correctionDeriv μ v) :=
  ((hψ.hasWeakFDerivOn_smulL μ v).sub (hasWeakFDerivOn (hψ.cutoffL μ v))).congr_ae
    (ae_restrict_of_ae (Lp.coeFn_sub _ _).symm) |>.congr_ae_deriv
    (ae_restrict_of_ae (Lp.coeFn_sub _ _).symm)

/-- The correction is orthogonal to the solenoidal fields, hence curl free. -/
theorem correction_mem_orthogonal (v : SolenoidalW1p E 2 μ) :
    hψ.correction μ v ∈ (solenoidalLp E 2 μ).toSubmoduleᗮ := by
  rw [correction, coe_toLpL_cutoffL, lerayProjection_def]
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- The derivative of the curl-free correction is self-adjoint almost everywhere. -/
theorem ae_adjoint_correctionDeriv (v : SolenoidalW1p E 2 μ) :
    ∀ᵐ x ∂μ, adjoint (hψ.correctionDeriv μ v x) = hψ.correctionDeriv μ v x := by
  obtain ⟨π, hπ⟩ := mem_orthogonal_solenoidalLp_two_iff.1 (hψ.correction_mem_orthogonal μ v)
  have hflip := hπ.ae_flip_eq ((hψ.hasWeakFDerivOn_correction μ v).clm_comp (innerSL ℝ))
  simp only [Opens.coe_top, Measure.restrict_univ] at hflip
  filter_upwards [hflip] with x hx
  refine ((eq_adjoint_iff _ _).2 fun a b ↦ ?_).symm
  have := congrArg (fun T ↦ T b a) hx
  simp only [flip_apply, comp_apply] at this
  exact this.trans (real_inner_comm _ _)

/-- The trace of the derivative of the correction is `∇ψ · v`: the divergence of `ψ v`, since
`v` and `ℙ (ψ v)` are solenoidal. -/
theorem ae_trace_correctionDeriv (v : SolenoidalW1p E 2 μ) :
    ∀ᵐ x ∂μ, LinearMap.trace ℝ E (hψ.correctionDeriv μ v x).toLinearMap =
      fderiv ℝ ψ x ((toLpL E 2 μ v : Lp E 2 μ) x) := by
  have h₁ := mem_solenoidalW1pSubmodule_iff_trace_ae_eq_zero.1 v.subtypeₗᵢ_mem
  have h₂ := mem_solenoidalW1pSubmodule_iff_trace_ae_eq_zero.1 (hψ.cutoffL μ v).subtypeₗᵢ_mem
  rw [coeFn_weakFDeriv_subtypeₗᵢ] at h₁ h₂
  filter_upwards [h₁, h₂, Lp.coeFn_sub (hψ.gradL μ v) (weakFDerivL E 2 μ (hψ.cutoffL μ v)),
    hψ.coeFn_gradL μ v] with x h₁ h₂ h₃ h₄
  rw [correctionDeriv, h₃, Pi.sub_apply, h₄, ContinuousLinearMap.toLinearMap_sub, map_sub, h₂,
    sub_zero, ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul,
    map_smul, h₁, smul_zero, zero_add]
  exact LinearMap.trace_smulRight _ _

/-- **The derivative of the correction is small:** `∫ ‖∇(ψ v - ℙ (ψ v))‖_HS² ≤ L² ‖v‖₂²`, because
the correction is curl free, so its gradient energy is that of its divergence `∇ψ · v`. -/
theorem integral_sq_hilbertSchmidtNorm_correctionDeriv_le (v : SolenoidalW1p E 2 μ) :
    ∫ x, (hψ.correctionDeriv μ v x).hilbertSchmidtNorm ^ 2 ∂μ ≤
      L ^ 2 * ‖(toLpL E 2 μ v : Lp E 2 μ)‖ ^ 2 := by
  rw [(hψ.hasWeakFDerivOn_correction μ v)
      |>.integral_sq_hilbertSchmidtNorm_eq_integral_trace_sq_of_ae_adjoint_eq
    (Lp.memLp _) (Lp.memLp _) (hψ.ae_adjoint_correctionDeriv μ v),
    ← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    (((Lp.memLp _).integrable_norm_pow two_ne_zero).const_mul _) ?_
  filter_upwards [hψ.ae_trace_correctionDeriv μ v] with x hx
  rw [hx, ← mul_pow]
  refine sq_le_sq' ?_ ?_
  · have := neg_abs_le (fderiv ℝ ψ x ((toLpL E 2 μ v : Lp E 2 μ) x))
    have h := (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hψ.norm_fderiv_le x)
      (norm_nonneg ((toLpL E 2 μ v : Lp E 2 μ) x)))
    rw [Real.norm_eq_abs] at h
    linarith
  · exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hψ.norm_fderiv_le x) (norm_nonneg _))))

/-- **The derivative of the correction is small in `L²`:** `‖∇(ψ v - ℙ (ψ v))‖₂ ≤ L ‖v‖₂`, with
pointwise operator norms. -/
theorem norm_correctionDeriv_le (v : SolenoidalW1p E 2 μ) :
    ‖hψ.correctionDeriv μ v‖ ≤ L * ‖(toLpL E 2 μ v : Lp E 2 μ)‖ := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hψ.norm_fderiv_le 0)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, ← Lp.integral_norm_sq_eq_norm_sq]
  refine le_trans ?_ (hψ.integral_sq_hilbertSchmidtNorm_correctionDeriv_le μ v)
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
    (Lp.memLp (hψ.correctionDeriv μ v)).hilbertSchmidtNorm.integrable_sq
    (.of_forall fun x ↦ ?_)
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ E
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_hilbertSchmidtNorm _ b (hilbertSchmidtEnergy_ne_top _ b)) 2

/-! ### The three terms of the localized equation -/

/-- `ℙ` commutes with derivatives, so testing the gradient form against `ℙ (ψ w)` is testing it
against `ψ w`: `∫ ⟪∇v, ∇ℙ (ψ w)⟫ = ∫ ⟪∇v, ∇(ψ w)⟫` for `v ∈ H¹_σ(E)`. -/
theorem gradientForm_cutoffL (v w : SolenoidalW1p E 2 μ) :
    gradientForm μ v (hψ.cutoffL μ w) =
      ∫ x, (weakFDerivL E 2 μ v x).hilbertSchmidtInner (hψ.gradL μ w x) ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  rw [gradientForm_apply_apply, Lp.integral_hilbertSchmidtInner_eq_sum_inner _ _ b,
    Lp.integral_hilbertSchmidtInner_eq_sum_inner _ _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h₁ := apply_compLpL_weakFDerivL_lerayProjectionL
    (WeakDerivStep.mkTop _ _ (hψ.hasWeakFDerivOn_smulL μ w)) (b i)
  rw [← hψ.cutoffL_eq, WeakDerivStep.topWeakFDerivL_mkTop] at h₁
  have h₂ := apply_compLpL_weakFDerivL_lerayProjectionL (subtypeₗᵢ E 2 μ v) (b i)
  rw [lerayProjectionL_subtypeₗᵢ, ← weakFDerivL_apply] at h₂
  rw [h₁, ← inner_lerayProjection_left_eq_right, ← h₂]

omit [μ.IsAddHaarMeasure] in
/-- The gradient `∇ψ` of a tail weight is bounded by `L`. -/
theorem memLp_top_gradient :
    MemLp (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ψ x)) ∞ μ :=
  memLp_top_of_bound (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (hψ.contDiff.continuous_fderiv (by simp))).aestronglyMeasurable) L
    (.of_forall fun x ↦ by rw [LinearIsometryEquiv.norm_map]; exact hψ.norm_fderiv_le x)

omit [μ.IsAddHaarMeasure] in
/-- The `L^∞` norm of `∇ψ` is at most `L`. -/
theorem toReal_eLpNorm_gradient_le :
    (eLpNorm (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ψ x)) ∞ μ).toReal ≤ L := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hψ.norm_fderiv_le 0)
  refine ENNReal.toReal_le_of_le_ofReal hL ?_
  rw [eLpNorm_exponent_top (hψ.memLp_top_gradient μ).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ by
    rw [LinearIsometryEquiv.norm_map]; exact hψ.norm_fderiv_le x)

/-- **The viscous term of the localized equation:** `-∫ ⟪∇v, ∇ℙ (ψ v)⟫ ≤ L ‖v‖₂ ‖∇v‖₂`. The part
`∫ ψ ‖∇v‖²` has the good sign, and the rest is `∫ ⟪∇v ∇ψ, v⟫`. -/
theorem neg_gradientForm_cutoffL_le (v : SolenoidalW1p E 2 μ) :
    -gradientForm μ v (hψ.cutoffL μ v) ≤
      L * ‖(toLpL E 2 μ v : Lp E 2 μ)‖ * ‖weakFDerivL E 2 μ v‖ := by
  set g := fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ψ x)
  have hg : MemLp g ∞ μ := hψ.memLp_top_gradient μ
  have hDg : MemLp (fun x ↦ weakFDerivL E 2 μ v x (g x)) 2 μ := by
    exact (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).memLp_of_bilin (p := 2) (q := ∞) 2
      (Lp.memLp _) hg
  have hint : Integrable
      (fun x ↦ ⟪weakFDerivL E 2 μ v x (g x), (toLpL E 2 μ v : Lp E 2 μ) x⟫_ℝ) μ :=
    hDg.integrable_inner_of_holderConjugate (Lp.memLp _)
  have hHS : Integrable
      (fun x ↦ (weakFDerivL E 2 μ v x).hilbertSchmidtInner (hψ.gradL μ v x)) μ := by
    have h := (hilbertSchmidtInnerSL (W := E) (V := E)).memLp_of_bilin (p := 2) (q := 2) 1
      (Lp.memLp (weakFDerivL E 2 μ v)) (Lp.memLp (hψ.gradL μ v))
    simpa only [hilbertSchmidtInnerSL_apply, hilbertSchmidtInnerL_apply,
      memLp_one_iff_integrable] using h
  have hle : ∫ x, ⟪weakFDerivL E 2 μ v x (g x), (toLpL E 2 μ v : Lp E 2 μ) x⟫_ℝ ∂μ ≤
      gradientForm μ v (hψ.cutoffL μ v) := by
    rw [hψ.gradientForm_cutoffL]
    refine integral_mono_ae hint hHS ?_
    filter_upwards [hψ.coeFn_gradL μ v] with x hx
    rw [hx, hilbertSchmidtInner_add_right, hilbertSchmidtInner_smul_right,
      hilbertSchmidtInner_smulRight, hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]
    exact le_add_of_nonneg_left (mul_nonneg (hψ.nonneg x) (sq_nonneg _))
  have hbound := norm_integral_inner_apply_le_of_holderTriple (p := 2) (s := ∞) hg
    (Lp.memLp (weakFDerivL E 2 μ v)) (Lp.memLp (toLpL E 2 μ v : Lp E 2 μ))
  rw [← Lp.norm_def, ← Lp.norm_def, Real.norm_eq_abs] at hbound
  have hgL := hψ.toReal_eLpNorm_gradient_le μ
  have := neg_abs_le (∫ x, ⟪weakFDerivL E 2 μ v x (g x), (toLpL E 2 μ v : Lp E 2 μ) x⟫_ℝ ∂μ)
  have h₃ : ‖(toLpL E 2 μ v : Lp E 2 μ)‖ * (‖weakFDerivL E 2 μ v‖ * (eLpNorm g ∞ μ).toReal) ≤
      ‖(toLpL E 2 μ v : Lp E 2 μ)‖ * (‖weakFDerivL E 2 μ v‖ * L) := by gcongr
  linarith [show ‖(toLpL E 2 μ v : Lp E 2 μ)‖ * (‖weakFDerivL E 2 μ v‖ * L) =
    L * ‖(toLpL E 2 μ v : Lp E 2 μ)‖ * ‖weakFDerivL E 2 μ v‖ by ring]

/-- **The force term of the localized equation:** `⟪f, ℙ (ψ v)⟫ = ⟪ℙf, ψ v⟫`, which is at most
`√⟪ℙf, ψ ℙf⟫ √⟪v, ψ v⟫`. -/
theorem gelfandDual_solenoidalProjection_cutoffL_le (f : Lp E 2 μ) (v : SolenoidalW1p E 2 μ) :
    (toLpL E 2 μ).gelfandDual (solenoidalProjection μ f) (hψ.cutoffL μ v) ≤
      √⟪lerayProjection μ f, hψ.smulL μ E (lerayProjection μ f)⟫_ℝ *
        √⟪(toLpL E 2 μ v : Lp E 2 μ), hψ.smulL μ E (toLpL E 2 μ v)⟫_ℝ := by
  rw [gelfandDual_toLpL_solenoidalProjection_apply, coe_toLpL_cutoffL,
    ← inner_lerayProjection_left_eq_right]
  exact hψ.inner_smulL_le μ _ _

/-- **The convective form along `ψ v`.** For a solenoidal field `b ∈ L^∞`, the antisymmetry of the
convective form gives `∫ ⟪v, ∇(ψ v) b⟫ = ½ ∫ (∇ψ · b) ‖v‖²`. -/
private theorem integral_inner_gradL_apply_eq (v : SolenoidalW1p E 2 μ) {b : Lp E ∞ μ}
    (hb : IsSolenoidalOn μ ⊤ b) :
    ∫ x, ⟪(toLpL E 2 μ v : Lp E 2 μ) x, hψ.gradL μ v x (b x)⟫_ℝ ∂μ =
      (∫ x, fderiv ℝ ψ x (b x) * ‖(toLpL E 2 μ v : Lp E 2 μ) x‖ ^ 2 ∂μ) / 2 := by
  set u : Lp E 2 μ := (toLpL E 2 μ v).val
  have hmem (A : Lp (E →L[ℝ] E) 2 μ) : MemLp (fun x ↦ A x (b x)) 2 μ :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).memLp_of_bilin (p := 2) (q := ∞) 2
      (Lp.memLp A) (Lp.memLp b)
  have hanti := hb.integral_inner_apply_eq_neg_integral_inner_apply_of_memLp_top
    (hasWeakFDerivOn v) (hψ.hasWeakFDerivOn_smulL μ v) (Lp.memLp b) (Lp.memLp _) (Lp.memLp _)
    (Lp.memLp _) (Lp.memLp _)
  have hsplit : ∫ x, ⟪u x, hψ.gradL μ v x (b x)⟫_ℝ ∂μ -
      ∫ x, ⟪weakFDerivL E 2 μ v x (b x), hψ.smulL μ E u x⟫_ℝ ∂μ =
      ∫ x, fderiv ℝ ψ x (b x) * ‖u x‖ ^ 2 ∂μ := by
    rw [← integral_sub ((Lp.memLp u).integrable_inner_of_holderConjugate (hmem _))
      ((hmem _).integrable_inner_of_holderConjugate (Lp.memLp _))]
    refine integral_congr_ae ?_
    filter_upwards [hψ.coeFn_gradL μ v, hψ.coeFn_smulL μ u] with x h₁ h₂
    rw [h₁, h₂, add_apply, smul_apply, smulRight_apply, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (u x)]
    ring
  rw [hanti] at hsplit
  linarith

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Hölder's inequality for the transport of energy by `∇ψ`:**
`∫ (∇ψ · b) ‖u‖² ≤ L ‖u‖₄ ‖u‖₂ ‖b‖₄`. -/
private theorem integral_fderiv_apply_mul_norm_sq_le {u : Lp E 2 μ} (hu : MemLp u 4 μ)
    {b : E → E} (hb : MemLp b 4 μ) :
    ∫ x, fderiv ℝ ψ x (b x) * ‖u x‖ ^ 2 ∂μ ≤
      L * ((eLpNorm u 4 μ).toReal * (‖u‖ * (eLpNorm b 4 μ).toReal)) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hψ.norm_fderiv_le 0)
  have hH := integral_norm_mul_norm_mul_norm_le (p := 4) (q := 4) (r := 2) (s := 2) hu
    (Lp.memLp u) hb
  rw [← Lp.norm_def] at hH
  have hint := hu.integrable_norm_mul_norm_mul_norm (r := 2) (s := 2) (Lp.memLp u) hb
  refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((norm_integral_le_of_norm_le (hint.const_mul L) (.of_forall fun x ↦ ?_)).trans ?_))
  · rw [norm_mul, norm_pow, norm_norm, Real.norm_eq_abs]
    calc |fderiv ℝ ψ x (b x)| * ‖u x‖ ^ 2 ≤ L * ‖b x‖ * ‖u x‖ ^ 2 := by
          gcongr
          exact (Real.norm_eq_abs _).symm.le.trans ((le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hψ.norm_fderiv_le x) (norm_nonneg _)))
      _ = L * (‖u x‖ * (‖u x‖ * ‖b x‖)) := by ring
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hH hL

/-- **The convective term of the localized equation.** For `ρ ∈ L¹` and `v ∈ H¹_σ(E) ∩ L⁴`, the
regularized convective term tested against `ℙ (ψ v)` is at least
`-2 L ‖v‖₂ ‖v‖₄ ‖ρ ⋆ v‖₄`: its part `∫ ⟪v, ((ρ ⋆ v) · ∇)(ψ v)⟫` is `½ ∫ (∇ψ · (ρ ⋆ v)) ‖v‖²`
by the antisymmetry of the convective form, and its part along the correction
`ψ v - ℙ (ψ v)` is small because the derivative of the correction is. -/
theorem neg_lerayConvectiveL_cutoffL_le (ρ : Lp ℝ 2 μ) (hρ : MemLp (ρ : E → ℝ) 1 μ)
    (v : SolenoidalW1p E 2 μ) (hv : MemLp (toLpL E 2 μ v : Lp E 2 μ) 4 μ) :
    -lerayConvectiveL ρ (toLpL E 2 μ v) (toLpL E 2 μ v) (hψ.cutoffL μ v) ≤
      2 * L * ‖(toLpL E 2 μ v : Lp E 2 μ)‖ * ((eLpNorm (toLpL E 2 μ v : Lp E 2 μ) 4 μ).toReal *
        (eLpNorm (lerayVelocityL ρ (toLpL E 2 μ v : Lp E 2 μ)) 4 μ).toReal) := by
  set u : Lp E 2 μ := (toLpL E 2 μ v).val
  set b : Lp E ∞ μ := lerayVelocityL ρ u
  set Q := hψ.correctionDeriv μ v
  have hL : 0 ≤ L := (norm_nonneg _).trans (hψ.norm_fderiv_le 0)
  have hb : IsSolenoidalOn μ ⊤ b :=
    mem_solenoidalLp_iff.1 (lerayVelocityL_mem_solenoidalLp ρ (toLpL E 2 μ v).property)
  have hb4 : MemLp b 4 μ :=
    memLp_iff.2 ((eLpNorm_lerayVelocityL_apply_le ρ u (by norm_num)).trans_lt
      (ENNReal.mul_lt_top hρ.eLpNorm_lt_top hv.eLpNorm_lt_top))
  -- The fields `∇(ψ v) (ρ ⋆ v)`, `∇v (ρ ⋆ v)` and `Q (ρ ⋆ v)` are square integrable.
  have hmem (A : Lp (E →L[ℝ] E) 2 μ) : MemLp (fun x ↦ A x (b x)) 2 μ := by
    exact (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).memLp_of_bilin (p := 2) (q := ∞) 2
      (Lp.memLp A) (Lp.memLp b)
  -- The derivative of `ℙ (ψ v)` is that of `ψ v` minus that of the correction.
  have hD : weakFDerivL E 2 μ (hψ.cutoffL μ v) = hψ.gradL μ v - Q := by
    simp only [Q, correctionDeriv, sub_sub_cancel]
  -- The part along `ψ v`: antisymmetry of the convective form.
  have hI₁ : ∫ x, ⟪u x, hψ.gradL μ v x (b x)⟫_ℝ ∂μ =
      (∫ x, fderiv ℝ ψ x (b x) * ‖u x‖ ^ 2 ∂μ) / 2 :=
    hψ.integral_inner_gradL_apply_eq μ v hb
  -- The part along the correction.
  have hI₂ := norm_integral_inner_apply_le_of_holderTriple (p := 4) (s := 4) hb4 (Lp.memLp Q) hv
  rw [← Lp.norm_def] at hI₂
  have hQ := hψ.norm_correctionDeriv_le μ v
  -- Hölder's inequality in three factors for `∫ ‖v‖ ‖v‖ ‖ρ ⋆ v‖`.
  have hK : ∫ x, fderiv ℝ ψ x (b x) * ‖u x‖ ^ 2 ∂μ ≤
      L * ((eLpNorm u 4 μ).toReal * (‖u‖ * (eLpNorm b 4 μ).toReal)) :=
    hψ.integral_fderiv_apply_mul_norm_sq_le μ hv hb4
  rw [lerayConvectiveL_apply_apply, convectiveL_apply_apply_apply, neg_neg, hD]
  have hsub : ∫ x, ⟪u x, (hψ.gradL μ v - Q : Lp (E →L[ℝ] E) 2 μ) x (b x)⟫_ℝ ∂μ =
      ∫ x, ⟪u x, hψ.gradL μ v x (b x)⟫_ℝ ∂μ - ∫ x, ⟪Q x (b x), u x⟫_ℝ ∂μ := by
    rw [← integral_sub ((Lp.memLp u).integrable_inner_of_holderConjugate (hmem _))
      ((hmem _).integrable_inner_of_holderConjugate (Lp.memLp _))]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hψ.gradL μ v) Q] with x hx
    rw [hx, Pi.sub_apply, sub_apply, inner_sub_right, real_inner_comm (u x)]
  rw [hsub, hI₁]
  have h₂ := neg_abs_le (∫ x, ⟪Q x (b x), u x⟫_ℝ ∂μ)
  rw [← Real.norm_eq_abs] at h₂
  have h₃ : (eLpNorm u 4 μ).toReal * (‖Q‖ * (eLpNorm b 4 μ).toReal) ≤
      (eLpNorm u 4 μ).toReal * (L * ‖u‖ * (eLpNorm b 4 μ).toReal) := by gcongr
  have hpos : 0 ≤ L * ‖u‖ * ((eLpNorm u 4 μ).toReal * (eLpNorm b 4 μ).toReal) := by positivity
  linarith

/-! ### The localizing operator on `L²_σ` -/

/-- The localizing operator `y ↦ ℙ (ψ y)` on `L²_σ(E)`. On `H¹_σ(E)` it is
`TauCeti.IsTailWeight.cutoffL` (`TauCeti.IsTailWeight.toLpL_cutoffL`). -/
def solenoidalCutoffL :
    (solenoidalLp E 2 μ).toSubmodule →L[ℝ] (solenoidalLp E 2 μ).toSubmodule :=
  (solenoidalProjection μ).comp ((hψ.smulL μ E).comp (solenoidalLp E 2 μ).toSubmodule.subtypeL)

/-- The field of `TauCeti.IsTailWeight.solenoidalCutoffL ψ y` is `ℙ (ψ y)`. -/
theorem coe_solenoidalCutoffL (y : (solenoidalLp E 2 μ).toSubmodule) :
    (hψ.solenoidalCutoffL μ y : Lp E 2 μ) = lerayProjection μ (hψ.smulL μ E y) := by
  rw [solenoidalCutoffL, comp_apply, comp_apply, coe_solenoidalProjection,
    Submodule.subtypeL_apply]

/-- The localizing operator on `H¹_σ(E)` is the restriction of the one on `L²_σ(E)`. -/
theorem toLpL_cutoffL (v : SolenoidalW1p E 2 μ) :
    toLpL E 2 μ (hψ.cutoffL μ v) = hψ.solenoidalCutoffL μ (toLpL E 2 μ v) :=
  Subtype.ext (by rw [coe_toLpL_cutoffL, coe_solenoidalCutoffL])

/-- Tested against itself, the localizing operator gives the weighted energy:
`⟪y, ℙ (ψ y)⟫ = ∫ ψ ‖y‖²` for solenoidal `y`. -/
theorem inner_solenoidalCutoffL_self (y : (solenoidalLp E 2 μ).toSubmodule) :
    ⟪y, hψ.solenoidalCutoffL μ y⟫_ℝ = ⟪(y : Lp E 2 μ), hψ.smulL μ E y⟫_ℝ := by
  rw [Submodule.coe_inner, coe_solenoidalCutoffL, ← inner_lerayProjection_left_eq_right,
    lerayProjection_eq_self_iff.2 y.property]

end IsTailWeight

/-! ### The localized energy identity -/

namespace IsLerayRegularizedSolution

variable {μ : Measure E} [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] {ψ : E → ℝ}
  {L ν a b : ℝ} {ρ : Lp ℝ 2 μ} {f : ℝ → Lp E 2 μ} {u : ℝ → SolenoidalW1p E 2 μ}
  {w : ℝ → (solenoidalLp E 2 μ).toSubmodule}

/-- **The localized energy identity.** Let `ψ` be a tail weight, let `f ∈ L²(a, b; L²)`, and let
`w` be the continuous representative of a weak solution `u` of Leray's regularized equations.
Testing the equations with `ℙ (ψ u)` gives, for `s, t ∈ [a, b]`,
`∫ ψ ‖w t‖² - ∫ ψ ‖w s‖² = 2 ∫ₛᵗ (⟪f, ℙ (ψ u)⟫ - ⟪ℙ ((ρ ⋆ u) · ∇) u, ℙ (ψ u)⟫ - ν ⟪∇u, ∇ℙ (ψ u)⟫)`.
-/
theorem inner_smulL_sub_inner_smulL_eq (h : IsLerayRegularizedSolution ν ρ f a b u)
    (hψ : IsTailWeight ψ L) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ⟪(w t : Lp E 2 μ), hψ.smulL μ E (w t)⟫_ℝ - ⟪(w s : Lp E 2 μ), hψ.smulL μ E (w s)⟫_ℝ =
      2 * ∫ r in s..t, ((toLpL E 2 μ).gelfandDual (solenoidalProjection μ (f r))
          (hψ.cutoffL μ (u r)) -
        lerayConvectiveL ρ (toLpL E 2 μ (u r)) (toLpL E 2 μ (u r)) (hψ.cutoffL μ (u r)) -
        ν * gradientForm μ (u r) (hψ.cutoffL μ (u r))) := by
  have hD := h.hasWeakLineDerivOn_gelfandDual hf
  -- Precomposition with the localizing operator, on the dual of `H¹_σ(E)`.
  set C : StrongDual ℝ (SolenoidalW1p E 2 μ) →L[ℝ] StrongDual ℝ (SolenoidalW1p E 2 μ) :=
    (compL ℝ (SolenoidalW1p E 2 μ) (SolenoidalW1p E 2 μ) ℝ).flip (hψ.cutoffL μ) with hC
  have hCapp (φ : StrongDual ℝ (SolenoidalW1p E 2 μ)) : C φ = φ.comp (hψ.cutoffL μ) := by
    rw [hC, flip_apply, compL_apply]
  -- `ℙ (ψ u)` has the time derivative `u' ∘ ℙ (ψ ·)`, by the symmetry of the localizing operator.
  have hz := (hD.clm_comp C).congr_ae (w := fun t ↦
      (toLpL E 2 μ).gelfandDual (toLpL E 2 μ (hψ.cutoffL μ (u t))))
    (.of_forall fun t ↦ by simp only [hCapp, hψ.gelfandDual_toLpL_cutoffL])
  have hu' := h.memLp_deriv hf hw hae
  have hid := hD.inner_sub_inner_eq_integral_of_gelfandDual hz h.memLp hu'
    ((hψ.cutoffL μ).comp_memLp' h.memLp) (C.comp_memLp' hu') (q := fun t ↦
      hψ.solenoidalCutoffL μ (w t)) hw ((hψ.solenoidalCutoffL μ).continuous.comp_continuousOn hw)
    hae (by filter_upwards [hae] with r hr; rw [hψ.toLpL_cutoffL, hr]) hs ht
  rw [hψ.inner_solenoidalCutoffL_self, hψ.inner_solenoidalCutoffL_self] at hid
  rw [hid, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp only [hCapp, comp_apply, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
  ring

end IsLerayRegularizedSolution

/-! ### The localized energy bound -/

section Volume

variable [FiniteDimensional ℝ E] (hd : finrank ℝ E ∈ Icc 2 4) {ψ : E → ℝ} {L : ℝ}
include hd

/-- **The localized dissipation and transport on `H¹_σ`**, in dimension `d ∈ {2, 3, 4}`. For
`ν ≥ 0`, `ρ ∈ L¹ ∩ L²` and `v ∈ H¹_σ(E)`, the viscous and convective terms tested with
`ℙ (ψ v)` contribute at most `L (ν + 2 ‖ρ‖₁ C² ‖v‖₂) ‖v‖²_{H¹}`, where `C` is the norm of the
Ladyzhenskaya embedding `TauCeti.WeakDerivStep.toLpFourL` of `H¹` into `L⁴`. -/
theorem IsTailWeight.neg_mul_gradientForm_sub_lerayConvectiveL_cutoffL_le
    (hψ : IsTailWeight ψ L) {ν : ℝ} (hν : 0 ≤ ν) {ρ : Lp ℝ 2 (volume : Measure E)}
    (hρ : MemLp ρ 1 volume) (v : SolenoidalW1p E 2 volume) :
    -(ν * gradientForm volume v (hψ.cutoffL volume v)) -
        lerayConvectiveL ρ (toLpL E 2 volume v) (toLpL E 2 volume v) (hψ.cutoffL volume v) ≤
      L * (ν + 2 * (eLpNorm ρ 1 volume).toReal * ‖WeakDerivStep.toLpFourL (F := E) hd‖ ^ 2 *
        ‖(toLpL E 2 volume v : Lp E 2 (volume : Measure E))‖) * ‖v‖ ^ 2 := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hψ.norm_fderiv_le 0)
  have hv4 := coeFn_toLpL_ae_eq_toLpFourL hd v
  have hmem4 : MemLp (toLpL E 2 volume v : Lp E 2 (volume : Measure E)) 4 volume :=
    (Lp.memLp _).ae_eq hv4.symm
  have h4 : (eLpNorm (toLpL E 2 volume v : Lp E 2 (volume : Measure E)) 4 volume).toReal ≤
      ‖WeakDerivStep.toLpFourL (F := E) hd‖ * ‖v‖ := by
    rw [eLpNorm_congr_ae hv4, ← Lp.norm_def, ← (subtypeₗᵢ E 2 volume).norm_map v]
    exact le_opNorm _ _
  have hb4 : (eLpNorm (lerayVelocityL ρ (toLpL E 2 volume v : Lp E 2 (volume : Measure E))) 4
      volume).toReal ≤
      (eLpNorm ρ 1 volume).toReal *
        (eLpNorm (toLpL E 2 volume v : Lp E 2 (volume : Measure E)) 4 volume).toReal := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hρ.eLpNorm_ne_top hmem4.eLpNorm_ne_top)
      (eLpNorm_lerayVelocityL_apply_le ρ _ (by norm_num))
  have hx : ‖(toLpL E 2 volume v : Lp E 2 (volume : Measure E))‖ ≤ ‖v‖ := by
    rw [Submodule.norm_coe]
    exact (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) norm_toLpL_le)
  have hDv := norm_weakFDerivL_apply_le v
  have hvisc := hψ.neg_gradientForm_cutoffL_le volume v
  have hconv := hψ.neg_lerayConvectiveL_cutoffL_le volume ρ hρ v hmem4
  set x := ‖(toLpL E 2 volume v : Lp E 2 (volume : Measure E))‖
  set A := (eLpNorm (toLpL E 2 volume v : Lp E 2 (volume : Measure E)) 4 volume).toReal
  set B := (eLpNorm (lerayVelocityL ρ (toLpL E 2 volume v : Lp E 2 (volume : Measure E))) 4
    volume).toReal
  set r := (eLpNorm ρ 1 volume).toReal
  set C := ‖WeakDerivStep.toLpFourL (F := E) hd‖
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have h₁ : ν * -gradientForm volume v (hψ.cutoffL volume v) ≤ ν * (L * ‖v‖ ^ 2) := by
    refine mul_le_mul_of_nonneg_left (hvisc.trans ?_) hν
    calc L * x * ‖weakFDerivL E 2 volume v‖ ≤ L * ‖v‖ * ‖v‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx hL) hDv (norm_nonneg _)
            (mul_nonneg hL (norm_nonneg _))
      _ = L * ‖v‖ ^ 2 := by ring
  have h₂ : A * B ≤ r * (C * ‖v‖) ^ 2 := by
    calc A * B ≤ A * (r * A) := mul_le_mul_of_nonneg_left hb4 hA
      _ = r * A ^ 2 := by ring
      _ ≤ r * (C * ‖v‖) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA h4 2) hr
  have h₃ : 2 * L * x * (A * B) ≤ 2 * L * x * (r * (C * ‖v‖) ^ 2) :=
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg (mul_nonneg zero_le_two hL) (norm_nonneg _))
  linarith

namespace IsLerayRegularizedSolution

variable {ν a b : ℝ} {ρ : Lp ℝ 2 (volume : Measure E)} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
  {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}

omit hd in
/-- The force term `⟪ℙf, ℙ(ψu)⟫` and the rest of the localized equation, tested with `ℙ (ψ u)`,
are integrable in time. -/
private theorem integrableOn_force_and_rest (h : IsLerayRegularizedSolution ν ρ f a b u)
    (hψ : IsTailWeight ψ L) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    IntegrableOn (fun r ↦ (toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f r))
      (hψ.cutoffL volume (u r))) (Ioo a b) ∧
    IntegrableOn (fun r ↦ -(ν * gradientForm volume (u r) (hψ.cutoffL volume (u r))) -
      lerayConvectiveL ρ (toLpL E 2 volume (u r)) (toLpL E 2 volume (u r))
        (hψ.cutoffL volume (u r))) (Ioo a b) := by
  have hz := (hψ.cutoffL volume).comp_memLp' h.memLp
  have hF : IntegrableOn (fun r ↦ (toLpL E 2 volume).gelfandDual
      (solenoidalProjection volume (f r)) (hψ.cutoffL volume (u r))) (Ioo a b) :=
    ((((toLpL E 2 volume).gelfandDual).comp (solenoidalProjection volume)).comp_memLp'
      hf).integrable_apply hz
  refine ⟨hF, ((h.memLp_deriv hf hw hae).integrable_apply hz |>.sub hF).congr
    (.of_forall fun r ↦ ?_)⟩
  simp only [Pi.sub_apply, Function.comp_apply, add_apply, sub_apply, neg_apply, smul_apply,
    smul_eq_mul]
  ring

/-- Pointwise in time, the rest of the localized equation is at most `L κ ‖u‖²_{H¹}`, with
`κ = ν + 2 ‖ρ‖₁ C² M`, where `M = ‖w a‖ + ∫ₐᵇ ‖f‖` bounds `‖u‖₂`. -/
private theorem ae_rest_le (h : IsLerayRegularizedSolution ν ρ f a b u) (hψ : IsTailWeight ψ L)
    (hν : 0 < ν) (hρ : MemLp ρ 1 volume) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    ∀ᵐ r ∂volume.restrict (Ioo a b),
      -(ν * gradientForm volume (u r) (hψ.cutoffL volume (u r))) -
        lerayConvectiveL ρ (toLpL E 2 volume (u r)) (toLpL E 2 volume (u r))
          (hψ.cutoffL volume (u r)) ≤
      L * (ν + 2 * (eLpNorm ρ 1 volume).toReal * ‖WeakDerivStep.toLpFourL (F := E) hd‖ ^ 2 *
        (‖w a‖ + ∫ s in a..b, ‖f s‖)) * ‖u r‖ ^ 2 := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hψ.norm_fderiv_le 0)
  have hfi : IntegrableOn (fun s ↦ ‖f s‖) (Ioo a b) := (hf.integrable one_le_two).norm
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with r hr hrI
  have hrI' := Ioo_subset_Icc_self hrI
  have hab : a ≤ b := hrI'.1.trans hrI'.2
  have hnorm : ‖(toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))‖ ≤
      ‖w a‖ + ∫ s in a..b, ‖f s‖ := by
    rw [Submodule.norm_coe, hr]
    exact (h.norm_le_add_integral hν.le hf hw hae hrI').trans (add_le_add le_rfl
      (intervalIntegral.integral_mono_interval le_rfl hrI'.1 hrI'.2
        (.of_forall fun _ ↦ norm_nonneg _) (hfi.intervalIntegrable_of_mem_Icc
          (left_mem_Icc.2 hab) (right_mem_Icc.2 hab))))
  refine (hψ.neg_mul_gradientForm_sub_lerayConvectiveL_cutoffL_le hd hν.le hρ (u r)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hL) (sq_nonneg _))
  gcongr

omit hd in
/-- The energy bound in squared form: `∫ₐᵇ ‖u‖²_{H¹} ≤ M² (b - a + 1 / (2ν))`, with
`M = ‖w a‖ + ∫ₐᵇ ‖f‖`. -/
private theorem integral_norm_sq_le (h : IsLerayRegularizedSolution ν ρ f a b u) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (hab : a ≤ b) :
    ∫ r in Ioo a b, ‖u r‖ ^ 2 ≤ (‖w a‖ + ∫ s in a..b, ‖f s‖) ^ 2 * (b - a + (2 * ν)⁻¹) := by
  have hM0 : 0 ≤ ‖w a‖ + ∫ s in a..b, ‖f s‖ :=
    add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
  have hc' : 0 ≤ b - a + (2 * ν)⁻¹ := by
    linarith [inv_nonneg.2 (mul_nonneg zero_le_two hν.le)]
  have h2 := h.eLpNorm_two_le hν hf hw hae
  rw [h.memLp.eLpNorm_two_eq_ofReal_sqrt_integral,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM0 (Real.sqrt_nonneg _))] at h2
  calc ∫ r in Ioo a b, ‖u r‖ ^ 2 = √(∫ r in Ioo a b, ‖u r‖ ^ 2) ^ 2 :=
        (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
    _ ≤ ((‖w a‖ + ∫ s in a..b, ‖f s‖) * √(b - a + (2 * ν)⁻¹)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    _ = (‖w a‖ + ∫ s in a..b, ‖f s‖) ^ 2 * (b - a + (2 * ν)⁻¹) := by
        rw [mul_pow, Real.sq_sqrt hc']

/-- **The rest of the localized equation is bounded by the energy:** for `s ∈ [a, b]`, its
integral over `(a, s)` is at most `L κ M² (b - a + 1 / (2ν))`. -/
private theorem intervalIntegral_rest_le (h : IsLerayRegularizedSolution ν ρ f a b u)
    (hψ : IsTailWeight ψ L) (hν : 0 < ν) (hρ : MemLp ρ 1 volume)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s : ℝ}
    (hs : s ∈ Icc a b) :
    ∫ r in a..s, (-(ν * gradientForm volume (u r) (hψ.cutoffL volume (u r))) -
      lerayConvectiveL ρ (toLpL E 2 volume (u r)) (toLpL E 2 volume (u r))
        (hψ.cutoffL volume (u r))) ≤
      L * (ν + 2 * (eLpNorm ρ 1 volume).toReal * ‖WeakDerivStep.toLpFourL (F := E) hd‖ ^ 2 *
        (‖w a‖ + ∫ s in a..b, ‖f s‖)) *
        ((‖w a‖ + ∫ s in a..b, ‖f s‖) ^ 2 * (b - a + (2 * ν)⁻¹)) := by
  have hab : a ≤ b := hs.1.trans hs.2
  have hL : 0 ≤ L := (norm_nonneg _).trans (hψ.norm_fderiv_le 0)
  have hκ : 0 ≤ (ν + 2 * (eLpNorm ρ 1 volume).toReal *
      ‖WeakDerivStep.toLpFourL (F := E) hd‖ ^ 2 * (‖w a‖ + ∫ s in a..b, ‖f s‖)) :=
    add_nonneg hν.le (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
      (sq_nonneg _)) (add_nonneg (norm_nonneg _)
        (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)))
  have hK : IntegrableOn (fun r ↦ L * (ν + 2 * (eLpNorm ρ 1 volume).toReal *
      ‖WeakDerivStep.toLpFourL (F := E) hd‖ ^ 2 * (‖w a‖ + ∫ s in a..b, ‖f s‖)) * ‖u r‖ ^ 2)
      (Ioo a b) :=
    ((memLp_two_iff_integrable_sq_norm h.memLp.aestronglyMeasurable).1 h.memLp).const_mul _
  have hsub : Ioo a s ⊆ Ioo a b := Ioo_subset_Ioo_right hs.2
  rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_mono_ae_restrict
    ((integrableOn_force_and_rest h hψ hf hw hae).2.mono_set hsub) (hK.mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub (ae_rest_le hd h hψ hν hρ hf hw hae))).trans ?_
  refine (setIntegral_mono_set hK (.of_forall fun r ↦ mul_nonneg (mul_nonneg hL hκ)
    (sq_nonneg _)) (.of_forall fun _ hx ↦ hsub hx)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_sq_le h hν hf hw hae hab) (mul_nonneg hL hκ)

/-- **The localized energy inequality.** For `s ∈ [a, b]`,
`∫ ψ ‖w s‖² ≤ ∫ ψ ‖w a‖² + 2 L κ M² (b - a + 1 / (2ν)) + 2 ∫ₐˢ ⟪ℙf, ℙ(ψu)⟫`. -/
private theorem inner_smulL_le_add_integral (h : IsLerayRegularizedSolution ν ρ f a b u)
    (hψ : IsTailWeight ψ L) (hν : 0 < ν) (hρ : MemLp ρ 1 volume)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s : ℝ}
    (hs : s ∈ Icc a b) :
    ⟪(w s : Lp E 2 (volume : Measure E)), hψ.smulL volume E (w s)⟫_ℝ ≤
      ⟪(w a : Lp E 2 (volume : Measure E)), hψ.smulL volume E (w a)⟫_ℝ +
        2 * L * ((ν + 2 * (eLpNorm ρ 1 volume).toReal * ‖WeakDerivStep.toLpFourL (F := E) hd‖ ^ 2 *
        (‖w a‖ + ∫ s in a..b, ‖f s‖)) * ((‖w a‖ + ∫ s in a..b, ‖f s‖) ^ 2 * (b - a + (2 * ν)⁻¹))) +
        2 * ∫ r in a..s, (toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f r))
          (hψ.cutoffL volume (u r)) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 (hs.1.trans hs.2)
  have hid := h.inner_smulL_sub_inner_smulL_eq hψ hf hw hae ha hs
  obtain ⟨hF, hN⟩ := integrableOn_force_and_rest h hψ hf hw hae
  have hsplit : ∫ r in a..s, ((toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f r))
        (hψ.cutoffL volume (u r)) -
      lerayConvectiveL ρ (toLpL E 2 volume (u r)) (toLpL E 2 volume (u r))
        (hψ.cutoffL volume (u r)) -
      ν * gradientForm volume (u r) (hψ.cutoffL volume (u r))) =
      (∫ r in a..s, (toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f r))
        (hψ.cutoffL volume (u r))) + ∫ r in a..s, (-(ν * gradientForm volume (u r)
          (hψ.cutoffL volume (u r))) - lerayConvectiveL ρ (toLpL E 2 volume (u r))
            (toLpL E 2 volume (u r)) (hψ.cutoffL volume (u r))) := by
    refine (intervalIntegral.integral_congr fun r _ ↦ ?_).trans
      (intervalIntegral.integral_add (hF.intervalIntegrable_of_mem_Icc ha hs)
        (hN.intervalIntegrable_of_mem_Icc ha hs))
    ring
  have hNle := intervalIntegral_rest_le hd h hψ hν hρ hf hw hae hs
  linarith

omit hd in
/-- The weighted norms `√(∫ ψ ‖ℙ f‖²)` of the force are integrable in time. -/
private theorem integrableOn_sqrt_inner_smulL (hψ : IsTailWeight ψ L)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun r ↦ √⟪lerayProjection volume (f r),
      hψ.smulL volume E (lerayProjection volume (f r))⟫_ℝ) (Ioo a b) := by
  refine Integrable.mono' (hf.integrable one_le_two).norm ((Real.continuous_sqrt.comp
    (continuous_inner.comp ((lerayProjection volume).continuous.prodMk
      ((hψ.smulL volume E).continuous.comp
        (lerayProjection volume).continuous)))).comp_aestronglyMeasurable
          hf.aestronglyMeasurable) (.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (Real.sqrt_le_sqrt (hψ.inner_smulL_self_le volume _)).trans ?_
  rw [Real.sqrt_sq (norm_nonneg _)]
  exact norm_lerayProjection_apply_le _

omit hd in
/-- The force term is at most `√(∫ ψ ‖ℙ f‖²) √(∫ ψ ‖w‖²)`, at almost every time in `(a, t]`. -/
private theorem ae_force_le (hψ : IsTailWeight ψ L)
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {t : ℝ}
    (ht : t ≤ b) :
    ∀ᵐ r ∂volume.restrict (Ioc a t),
      (toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f r))
          (hψ.cutoffL volume (u r)) ≤
        √⟪lerayProjection volume (f r), hψ.smulL volume E (lerayProjection volume (f r))⟫_ℝ *
          √⟪(w r : Lp E 2 (volume : Measure E)), hψ.smulL volume E (w r)⟫_ℝ := by
  refine ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht)) ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [hae] with r hr
  have := hψ.gelfandDual_solenoidalProjection_cutoffL_le volume (f r) (u r)
  rwa [hr] at this

/-- **The localized energy bound.** In dimension `d ∈ {2, 3, 4}`, let `ψ` be a tail weight with
gradient bound `L`, let `ν > 0`, `ρ ∈ L¹ ∩ L²` and `f ∈ L²(a, b; L²)`, and let `w` be the continuous
representative of a weak solution `u` of Leray's regularized equations. With
`M = ‖w a‖ + ∫ₐᵇ ‖f‖` and `C` the norm of the Ladyzhenskaya embedding
`TauCeti.WeakDerivStep.toLpFourL`, every `t ∈ [a, b]` satisfies

`∫ ψ ‖w t‖² ≤ (√(∫ ψ ‖w a‖² + 2 L K) + ∫ₐᵇ √(∫ ψ ‖ℙ f‖²))²`,
`K = (ν + 2 ‖ρ‖₁ C² M) M² (b - a + 1 / (2ν))`.

The tail of `w t` is controlled by the tails of `w a` and of `ℙ f`, up to an error proportional to
`L`; the bound depends on the kernel only through `‖ρ‖₁`. -/
theorem inner_smulL_le (h : IsLerayRegularizedSolution ν ρ f a b u) (hψ : IsTailWeight ψ L)
    (hν : 0 < ν) (hρ : MemLp ρ 1 volume) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ⟪(w t : Lp E 2 (volume : Measure E)), hψ.smulL volume E (w t)⟫_ℝ ≤
      (√(⟪(w a : Lp E 2 (volume : Measure E)), hψ.smulL volume E (w a)⟫_ℝ +
          2 * L * ((ν + 2 * (eLpNorm ρ 1 volume).toReal *
            ‖WeakDerivStep.toLpFourL (F := E) hd‖ ^ 2 * (‖w a‖ + ∫ s in a..b, ‖f s‖)) *
            ((‖w a‖ + ∫ s in a..b, ‖f s‖) ^ 2 * (b - a + (2 * ν)⁻¹)))) +
        ∫ r in a..b, √⟪lerayProjection volume (f r),
          hψ.smulL volume E (lerayProjection volume (f r))⟫_ℝ) ^ 2 := by
  have hab : a ≤ b := ht.1.trans ht.2
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hL : 0 ≤ L := (norm_nonneg _).trans (hψ.norm_fderiv_le 0)
  set M := ‖w a‖ + ∫ s in a..b, ‖f s‖
  set κ := ν + 2 * (eLpNorm ρ 1 volume).toReal * ‖WeakDerivStep.toLpFourL (F := E) hd‖ ^ 2 * M
  set c' := b - a + (2 * ν)⁻¹
  have hM0 : 0 ≤ M :=
    add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
  have hK : 0 ≤ κ * (M ^ 2 * c') :=
    mul_nonneg (add_nonneg hν.le (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      ENNReal.toReal_nonneg) (sq_nonneg _)) hM0)) (mul_nonneg (sq_nonneg M)
        (by linarith [inv_nonneg.2 (mul_nonneg zero_le_two hν.le)]))
  -- The Ou-Iang inequality, with the force term as the only remaining forcing.
  set F := fun r ↦ (toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f r))
    (hψ.cutoffL volume (u r))
  set φ := fun s ↦ √⟪(w s : Lp E 2 (volume : Measure E)), hψ.smulL volume E (w s)⟫_ℝ
  set G := fun r ↦ √⟪lerayProjection volume (f r),
    hψ.smulL volume E (lerayProjection volume (f r))⟫_ℝ
  set c := √(⟪(w a : Lp E 2 (volume : Measure E)), hψ.smulL volume E (w a)⟫_ℝ +
    2 * L * (κ * (M ^ 2 * c')))
  have hφ (s : ℝ) : φ s ^ 2 = ⟪(w s : Lp E 2 (volume : Measure E)), hψ.smulL volume E (w s)⟫_ℝ :=
    Real.sq_sqrt (hψ.inner_smulL_self_nonneg _ _)
  have hG0 (r : ℝ) : 0 ≤ G r := Real.sqrt_nonneg _
  have hG : IntegrableOn G (Ioo a b) := integrableOn_sqrt_inner_smulL hψ hf
  have hc2 : c ^ 2 = ⟪(w a : Lp E 2 (volume : Measure E)), hψ.smulL volume E (w a)⟫_ℝ +
      2 * L * (κ * (M ^ 2 * c')) :=
    Real.sq_sqrt (add_nonneg (hψ.inner_smulL_self_nonneg _ _)
      (mul_nonneg (mul_nonneg zero_le_two hL) hK))
  have key := sq_add_le_add_integral_sq_of_sq_add_le (φ := φ) (ψ := fun _ ↦ 0) (G := G) (h := F)
    (c := c) ht.1 (Real.sqrt_nonneg _) (fun _ _ ↦ le_rfl)
    (hG.intervalIntegrable_of_mem_Icc ha ht) (.of_forall hG0)
    ((integrableOn_force_and_rest h hψ hf hw hae).1.intervalIntegrable_of_mem_Icc ha ht)
    (ae_force_le hψ hae ht.2) fun s hs ↦ ?_
  · simp only [add_zero, hφ] at key
    refine key.trans (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _)
      (intervalIntegral.integral_nonneg ht.1 fun r _ ↦ hG0 r)) (add_le_add le_rfl ?_) 2)
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (.of_forall hG0)
      (hG.intervalIntegrable_of_mem_Icc ha (right_mem_Icc.2 hab))
  · -- The localized energy identity, with the rest bounded by the energy.
    simp only [hφ, hc2, add_zero]
    exact inner_smulL_le_add_integral hd h hψ hν hρ hf hw hae ⟨hs.1, hs.2.trans ht.2⟩

end IsLerayRegularizedSolution

end Volume

/-! ### Tail weights at every scale -/

section Scale

omit [MeasurableSpace E] [BorelSpace E] in
/-- The smooth bump behind `TauCeti.tailWeight`: `1` on the closed unit ball and `0` outside the
ball of radius `2`. -/
def tailBump : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The **tail weight at scale `R`**: `x ↦ 1 - φ (x / R)`, where `φ = TauCeti.tailBump` is a smooth
bump equal to `1` on the closed unit ball and to `0` outside the ball of radius `2`. For `R > 0` it
vanishes on the closed ball of radius `R` (`TauCeti.tailWeight_eq_zero`), equals `1` outside the
ball of radius `2R` (`TauCeti.tailWeight_eq_one`), and is a tail weight whose gradient bound is
proportional to `1 / R` (`TauCeti.exists_isTailWeight_tailWeight`). -/
def tailWeight (R : ℝ) (x : E) : ℝ := 1 - tailBump (E := E) (R⁻¹ • x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The tail weight at scale `R` vanishes on the closed ball of radius `R`. -/
theorem tailWeight_eq_zero {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) : tailWeight R x = 0 := by
  have h : R⁻¹ • x ∈ Metric.closedBall (0 : E) (tailBump (E := E)).rIn := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
    change R⁻¹ * ‖x‖ ≤ 1
    rw [inv_mul_le_iff₀ hR, mul_one]
    exact hx
  rw [tailWeight, tailBump.one_of_mem_closedBall h, sub_self]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The tail weight at scale `R` is `1` outside the ball of radius `2R`. -/
theorem tailWeight_eq_one {R : ℝ} (hR : 0 < R) {x : E} (hx : 2 * R ≤ ‖x‖) :
    tailWeight R x = 1 := by
  have h : (tailBump (E := E)).rOut ≤ dist (R⁻¹ • x) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
    change 2 ≤ R⁻¹ * ‖x‖
    rw [le_inv_mul_iff₀ hR, mul_comm]
    exact hx
  rw [tailWeight, tailBump.zero_of_le_dist h, sub_zero]

omit [MeasurableSpace E] [BorelSpace E] in
theorem tailWeight_nonneg (R : ℝ) (x : E) : 0 ≤ tailWeight R x :=
  sub_nonneg.2 tailBump.le_one

omit [MeasurableSpace E] [BorelSpace E] in
theorem tailWeight_le_one (R : ℝ) (x : E) : tailWeight R x ≤ 1 :=
  sub_le_self _ tailBump.nonneg

omit [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_tailWeight (R : ℝ) : ContDiff ℝ ∞ (tailWeight (E := E) R) :=
  contDiff_const.sub (tailBump.contDiff.comp (contDiff_id.const_smul R⁻¹))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of the tail weight at scale `R` is `-R⁻¹ Dφ (x / R)`. -/
theorem hasFDerivAt_tailWeight (R : ℝ) (x : E) :
    HasFDerivAt (tailWeight R)
      (-((fderiv ℝ (tailBump (E := E)) (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E))) x := by
  have h₁ : HasFDerivAt (fun y : E ↦ R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul R⁻¹
  exact (((tailBump (E := E)).contDiff (n := 1)).differentiable (by simp)
    (R⁻¹ • x)).hasFDerivAt.comp x h₁ |>.const_sub 1

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The tail weights at every scale.** There is a constant `C` such that, for every `R > 0`, the
tail weight at scale `R` is a tail weight with gradient bound `C / R`. -/
theorem exists_isTailWeight_tailWeight [FiniteDimensional ℝ E] :
    ∃ C : ℝ, ∀ R : ℝ, 0 < R → IsTailWeight (tailWeight (E := E) R) (C / R) := by
  obtain ⟨C, hC⟩ := (((tailBump (E := E)).contDiff (n := 1)).continuous_fderiv (by simp))
    |>.bounded_above_of_compact_support ((tailBump (E := E)).hasCompactSupport.fderiv ℝ)
  refine ⟨C, fun R hR ↦ ⟨contDiff_tailWeight R, tailWeight_nonneg R, tailWeight_le_one R,
    fun x ↦ ?_⟩⟩
  rw [(hasFDerivAt_tailWeight R x).fderiv, norm_neg, div_eq_mul_inv]
  refine (opNorm_comp_le _ _).trans (mul_le_mul (hC _) ?_ (norm_nonneg _) ((norm_nonneg _).trans
    (hC 0)))
  refine (norm_smul_le R⁻¹ (ContinuousLinearMap.id ℝ E)).trans ?_
  rw [Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
  exact mul_le_of_le_one_right (inv_nonneg.2 hR.le) (norm_id_le)

/-- **The weighted tails of an integrable function vanish at large scales:** `∫ ψ_R g → 0` as
`R → ∞`, where `ψ_R` is the tail weight at scale `R`. -/
theorem tendsto_integral_tailWeight_mul {μ : Measure E} {g : E → ℝ} (hg : Integrable g μ) :
    Tendsto (fun R ↦ ∫ x, tailWeight R x * g x ∂μ) atTop (𝓝 0) := by
  have hlim (x : E) : Tendsto (fun R ↦ tailWeight R x * g x) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max ‖x‖ 1)] with R hR
    rw [tailWeight_eq_zero (one_pos.trans_le ((le_max_right _ _).trans hR))
      ((le_max_left _ _).trans hR), zero_mul]
  simpa using tendsto_integral_filter_of_dominated_convergence
    (F := fun R x ↦ tailWeight R x * g x) (fun x ↦ ‖g x‖)
    (.of_forall fun R ↦ (contDiff_tailWeight R).continuous.aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    (.of_forall fun R ↦ .of_forall fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (tailWeight_nonneg R x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (tailWeight_le_one R x))
    hg.norm (.of_forall hlim)

/-- The `L²` mass of `g` outside the ball of radius `2R` is at most its mass weighted by the tail
weight at scale `R`. -/
theorem integral_compl_ball_le_integral_tailWeight_mul {μ : Measure E} (g : Lp E 2 μ) {R : ℝ}
    (hR : 0 < R) :
    ∫ x in (Metric.ball (0 : E) (2 * R))ᶜ, ‖g x‖ ^ 2 ∂μ ≤ ∫ x, tailWeight R x * ‖g x‖ ^ 2 ∂μ := by
  have hint : Integrable (fun x ↦ tailWeight R x * ‖g x‖ ^ 2) μ := by
    refine ((Lp.memLp g).integrable_norm_pow two_ne_zero).mono'
      ((contDiff_tailWeight R).continuous.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).norm.pow 2)) (.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (tailWeight_nonneg R x), norm_pow, norm_norm]
    exact mul_le_of_le_one_left (sq_nonneg _) (tailWeight_le_one R x)
  rw [← integral_indicator measurableSet_ball.compl]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
    hint (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ (Metric.ball (0 : E) (2 * R))ᶜ
  · rw [indicator_of_mem hx]
    dsimp only
    rw [tailWeight_eq_one hR (by simpa using hx), one_mul]
  · rw [indicator_of_notMem hx]
    exact mul_nonneg (tailWeight_nonneg R x) (sq_nonneg _)

end Scale

/-! ### Tightness -/

section Tightness

variable [FiniteDimensional ℝ E] (hd : finrank ℝ E ∈ Icc 2 4) {ν a b : ℝ}
  {f : ℝ → Lp E 2 (volume : Measure E)}
include hd

omit hd in
/-- The weighted tails of the force vanish at large scales, integrated in time:
`∫ₐᵇ √(∫ ψ_R ‖ℙ f‖²) → 0` as `R → ∞`, where `ψ_R` is the tail weight at scale `R`. -/
private theorem tendsto_intervalIntegral_sqrt_integral_tailWeight_mul (hab : a ≤ b)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
    Tendsto (fun R ↦ ∫ r in a..b,
      √(∫ x, tailWeight R x * ‖lerayProjection volume (f r) x‖ ^ 2)) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁⟩ := exists_isTailWeight_tailWeight (E := E)
  have hfi : IntegrableOn (fun s ↦ ‖f s‖) (Ioo a b) := (hf.integrable one_le_two).norm
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ι a b)) := by
    rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hf.aestronglyMeasurable
  have hmeasR : ∀ᶠ R in atTop, AEStronglyMeasurable (fun r ↦
      √(∫ x, tailWeight R x * ‖lerayProjection volume (f r) x‖ ^ 2))
        (volume.restrict (Ι a b)) := by
    filter_upwards [eventually_gt_atTop 0] with R hR
    have hψ := hC₁ R hR
    have hcont : Continuous fun g : Lp E 2 (volume : Measure E) ↦
        √⟪lerayProjection volume g, hψ.smulL volume E (lerayProjection volume g)⟫_ℝ :=
      Real.continuous_sqrt.comp (continuous_inner.comp ((lerayProjection volume).continuous.prodMk
        ((hψ.smulL volume E).continuous.comp (lerayProjection volume).continuous)))
    refine (hcont.comp_aestronglyMeasurable hmeas).congr (.of_forall fun r ↦ ?_)
    simp only [hψ.inner_smulL_self]
  have hbound : ∀ᶠ R in atTop, ∀ᵐ r ∂volume, r ∈ Ι a b →
      ‖√(∫ x, tailWeight R x * ‖lerayProjection volume (f r) x‖ ^ 2)‖ ≤ ‖f r‖ := by
    filter_upwards [eventually_gt_atTop 0] with R hR
    have hψ := hC₁ R hR
    refine .of_forall fun r _ ↦ ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← hψ.inner_smulL_self]
    refine (Real.sqrt_le_sqrt (hψ.inner_smulL_self_le volume _)).trans ?_
    rw [Real.sqrt_sq (norm_nonneg _)]
    exact norm_lerayProjection_apply_le _
  have hlim : ∀ᵐ r ∂volume, r ∈ Ι a b → Tendsto (fun R ↦
      √(∫ x, tailWeight R x * ‖lerayProjection volume (f r) x‖ ^ 2)) atTop (𝓝 0) :=
    .of_forall fun r _ ↦ by simpa using (tendsto_integral_tailWeight_mul
      ((Lp.memLp (lerayProjection volume (f r))).integrable_norm_pow two_ne_zero)).sqrt
  simpa using intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun r ↦ ‖f r‖) hmeasR hbound
    (hfi.intervalIntegrable_of_mem_Icc (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)) hlim

/-- **Spatial tightness of Leray's regularized solutions, uniformly in the kernel.** In dimension
`d ∈ {2, 3, 4}`, let `ν > 0`, `f ∈ L²(a, b; L²)` and `u₀ ∈ L²_σ(E)`. For every `ε > 0` and every
large enough radius `R`, every weak solution of Leray's regularized equations
(`TauCeti.IsLerayRegularizedSolution`) with a kernel `ρ ∈ L¹ ∩ L²` of `‖ρ‖₁ ≤ 1`, whose continuous
representative `w` starts at `w a = u₀`, satisfies `∫_{‖x‖ ≥ R} ‖w t x‖² ≤ ε` at every
`t ∈ [a, b]`. Every mollifier has `‖ρ‖₁ = 1`, so the regularized solutions behind Leray's existence
theorem do not lose mass to spatial infinity. -/
theorem eventually_forall_integral_compl_ball_le (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ ρ : Lp ℝ 2 (volume : Measure E), MemLp ρ 1 volume → eLpNorm ρ 1 volume ≤ 1 →
      ∀ (u : ℝ → SolenoidalW1p E 2 volume)
        (w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule),
        IsLerayRegularizedSolution ν ρ f a b u → ContinuousOn w (Icc a b) →
        (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w → w a = u₀ →
        ∀ t ∈ Icc a b,
          ∫ x in (Metric.ball (0 : E) R)ᶜ, ‖(w t : Lp E 2 (volume : Measure E)) x‖ ^ 2 ≤ ε := by
  rcases lt_or_ge b a with hba | hab
  · exact .of_forall fun _ _ _ _ _ _ _ _ _ _ t ht ↦ absurd (ht.1.trans ht.2) (not_le.2 hba)
  obtain ⟨C₁, hC₁⟩ := exists_isTailWeight_tailWeight (E := E)
  set M := ‖u₀‖ + ∫ s in a..b, ‖f s‖
  set c' := b - a + (2 * ν)⁻¹ with hc'def
  set K := (ν + 2 * ‖WeakDerivStep.toLpFourL (F := E) hd‖ ^ 2 * M) * (M ^ 2 * c') with hK
  have hM0 : 0 ≤ M :=
    add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
  have hc' : 0 ≤ c' := by
    rw [hc'def]
    linarith [inv_nonneg.2 (mul_nonneg zero_le_two hν.le)]
  -- The tail of `u₀`, the error term and the tail of `ℙ f` all vanish at large scales.
  have hA := tendsto_integral_tailWeight_mul (μ := volume)
    ((Lp.memLp (u₀ : Lp E 2 (volume : Measure E))).integrable_norm_pow two_ne_zero)
  have hL : Tendsto (fun R ↦ 2 * (C₁ / R) * K) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop tendsto_id).const_mul 2).mul_const K
  have hB := tendsto_intervalIntegral_sqrt_integral_tailWeight_mul hab hf
  have hΦ : Tendsto (fun R ↦ (√((∫ x, tailWeight R x *
      ‖(u₀ : Lp E 2 (volume : Measure E)) x‖ ^ 2) + 2 * (C₁ / R) * K) + ∫ r in a..b,
        √(∫ x, tailWeight R x * ‖lerayProjection volume (f r) x‖ ^ 2)) ^ 2) atTop (𝓝 0) := by
    simpa using ((hA.add hL).sqrt.add hB).pow 2
  -- At every large radius `R = 2R'`, the localized energy bound at the scale `R'` controls every
  -- solution.
  filter_upwards [(tendsto_id.atTop_div_const two_pos : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop)
    |>.eventually ((hΦ.eventually (ge_mem_nhds hε)).and (eventually_gt_atTop 0))]
    with R ⟨hR', hR'pos⟩ ρ hρ hρ1 u w h hw hae hw₀ t ht
  set R' := R / 2 with hR'def
  rw [show R = 2 * R' by rw [hR'def]; ring]
  have hψ := hC₁ R' hR'pos
  have hL0 : 0 ≤ C₁ / R' := (norm_nonneg _).trans (hψ.norm_fderiv_le 0)
  have hloc := h.inner_smulL_le hd hψ hν hρ hf hw hae ht
  rw [hw₀] at hloc
  simp only [hψ.inner_smulL_self] at hloc
  have hρ1' : (eLpNorm ρ 1 volume).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top hρ1).trans_eq ENNReal.toReal_one
  have hK' : (ν + 2 * (eLpNorm ρ 1 volume).toReal * ‖WeakDerivStep.toLpFourL (F := E) hd‖ ^ 2 *
      M) * (M ^ 2 * c') ≤ K := by
    rw [hK]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) hc')
    have := mul_nonneg (sq_nonneg ‖WeakDerivStep.toLpFourL (F := E) hd‖) hM0
    nlinarith
  refine (integral_compl_ball_le_integral_tailWeight_mul _ hR'pos).trans
    (hloc.trans (le_trans ?_ hR'))
  exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _)
    (intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.sqrt_nonneg _))
    (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hK' (mul_nonneg zero_le_two hL0)))) le_rfl) 2

end Tightness

end TauCeti
