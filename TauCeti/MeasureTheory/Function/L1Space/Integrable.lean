/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.FiniteProduct
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Integrability criteria

If `μ` is at most `ν` on a sub-σ-algebra `m`, then an `m`-strongly measurable function which is
integrable for `ν` is integrable for `μ` (`MeasureTheory.Integrable.of_trim_le_trim`). The
increments of a process are integrable if those from a fixed time on are
(`MeasureTheory.Integrable.sub_of_integrable_sub_right`). If `X - Y` is integrable at two times,
then the increment of `Y` between them is integrable as soon as the one of `X` is
(`MeasureTheory.Integrable.sub_of_integrable_sub`).

Adding integrable offsets to two nonnegative summands preserves the criterion for
integrability of their sum (`MeasureTheory.integrable_add_add_iff_of_nonneg`).

Taking the absolute value of an almost everywhere measurable real coefficient does not change
integrability of its scalar product with a real normed-space-valued function, even when that
function is not measurable by itself. The equivalence permits signed Jacobians in oriented
change of variables for arbitrary rough-form coefficients. Against an almost everywhere
nonnegative real weight `w`, integrability of `w • f` gives that of the weighted norm `w ‖f‖`
(`MeasureTheory.Integrable.mul_norm_of_smul`).

An integrable function weights singletons summably by the norms of its values
(`MeasureTheory.summable_measureReal_mul_norm_of_integrable`), so the singleton masses of a finite
measure are summable (`MeasureTheory.summable_measureReal_singleton`), and a measure carrying an
integrable function whose norm is almost everywhere at least one is finite
(`MeasureTheory.Integrable.isFiniteMeasure_of_one_le_norm`); in particular, if `‖f‖ ^ ν` is
integrable for a measure of infinite total mass, then `ν ≠ 0`
(`MeasureTheory.ne_zero_of_integrable_norm_pow`).

For absolute moments, a real function in `Lᵖ` of positive real order has an integrable `p`-th
power (`MeasureTheory.MemLp.integrable_rpow`), and a real function in `Lⁿ` of nonzero
natural order has an integrable `n`-th power (`MeasureTheory.MemLp.integrable_pow`,
with the case `n = 4` in `MeasureTheory.MemLp.integrable_pow_four`); against a finite measure `μ`,
the polynomial `1 + t X + k X ^ 2` in a real function `X` in `L²` is integrable, with integral
`μ(Ω) + t ∫ X + k ∫ X ^ 2` (`MeasureTheory.MemLp.integrable_one_add_mul_add_mul_sq`,
`MeasureTheory.MemLp.integral_one_add_mul_add_mul_sq`), and the `p`-th power of the
distance of an `Lᵖ` function from any constant is integrable
(`MeasureTheory.MemLp.integrable_norm_sub_const_rpow`). When the function is almost everywhere
nonnegative both its extended `p`-th moment and the `p`-th power of its `eLpNorm` agree with
`ENNReal.ofReal` of its Bochner `p`-th moment
(`MeasureTheory.MemLp.lintegral_ofReal_rpow_eq_ofReal_integral`,
`MeasureTheory.MemLp.eLpNorm_rpow_eq_ofReal_integral`), converting `eLpNorm` bounds between almost
everywhere nonnegative functions into Bochner `p`-th moment inequalities
(`MeasureTheory.integral_rpow_le_mul_integral_rpow_of_eLpNorm_le`). Without a sign condition, the
`L¹` seminorm of an integrable function is `ENNReal.ofReal` of the integral of its norm
(`MeasureTheory.Integrable.eLpNorm_one_eq_ofReal_integral_norm`). Membership of the identity in
`Lᵖ` gives integrability of its norm power even on a seminormed group. For a positive real order
`r`, an almost everywhere strongly measurable function lies in `Lʳ` exactly when the `r`-th power
of its norm is integrable (`TauCeti.memLp_ofReal_iff_integrable_norm_rpow`); on the real line this
makes positive-order `Lᵖ` membership of the identity equivalent to integrability of the
corresponding absolute power (`TauCeti.memLp_id_ofReal_iff_integrable_abs_rpow`). For a natural
order `n` the same criterion holds with `n = 0` included, if the set where the norm of the function
is zero has finite measure
(`MeasureTheory.AEStronglyMeasurable.memLp_natCast_iff_integrable_norm_pow`); under a σ-finite
measure on `ℕ` this applies to the cast count
(`MeasureTheory.Measure.memLp_natCast_natCast_iff_integrable_pow`).
For a finite measure and an almost everywhere strongly measurable real function `f`,
integrability of `f ^ n` implies integrability of `√f ^ n` (`MeasureTheory.Integrable.sqrt_pow`).
Under a finite measure on `ℕ`, every nonpositive real power of the cast count is integrable
(`MeasureTheory.integrable_natCast_rpow_of_nonpos`).
By Hölder's inequality, a finite product of functions, the `i`th in `L^(p i)`, is integrable when
`∑ i, (p i)⁻¹ = 1` (`TauCeti.integrable_fun_prod_of_memLp`); in particular a product of `k`
functions in `Lᵏ` is integrable when `k ≠ 0`
(`TauCeti.integrable_fun_prod_of_memLp_card_of_nonempty`), and on a finite measure space for
every `k` (`TauCeti.integrable_fun_prod_of_memLp_card`). In the same situation, the integral of
the product of the norms is at most the product of the `L^(p i)` norms
(`TauCeti.integral_prod_norm_le_prod_eLpNorm`). Against a finite measure, every power of
an almost everywhere strongly measurable, almost everywhere bounded function into a normed ring is
integrable (`TauCeti.integrable_pow_of_ae_norm_le`); in particular, a finite measure on `ℝ`
concentrated on `[-R, R]` has finite moments of every order (`TauCeti.integrable_pow_of_ae_abs_le`).

The pointwise supremum and infimum of a nonempty finite family of integrable lattice-valued
functions are integrable (`MeasureTheory.integrable_finset_sup'`,
`MeasureTheory.integrable_finset_inf'`), as is the maximum of the coordinates of an integrable
function with values in `PiLp q` (`MeasureTheory.Integrable.sup'_eval_piLp`); for an
integrable `f` with values in a real inner product space, the integral of the maximum of finitely
many inner products `⟪w i, f x⟫` with `‖w i‖ ≤ C` is at most `C` times the integral of `‖f x‖`
(`MeasureTheory.integral_finset_sup'_inner_le_mul_integral_norm`). A function nonzero at an
atom of infinite mass is not integrable
(`MeasureTheory.not_integrable_of_measure_singleton_eq_top`). A multiplier bounded on
a set containing the support of an integrable function keeps it integrable
(`MeasureTheory.Integrable.smul_of_support_subset`); in particular all moments `‖v‖ ^ i ‖f v‖` of
an integrable function with compact support are integrable
(`MeasureTheory.Integrable.integrable_pow_mul_norm_of_hasCompactSupport`). So does a factor `h ∘ u`
with `u` continuous into a compact set on which `h` is continuous
(`MeasureTheory.Integrable.smul_comp_of_range_subset_isCompact`), and so does an operator-valued
function bounded on a set outside which the integrable function vanishes
(`MeasureTheory.Integrable.apply_of_norm_le`). Along an integrable function, the distance to a set
containing `0`, such as a pointed cone, is integrable
(`MeasureTheory.Integrable.infDist_of_zero_mem`). An `Lᵖ` function with `1 ≤ p` vanishing outside
a set of finite measure is integrable (`MeasureTheory.MemLp.integrable_of_ae_notMem_eq_zero`), and
so is a function vanishing outside a measurable set and dominated on it by a function integrable
there (`MeasureTheory.integrable_of_forall_notMem_eq_zero_of_norm_le`). For a finite measure, a
function approximated almost everywhere to within every `ε > 0` by integrable functions is
integrable (`MeasureTheory.integrable_of_forall_exists_norm_sub_le`).
Scalar multiplication by a finite product of multiplicative indicators, each constant on a
null-measurable set and equal to `1` off it, preserves integrability
(`MeasureTheory.Integrable.prod_mulIndicator_const_smul`). Against an almost everywhere
nonnegative weight, the positive part of a function inherits integrability from the signed
weighted function (`MeasureTheory.Integrable.pos_part_mul`). For a fixed real weight `f`, not
necessarily measurable or nonnegative, the almost everywhere strongly measurable functions `G` for
which `‖G‖² f` is integrable are closed under subtraction
(`MeasureTheory.Integrable.norm_sub_sq_mul`).
If `h` is a.e. strongly measurable for
`μ`, a function integrable for the measure `μ` weighted by `‖h‖ₑ` has an integrable pairing with `h`
through every continuous bilinear map
(`ContinuousLinearMap.integrable_comp₂_of_integrable_withDensity_eNorm`), which only depends on the
function up to a.e. equality for the weighted measure
(`ContinuousLinearMap.comp₂_ae_eq_of_ae_eq_withDensity_eNorm`). When `‖h‖ₑ` is a.e. measurable for
`μ` and `f` is a.e. strongly measurable for the weighted measure, `f` is integrable for the weighted
measure exactly when `‖f‖ * ‖h‖` is integrable for `μ`
(`MeasureTheory.integrable_withDensity_eNorm_iff`).
For a countable family of a.e. strongly measurable functions whose norm supremum `⨆ i, ‖f i‖ₑ`
has finite lower integral, the real supremum is an integrable majorant
(`MeasureTheory.integrable_toReal_iSup_eNorm`) dominating every member almost everywhere
(`MeasureTheory.ae_norm_le_toReal_iSup_eNorm`).
On a finite measure space, an a.e. measurable supremum truncated from below is integrable
if the supremum of the positive parts has finite integral
(`MeasureTheory.integrable_max_ciSup_const`).
An integrable product with a multiplier bounded away from zero has an integrable
unweighted factor (`MeasureTheory.Integrable.of_mul_lower_bound`). If a real integrable function
lies almost everywhere between an a.e. strongly measurable lower bound and an upper bound whose
difference is integrable (or has finite `L¹` seminorm), both endpoints are integrable
(`MeasureTheory.integrable_and_integrable_of_le_of_le_of_integrable_sub`,
`MeasureTheory.integrable_and_integrable_of_le_of_le_of_eLpNorm_one_sub_lt_top`). A weight fixing
a nonzero vector `v` under an integrated family of linear isometries, `∫ k x • A x v = v`, is
integrable when the orbit `x ↦ A x v` is a.e. strongly measurable
(`TauCeti.integrable_kernel_of_integral_smul_eq_self`).

An operator on functions that is additive almost everywhere on integrable functions sends a finite
sum of integrable functions to the sum of the images almost everywhere
(`TauCeti.apply_finsetSum_ae_eq_sum_of_ae_additive`).

Over a finite measure, a function at finite `Lᵖ` distance from an integrable one is integrable, for
`p ≥ 1` (`MeasureTheory.Integrable.of_eLpNorm_sub_lt_top`).

The reciprocal of a density over a finite base measure is integrable under the weighted measure,
even when that measure is infinite (`AEMeasurable.integrable_inv_toReal_withDensity`).
An almost everywhere measurable real variable lies in `L²` if and only if its extended second
moment is finite (`AEMeasurable.memLp_two_iff_lintegral_ofReal_sq_ne_top`). An almost everywhere
measurable extended-real function sandwiched almost everywhere between coercions of two
integrable real functions has integrable `.toReal`
(`AEMeasurable.integrable_ereal_toReal_of_le_of_le`).

Mathlib's real-linear isometry `MeasureTheory.withDensitySMulLI`, multiplication by a weight
`w : α → ℝ≥0` from `L¹(w μ)` to `L¹(μ)`, is `w • u` almost everywhere
(`MeasureTheory.coeFn_withDensitySMulLI`) and commutes with every bounded scalar action on the
values (`MeasureTheory.withDensitySMulLI_smul`); such an action automatically commutes with that of
`ℝ`. When `w` vanishes only on a `μ`-null set, it is onto
(`MeasureTheory.withDensitySMulLI_surjective`), and `MeasureTheory.withDensitySMulLIE` packages it
as a linear isometric equivalence, which simplifies to `withDensitySMulLI`
(`MeasureTheory.coe_withDensitySMulLIE`) and whose inverse is division by `w`
(`MeasureTheory.coeFn_withDensitySMulLIE_symm`). This transports statements about
`L¹` of a finite measure to `L¹` of a σ-finite one.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- For an a.e. strongly measurable function into a seminormed group, integrability is
equivalent to integrability of its norm. This extends `integrable_norm_iff`. -/
theorem AEStronglyMeasurable.integrable_norm_iff {α E : Type*} [MeasurableSpace α]
    [SeminormedAddGroup E] {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    Integrable (fun x ↦ ‖f x‖) μ ↔ Integrable f μ := by
  have hn : AEStronglyMeasurable (fun x ↦ ‖f x‖) μ := continuous_norm.comp_aestronglyMeasurable hf
  rw [← integrable_eNorm_iff hn, ← integrable_eNorm_iff hf]
  simp [eNorm, nnNorm, Real.norm_of_nonneg (norm_nonneg _)]

/-- If `μ` is at most `ν` on a sub-σ-algebra `m`, then an `m`-strongly measurable function which is
integrable for `ν` is integrable for `μ`. -/
theorem Integrable.of_trim_le_trim {α E : Type*} {m m0 : MeasurableSpace α} [NormedAddCommGroup E]
    {μ ν : Measure α} {f : α → E} (hf_int : Integrable f ν) (hf : StronglyMeasurable[m] f)
    (hm : m ≤ m0) (h : μ.trim hm ≤ ν.trim hm) : Integrable f μ :=
  integrable_of_integrable_trim hm ((hf_int.trim hm hf).mono_measure h)

/-- If `f - h` and `g - h` are integrable, then so is `f - g`. For a process whose increments from a
fixed time `r` on are integrable, this gives the integrability of all its increments. -/
theorem Integrable.sub_of_integrable_sub_right {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f g h : α → E}
    (hf : Integrable (fun a ↦ f a - h a) μ) (hg : Integrable (fun a ↦ g a - h a) μ) :
    Integrable (fun a ↦ f a - g a) μ :=
  (hf.sub hg).congr (ae_of_all _ fun a ↦ by simp)

/-- If `f' - f`, `f - g` and `f' - g'` are integrable, then so is `g' - g`. For two processes `X`
and `Y` such that `X - Y` is integrable at the times `s` and `t`, the increment of `Y` from `s` to
`t` is integrable as soon as the one of `X` is. -/
theorem Integrable.sub_of_integrable_sub {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f f' g g' : α → E}
    (hf : Integrable (fun a ↦ f' a - f a) μ) (hfg : Integrable (fun a ↦ f a - g a) μ)
    (hfg' : Integrable (fun a ↦ f' a - g' a) μ) :
    Integrable (fun a ↦ g' a - g a) μ :=
  (hf.sub (hfg'.sub hfg)).congr (ae_of_all _ fun a ↦ by simp only [Pi.sub_apply]; abel)

/-- The sum of two almost everywhere nonnegative terms with integrable offsets is integrable
if and only if each offset term is integrable. Only one nonnegative term needs a separate
measurability hypothesis. -/
theorem integrable_add_add_iff_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g r s : α → ℝ} (hm : AEStronglyMeasurable f μ ∨ AEStronglyMeasurable g μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g) (hr : Integrable r μ) (hs : Integrable s μ) :
    Integrable ((f + r) + (g + s)) μ ↔ Integrable (f + r) μ ∧ Integrable (g + s) μ := by
  rw [add_add_add_comm, integrable_add_iff_integrable_left (hr.add hs),
    integrable_add_iff_integrable_left hr, integrable_add_iff_integrable_left hs]
  rcases hm with hf | hg
  · exact integrable_add_iff_of_nonneg hf hf₀ hg₀
  · rw [add_comm f g, and_comm]
    exact integrable_add_iff_of_nonneg hg hg₀ hf₀

/-- A multiplier bounded below by a positive constant can be removed from an integrable
real-valued product. The measure can in particular be a restricted measure. -/
theorem Integrable.of_mul_lower_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f w : X → ℝ} {c : ℝ} (hc : 0 < c) (hf : AEStronglyMeasurable f μ)
    (hw : ∀ᵐ x ∂μ, c ≤ w x) (h : Integrable (fun x => f x * w x) μ) :
    Integrable f μ := by
  have hscaled : Integrable (fun x => c * f x) μ := by
    refine h.norm.mono' (hf.const_mul c) ?_
    filter_upwards [hw] with x hx
    rw [norm_mul, norm_mul, Real.norm_eq_abs c, abs_of_pos hc,
      Real.norm_eq_abs (w x), abs_of_pos (hc.trans_le hx)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hx (norm_nonneg (f x))
  simpa only [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne')] using hscaled

/-- Scalar multiplication by a finite product of multiplicative indicators preserves
integrability, when each factor is a constant on a null-measurable set and `1` off it.
Neither a finite measure nor disjoint sets are required. -/
theorem Integrable.prod_mulIndicator_const_smul {X κ 𝕜 E : Type*} [MeasurableSpace X]
    [NormedCommRing 𝕜] [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E]
    {μ : Measure X} {f : X → E} (hf : Integrable f μ)
    (s : Finset κ) {B : κ → Set X} (hB : ∀ k ∈ s, NullMeasurableSet (B k) μ) (z : κ → 𝕜) :
    Integrable (fun x ↦ (∏ k ∈ s, (B k).mulIndicator (fun _ ↦ z k) x) • f x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | @insert k s hk ih =>
    have hi := ih (fun j hj ↦ hB j (Finset.mem_insert_of_mem hj))
    have hp := Integrable.piecewise (hB k (Finset.mem_insert_self k s))
      (hi.smul (z k)).integrableOn hi.integrableOn
    refine hp.congr (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ B k <;> simp [hx, Finset.prod_insert hk, mul_smul]

/-- The positive part of `g` against an almost everywhere nonnegative weight `w` is integrable
when the signed product `g * w` is. -/
theorem Integrable.pos_part_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {g w : X → ℝ}
    (h : Integrable (fun x ↦ g x * w x) μ) (hw : 0 ≤ᵐ[μ] w) :
    Integrable (fun x ↦ max (g x) 0 * w x) μ := by
  refine h.pos_part.congr ?_
  filter_upwards [hw] with x hx
  simp only [max_mul_of_nonneg _ _ hx, zero_mul]

/-- If `‖G‖² f` and `‖H‖² f` are integrable, for almost everywhere strongly measurable `G` and `H`,
then so is `‖G - H‖² f`. The real weight `f` need not be measurable. -/
theorem Integrable.norm_sub_sq_mul {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {G H : α → E} {f : α → ℝ} (hG : Integrable (fun x ↦ ‖G x‖ ^ 2 * f x) μ)
    (hH : Integrable (fun x ↦ ‖H x‖ ^ 2 * f x) μ) (hGm : AEStronglyMeasurable G μ)
    (hHm : AEStronglyMeasurable H μ) : Integrable (fun x ↦ ‖G x - H x‖ ^ 2 * f x) μ := by
  -- `f` need not be measurable: it is recovered from `‖G‖² f` and `‖H‖² f` where it matters.
  have hm : AEStronglyMeasurable (fun x ↦ ‖G x - H x‖ ^ 2 * f x) μ := by
    refine ((((hGm.sub hHm).norm.pow 2).div₀ ((hGm.norm.pow 2).add (hHm.norm.pow 2))).mul
      (hG.1.add hH.1)).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.pow_apply, Pi.sub_apply, ← add_mul]
    by_cases h0 : ‖G x‖ ^ 2 + ‖H x‖ ^ 2 = 0
    · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (sq_nonneg _)).1 h0
      simp only [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h1 h2
      simp [h1, h2]
    · field_simp
  refine ((hG.norm.add hH.norm).const_mul 2).mono' hm (.of_forall fun x ↦ ?_)
  have h1 : ‖G x - H x‖ ^ 2 ≤ 2 * (‖G x‖ ^ 2 + ‖H x‖ ^ 2) := by
    simpa using TauCeti.norm_sub_sq_le_two_mul (G x) (H x) 0
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
  exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg (f x))).trans_eq (by ring)

/-- The weighted norm `w ‖f‖` against an almost everywhere nonnegative real weight `w` is
integrable when the scalar product `w • f` is. -/
theorem Integrable.mul_norm_of_smul {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure X} {w : X → ℝ} {f : X → F}
    (h : Integrable (fun x ↦ w x • f x) μ) (hw : 0 ≤ᵐ[μ] w) :
    Integrable (fun x ↦ w x * ‖f x‖) μ := by
  refine h.norm.congr ?_
  filter_upwards [hw] with x hx
  rw [norm_smul, Real.norm_of_nonneg hx]

/-- Multiplication by an almost everywhere measurable real coefficient preserves integrability
exactly when its absolute value does, without assuming measurability of the vector-valued `f`. -/
theorem integrable_smul_iff_abs_smul {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {d : X → ℝ} {f : X → F} (hd : AEStronglyMeasurable d μ) :
    Integrable (fun x ↦ d x • f x) μ ↔ Integrable (fun x ↦ |d x| • f x) μ := by
  -- Multiplying by the measurable sign `u` of `d` exchanges `d • f` and `|d| • f`.
  let u : X → ℝ := fun x ↦ if 0 ≤ d x then 1 else -1
  have hu : AEStronglyMeasurable u μ :=
    ((Measurable.ite measurableSet_Ici measurable_const measurable_const).comp_aemeasurable
      hd.aemeasurable).aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1 := .of_forall fun x ↦ by unfold u; split_ifs <;> norm_num
  constructor <;> refine fun h ↦ (h.bdd_smul 1 hu hb).congr (.of_forall fun x ↦ ?_) <;>
    by_cases hx : 0 ≤ d x <;> simp [u, hx, smul_smul, abs_of_nonneg, abs_of_neg, lt_of_not_ge]

/-- Integrability with respect to a measure on a type with measurable singletons implies
summability of the singleton masses weighted by the norms of the function values. -/
theorem summable_measureReal_mul_norm_of_integrable {X E : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E]
    {ν : Measure X} {f : X → E} (hf : Integrable f ν) :
    Summable (fun x : X ↦ ν.real {x} * ‖f x‖) := by
  refine summable_of_sum_le (c := ∫ x, ‖f x‖ ∂ν) (fun x ↦ by positivity) fun S ↦ ?_
  calc ∑ x ∈ S, ν.real {x} * ‖f x‖
      = ∑ x ∈ S, ∫ y in {x}, ‖f y‖ ∂ν := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [integral_singleton, smul_eq_mul]
    _ = ∫ y in ⋃ x ∈ S, {x}, ‖f y‖ ∂ν := by
        rw [integral_biUnion_finset S (fun x _ ↦ measurableSet_singleton x)
          (fun x _ y _ hxy ↦ by simpa using hxy)
          (fun x _ ↦ hf.norm.integrableOn)]
    _ ≤ ∫ y, ‖f y‖ ∂ν :=
        setIntegral_le_integral hf.norm (Filter.Eventually.of_forall fun y ↦ norm_nonneg _)

/-- The singleton masses of a finite measure on a type with measurable singletons are
summable. -/
theorem summable_measureReal_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {ν : Measure X} [IsFiniteMeasure ν] :
    Summable fun x : X ↦ ν.real {x} := by
  simpa using summable_measureReal_mul_norm_of_integrable (integrable_const (1 : ℝ)) (ν := ν)

/-- An integrable function whose norm is almost everywhere at least one can only be carried by a
finite measure. -/
theorem Integrable.isFiniteMeasure_of_one_le_norm {X F : Type*} [MeasurableSpace X]
    [SeminormedAddGroup F] {f : X → F} {μ : Measure X} (hf : Integrable f μ)
    (h_one : ∀ᵐ x ∂μ, 1 ≤ ‖f x‖) : IsFiniteMeasure μ :=
  (hasFiniteIntegral_const_iff_isFiniteMeasure (one_ne_zero (α := ℝ))).1 <|
    hf.hasFiniteIntegral.mono_eNorm <| h_one.mono fun _ hx ↦ by
      rwa [eNorm_le_iff_norm_le, norm_one]

/-- If `‖f‖ ^ ν` is integrable for a measure of infinite total mass, then `ν ≠ 0`: the constant
function `1` is not integrable. -/
theorem ne_zero_of_integrable_norm_pow {X F : Type*} [MeasurableSpace X] [Norm F] {f : X → F}
    {μ : Measure X} (hμ : μ Set.univ = ∞) {ν : ℕ} (hν : Integrable (fun x ↦ ‖f x‖ ^ ν) μ) :
    ν ≠ 0 := by
  rintro rfl
  have := (hν.isFiniteMeasure_of_one_le_norm (.of_forall fun _ ↦ by simp)).measure_univ_lt_top
  exact this.ne hμ

/-- The pointwise supremum over a nonempty finset of integrable functions with values in a normed
lattice is integrable. -/
theorem integrable_finset_sup' {X β κ : Type*} [MeasurableSpace X] [NormedAddCommGroup β]
    [Lattice β] [HasSolidNorm β] [IsOrderedAddMonoid β] {μ : Measure X} {s : Finset κ}
    (hs : s.Nonempty) {f : κ → X → β} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ s.sup' hs fun i ↦ f i x) μ := by
  simpa only [← Finset.sup'_apply] using
    Finset.sup'_induction (p := fun h ↦ Integrable h μ) hs f (fun _ h₁ _ h₂ ↦ h₁.sup h₂) hf

/-- The pointwise infimum over a nonempty finset of integrable functions with values in a normed
lattice is integrable. -/
theorem integrable_finset_inf' {X β κ : Type*} [MeasurableSpace X] [NormedAddCommGroup β]
    [Lattice β] [HasSolidNorm β] [IsOrderedAddMonoid β] {μ : Measure X} {s : Finset κ}
    (hs : s.Nonempty) {f : κ → X → β} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ s.inf' hs fun i ↦ f i x) μ := by
  simpa only [← Finset.inf'_apply] using
    Finset.inf'_induction (p := fun h ↦ Integrable h μ) hs f (fun _ h₁ _ h₂ ↦ h₁.inf h₂) hf

/-- The maximum of the coordinates of an integrable function with values in `PiLp q` is
integrable. -/
theorem Integrable.sup'_eval_piLp {X ι β : Type*} [MeasurableSpace X] [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup β] [Lattice β] [HasSolidNorm β] [IsOrderedAddMonoid β] {q : ℝ≥0∞}
    [Fact (1 ≤ q)] {μ : Measure X} {f : X → PiLp q fun _ : ι ↦ β} (hf : Integrable f μ) :
    Integrable (fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ f x i) μ :=
  integrable_finset_sup' _ fun i _ ↦ hf.eval_piLp i

open scoped RealInnerProductSpace in
/-- For an integrable function `f` with values in a real inner product space, the integral of the
maximum of `⟪w i, f x⟫` over a nonempty finset of vectors `w i` of norm at most `C` is at most
`C` times the integral of `‖f x‖`. -/
theorem integral_finset_sup'_inner_le_mul_integral_norm {X E κ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X} {f : X → E}
    (hf : Integrable f μ) {s : Finset κ} (hs : s.Nonempty) {w : κ → E} {C : ℝ}
    (hw : ∀ i ∈ s, ‖w i‖ ≤ C) :
    ∫ x, s.sup' hs (fun i ↦ ⟪w i, f x⟫) ∂μ ≤ C * ∫ x, ‖f x‖ ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_finset_sup' hs fun i _ ↦ hf.const_inner (w i))
    (hf.norm.const_mul C) fun x ↦ Finset.sup'_le _ _ fun i hi ↦
      (real_inner_le_norm (w i) (f x)).trans (mul_le_mul_of_nonneg_right (hw i hi) (norm_nonneg _))

/-- A function that is nonzero at an atom of infinite mass is not integrable. -/
theorem not_integrable_of_measure_singleton_eq_top {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] {ν : Measure α} {f : α → E} {x : α}
    (hx : ν {x} = ⊤) (hf : f x ≠ 0) : ¬ Integrable f ν := fun hint ↦ by
  have h := (integrableOn_singleton_iff (μ := ν)).1 hint.integrableOn
  simp [hx, hf] at h

/-- Under a finite measure on `ℕ`, every nonpositive power of the cast count is integrable using
Lean's totalized `Real.rpow`, which assigns zero to a zero base under a negative exponent and one
when the exponent is zero. -/
theorem integrable_natCast_rpow_of_nonpos {μ : Measure ℕ} [IsFiniteMeasure μ]
    {p : ℝ} (hp : p ≤ 0) : Integrable (fun n : ℕ ↦ (n : ℝ) ^ p) μ := by
  refine (integrable_const (1 : ℝ)).mono
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun n ↦ ?_)
  rw [Real.norm_rpow_of_nonneg (Nat.cast_nonneg n), norm_natCast, norm_one]
  refine (Real.natCast_rpow_le_max_one_rpow (le_max_right 1 (n : ℝ)) p).trans ?_
  rw [max_le_iff]
  exact ⟨le_rfl, Real.rpow_le_one_of_one_le_of_nonpos (le_max_left 1 (n : ℝ)) hp⟩

/-- For a finite measure and an almost everywhere strongly measurable real function `f`,
integrability of `f ^ n` implies integrability of `√f ^ n`. -/
theorem Integrable.sqrt_pow {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {n : ℕ} (hf : AEStronglyMeasurable f μ)
    (hn : Integrable (fun x ↦ f x ^ n) μ) : Integrable (fun x ↦ √(f x) ^ n) μ := by
  refine ((integrable_const (1 : ℝ)).add hn.norm).mono'
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hf).pow n) (.of_forall fun x ↦ ?_)
  have h0 : 0 ≤ √(f x) := Real.sqrt_nonneg _
  simp only [norm_pow, Real.norm_eq_abs, abs_of_nonneg h0, Pi.add_apply]
  rcases le_total √(f x) 1 with h1 | h1
  · exact (pow_le_one₀ h0 h1).trans (le_add_of_nonneg_right (by positivity))
  · have hx : √(f x) ≤ |f x| := by
      nlinarith [Real.sq_sqrt (Real.sqrt_pos.1 (one_pos.trans_le h1)).le, le_abs_self (f x)]
    exact (pow_le_pow_left₀ h0 hx n).trans (le_add_of_nonneg_left zero_le_one)

/-- For a positive real order `p`, if `g` lies in `Lᵖ` then `g ^ p` is integrable. -/
theorem MemLp.integrable_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    {p : ℝ} (hp : 0 < p) (hg : MemLp g (ENNReal.ofReal p) μ) :
    Integrable (fun y => g y ^ p) μ := by
  have hn := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hn
  exact hn.mono' (hg.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs, abs_abs] using Real.abs_rpow_le_abs_rpow (g y) p)

/-- For a nonzero natural order `n`, if `g` lies in `Lⁿ` then `g ^ n` is integrable. -/
theorem MemLp.integrable_pow {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    {n : ℕ} (hn : n ≠ 0) (hg : MemLp g n μ) : Integrable (fun y => g y ^ n) μ := by
  rw [← integrable_norm_iff (hg.aestronglyMeasurable.fun_pow n)]
  simpa only [norm_pow] using hg.integrable_norm_pow hn

/-- If `g` lies in `L⁴` then `g ^ 4` is integrable. -/
theorem MemLp.integrable_pow_four {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : MemLp g 4 μ) : Integrable (fun y => g y ^ 4) μ :=
  (by exact_mod_cast hg : MemLp g (4 : ℕ) μ).integrable_pow four_ne_zero

/-- For `X` in `L²` under a finite measure, the polynomial `1 + t X + k X ^ 2` in `X` is
integrable. -/
theorem MemLp.integrable_one_add_mul_add_mul_sq {Ω : Type*} {_ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (t k : ℝ) :
    Integrable (fun ω ↦ 1 + t * X ω + k * X ω ^ 2) μ :=
  ((integrable_const 1).add ((hX.integrable one_le_two).const_mul t)).add
    (hX.integrable_sq.const_mul k)

/-- For `X` in `L²` under a finite measure `μ`, the integral of the polynomial
`1 + t X + k X ^ 2` is `μ(Ω) + t E X + k E X ^ 2`. -/
theorem MemLp.integral_one_add_mul_add_mul_sq {Ω : Type*} {_ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (t k : ℝ) :
    ∫ ω, (1 + t * X ω + k * X ω ^ 2) ∂μ =
      μ.real Set.univ + t * ∫ ω, X ω ∂μ + k * ∫ ω, X ω ^ 2 ∂μ := by
  have hXi : Integrable (fun ω ↦ t * X ω) μ := (hX.integrable one_le_two).const_mul t
  have hint : Integrable (fun ω ↦ 1 + t * X ω) μ := (integrable_const 1).add hXi
  rw [integral_add hint (hX.integrable_sq.const_mul k),
    integral_add (integrable_const 1) hXi, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul, mul_one]

/-- Against a finite measure, a function `g` in `Lᵖ` of positive real order `p` lies at an
integrable `p`-th power distance from every constant: `‖g y - c‖ ^ p` is integrable. -/
theorem MemLp.integrable_norm_sub_const_rpow {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup F] {g : X → F} {p : ℝ}
    (hg : MemLp g (ENNReal.ofReal p) μ) (hp : 0 < p) (c : F) :
    Integrable (fun y => ‖g y - c‖ ^ p) μ := by
  have h := (hg.sub (memLp_const c)).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal hp.le, Pi.sub_apply] using h

/-- For a positive real order `p` and an almost everywhere nonnegative `g` in `Lᵖ`, the lower
integral of `ENNReal.ofReal (g y) ^ p` equals `ENNReal.ofReal` of the Bochner `p`-th moment. -/
theorem MemLp.lintegral_ofReal_rpow_eq_ofReal_integral {X : Type*} {_ : MeasurableSpace X}
    {μ : Measure X} {g : X → ℝ} {p : ℝ} (hg : MemLp g (ENNReal.ofReal p) μ) (hp : 0 < p)
    (hnn : 0 ≤ᵐ[μ] g) :
    ∫⁻ y, ENNReal.ofReal (g y) ^ p ∂μ = ENNReal.ofReal (∫ y, g y ^ p ∂μ) := by
  let _ : MeasurableSpace X := ‹_›
  rw [ofReal_integral_eq_lintegral_ofReal (hg.integrable_rpow hp)
    (hnn.mono fun _ h => Real.rpow_nonneg h _)]
  refine lintegral_congr_ae ?_
  filter_upwards [hnn] with y hy
  rw [Pi.zero_apply] at hy
  exact ENNReal.ofReal_rpow_of_nonneg hy hp.le

/-- For a positive real order `p` and an almost everywhere nonnegative `g` in `Lᵖ`, the `p`-th
power of its `eLpNorm` equals `ENNReal.ofReal` of its Bochner `p`-th moment. -/
theorem MemLp.eLpNorm_rpow_eq_ofReal_integral {X : Type*} {_ : MeasurableSpace X}
    {μ : Measure X} {g : X → ℝ} {p : ℝ} (hg : MemLp g (ENNReal.ofReal p) μ) (hp : 0 < p)
    (hnn : 0 ≤ᵐ[μ] g) :
    eLpNorm g (ENNReal.ofReal p) μ ^ p = ENNReal.ofReal (∫ y, g y ^ p ∂μ) := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp,
    ← hg.lintegral_ofReal_rpow_eq_ofReal_integral hp hnn]
  refine lintegral_congr_ae ?_
  filter_upwards [hnn] with y hy
  rw [Pi.zero_apply] at hy
  rw [Real.eNorm_eq_ofReal hy]

/-- The `L¹` seminorm of an integrable function is `ENNReal.ofReal` of the integral of its norm. -/
theorem Integrable.eLpNorm_one_eq_ofReal_integral_norm {X E : Type*} {_ : MeasurableSpace X}
    {μ : Measure X} [NormedAddCommGroup E] {f : X → E} (hf : Integrable f μ) :
    eLpNorm f 1 μ = ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.1, ← ofReal_integral_norm_eq_lintegral_eNorm hf]

/-- An integrable function has nonzero `L¹` seminorm exactly when the integral of its norm
is positive. -/
theorem Integrable.eLpNorm_one_ne_zero_iff {X E : Type*} {_ : MeasurableSpace X}
    {μ : Measure X} [NormedAddCommGroup E] {f : X → E} (hf : Integrable f μ) :
    eLpNorm f 1 μ ≠ 0 ↔ 0 < ∫ x, ‖f x‖ ∂μ := by
  rw [hf.eLpNorm_one_eq_ofReal_integral_norm, ← pos_iff_ne_zero, ENNReal.ofReal_pos]

/-- For a positive real order `p`, an `eLpNorm` bound between almost everywhere nonnegative
real-valued functions with `v ∈ Lᵖ` yields the corresponding Bochner `p`-th moment inequality; no
separate `MemLp` or measurability hypothesis on `u` is needed. -/
theorem integral_rpow_le_mul_integral_rpow_of_eLpNorm_le {X Y : Type*}
    {_ : MeasurableSpace X} {_ : MeasurableSpace Y} {μ : Measure X} {ν : Measure Y}
    {u : X → ℝ} {v : Y → ℝ} {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (hu_nn : 0 ≤ᵐ[μ] u) (hv_nn : 0 ≤ᵐ[ν] v) (hv : MemLp v (ENNReal.ofReal p) ν)
    (hle : eLpNorm u (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal c * eLpNorm v (ENNReal.ofReal p) ν) :
    ∫ x, u x ^ p ∂μ ≤ c ^ p * ∫ y, v y ^ p ∂ν := by
  have hu : MemLp u (ENNReal.ofReal p) μ :=
    (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hp).ne').2
      (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.eLpNorm_lt_top))
  have hpow := ENNReal.rpow_le_rpow hle hp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_nonneg hc hp.le,
    hu.eLpNorm_rpow_eq_ofReal_integral hp hu_nn, hv.eLpNorm_rpow_eq_ofReal_integral hp hv_nn,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hc p)] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hc p)
      (integral_nonneg_of_ae (hv_nn.mono fun _ h ↦ Real.rpow_nonneg h _)))).1 hpow

/-- An integrable function times a multiplier bounded on a set containing its support is
integrable. -/
theorem Integrable.smul_of_support_subset {α 𝕜 E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [MeasurableSpace α]
    {μ : Measure α} {f : α → E} {g : α → 𝕜} {s : Set α} {K : ℝ} (hf : Integrable f μ)
    (hsupp : Function.support f ⊆ s) (hg : AEStronglyMeasurable g μ) (hK : ∀ x ∈ s, ‖g x‖ ≤ K) :
    Integrable (fun x ↦ g x • f x) μ :=
  (hf.norm.const_mul K).mono' (hg.smul hf.1)
    (ae_of_all _ (TauCeti.norm_smul_le_mul_norm_of_support_subset hsupp hK))

/-- All moments `‖v‖ ^ i ‖f v‖` of an integrable function with compact support are integrable. -/
theorem Integrable.integrable_pow_mul_norm_of_hasCompactSupport {V E : Type*}
    [NormedAddCommGroup V] [MeasurableSpace V] [OpensMeasurableSpace V] [NormedAddCommGroup E]
    {μ : Measure V} {f : V → E} (hf : Integrable f μ) (hfc : HasCompactSupport f) (i : ℕ) :
    Integrable (fun v ↦ ‖v‖ ^ i * ‖f v‖) μ := by
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall 0
  refine hf.norm.smul_of_support_subset (g := fun v ↦ ‖v‖ ^ i) (s := tsupport f) (K := R ^ i)
    (fun v hv ↦ subset_tsupport f (by simpa using hv)) (continuous_norm.pow i).aestronglyMeasurable
    fun v hv ↦ ?_
  rw [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg v) (by simpa using hR hv) i

/-- An integrable function times `h ∘ u`, where `u` is continuous with values in a compact set `s`
and `h` is continuous on `s`, is integrable. -/
theorem Integrable.smul_comp_of_range_subset_isCompact {α 𝕜 Y E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] [TopologicalSpace Y] {μ : Measure α}
    {g : α → 𝕜} (hg : Integrable g μ) {u : α → Y} (hu : Continuous u) {s : Set Y}
    (hs : IsCompact s) (hus : ∀ x, u x ∈ s) {h : Y → E} (hh : ContinuousOn h s) :
    Integrable (fun x ↦ g x • h (u x)) μ := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hh
  exact hg.smul_bdd C (hu.stronglyMeasurable_comp_of_range_subset_isCompact hs hus hh
    ).aestronglyMeasurable (ae_of_all _ fun x ↦ hC _ (hus x))

/-- On a finite measure space, an a.e. measurable real supremum truncated below at any constant
is integrable if the supremum of the positive parts has finite integral. The family need
neither be countable nor pointwise bounded. -/
theorem integrable_max_ciSup_const {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ι → X → ℝ} (hm : AEMeasurable (fun x ↦ ⨆ i, f i x) μ)
    (hfin : ∫⁻ x, ⨆ i, ENNReal.ofReal (f i x) ∂μ < ⊤) (c : ℝ) :
    Integrable (fun x ↦ max (⨆ i, f i x) c) μ := by
  have hpos : Integrable (fun x ↦ max (⨆ i, f i x) 0) μ := by
    refine ⟨(hm.max aemeasurable_const).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ le_max_right _ _)).2
        (lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hfin)⟩
    rw [ENNReal.ofReal_max, Pi.zero_apply, ENNReal.ofReal_zero, max_eq_left zero_le]
    by_cases hb : BddAbove (Set.range fun i ↦ f i x)
    · exact (ENNReal.ofReal_iSup hb).le
    · simp [ciSup_of_not_bddAbove hb]
  exact integrable_of_le_of_le (hm.max aemeasurable_const).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ le_max_right _ _)
    (ae_of_all _ fun _ ↦ max_le_max (le_max_left _ _) le_rfl)
    (integrable_const c) (hpos.sup (integrable_const c))

/-- For a countable family of a.e. strongly measurable functions whose norm supremum
`⨆ i, ‖f i‖ₑ` has finite lower integral, the real supremum `(⨆ i, ‖f i‖ₑ).toReal` is
integrable. -/
theorem integrable_toReal_iSup_eNorm {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [Countable ι] [NormedAddCommGroup E] {f : ι → α → E}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hmax : ∫⁻ x, ⨆ i, ‖f i x‖ₑ ∂μ ≠ ∞) :
    Integrable (fun x ↦ (⨆ i, ‖f i x‖ₑ).toReal) μ :=
  integrable_toReal_of_lintegral_ne_top (AEMeasurable.iSup fun i ↦ (hf i).eNorm) hmax

/-- For a countable family of a.e. strongly measurable functions whose norm supremum
`⨆ i, ‖f i‖ₑ` has finite lower integral, each `‖f i‖` is bounded almost everywhere by the real
supremum `(⨆ j, ‖f j‖ₑ).toReal`. -/
theorem ae_norm_le_toReal_iSup_eNorm {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [Countable ι] [NormedAddCommGroup E] {f : ι → α → E}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hmax : ∫⁻ x, ⨆ i, ‖f i x‖ₑ ∂μ ≠ ∞) (i : ι) :
    ∀ᵐ x ∂μ, ‖f i x‖ ≤ (⨆ j, ‖f j x‖ₑ).toReal := by
  filter_upwards [ae_lt_top' (AEMeasurable.iSup fun j ↦ (hf j).eNorm) hmax] with x hx
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hx.ne (le_iSup (fun j ↦ ‖f j x‖ₑ) i)

/-- The reciprocal of a density is integrable under the changed measure when the
original measure is finite, even if the changed measure is infinite. Zero and infinite
density values give reciprocal zero by totalization. No lower bound is required. -/
theorem _root_.AEMeasurable.integrable_inv_toReal_withDensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {w : Ω → ℝ≥0∞} (hw : AEMeasurable w μ) :
    Integrable (fun x ↦ ((w x).toReal)⁻¹) (μ.withDensity w) := by
  have hle := Measure.le_iff.mp (withDensity_inv_same_le hw) Set.univ MeasurableSet.univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hle
  have hi : AEMeasurable (fun x ↦ (w x)⁻¹) (μ.withDensity w) :=
    hw.fun_inv.mono_ac (withDensity_absolutelyContinuous μ w)
  simpa only [ENNReal.toReal_inv] using
    integrable_toReal_of_lintegral_ne_top hi (hle.trans_lt (measure_lt_top μ _)).ne

/-- An almost everywhere measurable `EReal`-valued function sandwiched almost everywhere between
coercions of two integrable real functions has integrable `.toReal`. -/
theorem _root_.AEMeasurable.integrable_ereal_toReal_of_le_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {u v : Ω → ℝ} {g : Ω → EReal} (hg : AEMeasurable g μ)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hgu : ∀ᵐ x ∂μ, (u x : EReal) ≤ g x) (hgv : ∀ᵐ x ∂μ, g x ≤ (v x : EReal)) :
    Integrable (fun x ↦ (g x).toReal) μ := by
  refine integrable_of_le_of_le hg.ereal_toReal.aestronglyMeasurable ?_ ?_ hu hv
  · filter_upwards [hgu, hgv] with x hl ht
    exact EReal.coe_le_coe_iff.mp
      (hl.trans (EReal.le_coe_toReal (lt_of_le_of_lt ht (EReal.coe_lt_top _)).ne))
  · filter_upwards [hgu, hgv] with x hl ht
    exact EReal.coe_le_coe_iff.mp
      ((EReal.coe_toReal_le (lt_of_lt_of_le (EReal.bot_lt_coe _) hl).ne').trans ht)

/-- An integrable function vanishing almost everywhere outside a set stays integrable when an
operator-valued function bounded on that set is applied to it. -/
theorem Integrable.apply_of_norm_le {α 𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [MeasurableSpace α] {μ : Measure α} {f : α → E} {A : α → E →L[𝕜] F} {t : Set α} {M : ℝ}
    (hf : Integrable f μ) (hA : AEStronglyMeasurable A μ) (hM : ∀ y ∈ t, ‖A y‖ ≤ M)
    (hft : ∀ᵐ y ∂μ, y ∉ t → f y = 0) : Integrable (fun y ↦ A y (f y)) μ := by
  refine (hf.norm.const_mul M).mono'
    ((isBoundedBilinearMap_apply.continuous).comp_aestronglyMeasurable
      (hA.prodMk hf.aestronglyMeasurable)) ?_
  filter_upwards [hft] with y hy
  by_cases hyt : y ∈ t
  · exact ((A y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM y hyt) (norm_nonneg _))
  · simp [hy hyt]

/-- **The distance to a set containing `0` is integrable** along an integrable field `ξ`, since it
is at most `‖ξ‖`. -/
theorem Integrable.infDist_of_zero_mem {F X : Type*} [NormedAddCommGroup F]
    [MeasurableSpace X] {μ : Measure X} {ξ : X → F} {s : Set F} (hs : (0 : F) ∈ s)
    (hξ : Integrable ξ μ) : Integrable (fun x ↦ Metric.infDist (ξ x) s) μ :=
  hξ.mono ((Metric.continuous_infDist_pt _).comp_aestronglyMeasurable hξ.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg Metric.infDist_nonneg]
      exact Metric.infDist_le_norm_of_zero_mem hs (ξ x))

/-- An `Lᵖ` function, `1 ≤ p`, vanishing almost everywhere outside a set of finite measure is
integrable. -/
theorem MemLp.integrable_of_ae_notMem_eq_zero {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} {p : ENNReal} (hf : MemLp f p μ) (hp : 1 ≤ p) {s : Set α}
    (hs : μ s ≠ ⊤) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) : Integrable f μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  exact IntegrableOn.integrable_of_ae_notMem_eq_zero ((hf.restrict s).integrable hp) hfs

/-- A function vanishing outside a measurable set `s`, a.e. strongly measurable on `s` and dominated
on `s` by a function integrable there, is integrable. -/
theorem integrable_of_forall_notMem_eq_zero_of_norm_le {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {s : Set α} {f : α → E} {g : α → ℝ}
    (hs : MeasurableSet s) (hf : AEStronglyMeasurable f (μ.restrict s)) (hg : IntegrableOn g s μ)
    (hf0 : ∀ x ∉ s, f x = 0) (hfg : ∀ x ∈ s, ‖f x‖ ≤ g x) : Integrable f μ :=
  IntegrableOn.integrable_of_forall_notMem_eq_zero
    (hg.mono' hf (ae_restrict_of_forall_mem hs hfg)) hf0

/-- Over a finite measure, a function at finite `Lᵖ` distance from an integrable one is integrable,
for `p ≥ 1`. -/
theorem Integrable.of_eLpNorm_sub_lt_top {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {f g : X → E} {p : ℝ≥0∞} (hg : Integrable g μ)
    (hp : 1 ≤ p) (h : eLpNorm (fun x ↦ f x - g x) p μ < ∞) : Integrable f μ := by
  have hfg := ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 h).integrable hp
  exact (hfg.add hg).congr (.of_forall fun x ↦ sub_add_cancel (f x) (g x))

/-- If `lo ≤ᵐ[μ] g ≤ᵐ[μ] up` with `lo` a.e. strongly measurable, `g` integrable and `up - lo`
integrable, then both `lo` and `up` are integrable. -/
theorem integrable_and_integrable_of_le_of_le_of_integrable_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {lo up g : α → ℝ} (hlo : AEStronglyMeasurable lo μ) (hlg : lo ≤ᵐ[μ] g)
    (hgu : g ≤ᵐ[μ] up) (hg : Integrable g μ) (hdiff : Integrable (up - lo) μ) :
    Integrable lo μ ∧ Integrable up μ := by
  have hlo_int : Integrable lo μ :=
    integrable_of_norm_sub_le hlo hg hdiff <| by
      filter_upwards [hlg, hgu] with x h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1)]
      exact sub_le_sub_right h2 (lo x)
  exact ⟨hlo_int, by simpa only [sub_add_cancel] using hdiff.add hlo_int⟩

/-- If `lo ≤ᵐ[μ] g ≤ᵐ[μ] up` with `lo` a.e. strongly measurable, `g` integrable and
`eLpNorm (up - lo) 1 μ < ∞`, then both `lo` and `up` are integrable. -/
theorem integrable_and_integrable_of_le_of_le_of_eLpNorm_one_sub_lt_top {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {lo up g : α → ℝ} (hlo : AEStronglyMeasurable lo μ)
    (hlg : lo ≤ᵐ[μ] g) (hgu : g ≤ᵐ[μ] up) (hg : Integrable g μ)
    (hdiff : eLpNorm (up - lo) 1 μ < ∞) : Integrable lo μ ∧ Integrable up μ :=
  integrable_and_integrable_of_le_of_le_of_integrable_sub hlo hlg hgu hg <|
    memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_pos one_pos).2 hdiff)

open Filter Topology in
/-- For a finite measure, a function that is approximated almost everywhere to within every
`ε > 0` by integrable functions is integrable. -/
theorem integrable_of_forall_exists_norm_sub_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasure μ] {f : X → E}
    (h : ∀ ε > 0, ∃ g : X → E, Integrable g μ ∧ ∀ᵐ t ∂μ, ‖f t - g t‖ ≤ ε) : Integrable f μ := by
  choose g hg hfg using fun k : ℕ ↦ h (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun k ↦ g k t) atTop (𝓝 (f t)) := by
    filter_upwards [ae_all_iff.2 hfg] with t ht
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]
    exact ht k
  apply integrable_of_norm_sub_le
    (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hg k).aestronglyMeasurable) hlim)
    (hg 0) (integrable_const (1 : ℝ))
  simpa [norm_sub_rev] using hfg 0

/-- Suppose that `‖h‖ₑ` is a.e. measurable for `μ`, and that `f` is a.e. strongly measurable for the
measure `μ` weighted by `‖h‖ₑ`. Then `f` is integrable for this weighted measure exactly when
`‖f‖ * ‖h‖` is integrable for `μ`. -/
theorem integrable_withDensity_eNorm_iff {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : α → F} {h : α → E}
    (hf : AEStronglyMeasurable f (μ.withDensity fun x ↦ ‖h x‖ₑ))
    (hh : AEMeasurable (fun x ↦ ‖h x‖ₑ) μ) :
    Integrable f (μ.withDensity fun x ↦ ‖h x‖ₑ) ↔ Integrable (fun x ↦ ‖f x‖ * ‖h x‖) μ := by
  rw [← integrable_norm_iff hf,
    integrable_withDensity_iff_integrable_smul₀' hh (ae_of_all _ fun _ ↦ eNorm_lt_top)]
  simp [mul_comm]

/-- If `‖h‖ₑ` is a.e. measurable for `μ`, and `f₁` and `f₂` agree a.e. for the measure `μ` weighted
by `‖h‖ₑ`, then their pairings with `h` through a continuous bilinear map agree a.e. for `μ`. -/
theorem _root_.ContinuousLinearMap.comp₂_ae_eq_of_ae_eq_withDensity_eNorm
    {α 𝕜 E F G : Type*} [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (B : F →L[𝕜] E →L[𝕜] G) {f₁ f₂ : α → F} {h : α → E}
    (hh : AEMeasurable (fun x ↦ ‖h x‖ₑ) μ) (hf : f₁ =ᵐ[μ.withDensity fun x ↦ ‖h x‖ₑ] f₂) :
    (fun x ↦ B (f₁ x) (h x)) =ᵐ[μ] fun x ↦ B (f₂ x) (h x) := by
  rw [Filter.EventuallyEq, ae_withDensity_iff' hh] at hf
  filter_upwards [hf] with x hx
  rcases eq_or_ne (h x) 0 with h0 | h0
  · simp [h0]
  · rw [hx (by simpa using h0)]

/-- If `h` is a.e. strongly measurable for `μ` and `f` is integrable for the measure `μ` weighted by
`‖h‖ₑ`, then the pairing of `f` with `h` through a continuous bilinear map is integrable for `μ`. -/
theorem _root_.ContinuousLinearMap.integrable_comp₂_of_integrable_withDensity_eNorm
    {α 𝕜 E F G : Type*} [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (B : F →L[𝕜] E →L[𝕜] G) {f : α → F} {h : α → E}
    (hh : AEStronglyMeasurable h μ) (hf : Integrable f (μ.withDensity fun x ↦ ‖h x‖ₑ)) :
    Integrable (fun x ↦ B (f x) (h x)) μ := by
  -- `f` need not be a.e. strongly measurable for `μ`, so work with a representative of `f`.
  obtain ⟨g, hg, hfg⟩ := hf.1
  have hgh := (integrable_withDensity_eNorm_iff hg.aestronglyMeasurable hh.eNorm).1 (hf.congr hfg)
  refine ((hgh.const_mul ‖B‖).mono' (B.aestronglyMeasurable_comp₂ hg.aestronglyMeasurable hh)
    (ae_of_all _ fun x ↦ ?_)).congr (B.comp₂_ae_eq_of_ae_eq_withDensity_eNorm hh.eNorm hfg.symm)
  simpa only [mul_assoc] using B.le_opNorm₂ (g x) (h x)

/-- An almost everywhere measurable real variable lies in `L²` if and only if its extended second
moment is finite. -/
theorem _root_.AEMeasurable.memLp_two_iff_lintegral_ofReal_sq_ne_top {Ω : Type*}
    {_ : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    MemLp Y 2 μ ↔ ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂μ ≠ ∞ :=
  (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).trans
    (lintegral_ofReal_ne_top_iff_integrable
      (hY.pow_const 2).aestronglyMeasurable (.of_forall fun ω ↦ sq_nonneg (Y ω))).symm

/-! ### Multiplication by a weight between `L¹` spaces -/

section WithDensitySMul

open scoped NNReal

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {w : α → ℝ≥0}

/-- The image of `u ∈ L¹(w μ)` under `withDensitySMulLI` is `w • u`, almost everywhere. -/
theorem coeFn_withDensitySMulLI (hw : Measurable w)
    (u : Lp E 1 (μ.withDensity fun x ↦ (w x : ℝ≥0∞))) :
    withDensitySMulLI μ hw u =ᵐ[μ] fun x ↦ w x • u x := by
  rw [withDensitySMulLI_apply]
  exact MemLp.coeFn_toLp _

/-- Multiplication by a weight `w`, from `L¹(w μ)` to `L¹(μ)`, commutes with every bounded scalar
action on `E`. Such an action commutes with that of `ℝ`, since `x ↦ c • x` is continuous and
additive. The priority puts this lemma ahead of Mathlib's `withDensitySMulLI_apply`, so that `simp`
moves the scalar out instead of unfolding the map. -/
@[simp high]
theorem withDensitySMulLI_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (hw : Measurable w) (c : 𝕜)
    (u : Lp E 1 (μ.withDensity fun x ↦ (w x : ℝ≥0∞))) :
    withDensitySMulLI μ hw (c • u) = c • withDensitySMulLI μ hw u := by
  ext1
  filter_upwards [(ae_withDensity_iff hw.coe_nnreal_ennreal).1 (Lp.coeFn_smul c u),
    coeFn_withDensitySMulLI hw (c • u), Lp.coeFn_smul c (withDensitySMulLI μ hw u),
    coeFn_withDensitySMulLI hw u] with x h₁ h₂ h₃ h₄
  rw [h₂, h₃, Pi.smul_apply, h₄]
  rcases eq_or_ne (w x) 0 with hx | hx
  · simp [hx]
  · rw [h₁ (ENNReal.coe_ne_zero.2 hx), Pi.smul_apply, NNReal.smul_def, NNReal.smul_def]
    exact (map_real_smul (DistribSMul.toAddMonoidHom E c) (continuous_const_smul c) _ _).symm

/-- Multiplication by a weight `w` vanishing only on a `μ`-null set maps `L¹(w μ)` onto `L¹(μ)`:
the preimage of `f` is `w⁻¹ • f`. -/
theorem withDensitySMulLI_surjective (hw : Measurable w) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) :
    Function.Surjective (withDensitySMulLI μ (E := E) hw) := by
  intro f
  have hμν : μ ≪ μ.withDensity fun x ↦ (w x : ℝ≥0∞) := withDensity_absolutelyContinuous'
    hw.coe_nnreal_ennreal.aemeasurable (hw0.mono fun x hx ↦ ENNReal.coe_ne_zero.2 hx)
  have hcancel : ∀ᵐ x ∂μ, w x • (w x : ℝ)⁻¹ • f x = f x := hw0.mono fun x hx ↦ by
    rw [NNReal.smul_def, smul_inv_smul₀ (NNReal.coe_ne_zero.2 hx)]
  have hu : MemLp (fun x ↦ (w x : ℝ)⁻¹ • f x) 1 (μ.withDensity fun x ↦ (w x : ℝ≥0∞)) :=
    memLp_one_iff_integrable.2 <| (integrable_withDensity_iff_integrable_smul hw).2 <|
      (memLp_one_iff_integrable.1 (Lp.memLp f)).congr (hcancel.mono fun x hx ↦ hx.symm)
  refine ⟨hu.toLp _, Lp.ext ?_⟩
  filter_upwards [coeFn_withDensitySMulLI hw (hu.toLp _), hμν.ae_le hu.coeFn_toLp, hcancel]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- For a weight `w` vanishing only on a `μ`-null set, multiplication by `w` is a linear isometric
equivalence from `L¹(w μ)` onto `L¹(μ)`. It is `withDensitySMulLI`, made linear over every scalar
ring acting boundedly on `E`, so that `coeFn_withDensitySMulLI` computes it after
`coe_withDensitySMulLIE`; its inverse is division by `w`
(`MeasureTheory.coeFn_withDensitySMulLIE_symm`). -/
noncomputable def withDensitySMulLIE (hw : Measurable w) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) :
    Lp E 1 (μ.withDensity fun x ↦ (w x : ℝ≥0∞)) ≃ₗᵢ[𝕜] Lp E 1 μ :=
  LinearIsometryEquiv.ofSurjective
    { toFun := withDensitySMulLI μ hw
      map_add' := map_add _
      map_smul' := withDensitySMulLI_smul hw
      norm_map' := (withDensitySMulLI μ hw).norm_map }
    (withDensitySMulLI_surjective hw hw0)

@[simp]
theorem coe_withDensitySMulLIE (hw : Measurable w) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) :
    ⇑(withDensitySMulLIE 𝕜 hw hw0) = withDensitySMulLI μ (E := E) hw :=
  LinearIsometryEquiv.coe_ofSurjective _ _

/-- The inverse of `withDensitySMulLIE` is division by the weight, almost everywhere. -/
theorem coeFn_withDensitySMulLIE_symm (hw : Measurable w) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0)
    (f : Lp E 1 μ) :
    (withDensitySMulLIE 𝕜 hw hw0).symm f =ᵐ[μ] fun x ↦ (w x : ℝ)⁻¹ • f x := by
  have h := coeFn_withDensitySMulLI hw ((withDensitySMulLIE 𝕜 hw hw0).symm f)
  rw [← coe_withDensitySMulLIE 𝕜 hw hw0, LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [h, hw0] with x hx hx0
  rw [hx, NNReal.smul_def, inv_smul_smul₀ (NNReal.coe_ne_zero.2 hx0)]

end WithDensitySMul

end MeasureTheory

open MeasureTheory

namespace TauCeti

/-- On a finite measure, `Lᵖ` membership of the identity gives integrability of its norm
power, including for seminormed groups and order zero. -/
theorem integrable_norm_rpow_of_memLp_id_ofReal {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] {p : ℝ} (hp : 0 ≤ p) {ν : Measure E} [IsFiniteMeasure ν]
    (hν : MemLp id (ENNReal.ofReal p) ν) : Integrable (fun x : E ↦ ‖x‖ ^ p) ν := by
  -- Apply the normed-target moment lemma to the real-valued norm.
  simpa only [ENNReal.toReal_ofReal hp, id_eq, norm_norm] using
    (hν.of_le_eNorm hν.aestronglyMeasurable.norm (by simp)).integrable_norm_rpow'

/-- For a positive real order `r`, an almost everywhere strongly measurable function into a
seminormed additive group lies in `Lʳ` exactly when the `r`-th power of its norm is integrable. -/
theorem memLp_ofReal_iff_integrable_norm_rpow {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} [SeminormedAddCommGroup F] {r : ℝ} (hr : 0 < r) {g : α → F}
    (hg : AEStronglyMeasurable g μ) :
    MemLp g (ENNReal.ofReal r) μ ↔ Integrable (fun x ↦ ‖g x‖ ^ r) μ := by
  have hn : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal r) μ ↔
      Integrable (fun x ↦ ‖g x‖ ^ r) μ := by
    simpa only [ENNReal.toReal_ofReal hr.le, norm_norm] using
      (integrable_norm_rpow_iff hg.norm (ENNReal.ofReal_pos.mpr hr).ne'
        ENNReal.ofReal_ne_top).symm
  exact ⟨fun h ↦ hn.1 (h.of_le_eNorm hg.norm (by simp)),
    fun h ↦ (hn.2 h).of_le_eNorm hg (by simp)⟩

/-- For a natural number `n`, an almost everywhere strongly measurable function into a seminormed
additive group lies in `Lⁿ` exactly when the `n`-th power of its norm is integrable. For `n = 0` the
function must have norm zero only on a set of finite measure, because `L⁰` bounds the measure of the
support of its norm, while integrability of the constant `1` bounds the measure of the whole
space. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.memLp_natCast_iff_integrable_norm_pow
    {α F : Type*} [MeasurableSpace α] {μ : Measure α} [SeminormedAddCommGroup F] {g : α → F}
    (hg : AEStronglyMeasurable g μ) {n : ℕ} (h0 : n = 0 → μ {x | ‖g x‖ = 0} ≠ ⊤) :
    MemLp g n μ ↔ Integrable (fun x ↦ ‖g x‖ ^ n) μ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [Nat.cast_zero, memLp_zero_iff, hg, true_and, pow_zero, integrable_const_iff,
      one_ne_zero, false_or, isFiniteMeasure_iff]
    refine ⟨fun h ↦ ?_, (measure_mono (Set.subset_univ _)).trans_lt⟩
    refine (measure_mono fun x _ ↦ ?_).trans_lt (measure_union_lt_top h (h0 rfl).lt_top)
    by_cases hx : ‖g x‖ = 0
    · exact Or.inr hx
    · exact Or.inl (by simpa [← ofReal_norm] using (norm_nonneg _).lt_of_ne' hx)
  · simpa only [ENNReal.ofReal_natCast, Real.rpow_natCast] using
      memLp_ofReal_iff_integrable_norm_rpow (Nat.cast_pos.2 hn) hg

/-- Under a σ-finite measure on `ℕ`, the cast count lies in `Lⁿ` exactly when its `n`-th power is
integrable. -/
theorem _root_.MeasureTheory.Measure.memLp_natCast_natCast_iff_integrable_pow (μ : Measure ℕ)
    [SigmaFinite μ] (n : ℕ) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) n μ ↔ Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) μ := by
  simpa only [Real.norm_natCast] using
    AEStronglyMeasurable.memLp_natCast_iff_integrable_norm_pow (μ := μ)
      (g := fun k : ℕ ↦ (k : ℝ)) .of_discrete
      fun _ ↦ by simpa using (measure_singleton_lt_top (μ := μ) (a := 0)).ne

/-- On a finite measure, an almost everywhere strongly measurable function into a seminormed
additive group is integrable when the `r`-th power of its norm is integrable for some `r ≥ 1`. -/
theorem integrable_of_integrable_norm_rpow {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [SeminormedAddCommGroup F] {r : ℝ} (hr : 1 ≤ r)
    {g : α → F} (hg : AEStronglyMeasurable g μ) (h : Integrable (fun x ↦ ‖g x‖ ^ r) μ) :
    Integrable g μ :=
  ((memLp_ofReal_iff_integrable_norm_rpow (zero_lt_one.trans_le hr) hg).2 h).integrable
    (by simpa using hr)

/-- For a positive real order, `Lᵖ` membership of the identity on the real line is
equivalent to integrability of the absolute power. -/
theorem memLp_id_ofReal_iff_integrable_abs_rpow {q : ℝ} (hq : 0 < q) (μ : Measure ℝ) :
    MemLp id (ENNReal.ofReal q) μ ↔ Integrable (fun x : ℝ ↦ |x| ^ q) μ := by
  simpa only [id_eq, Real.norm_eq_abs] using
    memLp_ofReal_iff_integrable_norm_rpow (μ := μ) hq aestronglyMeasurable_id

/-- **Hölder's inequality** for finite products, as an integrability criterion: a finite product
of functions, the `i`th in `L^(p i)`, is integrable when the reciprocal exponents sum to `1`.
This is Mathlib's `MeasureTheory.MemLp.fun_prod`, which gives membership in `Lʳ` with
`r = (∑ i ∈ s, (p i)⁻¹)⁻¹`, specialized to the output exponent `r = 1`. -/
theorem integrable_fun_prod_of_memLp {X ι 𝕜 : Type*} [MeasurableSpace X] [NormedCommRing 𝕜]
    {μ : Measure X} {f : ι → X → 𝕜} {p : ι → ENNReal} {s : Finset ι}
    (hf : ∀ i ∈ s, MemLp (f i) (p i) μ) (hp : ∑ i ∈ s, (p i)⁻¹ = 1) :
    Integrable (fun x ↦ ∏ i ∈ s, f i x) μ := by
  have h := MemLp.fun_prod hf
  rw [hp, inv_one] at h
  exact memLp_one_iff_integrable.1 h

/-- **Hölder's inequality** for finite products, as a bound on an integral: if the `i`th function
lies in `L^(p i)` and the reciprocal exponents sum to `1`, then the integral of the product of the
norms is at most the product of the `L^(p i)` norms. -/
theorem integral_prod_norm_le_prod_eLpNorm {X ι E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : ι → X → E} {p : ι → ENNReal} {s : Finset ι}
    (hf : ∀ i ∈ s, MemLp (f i) (p i) μ) (hp : ∑ i ∈ s, (p i)⁻¹ = 1) :
    ∫ x, ∏ i ∈ s, ‖f i x‖ ∂μ ≤ ∏ i ∈ s, (eLpNorm (f i) (p i) μ).toReal := by
  have hn (i : ι) (hi : i ∈ s) : MemLp (fun x ↦ ‖f i x‖) (p i) μ := (hf i hi).norm
  have hint := integrable_fun_prod_of_memLp hn hp
  -- Hölder's inequality in `eLpNorm` form for the real functions `‖f i‖`, at output exponent `1`.
  have h := eLpNorm_prod_le μ (fun i x ↦ ‖f i x‖) p s
    (fun i hi ↦ (hn i hi).aestronglyMeasurable) (r := 1) (by rw [hp, inv_one])
  rw [Finset.prod_fn, MeasureTheory.Integrable.eLpNorm_one_eq_ofReal_integral_norm hint] at h
  simp_rw [Real.norm_eq_abs, Finset.abs_prod, abs_norm] at h
  rw [← ENNReal.toReal_prod]
  refine (ENNReal.ofReal_le_iff_le_toReal ?_).1 (h.trans_eq ?_)
  · exact ENNReal.prod_ne_top fun i hi ↦ (hf i hi).eLpNorm_ne_top
  · exact Finset.prod_congr rfl fun i hi ↦ eLpNorm_norm _ (hf i hi).aestronglyMeasurable

/-- A product of functions indexed by a nonempty finset `s` is integrable when every factor lies
in `L^(s.card)`, for any measure. -/
theorem integrable_fun_prod_of_memLp_card_of_nonempty {X ι 𝕜 : Type*} [MeasurableSpace X]
    [NormedCommRing 𝕜] {μ : Measure X} {f : ι → X → 𝕜} {s : Finset ι} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, MemLp (f i) s.card μ) :
    Integrable (fun x ↦ ∏ i ∈ s, f i x) μ :=
  memLp_one_iff_integrable.1 <| memLp_fun_prod_of_memLp_mul_card hs fun i hi ↦ by
    simpa only [one_mul] using hf i hi

/-- On a finite measure space, a product of functions indexed by a finset `s` is integrable when
every factor lies in `L^(s.card)`. The finite measure is needed only for the empty product; see
`TauCeti.integrable_fun_prod_of_memLp_card_of_nonempty` for nonempty `s` and any measure. -/
theorem integrable_fun_prod_of_memLp_card {X ι 𝕜 : Type*} [MeasurableSpace X]
    [NormedCommRing 𝕜] {μ : Measure X} [IsFiniteMeasure μ] {f : ι → X → 𝕜} {s : Finset ι}
    (hf : ∀ i ∈ s, MemLp (f i) s.card μ) :
    Integrable (fun x ↦ ∏ i ∈ s, f i x) μ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  exact integrable_fun_prod_of_memLp_card_of_nonempty hs hf

/-- Against a finite measure, every power of an almost everywhere strongly measurable function
into a normed ring that is almost everywhere bounded in norm by `R` is integrable. For `g = id`,
when the identity is almost everywhere strongly measurable (as on `ℝ` with its Borel σ-algebra),
this says that a finite measure concentrated on a ball has finite moments of every order. -/
theorem integrable_pow_of_ae_norm_le {Ω A : Type*} [MeasurableSpace Ω] [NormedRing A]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → A} (hg : AEStronglyMeasurable g μ) {R : ℝ}
    (h : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ R) (n : ℕ) :
    Integrable (fun ω => g ω ^ n) μ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa only [pow_zero] using integrable_const (1 : A)
  refine .of_bound (hg.pow n) (R ^ n) ?_
  filter_upwards [h] with ω hω
  exact (norm_pow_le' (g ω) hn).trans (pow_le_pow_left₀ (norm_nonneg _) hω n)

/-- A finite measure on `ℝ` concentrated on `[-R, R]` has finite moments of every order: every
monomial `x ↦ xⁿ` is integrable. -/
theorem integrable_pow_of_ae_abs_le {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ}
    (hae : ∀ᵐ x ∂μ, |x| ≤ R) (n : ℕ) : Integrable (fun x : ℝ => x ^ n) μ :=
  integrable_pow_of_ae_norm_le (g := fun x : ℝ => x) aestronglyMeasurable_id
    (hae.mono fun x hx => (Real.norm_eq_abs x).trans_le hx) n

/-- A weight fixing a nonzero vector under the integrated field of linear isometries is
integrable if the vector's orbit is almost everywhere strongly measurable. -/
theorem integrable_kernel_of_integral_smul_eq_self {S 𝕜 V : Type*} [RCLike 𝕜]
    [MeasurableSpace S] [NormedAddCommGroup V] [NormedSpace ℝ V] [InnerProductSpace 𝕜 V]
    (A : S → V →ₗᵢ[𝕜] V) {ν : Measure S} {k : S → 𝕜} {v : V} (hv₀ : v ≠ 0)
    (hA : AEStronglyMeasurable (fun x ↦ A x v) ν) (hv : ∫ x, k x • A x v ∂ν = v) :
    Integrable k ν := by
  have hiv := Integrable.of_integral_ne_zero (hv.trans_ne hv₀)
  have hnorm : (‖v‖ : 𝕜) ^ 2 ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀)
  have hk := (hA.inner hiv.aestronglyMeasurable).const_mul (((‖v‖ : 𝕜) ^ 2)⁻¹)
  have hme : AEStronglyMeasurable k ν := hk.congr (.of_forall fun x ↦ by
    simp [inner_smul_right, inner_self_eq_norm_sq_to_K, mul_left_comm, hnorm])
  refine (integrable_norm_iff hme).mp ((integrable_mul_const_iff
    (isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mpr hv₀)) (fun x ↦ ‖k x‖)).mp ?_)
  simpa only [norm_smul, LinearIsometry.norm_map] using hiv.norm

/-- If `T` is additive almost everywhere on integrable functions, then `T` of a finite sum of
integrable functions is almost everywhere the sum of the images. -/
theorem apply_finsetSum_ae_eq_sum_of_ae_additive {X Y E F ι : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [TopologicalSpace E] [ESeminormedAddCommMonoid E] [ContinuousAdd E]
    [AddCancelCommMonoid F] {μ : Measure X} {ν : Measure Y} {T : (X → E) → Y → F}
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[ν] T f + T g)
    {u : ι → X → E} (s : Finset ι) (hu : ∀ i ∈ s, Integrable (u i) μ) :
    T (∑ i ∈ s, u i) =ᵐ[ν] ∑ i ∈ s, T (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : T 0 =ᵐ[ν] 0 := by
      have h := hadd 0 0 (integrable_zero _ _ _) (integrable_zero _ _ _)
      rw [add_zero] at h
      filter_upwards [h] with x hx
      rw [Pi.add_apply] at hx
      exact left_eq_add.1 hx
    simpa using h0
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, Integrable (u j) μ := fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    filter_upwards [hadd _ _ (hu i (Finset.mem_insert_self i s)) (integrable_finsetSum' s hs),
      ih hs] with x h1 h2
    simp only [Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]

end TauCeti
