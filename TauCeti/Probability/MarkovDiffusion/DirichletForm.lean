/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.SemiboundedForm
public import TauCeti.Probability.MarkovDiffusion.DiffusionTriple
import TauCeti.MeasureTheory.Function.L2Space

/-!
# The closed Dirichlet form of a diffusion triple

Let `(E, μ, Γ)` be a diffusion triple with test algebra `A₀` and generator `L`. The Dirichlet form
`ℰ(f, g) = ∫ Γ(f, g) dμ = -∫ f Lg dμ` (`TauCeti.DiffusionTriple.dirichletForm`) is defined on `A₀`.
This file closes it in `L²(μ)`.

Sending a test function to its class in `L²(μ)` (`TauCeti.DiffusionTriple.toL2`) has dense
range. Since `L f` only depends on the almost everywhere class of `f ∈ A₀`, the generator
descends to a densely defined operator `TauCeti.DiffusionTriple.testGenerator` on `L²(μ)` with
domain the image of `A₀`. By integration by parts, `-L` is symmetric and nonnegative there, with
`⟪-L f, g⟫ = ℰ(f, g)`. So the form `ℰ` is closable: its completion for the norm
`(‖f‖₂² + ℰ(f, f)) ^ (1 / 2)` injects into `L²(μ)` (`LinearPMap.friedrichsInclusion_injective`).
The closure is the closed semibounded form `TauCeti.DiffusionTriple.closedDirichletForm` on
`L²(μ)`, whose domain is the domain `𝒟(ℰ)` of the Dirichlet form. It is the closure
`LinearPMap.friedrichsClosedForm` of the form of the symmetric operator `-L`, so its properties
below specialize the general ones of closures of forms of symmetric operators bounded below.

## Main definitions

* `TauCeti.DiffusionTriple.toL2`: the class in `L²(μ)` of a test function.
* `TauCeti.DiffusionTriple.testGenerator`: the generator `L` on the image of `A₀` in `L²(μ)`.
* `TauCeti.DiffusionTriple.closedDirichletForm`: the closure of the Dirichlet form, a closed
  semibounded form on `L²(μ)`.

## Main statements

* `TauCeti.DiffusionTriple.inner_testGenerator_toL2`: pairing with the generator integrates
  against `L f`.
* `TauCeti.DiffusionTriple.isSymmetricBoundedBelow_neg_testGenerator`: `-L` is a nonnegative
  symmetric operator on the image of `A₀`.
* `TauCeti.DiffusionTriple.closedDirichletForm_form_toL2`: the closed form extends `ℰ`.
* `TauCeti.DiffusionTriple.isClosed_closedDirichletForm`: it is closed, so `𝒟(ℰ)` with the norm
  `(‖f‖₂² + ℰ(f, f)) ^ (1 / 2)` is a Hilbert space.
* `TauCeti.DiffusionTriple.denseRange_toFormSpace_toL2`: `A₀` is a form core.
* `TauCeti.DiffusionTriple.mem_domain_closedDirichletForm_iff`: `𝒟(ℰ)` consists of the `L²(μ)`
  limits of sequences in `A₀` that are Cauchy for `ℰ`.
* `TauCeti.DiffusionTriple.tendsto_dirichletForm_closedDirichletForm_form`: along such sequences,
  the closed form is the limit of `ℰ`.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: Definition 3.1.8 and §3.1.4.
* M. Fukushima, Y. Oshima and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd ed., de Gruyter, 2011: §1.1 (closable forms).
-/

public section

noncomputable section

open MeasureTheory Filter LinearPMap
open scoped ENNReal Topology InnerProductSpace

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E}

/-! ### Test functions in `L²(μ)` -/

variable (T) in
/-- The class in `L²(μ)` of a test function. -/
def toL2 : T.A₀ →ₗ[ℝ] Lp ℝ 2 T.μ where
  toFun f := (memLp_two_of_mem f.property).toLp f
  map_add' f g := MemLp.toLp_add (memLp_two_of_mem f.property) (memLp_two_of_mem g.property)
  map_smul' c f := MemLp.toLp_const_smul c (memLp_two_of_mem f.property)

/-- `TauCeti.DiffusionTriple.toL2 f` is the class of `f` given by `MemLp.toLp`. -/
theorem toL2_apply (f : T.A₀) : T.toL2 f = (memLp_two_of_mem f.property).toLp f :=
  (rfl)

/-- The class of a test function is almost everywhere equal to it. -/
theorem coeFn_toL2 (f : T.A₀) : T.toL2 f =ᵐ[T.μ] f :=
  (memLp_two_of_mem f.property).coeFn_toLp

/-- The `L²(μ)` inner product with the class of a test function `g` is integration against `g`. -/
theorem inner_toL2_right (u : Lp ℝ 2 T.μ) (g : T.A₀) :
    ⟪u, T.toL2 g⟫_ℝ = ∫ x, u x * (g : E → ℝ) x ∂T.μ := by
  rw [toL2_apply, L2.inner_toLp]
  simp [mul_comm]

/-- The classes of test functions are dense in `L²(μ)`. -/
theorem denseRange_toL2 : DenseRange T.toL2 := by
  refine Metric.denseRange_iff.2 fun u r hr ↦ ?_
  obtain ⟨f, hf, hfu⟩ := T.exists_mem_eLpNorm_sub_le 2 one_le_two ENNReal.ofNat_ne_top u
    (Lp.memLp u) (ENNReal.ofReal (r / 2)) (by simp [half_pos hr])
  refine ⟨⟨f, hf⟩, ?_⟩
  rw [Lp.dist_def, eLpNorm_congr_ae (EventuallyEq.rfl.sub (coeFn_toL2 ⟨f, hf⟩))]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hr).le hfu).trans_lt (half_lt_self hr)

/-! ### The generator on test functions -/

variable (T) in
/-- The class in `L²(μ)` of `L f`, for a test function `f`. -/
private def generatorToL2 : T.A₀ →ₗ[ℝ] Lp ℝ 2 T.μ where
  toFun f := (memLp_two_of_mem (T.L_mem f f.property)).toLp (T.L f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (L_add f.property g.property)
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (L_smul c f.property)

private theorem ker_toL2_le : LinearMap.ker T.toL2 ≤ LinearMap.ker (generatorToL2 T) := by
  intro f hf
  rw [LinearMap.mem_ker, Lp.eq_zero_iff_ae_eq_zero] at hf ⊢
  have hf0 : (f : E → ℝ) =ᵐ[T.μ] 0 := (coeFn_toL2 f).symm.trans hf
  exact (memLp_two_of_mem (T.L_mem f f.property)).coeFn_toLp.trans
    ((L_congr_ae f.property (zero_mem _) hf0).trans L_zero)

variable (T) in
/-- The generator `L` as a densely defined operator on `L²(μ)`, with domain the classes of test
functions. It is well defined because `L f` depends only on the almost everywhere class of `f`
(`TauCeti.DiffusionTriple.L_congr_ae`). -/
def testGenerator : Lp ℝ 2 T.μ →ₗ.[ℝ] Lp ℝ 2 T.μ where
  domain := LinearMap.range T.toL2
  toFun := (LinearMap.ker T.toL2).liftQ (generatorToL2 T) ker_toL2_le ∘ₗ
    T.toL2.quotKerEquivRange.symm.toLinearMap

/-- The domain of `TauCeti.DiffusionTriple.testGenerator` is the image of `A₀` in `L²(μ)`. -/
theorem domain_testGenerator : T.testGenerator.domain = LinearMap.range T.toL2 :=
  (rfl)

/-- The class of a test function lies in the domain of the generator on test functions. -/
theorem toL2_mem_domain_testGenerator (f : T.A₀) : T.toL2 f ∈ T.testGenerator.domain :=
  LinearMap.mem_range_self _ f

/-- Every vector of the domain of `T.testGenerator` is the class of a test function. -/
theorem exists_eq_toL2 (x : T.testGenerator.domain) :
    ∃ f : T.A₀, x = ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ := by
  obtain ⟨f, hf⟩ := x.property
  exact ⟨f, Subtype.ext hf.symm⟩

/-- The generator on the class of a test function `f` is the class of `L f`. -/
@[simp]
theorem testGenerator_toL2 (f : T.A₀) :
    T.testGenerator ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ =
      (memLp_two_of_mem (T.L_mem f f.property)).toLp (T.L f) := by
  have h := LinearMap.quotKerEquivRange_symm_apply_image T.toL2 f (LinearMap.mem_range_self _ f)
  simp only [testGenerator, LinearPMap.mk_apply, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, Function.comp_apply]
  exact (congrArg _ h).trans (Submodule.liftQ_apply _ _ _)

/-- Pairing with the test generator in L² is integration against the original function `L f`. -/
theorem inner_testGenerator_toL2 (u : Lp ℝ 2 T.μ) (f : T.A₀) :
    ⟪u, T.testGenerator ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩⟫_ℝ =
      ∫ x, u x * T.L f x ∂T.μ := by
  rw [testGenerator_toL2]
  simpa only [toL2_apply] using
    inner_toL2_right (T := T) u ⟨T.L f, T.L_mem f f.property⟩

/-- The domain of the generator on test functions is dense in `L²(μ)`. -/
theorem dense_domain_testGenerator : Dense (T.testGenerator.domain : Set (Lp ℝ 2 T.μ)) := by
  rw [domain_testGenerator, LinearMap.coe_range]
  exact denseRange_toL2

/-- Integration by parts in `L²(μ)`: `⟪-L f, g⟫ = ℰ(f, g)` for test functions `f` and `g`. -/
theorem inner_neg_testGenerator_toL2 (f g : T.A₀) :
    ⟪(-T.testGenerator) ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩, T.toL2 g⟫_ℝ =
      T.dirichletForm f g := by
  rw [LinearPMap.neg_apply, inner_neg_left, testGenerator_toL2, inner_toL2_right,
    dirichletForm_apply, neg_eq_iff_eq_neg, ← T.integral_mul_L f f.property g g.property]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_of_mem (T.L_mem f f.property)).coeFn_toLp] with x hx
  rw [hx, mul_comm]

variable (T) in
/-- `-L` is a nonnegative symmetric operator on the classes of test functions. -/
theorem isSymmetricBoundedBelow_neg_testGenerator :
    (-T.testGenerator).IsSymmetricBoundedBelow 0 where
  isFormalAdjoint := by
    intro x y
    obtain ⟨f, rfl⟩ := exists_eq_toL2 x
    obtain ⟨g, rfl⟩ := exists_eq_toL2 y
    have h := inner_neg_testGenerator_toL2 g f
    rw [real_inner_comm] at h
    exact (inner_neg_testGenerator_toL2 f g).trans ((T.isSymm_dirichletForm.eq f g).trans h.symm)
  mul_norm_sq_le_re_inner := by
    intro x
    obtain ⟨f, rfl⟩ := exists_eq_toL2 x
    rw [zero_mul, RCLike.re_to_real, inner_neg_testGenerator_toL2]
    exact T.isNonneg_dirichletForm.nonneg f

/-! ### The closed Dirichlet form -/

variable (T) in
/-- The **closed Dirichlet form** of a diffusion triple: the closure in `L²(μ)` of the Dirichlet
form `ℰ(f, g) = ∫ Γ(f, g) dμ` on test functions, that is the closure
`LinearPMap.friedrichsClosedForm` of the form of `-L`. Its domain is the domain `𝒟(ℰ)` of the
Dirichlet form, the vectors of `L²(μ)` approximated in `L²(μ)` by sequences of test functions that
are Cauchy for `ℰ` (`TauCeti.DiffusionTriple.mem_domain_closedDirichletForm_iff`), and its values
are the limits of `ℰ` along such sequences
(`TauCeti.DiffusionTriple.tendsto_dirichletForm_closedDirichletForm_form`). -/
def closedDirichletForm : SemiboundedForm ℝ (Lp ℝ 2 T.μ) :=
  friedrichsClosedForm T.isSymmetricBoundedBelow_neg_testGenerator

variable (T) in
/-- The closed Dirichlet form is the closure `LinearPMap.friedrichsClosedForm` of the form of
`-L`. -/
theorem closedDirichletForm_def :
    T.closedDirichletForm = friedrichsClosedForm T.isSymmetricBoundedBelow_neg_testGenerator :=
  (rfl)

/-- The class of a test function lies in the domain `𝒟(ℰ)` of the closed Dirichlet form. -/
theorem toL2_mem_domain_closedDirichletForm (f : T.A₀) :
    T.toL2 f ∈ T.closedDirichletForm.domain :=
  coe_mem_domain_friedrichsClosedForm T.isSymmetricBoundedBelow_neg_testGenerator
    ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩

/-- The closed Dirichlet form extends the Dirichlet form on test functions. -/
@[simp]
theorem closedDirichletForm_form_toL2 (f g : T.A₀) :
    T.closedDirichletForm.form ⟨T.toL2 f, toL2_mem_domain_closedDirichletForm f⟩
      ⟨T.toL2 g, toL2_mem_domain_closedDirichletForm g⟩ = T.dirichletForm f g :=
  (friedrichsClosedForm_form_coe T.isSymmetricBoundedBelow_neg_testGenerator
    ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ ⟨T.toL2 g, toL2_mem_domain_testGenerator g⟩).trans
    (inner_neg_testGenerator_toL2 f g)

/-- The closed Dirichlet form is nonnegative. -/
theorem isLowerBound_closedDirichletForm : T.closedDirichletForm.IsLowerBound 0 :=
  isLowerBound_friedrichsClosedForm _

/-- The closed Dirichlet form is nonnegative: `0 ≤ ℰ(u, u)` for `u ∈ 𝒟(ℰ)`. -/
theorem closedDirichletForm_form_self_nonneg (u : T.closedDirichletForm.domain) :
    0 ≤ T.closedDirichletForm.form u u := by
  simpa using T.closedDirichletForm.isLowerBound_iff.1 isLowerBound_closedDirichletForm u

/-- Every positive shift is admissible for the closed Dirichlet form. -/
theorem isAdmissibleShift_closedDirichletForm {α : ℝ} (hα : 0 < α) :
    T.closedDirichletForm.IsAdmissibleShift α :=
  isAdmissibleShift_friedrichsClosedForm _ (by simpa using hα)

/-- The domain `𝒟(ℰ)` of the closed Dirichlet form is dense in `L²(μ)`. -/
theorem dense_domain_closedDirichletForm :
    Dense (T.closedDirichletForm.domain : Set (Lp ℝ 2 T.μ)) :=
  dense_domain_friedrichsClosedForm _ dense_domain_testGenerator

/-- **The Dirichlet form is closable, and its closure is closed**: `𝒟(ℰ)` is complete for the
form norm `(ℰ(u, u) + α ‖u‖₂²) ^ (1 / 2)` of every admissible shift `α`. -/
theorem isClosed_closedDirichletForm : T.closedDirichletForm.IsClosed :=
  isClosed_friedrichsClosedForm _

/-- `𝒟(ℰ)` with the norm `(ℰ(u, u) + α ‖u‖₂²) ^ (1 / 2)` of an admissible shift `α`, for instance
`α = 1`, is a Hilbert space. -/
instance {α : ℝ} (hα : T.closedDirichletForm.IsAdmissibleShift α) :
    CompleteSpace (T.closedDirichletForm.FormSpace α hα) :=
  (T.closedDirichletForm.isClosed_iff_completeSpace hα).1 isClosed_closedDirichletForm

/-- **`A₀` is a form core**: the classes of test functions are dense in `𝒟(ℰ)` for the form norm
of every admissible shift. -/
theorem denseRange_toFormSpace_toL2 {α : ℝ} (hα : T.closedDirichletForm.IsAdmissibleShift α) :
    DenseRange fun f : T.A₀ ↦
      T.closedDirichletForm.toFormSpace hα ⟨T.toL2 f, toL2_mem_domain_closedDirichletForm f⟩ := by
  have hα' :
      (friedrichsClosedForm T.isSymmetricBoundedBelow_neg_testGenerator).IsAdmissibleShift α :=
    closedDirichletForm_def T ▸ hα
  refine ((isFormCore_domain T.isSymmetricBoundedBelow_neg_testGenerator).dense_toFormSpace
    hα').mono ?_
  rintro _ ⟨x, -, rfl⟩
  obtain ⟨f, rfl⟩ := exists_eq_toL2 x
  exact ⟨f, rfl⟩

/-- The Cauchy defect of `-L` on a difference of classes of test functions is `ℰ(f - g, f - g)`. -/
private theorem re_inner_neg_testGenerator_sub (f g : T.A₀) :
    RCLike.re ⟪(-T.testGenerator) (⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ -
        ⟨T.toL2 g, toL2_mem_domain_testGenerator g⟩),
      ((⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ - ⟨T.toL2 g, toL2_mem_domain_testGenerator g⟩ :
        (-T.testGenerator).domain) : Lp ℝ 2 T.μ)⟫_ℝ -
      0 * ‖((⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ -
        ⟨T.toL2 g, toL2_mem_domain_testGenerator g⟩ : (-T.testGenerator).domain) :
          Lp ℝ 2 T.μ)‖ ^ 2 =
      T.dirichletForm (f - g) (f - g) := by
  have h : (⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ -
      ⟨T.toL2 g, toL2_mem_domain_testGenerator g⟩ : (-T.testGenerator).domain) =
      ⟨T.toL2 (f - g), toL2_mem_domain_testGenerator (f - g)⟩ :=
    Subtype.ext (_root_.map_sub T.toL2 f g).symm
  rw [h, zero_mul, sub_zero, RCLike.re_to_real, inner_neg_testGenerator_toL2]

/-- **The domain of the closed Dirichlet form.** A vector `u` of `L²(μ)` lies in `𝒟(ℰ)` exactly
when it is the `L²(μ)` limit of a sequence of test functions `fₙ` that is Cauchy for `ℰ`:
`ℰ(fₙ - fₘ, fₙ - fₘ) → 0` as `n, m → ∞`. -/
theorem mem_domain_closedDirichletForm_iff {u : Lp ℝ 2 T.μ} :
    u ∈ T.closedDirichletForm.domain ↔
      ∃ f : ℕ → T.A₀, Tendsto (fun n ↦ T.toL2 (f n)) atTop (𝓝 u) ∧
        Tendsto (fun p : ℕ × ℕ ↦ T.dirichletForm (f p.1 - f p.2) (f p.1 - f p.2)) atTop (𝓝 0) := by
  refine (mem_domain_friedrichsClosedForm_iff _).trans ⟨?_, ?_⟩
  · rintro ⟨s, hsu, hs⟩
    choose f hf using fun n ↦ exists_eq_toL2 (s n)
    refine ⟨f, ?_, ?_⟩
    · simpa only [hf] using hsu
    · simpa only [hf, re_inner_neg_testGenerator_sub] using hs
  · rintro ⟨f, hfu, hf⟩
    exact ⟨fun n ↦ ⟨T.toL2 (f n), toL2_mem_domain_testGenerator (f n)⟩, hfu,
      by simpa only [re_inner_neg_testGenerator_sub] using hf⟩

/-- **The values of the closed Dirichlet form.** If test functions `fₙ` and `gₙ` converge in
`L²(μ)` to `u` and `v` and are Cauchy for `ℰ`, then `ℰ(fₙ, gₙ) → ℰ(u, v)`. -/
theorem tendsto_dirichletForm_closedDirichletForm_form {f g : ℕ → T.A₀}
    {u v : T.closedDirichletForm.domain}
    (hfu : Tendsto (fun n ↦ T.toL2 (f n)) atTop (𝓝 u))
    (hf : Tendsto (fun p : ℕ × ℕ ↦ T.dirichletForm (f p.1 - f p.2) (f p.1 - f p.2)) atTop (𝓝 0))
    (hgv : Tendsto (fun n ↦ T.toL2 (g n)) atTop (𝓝 v))
    (hg : Tendsto (fun p : ℕ × ℕ ↦ T.dirichletForm (g p.1 - g p.2) (g p.1 - g p.2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ T.dirichletForm (f n) (g n)) atTop
      (𝓝 (T.closedDirichletForm.form u v)) :=
  (tendsto_inner_friedrichsClosedForm_form T.isSymmetricBoundedBelow_neg_testGenerator
    (s := fun n ↦ ⟨T.toL2 (f n), toL2_mem_domain_testGenerator (f n)⟩)
    (t := fun n ↦ ⟨T.toL2 (g n), toL2_mem_domain_testGenerator (g n)⟩) (x := u) (y := v) hfu
    (by simpa only [re_inner_neg_testGenerator_sub] using hf) hgv
    (by simpa only [re_inner_neg_testGenerator_sub] using hg)).congr
    fun n ↦ inner_neg_testGenerator_toL2 (f n) (g n)

end TauCeti.DiffusionTriple
