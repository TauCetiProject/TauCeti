/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm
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
`L²(μ)`, whose domain is the domain `𝒟(ℰ)` of the Dirichlet form.

## Main definitions

* `TauCeti.DiffusionTriple.toL2`: the class in `L²(μ)` of a test function.
* `TauCeti.DiffusionTriple.testGenerator`: the generator `L` on the image of `A₀` in `L²(μ)`.
* `TauCeti.DiffusionTriple.closedDirichletForm`: the closure of the Dirichlet form, a closed
  semibounded form on `L²(μ)`.

## Main statements

* `TauCeti.DiffusionTriple.isSymmetricBoundedBelow_neg_testGenerator`: `-L` is a nonnegative
  symmetric operator on the image of `A₀`.
* `TauCeti.DiffusionTriple.closedDirichletForm_form_toL2`: the closed form extends `ℰ`.
* `TauCeti.DiffusionTriple.isClosed_closedDirichletForm`: it is closed, so `𝒟(ℰ)` with the norm
  `(‖f‖₂² + ℰ(f, f)) ^ (1 / 2)` is a Hilbert space.
* `TauCeti.DiffusionTriple.denseRange_toFormSpace_toL2`: `A₀` is a form core.
* `TauCeti.DiffusionTriple.mem_domain_closedDirichletForm_iff`: `𝒟(ℰ)` consists of the `L²(μ)`
  limits of sequences in `A₀` that are Cauchy for `ℰ`.
* `TauCeti.DiffusionTriple.tendsto_closedDirichletForm_form`: along such sequences, the closed form
  is the limit of `ℰ`.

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

/-- The completion of the classes of test functions for the norm `(‖f‖₂² + ℰ(f, f)) ^ (1 / 2)`. -/
private abbrev FormCompletion (T : DiffusionTriple E) : Type _ :=
  FriedrichsSpace (-T.testGenerator) 0 T.isSymmetricBoundedBelow_neg_testGenerator

/-- A test function as a vector of `FormCompletion`. -/
private def toCompletion : T.A₀ →ₗ[ℝ] FormCompletion T :=
  toFriedrichsSpace T.isSymmetricBoundedBelow_neg_testGenerator ∘ₗ
    (T.toL2.rangeRestrict : T.A₀ →ₗ[ℝ] (-T.testGenerator).domain)

private theorem toCompletion_apply (f : T.A₀) :
    toCompletion f = toFriedrichsSpace T.isSymmetricBoundedBelow_neg_testGenerator
      ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ :=
  (rfl)

private theorem friedrichsInclusion_toCompletion (f : T.A₀) :
    friedrichsInclusion T.isSymmetricBoundedBelow_neg_testGenerator (toCompletion f) = T.toL2 f :=
  friedrichsInclusion_toFriedrichsSpace _ _

private theorem norm_toCompletion_sq (f : T.A₀) :
    ‖toCompletion f‖ ^ 2 = T.dirichletForm f f + ‖T.toL2 f‖ ^ 2 := by
  rw [toCompletion_apply, norm_toFriedrichsSpace_sq, RCLike.re_to_real,
    inner_neg_testGenerator_toL2, sub_zero, one_mul]

private theorem denseRange_toCompletion : DenseRange (toCompletion (T := T)) := by
  refine (denseRange_toFriedrichsSpace T.isSymmetricBoundedBelow_neg_testGenerator).mono ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨f, rfl⟩ := exists_eq_toL2 x
  exact ⟨f, toCompletion_apply f⟩

variable (T) in
/-- The **closed Dirichlet form** of a diffusion triple: the closure in `L²(μ)` of the Dirichlet
form `ℰ(f, g) = ∫ Γ(f, g) dμ` on test functions. Its domain is the domain `𝒟(ℰ)` of the Dirichlet
form, the vectors of `L²(μ)` approximated in `L²(μ)` by sequences of test functions that are Cauchy
for `ℰ` (`TauCeti.DiffusionTriple.mem_domain_closedDirichletForm_iff`), and its values are the
limits of `ℰ` along such sequences (`TauCeti.DiffusionTriple.tendsto_closedDirichletForm_form`). -/
def closedDirichletForm : SemiboundedForm ℝ (Lp ℝ 2 T.μ) :=
  SemiboundedForm.ofModel (friedrichsInclusion T.isSymmetricBoundedBelow_neg_testGenerator)
    (friedrichsInclusion_injective _) (friedrichsForm _) (friedrichsForm_eq_star _)
    ⟨0, mul_norm_sq_le_re_friedrichsForm _⟩

/-- `FormCompletion` identified with the domain of the closed Dirichlet form. -/
private def toDomain : FormCompletion T ≃ₗ[ℝ] T.closedDirichletForm.domain :=
  SemiboundedForm.toOfModel _ _ _ _ _

private theorem coe_toDomain (u : FormCompletion T) :
    (toDomain u : Lp ℝ 2 T.μ) = friedrichsInclusion T.isSymmetricBoundedBelow_neg_testGenerator u :=
  SemiboundedForm.coe_toOfModel _ _ _ _ _ u

private theorem form_toDomain (u v : FormCompletion T) :
    T.closedDirichletForm.form (toDomain u) (toDomain v) =
      friedrichsForm T.isSymmetricBoundedBelow_neg_testGenerator u v :=
  SemiboundedForm.ofModel_form_toOfModel _ _ _ _ _ u v

/-- The class of a test function lies in the domain `𝒟(ℰ)` of the closed Dirichlet form. -/
theorem toL2_mem_domain_closedDirichletForm (f : T.A₀) :
    T.toL2 f ∈ T.closedDirichletForm.domain := by
  simpa [coe_toDomain, friedrichsInclusion_toCompletion] using (toDomain (toCompletion f)).property

private theorem toDomain_toCompletion (f : T.A₀) :
    toDomain (toCompletion f) = ⟨T.toL2 f, toL2_mem_domain_closedDirichletForm f⟩ :=
  Subtype.ext ((coe_toDomain _).trans (friedrichsInclusion_toCompletion f))

/-- The closed Dirichlet form extends the Dirichlet form on test functions. -/
@[simp]
theorem closedDirichletForm_form_toL2 (f g : T.A₀) :
    T.closedDirichletForm.form ⟨T.toL2 f, toL2_mem_domain_closedDirichletForm f⟩
      ⟨T.toL2 g, toL2_mem_domain_closedDirichletForm g⟩ = T.dirichletForm f g := by
  rw [← toDomain_toCompletion, ← toDomain_toCompletion, form_toDomain, toCompletion_apply,
    friedrichsForm_toFriedrichsSpace_left, friedrichsInclusion_toCompletion]
  exact inner_neg_testGenerator_toL2 f g

/-- The closed Dirichlet form is nonnegative. -/
theorem isLowerBound_closedDirichletForm : T.closedDirichletForm.IsLowerBound 0 :=
  SemiboundedForm.isLowerBound_ofModel _ _ _ _ _ (mul_norm_sq_le_re_friedrichsForm _)

/-- The closed Dirichlet form is nonnegative: `0 ≤ ℰ(u, u)` for `u ∈ 𝒟(ℰ)`. -/
theorem closedDirichletForm_form_self_nonneg (u : T.closedDirichletForm.domain) :
    0 ≤ T.closedDirichletForm.form u u := by
  simpa using T.closedDirichletForm.isLowerBound_iff.1 isLowerBound_closedDirichletForm u

/-- Every positive shift is admissible for the closed Dirichlet form. -/
theorem isAdmissibleShift_closedDirichletForm {α : ℝ} (hα : 0 < α) :
    T.closedDirichletForm.IsAdmissibleShift α :=
  T.closedDirichletForm.isAdmissibleShift_iff.2
    ⟨0, isLowerBound_closedDirichletForm, by simpa using hα⟩

/-- The domain `𝒟(ℰ)` of the closed Dirichlet form is dense in `L²(μ)`. -/
theorem dense_domain_closedDirichletForm :
    Dense (T.closedDirichletForm.domain : Set (Lp ℝ 2 T.μ)) :=
  SemiboundedForm.dense_ofModel_domain _ _ _ _ _
    (denseRange_friedrichsInclusion _ dense_domain_testGenerator)

/-- **The Dirichlet form is closable, and its closure is closed**: `𝒟(ℰ)` is complete for the
form norm `(ℰ(u, u) + α ‖u‖₂²) ^ (1 / 2)` of every admissible shift `α`. -/
theorem isClosed_closedDirichletForm : T.closedDirichletForm.IsClosed :=
  SemiboundedForm.isClosed_ofModel _ _ _ _ _ one_pos (one_mul_norm_sq_le_re_friedrichsForm_add _)

/-- `𝒟(ℰ)` with the norm `(ℰ(u, u) + α ‖u‖₂²) ^ (1 / 2)` of an admissible shift `α`, for instance
`α = 1`, is a Hilbert space. -/
instance {α : ℝ} (hα : T.closedDirichletForm.IsAdmissibleShift α) :
    CompleteSpace (T.closedDirichletForm.FormSpace α hα) :=
  (T.closedDirichletForm.isClosed_iff_completeSpace hα).1 isClosed_closedDirichletForm

/-- `FormCompletion` is isometric to the form space of the shift `1`. -/
private theorem norm_toFormSpace_toDomain (u : FormCompletion T) :
    ‖T.closedDirichletForm.toFormSpace (isAdmissibleShift_closedDirichletForm one_pos)
      (toDomain u)‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), SemiboundedForm.norm_toFormSpace_sq,
    form_toDomain, coe_toDomain, re_friedrichsForm_self]
  ring

/-- **`A₀` is a form core**: the classes of test functions are dense in `𝒟(ℰ)` for the form norm
of every admissible shift. -/
theorem denseRange_toFormSpace_toL2 {α : ℝ} (hα : T.closedDirichletForm.IsAdmissibleShift α) :
    DenseRange fun f : T.A₀ ↦
      T.closedDirichletForm.toFormSpace hα ⟨T.toL2 f, toL2_mem_domain_closedDirichletForm f⟩ := by
  have h₁ := isAdmissibleShift_closedDirichletForm (T := T) one_pos
  let Φ : FormCompletion T →ₗ[ℝ] T.closedDirichletForm.FormSpace α hα :=
    (T.closedDirichletForm.formSpaceEquiv h₁ hα).toLinearEquiv.toLinearMap ∘ₗ
      (T.closedDirichletForm.toFormSpace h₁).toLinearMap ∘ₗ toDomain.toLinearMap
  have hΦ : Continuous Φ :=
    (T.closedDirichletForm.formSpaceEquiv h₁ hα).continuous.comp <|
      AddMonoidHomClass.continuous_of_bound
        ((T.closedDirichletForm.toFormSpace h₁).toLinearMap ∘ₗ toDomain.toLinearMap) 1
        fun u ↦ by simp [norm_toFormSpace_toDomain]
  have hsurj : Function.Surjective Φ :=
    (T.closedDirichletForm.formSpaceEquiv h₁ hα).surjective.comp
      ((T.closedDirichletForm.toFormSpace h₁).surjective.comp toDomain.surjective)
  convert hsurj.denseRange.comp denseRange_toCompletion hΦ using 1
  ext f
  simp [Φ, toDomain_toCompletion]

/-- The form norm of a difference of test functions splits into its `ℰ` part and its `L²` part. -/
private theorem dist_toCompletion_sq (f g : T.A₀) :
    dist (toCompletion f) (toCompletion g) ^ 2 =
      T.dirichletForm (f - g) (f - g) + dist (T.toL2 f) (T.toL2 g) ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← _root_.map_sub, ← _root_.map_sub, norm_toCompletion_sq]

/-- A sequence of test functions converging in `L²(μ)` to `u` and Cauchy for `ℰ` converges in
`FormCompletion` to a vector over `u`. -/
private theorem exists_tendsto_toCompletion {f : ℕ → T.A₀} {u : Lp ℝ 2 T.μ}
    (hfu : Tendsto (fun n ↦ T.toL2 (f n)) atTop (𝓝 u))
    (hf : Tendsto (fun p : ℕ × ℕ ↦ T.dirichletForm (f p.1 - f p.2) (f p.1 - f p.2)) atTop (𝓝 0)) :
    ∃ w : FormCompletion T, friedrichsInclusion T.isSymmetricBoundedBelow_neg_testGenerator w = u ∧
      Tendsto (fun n ↦ toCompletion (f n)) atTop (𝓝 w) := by
  have hd := (hf.add ((cauchySeq_iff_tendsto_dist_atTop_0.1 hfu.cauchySeq).pow 2)).sqrt
  simp only [← dist_toCompletion_sq, Real.sqrt_sq dist_nonneg, zero_pow two_ne_zero, add_zero,
    Real.sqrt_zero] at hd
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    ((cauchySeq_iff_tendsto_dist_atTop_0 (u := fun n ↦ toCompletion (f n))).2 hd)
  refine ⟨w, tendsto_nhds_unique
    (((friedrichsInclusion _).continuous.tendsto w).comp hw) ?_, hw⟩
  simpa only [Function.comp_def, friedrichsInclusion_toCompletion] using hfu

/-- **The domain of the closed Dirichlet form.** A vector `u` of `L²(μ)` lies in `𝒟(ℰ)` exactly
when it is the `L²(μ)` limit of a sequence of test functions `fₙ` that is Cauchy for `ℰ`:
`ℰ(fₙ - fₘ, fₙ - fₘ) → 0` as `n, m → ∞`. -/
theorem mem_domain_closedDirichletForm_iff {u : Lp ℝ 2 T.μ} :
    u ∈ T.closedDirichletForm.domain ↔
      ∃ f : ℕ → T.A₀, Tendsto (fun n ↦ T.toL2 (f n)) atTop (𝓝 u) ∧
        Tendsto (fun p : ℕ × ℕ ↦ T.dirichletForm (f p.1 - f p.2) (f p.1 - f p.2)) atTop (𝓝 0) := by
  constructor
  · intro hu
    obtain ⟨w, hw⟩ := toDomain.surjective (⟨u, hu⟩ : T.closedDirichletForm.domain)
    obtain rfl : friedrichsInclusion T.isSymmetricBoundedBelow_neg_testGenerator w = u := by
      rw [← coe_toDomain, hw]
    obtain ⟨x, hx, hxw⟩ := mem_closure_iff_seq_limit.1 (denseRange_toCompletion w)
    choose f hf using hx
    have hxw' : Tendsto (fun n ↦ toCompletion (f n)) atTop (𝓝 w) := by
      simpa only [hf] using hxw
    refine ⟨f, ?_, ?_⟩
    · simpa only [Function.comp_def, friedrichsInclusion_toCompletion] using
        ((friedrichsInclusion _).continuous.tendsto w).comp hxw'
    · have hd := (cauchySeq_iff_tendsto_dist_atTop_0.1 hxw'.cauchySeq).pow 2
      rw [zero_pow two_ne_zero] at hd
      refine squeeze_zero (fun p ↦ T.isNonneg_dirichletForm.nonneg _) (fun p ↦ ?_) hd
      rw [dist_toCompletion_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · rintro ⟨f, hfu, hf⟩
    obtain ⟨w, rfl, -⟩ := exists_tendsto_toCompletion hfu hf
    rw [← coe_toDomain]
    exact (toDomain w).property

/-- **The values of the closed Dirichlet form.** If test functions `fₙ` and `gₙ` converge in
`L²(μ)` to `u` and `v` and are Cauchy for `ℰ`, then `ℰ(fₙ, gₙ) → ℰ(u, v)`. -/
theorem tendsto_closedDirichletForm_form {f g : ℕ → T.A₀} {u v : T.closedDirichletForm.domain}
    (hfu : Tendsto (fun n ↦ T.toL2 (f n)) atTop (𝓝 u))
    (hf : Tendsto (fun p : ℕ × ℕ ↦ T.dirichletForm (f p.1 - f p.2) (f p.1 - f p.2)) atTop (𝓝 0))
    (hgv : Tendsto (fun n ↦ T.toL2 (g n)) atTop (𝓝 v))
    (hg : Tendsto (fun p : ℕ × ℕ ↦ T.dirichletForm (g p.1 - g p.2) (g p.1 - g p.2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ T.dirichletForm (f n) (g n)) atTop
      (𝓝 (T.closedDirichletForm.form u v)) := by
  obtain ⟨wf, hwf, hf'⟩ := exists_tendsto_toCompletion hfu hf
  obtain ⟨wg, hwg, hg'⟩ := exists_tendsto_toCompletion hgv hg
  obtain rfl : toDomain wf = u := Subtype.ext ((coe_toDomain wf).trans hwf)
  obtain rfl : toDomain wg = v := Subtype.ext ((coe_toDomain wg).trans hwg)
  have hB : Continuous fun p : FormCompletion T × FormCompletion T ↦
      friedrichsForm T.isSymmetricBoundedBelow_neg_testGenerator p.1 p.2 :=
    ((friedrichsForm _).continuous.comp continuous_fst).clm_apply continuous_snd
  rw [form_toDomain]
  refine ((hB.tendsto (wf, wg)).comp (hf'.prodMk_nhds hg')).congr fun n ↦ ?_
  rw [Function.comp_apply, ← closedDirichletForm_form_toL2, ← toDomain_toCompletion,
    ← toDomain_toCompletion, form_toDomain]

end TauCeti.DiffusionTriple
