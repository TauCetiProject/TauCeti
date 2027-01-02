/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Series
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# The series of translates of automorphic forms

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, `G(s)` its
adelic unitary group and `G_f` the finite adelic unitary group. For a set `A` of finite places and
coefficients `c` on `G_f`, the series
`rallisSeries c A y g = ∑_{q ∈ G_f/K_A} c(r(q)) y(g (1, r(q)))` sums right translates of a function
`y` on `G(s)` over the representatives `r(q)`, supported on `A ∪ conj A`, of the cosets of the
level `K_A`. Assume that `∑_q |c(r(q))|` converges.

For bounded measurable `y` the series can be integrated term by term against an integrable
function. So it commutes with right convolution over the real points, and its Petersson product with
an integrable function is computed term by term.

Let moreover `c` be invariant on both sides under `K₀ ∩ G_f^A`, the integral elements supported on
`A ∪ conj A`, as is the vacuum coefficient `(b(det g) Δ(g)^m)⁻¹` when `b ∘ det` is unramified on
`A`. Then the series maps bounded automorphic functions fixed by `K₀ ∩ G_f^A` to bounded automorphic
functions, and it keeps forms of type `e` and level `J` for every `J` between `K₀ ∩ G_f^A` and
`K_A`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.hasSum_integral_mul_rallisSeries`: termwise integration.
* `TauCeti.finiteAdelicUnitaryGroup.infiniteConv_rallisSeries`: the series commutes with right
  convolution over the real points.
* `TauCeti.finiteAdelicUnitaryGroup.hasSum_petersson_rallisSeries`: the Petersson product with a
  translate of the series, term by term, with the variant
  `TauCeti.finiteAdelicUnitaryGroup.hasSum_petersson_rallisSeries_of_borel_measurable` for Borel
  functions.
* `TauCeti.FramedHermitianSpace.exists_mem_formsOfTypeOfLevel_eq_rallisSeries`: the series of a
  form of type `e` and level `J` is a form of type `e` and level `J`.
* `TauCeti.FramedHermitianSpace.rallisSeriesEnd`: the resulting linear endomorphism on the forms
  of type `e` and level `J`, with `coe_rallisSeriesEnd_apply`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6,
`src/Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean`, declarations
`New.SiegelWeil.hasLevel_rallisSeries`,
`New.SiegelWeil.hasSum_integral_mul_rallisSeries`, `New.SiegelWeil.realConv_rallisSeries`,
`New.SiegelWeil.hasSum_petersson_rallisSeries`, `New.SiegelWeil.isAutomorphic_rallisSeries` and
`New.SiegelWeil.exists_form_eq_rallisSeries`, which descends from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). There `c` is the
vacuum coefficient and the measures are fixed.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory NumberField
  NumberField.IsCMField
open scoped ComplexConjugate

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} {c : finiteAdelicUnitaryGroup E ι → ℂ} {A : Set (HeightOneSpectrum (𝓞 E))}

namespace finiteAdelicUnitaryGroup

/-! ### Termwise integration -/

section Integration

variable (hc : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ ‖c (cosetRep q)‖)
  {y : adelicUnitaryGroup E s → ℂ} {C : ℝ} (hy : ∀ g, ‖y g‖ ≤ C)
  [MeasurableSpace (adelicUnitaryGroup E s)]
include hc hy

/-- **Termwise integration of the series of translates.** Let `∑_q ‖c(r(q))‖ < ∞`, let `y` be
bounded and measurable, `f` integrable and `j` measurable with values in `G(s)`. Then
`∑_q c(r(q)) ∫ f(z) y(j(z) (1, r(q))) dν(z)` converges to `∫ f(z) (rallisSeries c A y)(j(z)) dν(z)`.
-/
theorem hasSum_integral_mul_rallisSeries [MeasurableMul (adelicUnitaryGroup E s)]
    (hy_meas : Measurable y) {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {f : Z → ℂ}
    (hf : Integrable f ν) {j : Z → adelicUnitaryGroup E s} (hj : AEMeasurable j ν) :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
        c (cosetRep q) * ∫ z, f z * y (j z * adelicUnitaryGroup.ofFinite E s (cosetRep q)) ∂ν)
      (∫ z, f z * rallisSeries c A y (j z) ∂ν) := by
  have : Countable (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :=
    QuotientGroup.countable_of_isOpen (isOpen_integralOn A)
  have h_sum := TauCeti.MeasureTheory.hasSum_integral_smul_of_tsum_norm_le hf
    (W := fun (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) z ↦
      c (cosetRep q) * y (j z * adelicUnitaryGroup.ofFinite E s (cosetRep q)))
    (fun q ↦ ((hy_meas.comp_aemeasurable (hj.mul_const _)).const_mul _).aestronglyMeasurable)
    (.of_forall fun z ↦ summable_norm_rallisSeries_term hc hy (j z))
    (.of_forall fun z ↦ (summable_norm_rallisSeries_term hc hy (j z)).tsum_le_tsum
      (fun _ ↦ norm_mul_le_of_le le_rfl (hy _)) (hc.mul_right C))
  simpa only [smul_eq_mul, mul_left_comm (f _), integral_const_mul, ← rallisSeries_def] using h_sum

/-- **The series of translates commutes with right convolution over the real points**: for
`∑_q ‖c(r(q))‖ < ∞`, integrable `k` and bounded measurable `y`, the convolution `R(k)` of the series
of `y` is the series of `R(k)y`. -/
theorem infiniteConv_rallisSeries [BorelSpace (adelicUnitaryGroup E s)]
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)] (hy_meas : Measurable y)
    {μ : Measure (infiniteAdelicUnitaryGroup E s)} {k : infiniteAdelicUnitaryGroup E s → ℂ}
    (hk : Integrable k μ) :
    adelicUnitaryGroup.infiniteConv μ k (rallisSeries c A y) =
      rallisSeries c A (adelicUnitaryGroup.infiniteConv μ k y) := by
  funext g
  have hj : Measurable fun z ↦ g * adelicUnitaryGroup.ofInfinite E s z :=
    (continuous_const.mul (adelicUnitaryGroup.continuous_ofInfinite s)).measurable
  rw [adelicUnitaryGroup.infiniteConv_apply, rallisSeries_def,
    ← (hasSum_integral_mul_rallisSeries hc hy hy_meas hk hj.aemeasurable).tsum_eq]
  refine tsum_congr fun q ↦ ?_
  rw [← adelicUnitaryGroup.infiniteConv_comp_mul_ofFinite, adelicUnitaryGroup.infiniteConv_apply]

/-- **The Petersson product with the series of translates, term by term.** Let `∑_q ‖c(r(q))‖ < ∞`,
let `y` be bounded and measurable, `y'` integrable for `ν`, and `x ∈ G(s)`. Then
`∑_q c(r(q)) ⟨y', y(· x (1, r(q)))⟩` converges to `⟨y', (rallisSeries c A y)(· x)⟩`. -/
theorem hasSum_petersson_rallisSeries [MeasurableMul (adelicUnitaryGroup E s)]
    (hy_meas : Measurable y) {ν : Measure (adelicUnitaryGroup E s)}
    {y' : adelicUnitaryGroup E s → ℂ} (hy' : Integrable y' ν) (x : adelicUnitaryGroup E s) :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
        c (cosetRep q) * adelicUnitaryGroup.petersson ν y'
          fun g ↦ y (g * x * adelicUnitaryGroup.ofFinite E s (cosetRep q)))
      (adelicUnitaryGroup.petersson ν y' fun g ↦ rallisSeries c A y (g * x)) := by
  simp only [adelicUnitaryGroup.petersson_def]
  exact hasSum_integral_mul_rallisSeries hc hy hy_meas
    (by simpa using Complex.conjCLE.toContinuousLinearMap.integrable_comp hy')
    (measurable_mul_const x).aemeasurable

/-- **The Petersson product with the series of translates of a Borel function, term by term.**
The conclusion of `hasSum_petersson_rallisSeries` for bounded Borel measurable `y`, assuming only
that open subsets of `G(s)` are measurable, not that translations are. -/
theorem hasSum_petersson_rallisSeries_of_borel_measurable
    [OpensMeasurableSpace (adelicUnitaryGroup E s)] (hy_meas : Measurable[borel _] y)
    {ν : Measure (adelicUnitaryGroup E s)} {y' : adelicUnitaryGroup E s → ℂ}
    (hy' : Integrable y' ν) (x : adelicUnitaryGroup E s) :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
        c (cosetRep q) * adelicUnitaryGroup.petersson ν y'
          fun g ↦ y (g * x * adelicUnitaryGroup.ofFinite E s (cosetRep q)))
      (adelicUnitaryGroup.petersson ν y' fun g ↦ rallisSeries c A y (g * x)) := by
  -- Integrate along a map into `G(s)` with its Borel σ-algebra, where translations are measurable.
  have h {Z : Type _} [MeasurableSpace Z] {ρ : Measure Z} {k : Z → ℂ} (hk : Integrable k ρ)
      {j : Z → adelicUnitaryGroup E s} (hj : Measurable[_, borel _] j) :=
    letI : MeasurableSpace (adelicUnitaryGroup E s) := borel _
    haveI : BorelSpace (adelicUnitaryGroup E s) := ⟨rfl⟩
    hasSum_integral_mul_rallisSeries hc hy hy_meas hk hj.aemeasurable
  simp only [adelicUnitaryGroup.petersson_def]
  exact h (by simpa using Complex.conjCLE.toContinuousLinearMap.integrable_comp hy')
    ((continuous_mul_const x).borel_measurable.mono OpensMeasurableSpace.borel_le le_rfl)

end Integration

end finiteAdelicUnitaryGroup

/-! ### Forms -/

namespace FramedHermitianSpace

open finiteAdelicUnitaryGroup

variable {V : FramedHermitianSpace E s}
  (hc : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ ‖c (cosetRep q)‖)
  (hc_left : ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
    ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (a * u) = c u)
  (hc_right : ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
    ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (u * a) = c u)
include hc hc_left hc_right

/-- **The series of translates of a bounded automorphic function.** Let `∑_q ‖c(r(q))‖ < ∞` and let
`c` be invariant on both sides under the integral elements supported on `A ∪ conj A`, on the
elements supported there. The series of a bounded automorphic function fixed by these integral
elements is a bounded automorphic function. -/
theorem exists_boundedAutomorphicFunction_eq_rallisSeries (F : V.BoundedAutomorphicFunction)
    (hF : F ∈ V.boundedAutomorphicFunctionsOfLevel
      (integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A))) :
    ∃ F' : V.BoundedAutomorphicFunction, ⇑F' = rallisSeries c A F := by
  obtain ⟨K, hK⟩ := F.exists_openSubgroup
  refine ⟨.ofFunction V (rallisSeries c A F)
    (continuous_rallisSeries hc F.val.norm_coe_le_norm F.continuous) _
    (norm_rallisSeries_le hc F.val.norm_coe_le_norm) (fun γ hγ g ↦ ?_)
    (K ⊓ ⟨integralOn E ι A, isOpen_integralOn A⟩) fun k hk g ↦ ?_, ?_⟩
  · simp only [← rallisSeries_comp_mul_left, F.rationalPoint_mul hγ]
  · exact rallisSeries_mul_ofFinite hc_left hc_right
      ((V.mem_boundedAutomorphicFunctionsOfLevel_iff _ F).1 hF) hk.2 (hK k hk.1) g
  · rw [BoundedAutomorphicFunction.coe_ofFunction,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- **The series of translates keeps forms of a type and level.** Let `c` be as in
`exists_boundedAutomorphicFunction_eq_rallisSeries`, and let `J` be a subgroup of `K_A` containing
the integral elements supported on `A ∪ conj A`. The series of a form of type `e` and level `J` is
a form of type `e` and level `J`. -/
theorem exists_mem_formsOfTypeOfLevel_eq_rallisSeries
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    {μ : Measure (infiniteAdelicUnitaryGroup E s)} {e : infiniteAdelicUnitaryGroup E s → ℂ}
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ_ge : integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) ≤ J)
    (hJ_le : J ≤ integralOn E ι A) {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.formsOfTypeOfLevel μ e J) :
    ∃ F' ∈ V.formsOfTypeOfLevel μ e J, ⇑F' = rallisSeries c A F := by
  obtain ⟨hF_type, hF_level⟩ := (mem_formsOfTypeOfLevel_iff J F).1 hF
  obtain ⟨F', hF'⟩ := exists_boundedAutomorphicFunction_eq_rallisSeries hc hc_left hc_right F
    ((V.mem_boundedAutomorphicFunctionsOfLevel_iff _ F).2 fun k hk ↦ hF_level k (hJ_ge hk))
  refine ⟨F', (mem_formsOfTypeOfLevel_iff J F').2 ⟨(mem_formsOfType_iff F').2 fun he g ↦ ?_,
    fun k hk g ↦ ?_⟩, hF'⟩
  · borelize ↥(adelicUnitaryGroup E s)
    rw [hF', infiniteConv_rallisSeries hc F.val.norm_coe_le_norm F.continuous.measurable he,
      funext ((mem_formsOfType_iff F).1 hF_type he)]
  · rw [hF']
    exact rallisSeries_mul_ofFinite hc_left hc_right (fun a ha ↦ hF_level a (hJ_ge ha))
      (hJ_le hk) (hF_level k hk) g

/-- The linear endomorphism of `V.formsOfTypeOfLevel μ e J` sending `F` to `rallisSeries c A F`. -/
def rallisSeriesEnd
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    (J : Subgroup (finiteAdelicUnitaryGroup E ι))
    (hJ_ge : integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) ≤ J)
    (hJ_le : J ≤ integralOn E ι A) :
    Module.End ℂ (V.formsOfTypeOfLevel μ e J) :=
  let toFun (F : V.formsOfTypeOfLevel μ e J) : V.formsOfTypeOfLevel μ e J :=
    ⟨(exists_mem_formsOfTypeOfLevel_eq_rallisSeries hc hc_left hc_right hJ_ge hJ_le
        F.property).choose,
      (exists_mem_formsOfTypeOfLevel_eq_rallisSeries hc hc_left hc_right hJ_ge hJ_le
        F.property).choose_spec.1⟩
  have h_apply (F : V.formsOfTypeOfLevel μ e J) (g : adelicUnitaryGroup E s) :
      (toFun F).val g = rallisSeries c A F.val g :=
    congrFun (exists_mem_formsOfTypeOfLevel_eq_rallisSeries hc hc_left hc_right hJ_ge hJ_le
      F.property).choose_spec.2 g
  { toFun := toFun
    map_add' F₁ F₂ := by
      apply Subtype.ext
      apply BoundedAutomorphicFunction.ext
      intro g
      simp only [h_apply, Submodule.coe_add, FunLike.coe_add, Pi.add_apply, rallisSeries_def]
      have hs₁ := (summable_norm_rallisSeries_term hc F₁.val.val.norm_coe_le_norm g).of_norm
      have hs₂ := (summable_norm_rallisSeries_term hc F₂.val.val.norm_coe_le_norm g).of_norm
      simpa only [mul_add] using hs₁.tsum_add hs₂
    map_smul' a F := by
      apply Subtype.ext
      apply BoundedAutomorphicFunction.ext
      intro g
      simp only [RingHom.id_apply, h_apply, SetLike.val_smul, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, rallisSeries_def, ← tsum_mul_left]
      exact tsum_congr fun q ↦ by ring }

/-- The underlying function of `rallisSeriesEnd` applied to `F` is `rallisSeries c A F`. -/
@[simp]
theorem coe_rallisSeriesEnd_apply
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    (J : Subgroup (finiteAdelicUnitaryGroup E ι))
    (hJ_ge : integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) ≤ J)
    (hJ_le : J ≤ integralOn E ι A) (F : V.formsOfTypeOfLevel μ e J) :
    ⇑(V.rallisSeriesEnd hc hc_left hc_right μ e J hJ_ge hJ_le F : V.BoundedAutomorphicFunction) =
      rallisSeries c A F :=
  (exists_mem_formsOfTypeOfLevel_eq_rallisSeries hc hc_left hc_right hJ_ge hJ_le
    F.property).choose_spec.2

end FramedHermitianSpace

end TauCeti
