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
  translate of the series, term by term.
* `TauCeti.finiteAdelicUnitaryGroup.rallisSeries_mul_ofFinite`: an element of `K_A` that fixes `y`
  fixes its series.
* `TauCeti.finiteAdelicUnitaryGroup.rallisSeries_mul_ofFinite_comm`: right translation by any
  element of `K_A` commutes with the series.
* `TauCeti.FramedHermitianSpace.exists_mem_formsOfTypeOfLevel_eq_rallisSeries`: the series of a
  form of type `e` and level `J` is a form of type `e` and level `J`.
* `TauCeti.FramedHermitianSpace.rallisSeriesEnd`: the resulting linear endomorphism on the forms
  of type `e` and level `J`, with `coe_rallisSeriesEnd_apply` and
  `hasSum_petersson_rallisSeriesEnd`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6,
`src/Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean`, declarations
`New.SiegelWeil.rallisSeries_mul_of_mem_localLevel`, `New.SiegelWeil.hasLevel_rallisSeries`,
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

end Integration

/-! ### Levels -/

/-- **Levels of the series of translates.** Let `c` be invariant on both sides under the integral
elements supported on `A ∪ conj A`, on the elements supported there, and let `y` be fixed by these
integral elements. If `k ∈ K_A` fixes `y`, then `k` fixes `rallisSeries c A y`. No convergence is
assumed. -/
theorem rallisSeries_mul_ofFinite
    (hc_left : ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (a * u) = c u)
    (hc_right : ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
        c (u * a) = c u)
    {y : adelicUnitaryGroup E s → ℂ}
    (hy : ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ g, y (g * adelicUnitaryGroup.ofFinite E s a) = y g)
    {k : finiteAdelicUnitaryGroup E ι} (hk : k ∈ integralOn E ι A)
    (hk_fix : ∀ g, y (g * adelicUnitaryGroup.ofFinite E s k) = y g) (g : adelicUnitaryGroup E s) :
    rallisSeries c A y (g * adelicUnitaryGroup.ofFinite E s k) = rallisSeries c A y g := by
  have hS := Function.Involutive.preimage_union_preimage conjPlace_conjPlace A
  -- `k = a b` with `a ∈ K₀` supported on `A ∪ conj A` and `b` trivial there; both fix `y`.
  obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, a ∈ integralAdelicUnitaryGroup E ι ⊓
      supportedOn E ι (A ∪ conjPlace ⁻¹' A) ∧ b ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A)ᶜ ∧
      a * b = k :=
    ⟨_, _, ⟨(cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn hS).2
      (by rwa [integralOn_union_preimage_conjPlace]), cut_mem_supportedOn hS k⟩,
      cut_mem_supportedOn _ k, cut_mul_cut_compl hS k⟩
  have hb_fix g : y (g * adelicUnitaryGroup.ofFinite E s b) = y g := by
    have h := hk_fix (g * adelicUnitaryGroup.ofFinite E s a⁻¹)
    rwa [mul_assoc, ← map_mul, inv_mul_cancel_left, hy _ (inv_mem ha)] at h
  let term (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) : ℂ :=
    c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q))
  -- Translating by `a b` permutes the terms by the action of `a` on the cosets.
  have h_term q : c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (a * b) *
      adelicUnitaryGroup.ofFinite E s (cosetRep q)) = term (a • q) := by
    set r := cosetRep q with hr
    have hr_supp : r ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A) := cosetRep_mem_supportedOn q
    have har := mul_mem ha.2 hr_supp
    have h_mk : a • q = ((a * r : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, hr, mk_cosetRep]
    have h_comm : b * r = r * b :=
      (commute_of_mem_supportedOn_of_disjoint disjoint_compl_left hb hr_supp).eq
    -- The representative of `a • q` is `a r t` with `t ∈ K₀` supported on `A ∪ conj A`.
    obtain ⟨t, ht, h_rep⟩ : ∃ t ∈ integralAdelicUnitaryGroup E ι ⊓
        supportedOn E ι (A ∪ conjPlace ⁻¹' A), cosetRep (a • q) = a * r * t :=
      ⟨_, by rw [h_mk]; exact inv_mul_cosetRep_mem har, (mul_inv_cancel_left _ _).symm⟩
    have h_shift : y (g * adelicUnitaryGroup.ofFinite E s (a * b) *
        adelicUnitaryGroup.ofFinite E s r) =
        y (g * adelicUnitaryGroup.ofFinite E s (a * r * t)) := calc
      _ = y (g * adelicUnitaryGroup.ofFinite E s (a * r) * adelicUnitaryGroup.ofFinite E s b) := by
        simp only [mul_assoc, ← map_mul, h_comm]
      _ = y (g * adelicUnitaryGroup.ofFinite E s (a * r)) := hb_fix _
      _ = y (g * adelicUnitaryGroup.ofFinite E s (a * r) * adelicUnitaryGroup.ofFinite E s t) :=
        (hy t ht _).symm
      _ = _ := by simp only [map_mul, mul_assoc]
    simp only [term]
    rw [h_rep, hc_right _ har t ht, hc_left a ha r hr_supp, h_shift]
  rw [rallisSeries_def, rallisSeries_def, tsum_congr h_term]
  exact (MulAction.toPerm a).tsum_eq term

/-- **Commutation with right translation by `K_A`.** Under the bi-invariance of `c` and invariance
of `y` under `K₀ ∩ G_f^A`, right translation by any `k ∈ K_A` commutes with `rallisSeries c A`. -/
theorem rallisSeries_mul_ofFinite_comm
    (hc_left : ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (a * u) = c u)
    (hc_right : ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
        c (u * a) = c u)
    {y : adelicUnitaryGroup E s → ℂ}
    (hy : ∀ a ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ g, y (g * adelicUnitaryGroup.ofFinite E s a) = y g)
    {k : finiteAdelicUnitaryGroup E ι} (hk : k ∈ integralOn E ι A)
    (g : adelicUnitaryGroup E s) :
    rallisSeries c A (fun x ↦ y (x * adelicUnitaryGroup.ofFinite E s k)) g =
      rallisSeries c A y (g * adelicUnitaryGroup.ofFinite E s k) := by
  have hS := Function.Involutive.preimage_union_preimage conjPlace_conjPlace A
  obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, a ∈ integralAdelicUnitaryGroup E ι ⊓
      supportedOn E ι (A ∪ conjPlace ⁻¹' A) ∧ b ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A)ᶜ ∧
      a * b = k :=
    ⟨_, _, ⟨(cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn hS).2
      (by rwa [integralOn_union_preimage_conjPlace]), cut_mem_supportedOn hS k⟩,
      cut_mem_supportedOn _ k, cut_mul_cut_compl hS k⟩
  have hab : a * b = b * a :=
    (commute_of_mem_supportedOn_of_disjoint disjoint_compl_right ha.2 hb).eq
  have hlhs : rallisSeries c A (fun x ↦ y (x * adelicUnitaryGroup.ofFinite E s (a * b))) g =
      rallisSeries c A y (g * adelicUnitaryGroup.ofFinite E s b) := by
    rw [rallisSeries_def, rallisSeries_def]
    refine tsum_congr fun q ↦ congrArg (c (cosetRep q) * ·) ?_
    have hbr : b * cosetRep q = cosetRep q * b :=
      (commute_of_mem_supportedOn_of_disjoint disjoint_compl_left hb
        (cosetRep_mem_supportedOn q)).eq
    calc y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q) *
            adelicUnitaryGroup.ofFinite E s (a * b))
        = y (g * adelicUnitaryGroup.ofFinite E s b *
            adelicUnitaryGroup.ofFinite E s (cosetRep q) * adelicUnitaryGroup.ofFinite E s a) := by
          simp only [hab, mul_assoc, ← map_mul, hbr]
      _ = y (g * adelicUnitaryGroup.ofFinite E s b *
            adelicUnitaryGroup.ofFinite E s (cosetRep q)) := hy a ha _
  have hrhs : rallisSeries c A y (g * adelicUnitaryGroup.ofFinite E s (a * b)) =
      rallisSeries c A y (g * adelicUnitaryGroup.ofFinite E s b) := by
    rw [hab, map_mul, ← mul_assoc]
    exact rallisSeries_mul_ofFinite hc_left hc_right hy
      (integralAdelicUnitaryGroup_le_integralOn A ha.1) (hy a ha) _
  exact hlhs.trans hrhs.symm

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

/-- **Termwise Petersson product of `rallisSeriesEnd`.** For any measure `ν` on `G(s)` and
integrable `x`, the Petersson product `⟨x, rallisSeriesEnd F⟩` is the sum of the terms
`c(r(q)) ⟨x, F(· (1, r(q)))⟩`. -/
theorem hasSum_petersson_rallisSeriesEnd
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
    [MeasurableMul (adelicUnitaryGroup E s)]
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    (J : Subgroup (finiteAdelicUnitaryGroup E ι))
    (hJ_ge : integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) ≤ J)
    (hJ_le : J ≤ integralOn E ι A) {ν : Measure (adelicUnitaryGroup E s)}
    {x : adelicUnitaryGroup E s → ℂ} (hx : Integrable x ν)
    (F : V.formsOfTypeOfLevel μ e J) :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
        c (cosetRep q) * adelicUnitaryGroup.petersson ν x
          fun g ↦ F.val (g * adelicUnitaryGroup.ofFinite E s (cosetRep q)))
      (adelicUnitaryGroup.petersson ν x
        (V.rallisSeriesEnd hc hc_left hc_right μ e J hJ_ge hJ_le F :
          V.BoundedAutomorphicFunction)) := by
  simpa only [coe_rallisSeriesEnd_apply, mul_one] using
    hasSum_petersson_rallisSeries hc F.val.val.norm_coe_le_norm F.val.continuous.measurable hx
      (1 : adelicUnitaryGroup E s)

end FramedHermitianSpace

end TauCeti
