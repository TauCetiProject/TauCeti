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
* `TauCeti.FramedHermitianSpace.exists_mem_formsOfTypeOfLevel_eq_rallisSeries`: the series of a
  form of type `e` and level `J` is a form of type `e` and level `J`.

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

end FramedHermitianSpace

/-! ### The automorphic form of the series of translates

The construction `rallisSeriesAutomorphic` and its preservation results are stated here,
rather than in `Vacuum/Series.lean` with the series itself, because their proofs go through
results above (`rallisSeries_mul_ofFinite` for the construction's level argument,
`infiniteConv_rallisSeries` for preservation), and `Vacuum/Series.lean` cannot import this
file (this file imports it). -/

namespace finiteAdelicUnitaryGroup

variable (hc : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ ‖c (cosetRep q)‖)

/-- **The series of translates on a bounded automorphic function.** If `‖c(r(q))‖` is summable,
`c` is bi-invariant under `K₀ ∩ G_f^A` on `G_f^A`, and `F` is a bounded automorphic function on `V`
fixed by `K₀ ∩ G_f^A`, then `rallisSeries c A F` is a bounded automorphic function on `V`. -/
def rallisSeriesAutomorphic (V : FramedHermitianSpace E s)
    (hc_left : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (k * u) = c u)
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (u * k) = c u)
    (F : V.BoundedAutomorphicFunction)
    (hF_inv : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ g, F (g * adelicUnitaryGroup.ofFinite E s k) = F g) :
    V.BoundedAutomorphicFunction := by
  let K₀_F := F.exists_openSubgroup.choose
  have hK₀_F := F.exists_openSubgroup.choose_spec
  let KA_open : OpenSubgroup (finiteAdelicUnitaryGroup E ι) :=
    ⟨integralOn E ι A, isOpen_integralOn A⟩
  let K_open : OpenSubgroup (finiteAdelicUnitaryGroup E ι) := K₀_F ⊓ KA_open
  let J : Subgroup (finiteAdelicUnitaryGroup E ι) :=
    (integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A)) ⊔ K_open.toSubgroup
  have hJ_le : J ≤ integralOn E ι A :=
    sup_le (inf_le_left.trans (integralAdelicUnitaryGroup_le_integralOn A)) inf_le_right
  let stab : Subgroup (finiteAdelicUnitaryGroup E ι) :=
    { carrier := {j | ∀ g, F (g * adelicUnitaryGroup.ofFinite E s j) = F g}
      mul_mem' := fun ha hb g ↦ by
        rw [map_mul (adelicUnitaryGroup.ofFinite E s), ← mul_assoc, hb, ha]
      one_mem' := fun g ↦ by simp
      inv_mem' := fun {a} ha g ↦ by
        have := ha (g * adelicUnitaryGroup.ofFinite E s a⁻¹)
        simpa [mul_assoc, ← map_mul (adelicUnitaryGroup.ofFinite E s)] using this.symm }
  have hF_J₁ : integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) ≤ stab :=
    fun k hk ↦ hF_inv k hk
  have hF_J₂ : K_open.toSubgroup ≤ stab := fun k hk ↦ hK₀_F k hk.1
  have hF_J : ∀ j ∈ J, ∀ g, F (g * adelicUnitaryGroup.ofFinite E s j) = F g :=
    sup_le hF_J₁ hF_J₂
  exact FramedHermitianSpace.BoundedAutomorphicFunction.ofFunction V (rallisSeries c A F)
    (continuous_rallisSeries hc F.val.norm_coe_le_norm F.continuous)
    ((∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A, ‖c (cosetRep q)‖) * ‖F.val‖)
    (norm_rallisSeries_le hc F.val.norm_coe_le_norm)
    (fun γ hγ g ↦ by
      rw [← rallisSeries_comp_mul_left]
      exact congrArg (rallisSeries c A · g) (funext fun x ↦ F.rationalPoint_mul hγ x))
    K_open
    (fun k hk g ↦ rallisSeries_mul_ofFinite hc_left (fun u hu a ha ↦ hc_right a ha u hu)
      (fun a ha g ↦ hF_J a (Subgroup.mem_sup_left ha) g) (hJ_le (Subgroup.mem_sup_right hk))
      (fun g ↦ hF_J k (Subgroup.mem_sup_right hk) g) g)

/-- The underlying function of `rallisSeriesAutomorphic` is `rallisSeries c A F`. -/
@[simp]
theorem coe_rallisSeriesAutomorphic (V : FramedHermitianSpace E s)
    (hc_left : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (k * u) = c u)
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (u * k) = c u)
    (F : V.BoundedAutomorphicFunction)
    (hF_inv : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ g, F (g * adelicUnitaryGroup.ofFinite E s k) = F g) :
    (rallisSeriesAutomorphic hc V hc_left hc_right F hF_inv : adelicUnitaryGroup E s → ℂ) =
      rallisSeries c A F := by
  funext g
  simp [rallisSeriesAutomorphic]

/-- **Preservation of forms of type `e`.** If `F` is a form of type `e` fixed by `K₀ ∩ G_f^A`,
then `rallisSeriesAutomorphic` produces a form of type `e`. -/
theorem rallisSeriesAutomorphic_mem_formsOfType (V : FramedHermitianSpace E s)
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    (hc_left : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (k * u) = c u)
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (u * k) = c u)
    {F : V.BoundedAutomorphicFunction}
    (hF_inv : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ g, F (g * adelicUnitaryGroup.ofFinite E s k) = F g)
    (hF : F ∈ V.formsOfType μ e) :
    rallisSeriesAutomorphic hc V hc_left hc_right F hF_inv ∈ V.formsOfType μ e := by
  refine (V.mem_formsOfType_iff _).2 fun he g ↦ ?_
  borelize ↥(adelicUnitaryGroup E s)
  rw [coe_rallisSeriesAutomorphic, infiniteConv_rallisSeries hc F.val.norm_coe_le_norm
    F.continuous.measurable he]
  exact congrArg (rallisSeries c A · g) (funext fun x ↦ (V.mem_formsOfType_iff F).1 hF he x)

/-- **Preservation of forms of type `e` and level `J`.** If `K₀ ∩ G_f^A ≤ J ≤ K_A` and `F` is a
form of type `e` fixed by `J`, then `rallisSeriesAutomorphic` produces a form of type `e` fixed by
`J`. -/
theorem rallisSeriesAutomorphic_mem_formsOfTypeOfLevel (V : FramedHermitianSpace E s)
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    (hc_left : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (k * u) = c u)
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (u * k) = c u)
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ₁ : integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A) ≤ J)
    (hJ₂ : J ≤ integralOn E ι A) {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.formsOfTypeOfLevel μ e J) :
    rallisSeriesAutomorphic hc V hc_left hc_right F
        (fun k hk g ↦ ((V.mem_formsOfTypeOfLevel_iff J F).1 hF).2 k (hJ₁ hk) g) ∈
      V.formsOfTypeOfLevel μ e J := by
  obtain ⟨hF_form, hF_J⟩ := (V.mem_formsOfTypeOfLevel_iff J F).1 hF
  refine (V.mem_formsOfTypeOfLevel_iff J _).2
    ⟨rallisSeriesAutomorphic_mem_formsOfType hc V μ e hc_left hc_right _ hF_form, fun j hj g ↦ ?_⟩
  rw [coe_rallisSeriesAutomorphic]
  exact rallisSeries_mul_ofFinite hc_left (fun u hu a ha ↦ hc_right a ha u hu)
    (fun a ha g ↦ hF_J a (hJ₁ ha) g) (hJ₂ hj) (fun g ↦ hF_J j hj g) g

end finiteAdelicUnitaryGroup

end TauCeti
