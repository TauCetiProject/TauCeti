/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticHeatEquation.MildSolution.Basic
public import TauCeti.Topology.MetricSpace.DirectedMetric.ForwardPair
import Mathlib.Probability.Independence.Integration

/-!
# Four-parameter fields of linear stochastic heat equations

Let `W` be a white noise on space-time `ℝ × E` and let `K t x y` be a kernel on `E`, for instance a
heat kernel. A *four-parameter field* of the equation `∂_t Z = A Z + β Z ξ`, with `K` the kernel of
`exp (t A)` and `ξ` the noise, is a jointly measurable random field `Z(x, s; y, t)`, `s < t`, such
that for every starting point `(x, s)` the field `(y, t) ↦ Z(x, s; y, t)` is a mild solution with
the initial datum `δ_x` at the time `s`, up to every horizon and relative to the natural filtration
of the noise after `s`. So almost surely

`Z(x, s; y, t) = K_(t-s)(y, x) + β ∫_(s,t) ∫_E K_(t-r)(y, z) Z(x, s; z, r) W(dr, dz)`.

All these solutions are driven by the same noise. For the heat kernel on the line `Z(x, s; y, t)` is
the partition function of the continuum directed random polymer from `(x, s)` to `(y, t)`.

The noise enters `Z(x, s; y, t)` only through the times `(s, t]`. Hence the values of the field over
disjoint time intervals are independent, jointly in the endpoints.

Existence for `β ≠ 0`, uniqueness, and the existence of a continuous version, for which the
Chapman–Kolmogorov identity can be asked for all points at once, are not treated here.

## Main definitions

* `TauCeti.forwardSection Z p`: the field `(r, y) ↦ Z(p; y, p.2 + r)` of the elapsed time `r`.
* `TauCeti.IsFourParameterField K D β W P Z`: the field `Z` is a four-parameter field for the points
  of `D`.

## Main results

* `TauCeti.IsFourParameterField.measurable_blockSigma`: `Z(x, s; y, t)` is measurable for the noise
  in the times `(s, t]`.
* `TauCeti.IsFourParameterField.iIndepFun_timeSlice`, `TauCeti.IsFourParameterField.iIndepFun`:
  independence over disjoint time intervals, of the random functions `(x, y) ↦ Z(x, sᵢ; y, tᵢ)` and
  of single values.
* `TauCeti.IsFourParameterField.integral_prod_eq`: the mean of a product over such intervals.
* `TauCeti.isFourParameterField_translateTime_iff`, `TauCeti.isFourParameterField_neg_iff`:
  translation in time, and the change of sign of the noise.
* `TauCeti.isFourParameterField_kernel`, `TauCeti.IsFourParameterField.ae_eq_kernel`: for `β = 0`
  the kernel is a four-parameter field, and every other one is a modification of it.

## References

* T. Alberts, K. Khanin, J. Quastel, *The continuum directed random polymer*, J. Stat. Phys. 154
  (2014), arXiv:1202.4403, (14)–(15) and Theorem 3.1.
* J. Quastel, A. Ramírez, B. Virág, *KPZ fluctuations in the planar stochastic heat equation*, Duke
  Math. J. 174 (2025), arXiv:2210.13607, Theorem 6.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TauCeti

open WhiteNoise

variable {E Ω : Type*} {Z Z' : ForwardPair E → Ω → ℝ} {p : E × ℝ} {r : ℝ≥0} {y : E} {ω : Ω}

/-! ### Sections of fields on forward pairs -/

/-- The field `(r, y) ↦ Z(p; y, p.2 + r)` of the time `r` elapsed since the starting point `p`, for
a random field `Z` on the pairs of space-time points with increasing times. It is set to zero at the
time `r = 0`. -/
noncomputable def forwardSection (Z : ForwardPair E → Ω → ℝ) (p : E × ℝ) : ℝ≥0 → E → Ω → ℝ :=
  fun r y ω ↦ if h : 0 < r then Z ⟨(p, (y, p.2 + r)), lt_add_of_pos_right _ h⟩ ω else 0

/-- At a positive elapsed time the section is the field. -/
@[simp]
theorem forwardSection_of_pos (Z : ForwardPair E → Ω → ℝ) (p : E × ℝ) (hr : 0 < r) :
    forwardSection Z p r y = Z ⟨(p, (y, p.2 + r)), lt_add_of_pos_right _ hr⟩ := by
  ext ω
  simp [forwardSection, hr]

/-- The section vanishes at the elapsed time zero. -/
@[simp]
theorem forwardSection_zero (Z : ForwardPair E → Ω → ℝ) (p : E × ℝ) :
    forwardSection Z p 0 y = 0 := by
  ext ω
  simp [forwardSection]

/-- The value of a field at a pair is the value of its section at the elapsed time. -/
@[simp]
theorem forwardSection_toNNReal_sub (Z : ForwardPair E → Ω → ℝ) (q : ForwardPair E) :
    forwardSection Z q.val.1 (q.val.2.2 - q.val.1.2).toNNReal q.val.2.1 = Z q := by
  obtain ⟨⟨⟨x, s⟩, ⟨y, t⟩⟩, h : s < t⟩ := q
  have ht : s + ((t - s).toNNReal : ℝ) = t := by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 h.le), add_sub_cancel]
  rw [forwardSection_of_pos Z (x, s) (Real.toNNReal_pos.2 (sub_pos.2 h))]
  congr! 3
  exact Prod.ext rfl ht

variable [MeasurableSpace E] {mΩ : MeasurableSpace Ω}

/-- The sections of a jointly measurable field are jointly measurable. -/
theorem measurable_forwardSection (hZ : Measurable (uncurry Z)) (p : E × ℝ) :
    Measurable fun q : (ℝ≥0 × Ω) × E ↦ forwardSection Z p q.1.1 q.2 q.1.2 := by
  simp only [forwardSection]
  exact Measurable.dite (s := {q : (ℝ≥0 × Ω) × E | 0 < q.1.1})
    (f := fun q ↦ Z ⟨(p, (q.val.2, p.2 + q.val.1.1)), lt_add_of_pos_right _ q.property⟩ q.val.1.2)
    (hZ.comp ((Measurable.subtype_mk (by fun_prop)).prodMk (by fun_prop))) measurable_const
    (measurableSet_lt measurable_const measurable_fst.fst)

/-! ### Four-parameter fields -/

variable {P : Measure Ω} {ν : Measure E} {K : ℝ → E → E → ℝ} {D : Set E} {β : ℝ}
  {W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ}

/-- **Four-parameter fields.** The random field `Z(x, s; y, t)`, `s < t`, is a four-parameter field
of the linear equation with kernel `K` and coupling `β` driven by the white noise `W` on `ℝ × E`: it
is jointly measurable, and for every time `s` and every point `x ∈ D` the field
`(y, t) ↦ Z(x, s; y, t)` is, for every horizon, a mild solution on `D` after the time `s` with the
initial datum `δ_x`, relative to the natural filtration of `W` after `s`. -/
structure IsFourParameterField (K : ℝ → E → E → ℝ) (D : Set E) (β : ℝ)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (P : Measure Ω)
    (Z : ForwardPair E → Ω → ℝ) : Prop extends IsIsonormal W P where
  /-- The field is jointly measurable. -/
  measurable_uncurry : Measurable (uncurry Z)
  /-- The field solves the equation from every point mass. -/
  isWalshMildSolution : ∀ x ∈ D, ∀ (s : ℝ) (T : ℝ≥0), IsWalshMildSolution K D β
    (naturalFiltration W toIsIsonormal.measurable s) s W P T (fun _ ↦ .dirac x)
      (forwardSection Z (x, s))

namespace IsFourParameterField

/-- A four-parameter field is one for every smaller set of points. -/
theorem mono (hZ : IsFourParameterField K D β W P Z) {D' : Set E} (hD : D' ⊆ D) :
    IsFourParameterField K D' β W P Z where
  toIsIsonormal := hZ.toIsIsonormal
  measurable_uncurry := hZ.measurable_uncurry
  isWalshMildSolution x hx s T := (hZ.isWalshMildSolution x (hD hx) s T).mono le_rfl hD

/-- **The mild equation.** For `x, y ∈ D` and `s < t`, almost surely
`Z(x, s; y, t) = K_(t-s)(y, x) + β ∫_(s,t) ∫_E K_(t-r)(y, z) Z(x, s; z, r) W(dr, dz)`. -/
theorem exists_isWalshIntegral (hZ : IsFourParameterField K D β W P Z) (q : ForwardPair E)
    (hx : q.val.1.1 ∈ D) (hy : q.val.2.1 ∈ D) : ∃ I : Ω → ℝ,
      IsWalshIntegral (naturalFiltration W hZ.toIsIsonormal.measurable q.val.1.2) q.val.1.2 W P
        (q.val.2.2 - q.val.1.2).toNNReal
        (duhamelField K (q.val.2.2 - q.val.1.2).toNNReal q.val.2.1 (forwardSection Z q.val.1)) I ∧
      Z q =ᵐ[P] fun ω ↦ K (q.val.2.2 - q.val.1.2) q.val.2.1 q.val.1.1 + β * I ω := by
  have := hZ.toIsIsonormal.isProbabilityMeasure
  have hr := sub_pos.2 q.property
  have hsol := hZ.isWalshMildSolution _ hx q.val.1.2 (q.val.2.2 - q.val.1.2).toNNReal
  obtain ⟨_, hK⟩ := (hsol.ae_integrable_initial _ ⟨Real.toNNReal_pos.2 hr, le_rfl⟩ _ hy).exists
  obtain ⟨I, hI, hZI⟩ := hsol.exists_isWalshIntegral _ ⟨Real.toNNReal_pos.2 hr, le_rfl⟩ _ hy
  refine ⟨I, hI, ?_⟩
  rw [Prod.mk.eta, forwardSection_toNNReal_sub,
    integral_congr_ae (ae_eq_dirac₀ hK.aemeasurable (measurableSet_singleton _))] at hZI
  simpa [Real.coe_toNNReal _ hr.le] using hZI

/-- **The noise in the times `(s, t]` determines the field from `s` to `t`**: for `x ∈ D`, the
variables `Z(x, s; y, t)` are measurable for it, jointly in `y`. -/
theorem measurable_prod_blockSigma (hZ : IsFourParameterField K D β W P Z) {x : E} (hx : x ∈ D)
    {s t : ℝ} (h : s < t) : Measurable[(Probability.blockSigma W (timeSlab ν (Ioc s t))).prod
      inferInstance] fun q : Ω × E ↦ Z ⟨((x, s), (q.2, t)), h⟩ q.1 := by
  have hm := (hZ.isWalshMildSolution x hx s 0).isPredictableField.measurable_apply (t - s).toNNReal
  rw [naturalFiltration_apply, Real.coe_toNNReal _ (sub_nonneg.2 h.le), add_sub_cancel] at hm
  convert hm using 2 with q
  exact congrFun (forwardSection_toNNReal_sub Z ⟨((x, s), (q.2, t)), h⟩).symm q.1

/-- The variable `Z(x, s; y, t)`, `x ∈ D`, is measurable for the noise in the times `(s, t]`. -/
theorem measurable_blockSigma (hZ : IsFourParameterField K D β W P Z) (q : ForwardPair E)
    (hx : q.val.1.1 ∈ D) :
    Measurable[Probability.blockSigma W (timeSlab ν (Ioc q.val.1.2 q.val.2.2))] (Z q) :=
  (hZ.measurable_prod_blockSigma hx q.property).comp (measurable_id.prodMk measurable_const)

/-- **Independence over disjoint time intervals.** For time intervals `(s i, t i]` that are pairwise
disjoint, the time slices `(x, y) ↦ Z(x, s i; y, t i)`, `x ∈ D`, of the field, which are random
functions of the endpoints at fixed times, are independent. -/
theorem iIndepFun_timeSlice (hZ : IsFourParameterField K D β W P Z) {ι : Type*} {s t : ι → ℝ}
    (h : ∀ i, s i < t i) (hd : Pairwise (Disjoint on fun i ↦ Ioc (s i) (t i))) :
    iIndepFun (fun i ω (q : D × E) ↦ Z ⟨((q.1, s i), (q.2, t i)), h i⟩ ω) P := by
  have hm (i : ι) : Measurable[Probability.blockSigma W (timeSlab ν (Ioc (s i) (t i)))]
      fun ω (q : D × E) ↦ Z ⟨((q.1, s i), (q.2, t i)), h i⟩ ω := by
    have hq (q : D × E) :=
      hZ.measurable_blockSigma ⟨((q.1, s i), (q.2, t i)), h i⟩ q.1.property
    fun_prop
  rw [iIndepFun_iff_iIndep]
  exact iIndep_of_iIndep_of_le (hZ.toIsIsonormal.iIndep_blockSigma
    (S := fun i ↦ timeSlab ν (Ioc (s i) (t i))) fun i j hij φ hφ ψ hψ ↦
      inner_eq_zero_of_mem_timeSlab (hd hij) hφ hψ) fun i ↦ (hm i).comap_le

/-- The values of a four-parameter field at pairs of points over pairwise disjoint time intervals
are independent. -/
theorem iIndepFun (hZ : IsFourParameterField K D β W P Z) {ι : Type*} {q : ι → ForwardPair E}
    (hx : ∀ i, (q i).val.1.1 ∈ D)
    (hd : Pairwise (Disjoint on fun i ↦ Ioc (q i).val.1.2 (q i).val.2.2)) :
    ProbabilityTheory.iIndepFun (fun i ↦ Z (q i)) P :=
  (hZ.iIndepFun_timeSlice (fun i ↦ (q i).property) hd).comp
    (fun i f ↦ f (⟨(q i).val.1.1, hx i⟩, (q i).val.2.1)) fun _ ↦ measurable_pi_apply _

/-- **The mean of a product.** The mean of a product of values of a four-parameter field over
pairwise disjoint time intervals is the product of the means. If one of the values is not
integrable, this holds by the convention that Bochner integrals of nonintegrable functions are
zero. -/
theorem integral_prod_eq (hZ : IsFourParameterField K D β W P Z) {ι : Type*} [Fintype ι]
    {q : ι → ForwardPair E} (hx : ∀ i, (q i).val.1.1 ∈ D)
    (hd : Pairwise (Disjoint on fun i ↦ Ioc (q i).val.1.2 (q i).val.2.2)) :
    ∫ ω, ∏ i, Z (q i) ω ∂P = ∏ i, ∫ ω, Z (q i) ω ∂P :=
  (hZ.iIndepFun hx hd).integral_fun_prod_eq_prod_integral fun _ ↦
    (hZ.measurable_uncurry.comp measurable_prodMk_left).aestronglyMeasurable

/-- **Modifications.** Suppose that `(t, z) ↦ K_t(y, z)` is measurable for every `y ∈ D` and that
the noise lives on `D`. Then a jointly measurable field with predictable sections that agrees with a
four-parameter field almost surely at every pair of points of `D` is a four-parameter field. -/
theorem congr [SFinite ν] (hZ : IsFourParameterField K D β W P Z)
    (hK : ∀ y ∈ D, Measurable fun p : ℝ × E ↦ K p.1 y p.2) (hD : ∀ᵐ y ∂ν, y ∈ D)
    (hm : Measurable (uncurry Z')) (hpred : ∀ x ∈ D, ∀ s, IsPredictableField
      (naturalFiltration W hZ.toIsIsonormal.measurable s) (forwardSection Z' (x, s)))
    (h : ∀ q : ForwardPair E, q.val.1.1 ∈ D → q.val.2.1 ∈ D → Z q =ᵐ[P] Z' q) :
    IsFourParameterField K D β W P Z' where
  toIsIsonormal := hZ.toIsIsonormal
  measurable_uncurry := hm
  isWalshMildSolution x hx s T := by
    have := hZ.toIsIsonormal.isProbabilityMeasure
    refine (hZ.isWalshMildSolution x hx s T).congr hK hD (hpred x hx s) fun r hr y hy ↦ ?_
    rw [forwardSection_of_pos Z _ hr.1, forwardSection_of_pos Z' _ hr.1]
    exact h _ hx hy

/-- For `β = 0` every four-parameter field is a modification of the kernel: for `x, y ∈ D` and
`s < t`, almost surely `Z(x, s; y, t) = K_(t-s)(y, x)`. -/
theorem ae_eq_kernel (hZ : IsFourParameterField K D 0 W P Z) (q : ForwardPair E)
    (hx : q.val.1.1 ∈ D) (hy : q.val.2.1 ∈ D) :
    Z q =ᵐ[P] fun _ ↦ K (q.val.2.2 - q.val.1.2) q.val.2.1 q.val.1.1 := by
  obtain ⟨I, -, hI⟩ := hZ.exists_isWalshIntegral q hx hy
  simpa using hI

end IsFourParameterField

/-- **Zero coupling.** Let `K` be a jointly measurable kernel such that for all `x, y ∈ D` and
`r > 0` the function `(s, z) ↦ K_(r-s)(y, z) K_s(z, x)` is square integrable on `(0, r] × E`. Then
for `β = 0` the kernel, as the deterministic field `Z(x, s; y, t) = K_(t-s)(y, x)`, is a
four-parameter field. -/
theorem isFourParameterField_kernel [SigmaFinite ν] (hW : IsIsonormal W P)
    (hK : Measurable fun p : ℝ × E × E ↦ K p.1 p.2.1 p.2.2)
    (hfin : ∀ x ∈ D, ∀ y ∈ D, ∀ r : ℝ≥0,
      ∫⁻ z, ‖K (r - z.1) y z.2 * K z.1 z.2 x‖ₑ ^ 2 ∂(Probability.timeMeasure r).prod ν ≠ ∞) :
    IsFourParameterField K D 0 W P fun q _ ↦ K (q.val.2.2 - q.val.1.2) q.val.2.1 q.val.1.1 where
  toIsIsonormal := hW
  measurable_uncurry := hK.comp (by fun_prop :
    Measurable fun p : ForwardPair E × Ω ↦ (p.1.val.2.2 - p.1.val.1.2, p.1.val.2.1, p.1.val.1.1))
  isWalshMildSolution x hx s T := by
    have hsec : forwardSection (Ω := Ω)
        (fun q _ ↦ K (q.val.2.2 - q.val.1.2) q.val.2.1 q.val.1.1) (x, s) =
          fun r y _ ↦ (Ioi 0).indicator (fun r : ℝ≥0 ↦ K r y x) r := by
      ext r y ω
      rcases eq_zero_or_pos r with rfl | hr
      · simp
      · simp [hr]
    have hKr (r : ℝ) (y : E) : StronglyMeasurable (K r y) :=
      (hK.comp (by fun_prop : Measurable fun z : E ↦ (r, y, z))).stronglyMeasurable
    rw [hsec]
    refine (isWalshMildSolution_zero_coupling_iff (hW.isSpaceTimeWhiteNoise s) fun y _ ↦
      hK.comp (by fun_prop : Measurable fun p : ℝ × E ↦ (p.1, y, p.2))).2
        ⟨.of_measurable (f := fun r y ↦ (Ioi 0).indicator (fun r : ℝ≥0 ↦ K r y x) r) ?_,
          measurable_const, fun r hr y hy ↦ ⟨.of_forall fun _ ↦
            integrable_dirac' (hKr r y) (by finiteness), .of_forall fun ω ↦ ?_,
              .of_forall fun ω ↦ by simp [hr.1, integral_dirac' _ _ (hKr r y)]⟩⟩
    · exact (hK.comp (by fun_prop : Measurable fun z : ℝ≥0 × E ↦ ((z.1 : ℝ), z.2, x))).indicator
        (measurable_fst measurableSet_Ioi)
    · rw [Measure.fieldEnergy_def]
      refine (lintegral_mono fun z ↦ ?_).trans_lt (hfin x hx y hy r).lt_top
      rcases lt_or_ge z.1 r with h | h
      · rw [duhamelField_of_lt h]
        gcongr
        rw [eNorm_mul, eNorm_mul]
        gcongr
        exact eNorm_indicator_le_eNorm_self _ _
      · simp [h]

/-- **The sign of the noise.** The four-parameter fields with the coupling `β` driven by the noise
`-W` are the four-parameter fields with the coupling `-β` driven by the noise `W`. -/
theorem isFourParameterField_neg_iff :
    IsFourParameterField K D β (-W) P Z ↔ IsFourParameterField K D (-β) W P Z := by
  have key {W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ} {β : ℝ}
      (hZ : IsFourParameterField K D (-β) W P Z) : IsFourParameterField K D β (-W) P Z :=
    { toIsIsonormal := hZ.toIsIsonormal.neg
      measurable_uncurry := hZ.measurable_uncurry
      isWalshMildSolution := fun x hx s T ↦ by
        rw [naturalFiltration_neg hZ.toIsIsonormal.measurable]
        simpa using (isWalshMildSolution_smul_noise_iff (c := -1) (by simp)).2
          (by simpa using hZ.isWalshMildSolution x hx s T) }
  refine ⟨fun h ↦ ?_, key⟩
  simpa using key (W := -W) (β := -β) (by simpa using h)

/-- **Translation in time.** The field `Z` is a four-parameter field driven by the noise translated
by `c` if and only if `(x, s; y, t) ↦ Z(x, s + c; y, t + c)` is a four-parameter field driven by the
original noise. -/
theorem isFourParameterField_translateTime_iff (c : ℝ) :
    IsFourParameterField K D β (fun φ ↦ W (translateTime ν c φ)) P Z ↔
      IsFourParameterField K D β W P fun q ↦
        Z ⟨((q.val.1.1, q.val.1.2 + c), (q.val.2.1, q.val.2.2 + c)),
          add_lt_add_left q.property c⟩ := by
  have key {W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ} {Z : ForwardPair E → Ω → ℝ} (c : ℝ)
      (hZ : IsFourParameterField K D β (fun φ ↦ W (translateTime ν c φ)) P Z) :
      IsFourParameterField K D β W P fun q ↦
        Z ⟨((q.val.1.1, q.val.1.2 + c), (q.val.2.1, q.val.2.2 + c)),
          add_lt_add_left q.property c⟩ := by
    have hW : IsIsonormal W P := by
      simpa using hZ.toIsIsonormal.comp_linearIsometry (translateTime ν (-c))
    refine ⟨hW, hZ.measurable_uncurry.comp
      ((Measurable.subtype_mk (by fun_prop)).prodMk measurable_snd), fun x hx s T ↦ ?_⟩
    have h := hZ.isWalshMildSolution x hx (s + c) T
    rw [naturalFiltration_translateTime hW.measurable, isWalshMildSolution_translateTime_iff] at h
    convert h using 1
    ext r y ω
    rcases eq_zero_or_pos r with rfl | hr
    · simp
    · simp [hr, add_right_comm s c]
  refine ⟨key c, fun h ↦ ?_⟩
  convert key (W := fun φ ↦ W (translateTime ν c φ)) (-c) (by simpa using h) using 1
  funext q
  congr 1
  exact Subtype.ext (by simp)

end TauCeti
