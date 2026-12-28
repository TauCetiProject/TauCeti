/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Topology.Compactness.Normed
import TauCeti.MeasureTheory.Function.Lp.ContinuousRepresentative
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The strip measure and jets of sections over the strip

Sections of a trivial bundle with fibre `V` over the strip `ℝ × [0, 1]` are maps
`ξ : ℝ × ℝ → V`. This file collects the measure and the jets shared by the Sobolev spaces built
over the strip: the Sobolev space with boundary conditions in
`TauCeti.Analysis.Sobolev.Strip.Basic` and the Sobolev space of the cylinder `ℝ × S¹`, whose
fundamental domain is the strip, in `TauCeti.Analysis.Sobolev.Cylinder`.

* `TauCeti.StripSobolev.stripMeasure` is Lebesgue measure on `ℝ × [0, 1]`; it is the product of
  Lebesgue measure on `ℝ` and on `[0, 1]` (`TauCeti.StripSobolev.stripMeasure_eq_prod`), or on
  `(0, 1]`, the measure of paths on the segment (`TauCeti.StripSobolev.stripMeasure_eq_prod_Ioc`),
  and Lebesgue measure on the bands `ℝ × [0, 1)` and `ℝ × (0, 1)`
  (`TauCeti.StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico`,
  `TauCeti.StripSobolev.stripMeasure_eq_restrict_univ_prod_Ioo`).
  A section that is bounded on a box `[-R, R] × [0, 1]` and vanishes outside it lies in every `Lᵖ`
  of the strip (`TauCeti.StripSobolev.memLp_stripMeasure_of_bound_of_eq_zero`), in particular a
  continuous section vanishing for `|s|` large
  (`TauCeti.StripSobolev.memLp_stripMeasure_of_continuous`), such as a product section `φ(s) ψ(t)`
  with `φ` compactly supported (`TauCeti.StripSobolev.memLp_smul_of_hasCompactSupport`); so does
  `z ↦ Y (t, u z) (δ z)` for `δ` in `Lᵖ`, `u` continuous and `Y (t, x)` a continuous field
  vanishing for `x` outside a compact set
  (`TauCeti.StripSobolev.memLp_apply_of_eventually_eq_zero`).
* The **jet** of a section is `TauCeti.StripSobolev.jet ξ = (ξ, ∂s ξ, ∂t ξ)`. It is of class `C^n`
  for `C^(n+1)` maps (`TauCeti.StripSobolev.contDiff_jet`), in particular continuous for `C¹` maps,
  linear on differentiable maps, vanishes where the section vanishes near a point,
  bounds each of its components (`TauCeti.StripSobolev.norm_le_norm_jet`,
  `TauCeti.StripSobolev.norm_fderiv_one_zero_le_norm_jet`,
  `TauCeti.StripSobolev.norm_fderiv_zero_one_le_norm_jet`), is bounded in turn by the section
  plus the derivative (`TauCeti.StripSobolev.norm_jet_le_norm_add_norm_fderiv`), so that the jet
  of a difference is bounded by `C¹` distances (`TauCeti.StripSobolev.norm_jet_sub_le`,
  `TauCeti.StripSobolev.norm_jet_sub_le_add`), and is in `Lᵖ` on the strip for a
  `C¹` map vanishing for `|s|` large (`TauCeti.StripSobolev.memLp_jet_of_contDiff`). For a
  section vanishing for `s ∉ (a, b)`, a function vanishing wherever the jet does has the same
  integral over the strip and over `[a, b] × [0, 1]`
  (`TauCeti.StripSobolev.integral_strip_eq_setIntegral_Icc_of_jet_eq_zero`), and is integrable
  on the strip when it is continuous (`TauCeti.StripSobolev.integrable_of_jet_eq_zero`). Near
  the strip, a `C^n` map vanishing for `|s|` large agrees with a compactly supported one
  (`TauCeti.StripSobolev.exists_contDiff_hasCompactSupport_eventuallyEq`). For a
  compactly supported `C¹` map, the pairing `⟪g, M (jet ξ)⟫` of a locally integrable function
  with a continuous coefficient field applied to the jet is integrable on the plane
  (`TauCeti.StripSobolev.integrable_inner_apply_jet`). The jet also
  bounds the whole derivative (`TauCeti.StripSobolev.norm_fderiv_le_two_mul_norm_jet`), so a `C¹`
  cutoff supported in a set `P` multiplies a section into a map whose derivative is bounded in
  `Lᵖ(ℝ²)` by the jet on `P` (`TauCeti.eLpNorm_fderiv_smul_le_of_tsupport_subset`). A map
  whose jet is in `Lᵖ` has its directional derivatives in `Lᵖ`
  (`MeasureTheory.MemLp.fderiv_apply_of_jet`). The jet of a product `z ↦ B (ξ z) (η z)` under a
  continuous bilinear map `B` is given by the Leibniz rule `TauCeti.StripSobolev.jetBilin`
  (`TauCeti.StripSobolev.jet_bilin`), and is bounded by `‖B‖` times the value of each factor
  times the jet of the other (`TauCeti.StripSobolev.norm_jet_bilin_le`). The jet of a
  composition `f ∘ ξ` is given by the chain rule `TauCeti.StripSobolev.jetComp`
  (`TauCeti.StripSobolev.jet_comp`), whose change between two jets is bounded through the
  derivative of `f` (`TauCeti.StripSobolev.norm_jetComp_sub_jetComp_le`). The derivative of the
  jet of a `C²` map in a direction `e` is the jet of its derivative `∂_e ξ`
  (`TauCeti.StripSobolev.fderiv_jet_apply`).
* The **restricted value** `TauCeti.StripSobolev.restrictValue p T` takes an `Lᵖ` jet on the
  strip to its value on the compact piece `[-T, T] × [0, 1]`, the operator whose compactness is
  Rellich's theorem on the cylinder and on the strip.
* **Multiplication by a function `β(s)`** acts on jets through the coefficient field
  `TauCeti.StripSobolev.cutoffCoeff`, `(ξ, ξ_s, ξ_t) ↦ (β ξ, β ξ_s + β' ξ, β ξ_t)`, the change of
  frame by `β(s) • id` (`TauCeti.StripSobolev.cutoffCoeff_eq_frameJetCoeff` and
  `TauCeti.StripSobolev.jet_frame_eq_frameJetCoeff`), which is multiplicative and additive in
  `β` and essentially bounded on the strip when `β` is `C¹` with `β` and `β'` bounded
  (`TauCeti.StripSobolev.memLp_cutoffCoeff`); it multiplies the `Lᵖ` norm of a jet by at most a
  bound on `|β| + |β'|` (`TauCeti.StripSobolev.eLpNorm_jet_smul_fst_le`). A linear map applied to
  it splits into `β` and `β'` terms (`ContinuousLinearMap.apply_cutoffCoeff`).
* **Translation in the `s` direction** preserves the strip measure
  (`TauCeti.StripSobolev.measurePreserving_add_strip`) and commutes with taking jets
  (`TauCeti.StripSobolev.jet_comp_add`). It acts on `Lᵖ` of the strip by linear isometric
  equivalences (`TauCeti.StripSobolev.translateLp`), an action of the additive group `ℝ`
  (`TauCeti.StripSobolev.translateLp_zero`, `TauCeti.StripSobolev.translateLp_translateLp`,
  `TauCeti.StripSobolev.translateLp_symm`), strongly continuous for `p < ∞`
  (`TauCeti.StripSobolev.continuous_translateLp`).
* For a space `S` of sections with jets in `Lᵖ` (`TauCeti.StripSobolev.HasLpJets`),
  `TauCeti.StripSobolev.jetLp p S` is the `Lᵖ` jet and `TauCeti.StripSobolev.jetClosure p S` the
  closure of the `Lᵖ` jets. For `1 ≤ p < ∞` it is the Sobolev space `W^{1,p}` shared by the strip
  and the cylinder; for `p = ∞` it is only the closure of the jets of `S`, not `W^{1,∞}`. The jets
  of the elements of `S` are dense in it (`TauCeti.StripSobolev.toJetClosure`,
  `TauCeti.StripSobolev.denseRange_toJetClosure`). A bound on the values of the elements of `S` by
  the `Lᵖ` norms of their jets passes to the values of the elements of the closure
  (`TauCeti.StripSobolev.ae_norm_fst_le_of_mem_jetClosure`). When `S` is translation invariant
  (`TauCeti.StripSobolev.IsTranslationInvariant`), translation is a linear isometric equivalence
  of `jetClosure p S` (`TauCeti.StripSobolev.translate`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Lebesgue measure on the strip `ℝ × [0, 1]`, the fundamental domain of the cylinder
`ℝ × S¹`. -/
abbrev stripMeasure : Measure (ℝ × ℝ) := volume.restrict (univ ×ˢ Icc 0 1)

/-- The strip measure is the product of Lebesgue measure on `ℝ` and on `[0, 1]`, so that
integrals over the strip are iterated integrals over the segments `{s} × [0, 1]`. -/
theorem stripMeasure_eq_prod :
    stripMeasure = (volume : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
  unfold stripMeasure
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- A bound of a norm which holds almost everywhere on the strip, which has positive measure, is
nonnegative. -/
theorem nonneg_of_ae_norm_le_stripMeasure {F : Type*} [SeminormedAddCommGroup F]
    {f : ℝ × ℝ → F} {C : ℝ} (h : ∀ᵐ ζ ∂stripMeasure, ‖f ζ‖ ≤ C) : 0 ≤ C := by
  have : NeZero stripMeasure := ⟨by simp [Measure.restrict_eq_zero, Measure.volume_eq_prod]⟩
  obtain ⟨ζ, hζ⟩ := h.exists
  exact (norm_nonneg _).trans hζ

/-- The strip measure is the product of Lebesgue measure on `ℝ` and on `(0, 1]`, the measure of
paths on the segment: the two differ by the null line `ℝ × {0}`. -/
theorem stripMeasure_eq_prod_Ioc :
    stripMeasure = (volume : Measure ℝ).prod (volume.restrict (Ioc (0 : ℝ) 1)) := by
  rw [stripMeasure_eq_prod, Measure.restrict_congr_set (μ := volume (α := ℝ))
    (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm]

/-- The strip measure is Lebesgue measure on the band `ℝ × [0, 1)`: the two differ by the null
line `ℝ × {1}`. -/
theorem stripMeasure_eq_restrict_univ_prod_Ico :
    stripMeasure = volume.restrict ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1) := by
  rw [stripMeasure_eq_prod, Measure.restrict_congr_set (μ := volume (α := ℝ))
    (Ico_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm, Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ]

/-- The strip measure is Lebesgue measure on the open band `ℝ × (0, 1)`: the two differ by the
null lines `ℝ × {0}` and `ℝ × {1}`. -/
theorem stripMeasure_eq_restrict_univ_prod_Ioo :
    stripMeasure = volume.restrict ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) := by
  rw [stripMeasure_eq_prod, Measure.restrict_congr_set (μ := volume (α := ℝ))
    (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm, Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ]

/-- For `p < ∞` and a nonzero space `E`, the space `Lᵖ(ℝ × [0, 1], E)` is nonzero: the unit square
has measure one. -/
theorem nontrivial_Lp_stripMeasure {E : Type*} [NormedAddCommGroup E] [Nontrivial E] {p : ℝ≥0∞}
    (hp : p ≠ ∞) : Nontrivial (Lp E p stripMeasure) := by
  have h : stripMeasure (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
    rw [stripMeasure_eq_prod, Measure.prod_prod]
    simp
  exact (nontrivial_Lp_iff hp).2
    ⟨inferInstance, _, measurableSet_Icc.prod measurableSet_Icc,
      h ▸ one_ne_zero, h ▸ ENNReal.one_ne_top⟩

/-- The jet `(ξ, ∂s ξ, ∂t ξ)` of a map `ξ : ℝ × ℝ → V`. -/
def jet (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) : V × V × V :=
  (ξ z, fderiv ℝ ξ z (1, 0), fderiv ℝ ξ z (0, 1))

/-- The components of the jet. -/
theorem jet_apply (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    jet ξ z = (ξ z, fderiv ℝ ξ z (1, 0), fderiv ℝ ξ z (0, 1)) :=
  (rfl)

/-- The jet bounds the section. -/
theorem norm_le_norm_jet (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) : ‖ξ z‖ ≤ ‖jet ξ z‖ := by
  rw [jet_apply]
  exact norm_fst_le (ξ z, fderiv ℝ ξ z (1, 0), fderiv ℝ ξ z (0, 1))

/-- The jet bounds the `s`-derivative. -/
theorem norm_fderiv_one_zero_le_norm_jet (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ‖fderiv ℝ ξ z (1, 0)‖ ≤ ‖jet ξ z‖ := by
  rw [jet_apply]
  exact (norm_fst_le (fderiv ℝ ξ z (1, 0), fderiv ℝ ξ z (0, 1))).trans
    (norm_snd_le (ξ z, fderiv ℝ ξ z (1, 0), fderiv ℝ ξ z (0, 1)))

/-- The jet bounds the `t`-derivative. -/
theorem norm_fderiv_zero_one_le_norm_jet (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ‖fderiv ℝ ξ z (0, 1)‖ ≤ ‖jet ξ z‖ := by
  rw [jet_apply]
  exact (norm_snd_le (fderiv ℝ ξ z (1, 0), fderiv ℝ ξ z (0, 1))).trans
    (norm_snd_le (ξ z, fderiv ℝ ξ z (1, 0), fderiv ℝ ξ z (0, 1)))

/-- The operator norm of the derivative is at most twice the norm of the jet. -/
theorem norm_fderiv_le_two_mul_norm_jet (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ‖fderiv ℝ ξ z‖ ≤ 2 * ‖jet ξ z‖ := by
  linarith [(fderiv ℝ ξ z).opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one,
    norm_fderiv_one_zero_le_norm_jet ξ z, norm_fderiv_zero_one_le_norm_jet ξ z]

/-- The jet is bounded by the section plus any common bound on the two partial derivatives. -/
theorem norm_jet_le_norm_add_of_le {ξ : ℝ × ℝ → V} {z : ℝ × ℝ} {c : ℝ}
    (h₁ : ‖fderiv ℝ ξ z (1, 0)‖ ≤ c) (h₂ : ‖fderiv ℝ ξ z (0, 1)‖ ≤ c) :
    ‖jet ξ z‖ ≤ ‖ξ z‖ + c := by
  rw [jet_apply, Prod.norm_mk, Prod.norm_mk]
  exact max_le (le_add_of_nonneg_right ((norm_nonneg _).trans h₁))
    (max_le (h₁.trans (le_add_of_nonneg_left (norm_nonneg _)))
      (h₂.trans (le_add_of_nonneg_left (norm_nonneg _))))

/-- The jet is bounded by the section plus the operator norm of the derivative; a converse to
`norm_le_norm_jet` and `norm_fderiv_le_two_mul_norm_jet`. -/
theorem norm_jet_le_norm_add_norm_fderiv (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ‖jet ξ z‖ ≤ ‖ξ z‖ + ‖fderiv ℝ ξ z‖ :=
  norm_jet_le_norm_add_of_le
    (((fderiv ℝ ξ z).le_opNorm_of_le (by simp)).trans_eq (mul_one _))
    (((fderiv ℝ ξ z).le_opNorm_of_le (by simp)).trans_eq (mul_one _))

/-- The jet of `f - g` at a point where both are differentiable is bounded by the `C¹` distance of
`f` and `g` at that point. -/
theorem norm_jet_sub_le {f g : ℝ × ℝ → V} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    ‖jet (f - g) z‖ ≤ ‖f z - g z‖ + ‖fderiv ℝ f z - fderiv ℝ g z‖ := by
  simpa [fderiv_sub hf hg] using norm_jet_le_norm_add_norm_fderiv (f - g) z

/-- The jet of `f - g` is bounded by the sum of the `C¹` distances of `f` and of `g` from a value
`y` and a derivative `L`, such as those of a stationary cylinder. -/
theorem norm_jet_sub_le_add {f g : ℝ × ℝ → V} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (y : V) (L : ℝ × ℝ →L[ℝ] V) :
    ‖jet (f - g) z‖ ≤
      ‖f z - y‖ + ‖fderiv ℝ f z - L‖ + (‖g z - y‖ + ‖fderiv ℝ g z - L‖) := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (f z) y (g z)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ f z) L (fderiv ℝ g z)
  rw [norm_sub_rev y] at h₁
  rw [norm_sub_rev L] at h₂
  linarith [norm_jet_sub_le hf hg]

variable {ξ η : ℝ × ℝ → V}

/-- The jet of a map of class `C^(n+1)` is of class `C^n`. -/
theorem contDiff_jet {n : WithTop ℕ∞} (hξ : ContDiff ℝ (n + 1) ξ) : ContDiff ℝ n (jet ξ) := by
  have h1 : ContDiff ℝ n (fderiv ℝ ξ) := hξ.fderiv_right le_rfl
  rw [funext (jet_apply ξ)]
  exact (hξ.of_le le_self_add).prodMk
    ((h1.clm_apply contDiff_const).prodMk (h1.clm_apply contDiff_const))

/-- The jet of a `C¹` map is continuous. -/
theorem continuous_jet (hξ : ContDiff ℝ 1 ξ) : Continuous (jet ξ) :=
  (contDiff_jet (n := 0) (by simpa using hξ)).continuous

/-- The jet of a map that is `C¹` on an open set is continuous there. -/
theorem continuousOn_jet {s : Set (ℝ × ℝ)} (hs : IsOpen s) (hξ : ContDiffOn ℝ 1 ξ s) :
    ContinuousOn (jet ξ) s := by
  have hd := hξ.continuousOn_fderiv_of_isOpen hs le_rfl
  exact (hξ.continuousOn.prodMk ((hd.clm_apply continuousOn_const).prodMk
    (hd.clm_apply continuousOn_const))).congr fun z _ ↦ jet_apply ξ z

/-- The jet of a map that is `C¹` on an open set `s`, extended by zero off `s`, is almost
everywhere strongly measurable for every measure. -/
theorem aestronglyMeasurable_indicator_jet {s : Set (ℝ × ℝ)} (hs : IsOpen s)
    (hξ : ContDiffOn ℝ 1 ξ s) {μ : Measure (ℝ × ℝ)} :
    AEStronglyMeasurable (s.indicator (jet ξ)) μ :=
  (aestronglyMeasurable_indicator_iff hs.measurableSet).2
    ((continuousOn_jet hs hξ).aestronglyMeasurable hs.measurableSet)

/-- The jet is additive on differentiable maps. -/
theorem jet_add (hξ : Differentiable ℝ ξ) (hη : Differentiable ℝ η) :
    jet (ξ + η) = jet ξ + jet η := by
  funext z
  simp [jet, fderiv_add (hξ z) (hη z)]

/-- The jet of a difference of differentiable maps is the difference of their jets. -/
theorem jet_sub (hξ : Differentiable ℝ ξ) (hη : Differentiable ℝ η) :
    jet (ξ - η) = jet ξ - jet η := by
  funext z
  simp [jet, fderiv_sub (hξ z) (hη z)]

/-- The jet commutes with scalar multiplication. -/
theorem jet_smul (c : ℝ) (ξ : ℝ × ℝ → V) : jet (c • ξ) = c • jet ξ := by
  funext z
  simp [jet, fderiv_const_smul_field]

/-- The jet of a section vanishing for `s ∉ (a, b)` vanishes for `s ∉ [a, b]`. -/
theorem jet_eq_zero_of_notMem_Icc {a b : ℝ} (hvan : ∀ s t, s ∉ Ioo a b → ξ (s, t) = 0)
    {z : ℝ × ℝ} (hz : z.1 ∉ Icc a b) : jet ξ z = 0 := by
  have h : ξ =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_fst).mem_nhds hz] with w hw
    exact hvan w.1 w.2 fun h ↦ hw (Ioo_subset_Icc_self h)
  simp [jet, h.fderiv_eq, h.eq_of_nhds]

omit [NormedSpace ℝ V] in
/-- A section vanishing for `|s| ≥ R` vanishes for `s ∉ (-R, R)`. -/
theorem eq_zero_of_notMem_Ioo_neg {R : ℝ} (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) (s t : ℝ)
    (hs : s ∉ Ioo (-R) R) : ξ (s, t) = 0 :=
  hR s t (by rwa [mem_Ioo, ← abs_lt, not_lt] at hs)

/-- **The jet of a section cut off in `s`.** If `β` has derivative `β'` at `z.1` and `ξ` is
differentiable at `z`, then the jet of `w ↦ β(w.1) ξ w` at `z` is `β(z.1) (ξ, ∂s ξ, ∂t ξ)` plus
`(0, β' ξ z, 0)`: the factor only differentiates in the `s` direction. -/
theorem jet_smul_fst {β : ℝ → ℝ} {β' : ℝ} {z : ℝ × ℝ} (hβ : HasDerivAt β β' z.1)
    (hξ : DifferentiableAt ℝ ξ z) :
    jet (fun w ↦ β w.1 • ξ w) z = β z.1 • jet ξ z + (0, β' • ξ z, 0) := by
  have hd : HasFDerivAt (fun w : ℝ × ℝ ↦ β w.1 • ξ w) _ z :=
    (hβ.hasFDerivAt.comp z hasFDerivAt_fst).smul hξ.hasFDerivAt
  simp only [jet_apply, hd.fderiv]
  ext <;> simp [add_comm]

/-! ### The Leibniz rule on jets -/

section Bilin

variable {V' W : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup W]
  [NormedSpace ℝ W] (B : V →L[ℝ] V' →L[ℝ] W)

/-- The **Leibniz rule on jets**: the jet of `z ↦ B (ξ z) (η z)` in terms of the jets
`a = (ξ, ξ_s, ξ_t)` and `b = (η, η_s, η_t)`, that is,
`(B(ξ, η), B(ξ_s, η) + B(ξ, η_s), B(ξ_t, η) + B(ξ, η_t))` (`TauCeti.StripSobolev.jet_bilin`). -/
def jetBilin (a : V × V × V) (b : V' × V' × V') : W × W × W :=
  (B a.1 b.1, B a.2.1 b.1 + B a.1 b.2.1, B a.2.2 b.1 + B a.1 b.2.2)

theorem jetBilin_def (a : V × V × V) (b : V' × V' × V') :
    jetBilin B a b = (B a.1 b.1, B a.2.1 b.1 + B a.1 b.2.1, B a.2.2 b.1 + B a.1 b.2.2) :=
  (rfl)

/-- The Leibniz rule on jets is jointly continuous. -/
theorem continuous_jetBilin :
    Continuous fun ab : (V × V × V) × (V' × V' × V') ↦ jetBilin B ab.1 ab.2 := by
  simp only [jetBilin_def]
  fun_prop

/-- Each component of the jet of a product pairs a component of one jet with the value of the
other factor. -/
theorem norm_jetBilin_le (a : V × V × V) (b : V' × V' × V') :
    ‖jetBilin B a b‖ ≤ ‖B‖ * (‖a.1‖ * ‖b‖ + ‖a‖ * ‖b.1‖) := by
  have hB (x : V) (y : V') : ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ := B.le_opNorm₂ x y
  have ha₂ : ‖a.2.1‖ ≤ ‖a‖ := (norm_fst_le a.2).trans (norm_snd_le a)
  have ha₃ : ‖a.2.2‖ ≤ ‖a‖ := (norm_snd_le a.2).trans (norm_snd_le a)
  have hb₁ : ‖b.1‖ ≤ ‖b‖ := norm_fst_le b
  have hb₂ : ‖b.2.1‖ ≤ ‖b‖ := (norm_fst_le b.2).trans (norm_snd_le b)
  have hb₃ : ‖b.2.2‖ ≤ ‖b‖ := (norm_snd_le b.2).trans (norm_snd_le b)
  have hterm {x : V} {y : V'} (hx : ‖x‖ ≤ ‖a‖) (hy : ‖y‖ ≤ ‖b‖) :
      ‖B x b.1 + B a.1 y‖ ≤ ‖B‖ * (‖a.1‖ * ‖b‖ + ‖a‖ * ‖b.1‖) :=
    calc ‖B x b.1 + B a.1 y‖ ≤ ‖B x b.1‖ + ‖B a.1 y‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖x‖ * ‖b.1‖ + ‖B‖ * ‖a.1‖ * ‖y‖ := add_le_add (hB _ _) (hB _ _)
      _ = ‖B‖ * (‖a.1‖ * ‖y‖ + ‖x‖ * ‖b.1‖) := by ring
      _ ≤ ‖B‖ * (‖a.1‖ * ‖b‖ + ‖a‖ * ‖b.1‖) := by gcongr
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · calc ‖B a.1 b.1‖ ≤ ‖B‖ * ‖a.1‖ * ‖b.1‖ := hB _ _
      _ ≤ ‖B‖ * (‖a.1‖ * ‖b‖ + ‖a‖ * ‖b.1‖) := by
        rw [mul_assoc]
        gcongr
        exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · exact hterm ha₂ hb₂
  · exact hterm ha₃ hb₃

/-- **The Leibniz rule.** The jet of the product `z ↦ B (ξ z) (η z)` of two maps differentiable at
`z` is `TauCeti.StripSobolev.jetBilin B` of their jets. -/
theorem jet_bilin {ξ : ℝ × ℝ → V} {η : ℝ × ℝ → V'} {z : ℝ × ℝ} (hξ : DifferentiableAt ℝ ξ z)
    (hη : DifferentiableAt ℝ η z) :
    jet (fun z ↦ B (ξ z) (η z)) z = jetBilin B (jet ξ z) (jet η z) := by
  simp [jet_apply, jetBilin_def, B.fderiv_of_bilinear hξ hη, add_comm]

/-- **The pointwise product estimate.** The jet of the product `z ↦ B (ξ z) (η z)` of two maps
differentiable at `z` is bounded by `‖B‖` times the value of each factor times the jet of the
other. -/
theorem norm_jet_bilin_le {ξ : ℝ × ℝ → V} {η : ℝ × ℝ → V'} {z : ℝ × ℝ}
    (hξ : DifferentiableAt ℝ ξ z) (hη : DifferentiableAt ℝ η z) :
    ‖jet (fun z ↦ B (ξ z) (η z)) z‖ ≤ ‖B‖ * (‖ξ z‖ * ‖jet η z‖ + ‖jet ξ z‖ * ‖η z‖) := by
  rw [jet_bilin B hξ hη]
  simpa only [jet_apply] using norm_jetBilin_le B (jet ξ z) (jet η z)

end Bilin

section Comp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The **chain rule on jets**: the jet of `f ∘ ξ` in terms of the jet `a = (ξ, ξ_s, ξ_t)`, that
is, `(f ξ, Df(ξ) ξ_s, Df(ξ) ξ_t)` (`TauCeti.StripSobolev.jet_comp`). -/
def jetComp (f : V → W) (a : V × V × V) : W × W × W :=
  (f a.1, fderiv ℝ f a.1 a.2.1, fderiv ℝ f a.1 a.2.2)

theorem jetComp_def (f : V → W) (a : V × V × V) :
    jetComp f a = (f a.1, fderiv ℝ f a.1 a.2.1, fderiv ℝ f a.1 a.2.2) :=
  (rfl)

/-- The chain rule on jets is continuous for a `C¹` map. -/
theorem continuous_jetComp {f : V → W} (hf : ContDiff ℝ 1 f) : Continuous (jetComp f) := by
  have h := (hf.continuous_fderiv one_ne_zero).comp (continuous_fst (X := V) (Y := V × V))
  rw [show jetComp f = _ from funext (jetComp_def f)]
  exact (hf.continuous.comp continuous_fst).prodMk
    ((h.clm_apply (continuous_fst.comp continuous_snd)).prodMk
      (h.clm_apply (continuous_snd.comp continuous_snd)))

/-- The chain rule on jets sends the zero jet to zero when `f 0 = 0`. -/
@[simp]
theorem jetComp_zero {f : V → W} (hf0 : f 0 = 0) : jetComp f 0 = 0 := by
  simp [jetComp_def, hf0]

/-- **The chain rule.** The jet of `f ∘ ξ`, for `ξ` differentiable at `z` and `f` differentiable at
`ξ z`, is `TauCeti.StripSobolev.jetComp f` of the jet of `ξ`. -/
theorem jet_comp {f : V → W} {ξ : ℝ × ℝ → V} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f (ξ z))
    (hξ : DifferentiableAt ℝ ξ z) : jet (f ∘ ξ) z = jetComp f (jet ξ z) := by
  simp [jet_apply, jetComp_def, fderiv_comp z hf hξ]

/-- **The pointwise difference estimate for the chain rule.** If `‖Df(a₁)‖ ≤ L` and
`‖f a₁ - f b₁‖ ≤ L ‖a₁ - b₁‖` for the values `a₁`, `b₁` of two jets `a` and `b`, then the chain
rule changes by at most `L ‖a - b‖ + ‖Df(a₁) - Df(b₁)‖ ‖b‖`: each derivative term is the derivative
at `a₁` of the difference of the derivatives of the jets, plus the difference of the derivatives
of `f` applied to a derivative of `b`. -/
theorem norm_jetComp_sub_jetComp_le {f : V → W} {a b : V × V × V} {L : ℝ}
    (hL : ‖fderiv ℝ f a.1‖ ≤ L) (hfL : ‖f a.1 - f b.1‖ ≤ L * ‖a.1 - b.1‖) :
    ‖jetComp f a - jetComp f b‖ ≤
      L * ‖a - b‖ + ‖fderiv ℝ f a.1 - fderiv ℝ f b.1‖ * ‖b‖ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hD : 0 ≤ ‖fderiv ℝ f a.1 - fderiv ℝ f b.1‖ * ‖b‖ := by positivity
  have hterm {x y : V} (hxy : ‖x - y‖ ≤ ‖a - b‖) (hy : ‖y‖ ≤ ‖b‖) :
      ‖fderiv ℝ f a.1 x - fderiv ℝ f b.1 y‖ ≤
        L * ‖a - b‖ + ‖fderiv ℝ f a.1 - fderiv ℝ f b.1‖ * ‖b‖ :=
    calc ‖fderiv ℝ f a.1 x - fderiv ℝ f b.1 y‖
        = ‖fderiv ℝ f a.1 (x - y) + (fderiv ℝ f a.1 - fderiv ℝ f b.1) y‖ := by
          rw [map_sub, sub_apply, sub_add_sub_cancel]
      _ ≤ ‖fderiv ℝ f a.1‖ * ‖x - y‖ + ‖fderiv ℝ f a.1 - fderiv ℝ f b.1‖ * ‖y‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.le_opNorm _ _))
      _ ≤ _ := add_le_add (mul_le_mul hL hxy (norm_nonneg _) hL0) (by gcongr)
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · calc ‖f a.1 - f b.1‖ ≤ L * ‖a.1 - b.1‖ := hfL
      _ ≤ L * ‖a - b‖ := by gcongr; exact norm_fst_le (a - b)
      _ ≤ _ := le_add_of_nonneg_right hD
  · exact hterm ((norm_fst_le (a - b).2).trans (norm_snd_le (a - b)))
      ((norm_fst_le b.2).trans (norm_snd_le b))
  · exact hterm ((norm_snd_le (a - b).2).trans (norm_snd_le (a - b)))
      ((norm_snd_le b.2).trans (norm_snd_le b))

end Comp

/-- **The jet commutes with derivatives.** For a map `u` of class `C²` at `z` and a direction `e`,
the derivative at `z` of the jet `(u, ∂s u, ∂t u)` in the direction `e` is the jet of the
directional derivative `∂_e u`. -/
theorem fderiv_jet_apply {u : ℝ × ℝ → V} {z : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u z) (e : ℝ × ℝ) :
    fderiv ℝ (jet u) z e = jet (fun w ↦ fderiv ℝ u w e) z := by
  have hd (a : ℝ × ℝ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w a) z :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have h := ((hu.differentiableAt two_ne_zero).hasFDerivAt.prodMk
    ((hd (1, 0)).hasFDerivAt.prodMk (hd (0, 1)).hasFDerivAt)).fderiv
  have hj : jet u = fun w ↦ (u w, fderiv ℝ u w (1, 0), fderiv ℝ u w (0, 1)) :=
    funext (jet_apply u)
  have hn : minSmoothness ℝ 2 ≤ 2 := by simp [minSmoothness_of_isRCLikeNormedField]
  rw [hj, h, jet_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    fderiv_fderiv_apply_comm hu hn (1, 0) e, fderiv_fderiv_apply_comm hu hn (0, 1) e]

/-- The jet of a section vanishing for `|s| ≥ R` vanishes for `|s| > R`. -/
theorem jet_eq_zero_of_lt_abs {R : ℝ} (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) {z : ℝ × ℝ}
    (hz : R < |z.1|) : jet ξ z = 0 :=
  jet_eq_zero_of_notMem_Icc (eq_zero_of_notMem_Ioo_neg hR) (by rwa [mem_Icc, ← abs_le, not_le])

omit [NormedSpace ℝ V] in
/-- A section bounded on `[-R, R] × [0, 1]` and vanishing for `|s| > R` lies in every `Lᵖ` of the
strip. -/
theorem memLp_stripMeasure_of_bound_of_eq_zero {u : ℝ × ℝ → V}
    (hu : AEStronglyMeasurable u stripMeasure) {C R : ℝ}
    (hC : ∀ z ∈ Icc (-R) R ×ˢ Icc 0 1, ‖u z‖ ≤ C) (hR : ∀ z : ℝ × ℝ, R < |z.1| → u z = 0)
    (p : ℝ≥0∞) : MemLp u p stripMeasure := by
  set K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 1
  have hK : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hae : u =ᵐ[stripMeasure] K.indicator u := by
    refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Icc) fun z hz ↦ ?_
    by_cases hzR : |z.1| ≤ R
    · rw [indicator_of_mem (show z ∈ K from ⟨abs_le.1 hzR, hz.2⟩)]
    · rw [hR z (not_le.1 hzR), indicator_apply_eq_zero.2 fun _ ↦ hR z (not_le.1 hzR)]
  refine (memLp_congr_ae hae).2 ((memLp_indicator_iff_restrict hK.nullMeasurableSet).2 ?_)
  have : IsFiniteMeasure (stripMeasure.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ, stripMeasure, Measure.restrict_apply hK]
    exact (measure_mono inter_subset_left).trans_lt
      ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)⟩
  exact MemLp.of_bound hu.restrict C ((ae_restrict_mem hK).mono hC)

omit [NormedSpace ℝ V] in
/-- A continuous section vanishing for `|s| > R` is bounded on the strip `ℝ × [0, 1]`. -/
theorem exists_forall_mem_strip_norm_le {u : ℝ × ℝ → V} (hu : Continuous u) {R : ℝ}
    (hR : ∀ z : ℝ × ℝ, R < |z.1| → u z = 0) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ‖u z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-R) R ×ˢ Icc (0 : ℝ) 1) hu.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z hz ↦ ?_⟩
  by_cases hzR : R < |z.1|
  · rw [hR z hzR, norm_zero]
    exact le_max_right _ _
  · exact (hC z ⟨abs_le.1 (not_lt.1 hzR), hz.2⟩).trans (le_max_left _ _)

omit [NormedSpace ℝ V] in
/-- A continuous section vanishing for `|s| > R` lies in every `Lᵖ` of the strip. -/
theorem memLp_stripMeasure_of_continuous {u : ℝ × ℝ → V} (hu : Continuous u) {R : ℝ}
    (hR : ∀ z : ℝ × ℝ, R < |z.1| → u z = 0) (p : ℝ≥0∞) : MemLp u p stripMeasure := by
  obtain ⟨C, -, hC⟩ := exists_forall_mem_strip_norm_le hu hR
  exact memLp_stripMeasure_of_bound_of_eq_zero hu.aestronglyMeasurable
    (fun z hz ↦ hC z ⟨mem_univ _, hz.2⟩) hR p

/-- A product section `φ(s) ψ(t)`, with `φ` continuous of compact support and `ψ` continuous,
lies in every `Lᵖ` of the strip. -/
theorem memLp_smul_of_hasCompactSupport {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {ψ : ℝ → V} (hψ : Continuous ψ) (p : ℝ≥0∞) :
    MemLp (fun z : ℝ × ℝ ↦ φ z.1 • ψ z.2) p stripMeasure := by
  obtain ⟨R, -, hR⟩ := hφc.exists_pos_le_norm
  exact memLp_stripMeasure_of_continuous (u := fun z : ℝ × ℝ ↦ φ z.1 • ψ z.2)
    ((hφ.comp continuous_fst).smul (hψ.comp continuous_snd)) (R := R)
    (fun z hz ↦ by rw [hR z.1 (by rw [Real.norm_eq_abs]; exact hz.le), zero_smul]) p

omit [NormedSpace ℝ V] in
/-- The variation `z ↦ Y (t, u z) (δ z)` of a continuous field `Y (t, x)` vanishing for `x` outside
a compact set lies in `Lᵖ` of the strip when `δ` does. -/
theorem memLp_apply_of_eventually_eq_zero {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {Y : ℝ × V → W →L[ℝ] W} (hY : Continuous Y)
    (hYc : ∀ᶠ p in comap Prod.snd (cocompact V), Y p = 0) {u : ℝ × ℝ → V} (hu : Continuous u)
    {δ : ℝ × ℝ → W} {p : ℝ≥0∞} (hδ : MemLp δ p stripMeasure) :
    MemLp (fun z ↦ Y (z.2, u z) (δ z)) p stripMeasure := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_forall_norm_le_of_eventually_eq_zero
      hY.continuousOn hYc
  have hYu : Continuous fun z : ℝ × ℝ ↦ Y (z.2, u z) := hY.comp (continuous_snd.prodMk hu)
  refine hδ.of_le_mul (c := C) ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
    (g := fun (L : W →L[ℝ] W) v ↦ L v) hYu.aestronglyMeasurable hδ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  exact (Y (z.2, u z)).le_of_opNorm_le (hC z.2 hz.2 (u z)) (δ z)

/-- For a section vanishing for `|s| ≥ R`, a continuous function vanishing wherever the jet of the
section vanishes is integrable on the strip. -/
theorem integrable_of_jet_eq_zero {E : Type*} [NormedAddCommGroup E] {R : ℝ}
    (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) {F : ℝ × ℝ → E} (hF : Continuous F)
    (h0 : ∀ z, jet ξ z = 0 → F z = 0) : Integrable F stripMeasure :=
  memLp_one_iff_integrable.1 <|
    memLp_stripMeasure_of_continuous hF (fun z hz ↦ h0 z (jet_eq_zero_of_lt_abs hR hz)) 1

/-- The jet of a `C¹` map vanishing for `|s|` large is in `Lᵖ` on the strip for every `p`. -/
theorem memLp_jet_of_contDiff (hξ : ContDiff ℝ 1 ξ) {R : ℝ}
    (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) {p : ℝ≥0∞} : MemLp (jet ξ) p stripMeasure :=
  memLp_stripMeasure_of_continuous (continuous_jet hξ) (fun _ hz ↦ jet_eq_zero_of_lt_abs hR hz) p

/-- For a section vanishing for `s ∉ (a, b)`, the integral over the strip of a function vanishing
wherever the jet of the section vanishes is its integral over `[a, b] × [0, 1]`. -/
theorem integral_strip_eq_setIntegral_Icc_of_jet_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hvan : ∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) {F : ℝ × ℝ → E}
    (hF : ∀ z, jet ξ z = 0 → F z = 0) :
    ∫ z, F z ∂stripMeasure = ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, F z :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc)
    (prod_mono (subset_univ _) subset_rfl) fun z hz ↦
      hF z (jet_eq_zero_of_notMem_Icc hvan fun h ↦ hz.2 ⟨h, hz.1.2⟩)

/-- For a section vanishing for `|s| ≥ R`, the integral over the strip of a function vanishing
wherever the jet of the section vanishes is its integral over `[-R, R] × [0, 1]`. -/
theorem integral_strip_eq_setIntegral_of_jet_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ} (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) {F : ℝ × ℝ → E}
    (hF : ∀ z, jet ξ z = 0 → F z = 0) :
    ∫ z, F z ∂stripMeasure = ∫ z in Icc (-R) R ×ˢ Icc (0 : ℝ) 1, F z :=
  integral_strip_eq_setIntegral_Icc_of_jet_eq_zero (eq_zero_of_notMem_Ioo_neg hR) hF

/-! ### The restricted value -/

section RestrictValue

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The value of an `Lᵖ` jet on the strip, restricted to the compact piece `[-T, T] × [0, 1]`. -/
def restrictValue (T : ℝ) :
    Lp (V × V × V) p stripMeasure →L[ℝ]
      Lp V p (stripMeasure.restrict (Icc (-T) T ×ˢ Icc 0 1)) :=
  (LpToLpRestrictCLM (ℝ × ℝ) V ℝ stripMeasure p (Icc (-T) T ×ˢ Icc 0 1)).comp
    ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure)

/-- The restricted value of an `Lᵖ` jet is represented by the first component of the jet. -/
theorem coeFn_restrictValue (T : ℝ) (f : Lp (V × V × V) p stripMeasure) :
    restrictValue p T f =ᵐ[stripMeasure.restrict (Icc (-T) T ×ˢ Icc 0 1)] fun z ↦ (f z).1 :=
  (LpToLpRestrictCLM_coeFn ℝ _ _).trans
    (ae_restrict_of_ae ((ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL f))

end RestrictValue

/-! ### Multiplication by a function of `s` -/

section Cutoff

variable (V) in
/-- The map `(a, b, c) ↦ (0, a, 0)` on jets, moving the value into the `s`-derivative slot. -/
def sSlot : V × V × V →L[ℝ] V × V × V :=
  (ContinuousLinearMap.inr ℝ V (V × V)).comp
    ((ContinuousLinearMap.inl ℝ V V).comp (ContinuousLinearMap.fst ℝ V (V × V)))

/-- `sSlot V` moves the value of a jet into the `s`-derivative slot. -/
@[simp]
theorem sSlot_apply (v : V × V × V) : sSlot V v = (0, v.1, 0) := by
  simp [sSlot]

/-- `sSlot V` does not increase norms. -/
theorem norm_sSlot_apply_le (v : V × V × V) : ‖sSlot V v‖ ≤ ‖v‖ := by
  simp [Prod.norm_def]

variable (V) in
/-- `sSlot V` has operator norm at most `1`. -/
theorem opNorm_sSlot_le : ‖sSlot V‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa using norm_sSlot_apply_le v

variable (V) in
/-- The coefficient field of multiplication by a function `β(s)` of the first variable, acting
on jets: `(ξ, ξ_s, ξ_t) ↦ (β ξ, β ξ_s + β' ξ, β ξ_t)`. On the jet of a section `ξ` it is the jet
of `β(s) ξ`: it is the change of frame by `β(s) • id`
(`TauCeti.StripSobolev.cutoffCoeff_eq_frameJetCoeff`), so
`TauCeti.StripSobolev.jet_frame_eq_frameJetCoeff` applies. -/
def cutoffCoeff (β : ℝ → ℝ) (z : ℝ × ℝ) : V × V × V →L[ℝ] V × V × V :=
  β z.1 • ContinuousLinearMap.id ℝ (V × V × V) + deriv β z.1 • sSlot V

/-- Multiplication by `β(s)` is `β(s)` times the identity plus `β'(s)` times `sSlot V`. -/
theorem cutoffCoeff_def (β : ℝ → ℝ) (z : ℝ × ℝ) :
    cutoffCoeff V β z = β z.1 • ContinuousLinearMap.id ℝ (V × V × V) + deriv β z.1 • sSlot V :=
  (rfl)

/-- The components of `cutoffCoeff V β z v`. -/
@[simp]
theorem cutoffCoeff_apply (β : ℝ → ℝ) (z : ℝ × ℝ) (v : V × V × V) :
    cutoffCoeff V β z v = (β z.1 • v.1, β z.1 • v.2.1 + deriv β z.1 • v.1, β z.1 • v.2.2) := by
  obtain ⟨a, b, c⟩ := v
  simp [cutoffCoeff]

/-- A linear map `L` applied to the jet `cutoffCoeff V β z v` is `β` times `L v` plus `β'` times
`L` applied to the value of `v` placed in the `s`-derivative slot. -/
theorem _root_.ContinuousLinearMap.apply_cutoffCoeff {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (L : V × V × V →L[ℝ] W) (β : ℝ → ℝ) (z : ℝ × ℝ) (v : V × V × V) :
    L (cutoffCoeff V β z v) = β z.1 • L v + deriv β z.1 • L (0, v.1, 0) := by
  simp only [cutoffCoeff_def, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, sSlot_apply, map_add, map_smul]

/-- Where `β` is locally constant, equal to `b`, multiplication by `β(s)` is multiplication by `b`:
the derivative term vanishes. -/
theorem cutoffCoeff_of_eventuallyEq {β : ℝ → ℝ} {b : ℝ} {z : ℝ × ℝ}
    (h : β =ᶠ[𝓝 z.1] fun _ ↦ b) : cutoffCoeff V β z = b • ContinuousLinearMap.id ℝ (V × V × V) := by
  rw [cutoffCoeff_def, h.eq_of_nhds, h.deriv_eq, deriv_const, zero_smul, add_zero]

/-- Multiplication by `β(s)` followed by multiplication by `γ(s)` is multiplication by
`β(s) γ(s)`. -/
theorem cutoffCoeff_comp_cutoffCoeff {β γ : ℝ → ℝ} {z : ℝ × ℝ} (hβ : DifferentiableAt ℝ β z.1)
    (hγ : DifferentiableAt ℝ γ z.1) :
    (cutoffCoeff V β z).comp (cutoffCoeff V γ z) = cutoffCoeff V (β * γ) z := by
  have h : deriv (β * γ) z.1 = deriv β z.1 * γ z.1 + β z.1 * deriv γ z.1 :=
    (hβ.hasDerivAt.mul hγ.hasDerivAt).deriv
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, cutoffCoeff_apply, Pi.mul_apply, h, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> module

/-- Multiplication by `β(s)` plus multiplication by `γ(s)` is multiplication by `β(s) + γ(s)`. -/
theorem cutoffCoeff_add_cutoffCoeff {β γ : ℝ → ℝ} {z : ℝ × ℝ} (hβ : DifferentiableAt ℝ β z.1)
    (hγ : DifferentiableAt ℝ γ z.1) :
    cutoffCoeff V β z + cutoffCoeff V γ z = cutoffCoeff V (β + γ) z := by
  have h : deriv (β + γ) z.1 = deriv β z.1 + deriv γ z.1 :=
    (hβ.hasDerivAt.add hγ.hasDerivAt).deriv
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, cutoffCoeff_apply, Pi.add_apply, h, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> module

/-- Multiplication by the constant function `1` is the identity. -/
@[simp]
theorem cutoffCoeff_one (z : ℝ × ℝ) :
    cutoffCoeff V 1 z = ContinuousLinearMap.id ℝ (V × V × V) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [cutoffCoeff, Pi.one_def]

/-- The coefficient of multiplication by `β(s)` has norm at most `|β(s)| + |β'(s)|`. -/
theorem norm_cutoffCoeff_le (β : ℝ → ℝ) (z : ℝ × ℝ) :
    ‖cutoffCoeff V β z‖ ≤ |β z.1| + |deriv β z.1| := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
  · exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  · exact mul_le_of_le_one_right (abs_nonneg _) (opNorm_sSlot_le V)

/-- Multiplication by a function `β(s)` with `|β| + |β'| ≤ B` multiplies the `Lᵖ` norm of the jet of
a map on the strip by at most `B`. -/
theorem eLpNorm_jet_smul_fst_le {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) {B : ℝ}
    (hβB : ∀ s, |β s| + |deriv β s| ≤ B) (hξ : ContDiff ℝ 1 ξ) (p : ℝ≥0∞) :
    eLpNorm (jet fun z ↦ β z.1 • ξ z) p stripMeasure ≤
      ENNReal.ofReal B * eLpNorm (jet ξ) p stripMeasure := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (continuous_jet ((hβ.comp contDiff_fst).smul hξ)).aestronglyMeasurable (.of_forall fun z ↦ ?_) p
  have hz : jet (fun w ↦ β w.1 • ξ w) z = cutoffCoeff V β z (jet ξ z) := by
    rw [jet_smul_fst (hβ.differentiable one_ne_zero z.1).hasDerivAt
      (hξ.differentiable one_ne_zero z), cutoffCoeff_apply, jet_apply]
    simp
  exact (congrArg norm hz).trans_le
    ((cutoffCoeff V β z).le_of_opNorm_le ((norm_cutoffCoeff_le β z).trans (hβB z.1)) _)

/-- For a `C¹` function `β` with `β` and `β'` bounded, the coefficient field of multiplication by
`β(s)` is essentially bounded. -/
theorem memLp_cutoffCoeff {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) {B : ℝ} (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) : MemLp (cutoffCoeff V β) ∞ stripMeasure := by
  have hc : Continuous (cutoffCoeff V β) :=
    ((hβ.continuous.comp continuous_fst).smul continuous_const).add
      (((hβ.continuous_deriv le_rfl).comp continuous_fst).smul continuous_const)
  exact memLp_top_of_bound hc.aestronglyMeasurable (B + B) (ae_of_all _ fun z ↦
    (norm_cutoffCoeff_le β z).trans (add_le_add (hβB _) (hβ'B _)))

end Cutoff

/-! ### Translation in the `s` direction -/

/-- Translation by `a` in the `s` direction preserves the strip measure. -/
theorem measurePreserving_add_strip (a : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ ↦ z + (a, 0)) stripMeasure stripMeasure := by
  -- `volume` on `ℝ × ℝ` is `volume.prod volume`, whose translation invariance is an instance.
  have h : MeasurePreserving (fun z : ℝ × ℝ ↦ z + (a, 0)) volume volume :=
    measurePreserving_add_right (volume.prod volume) (a, 0)
  replace h := h.restrict_preimage
    (MeasurableSet.univ.prod (measurableSet_Icc (a := (0 : ℝ)) (b := 1)))
  have hpre : (fun z : ℝ × ℝ ↦ z + (a, 0)) ⁻¹' (univ ×ˢ Icc (0 : ℝ) 1) =
      univ ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp
  rwa [hpre] at h

/-- The jet of a translate is the translate of the jet. -/
theorem jet_comp_add (a : ℝ) (z : ℝ × ℝ) :
    jet (fun w ↦ ξ (w + (a, 0))) z = jet ξ (z + (a, 0)) := by
  simp only [jet_apply, fderiv_comp_add_right]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Translation by `a` in the `s` direction, on `Lᵖ` of the strip, as a linear isometric
equivalence with inverse the translation by `-a`. -/
def translateLp (a : ℝ) : Lp E p stripMeasure ≃ₗᵢ[ℝ] Lp E p stripMeasure :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_add_strip a)
    (measurePreserving_add_strip (-a)) (EventuallyEq.of_eq (funext fun z ↦ by ext <;> simp))

/-- `translateLp a` is the composition with the translation by `a`. -/
theorem translateLp_apply (a : ℝ) (x : Lp E p stripMeasure) :
    translateLp a x = Lp.compMeasurePreserving _ (measurePreserving_add_strip a) x :=
  Lp.compMeasurePreservingₗᵢEquiv_apply ℝ _ _ _ x

/-- The translate of an `Lᵖ` class is represented by the translate of its representative. -/
theorem coeFn_translateLp (a : ℝ) (x : Lp E p stripMeasure) :
    translateLp a x =ᵐ[stripMeasure] fun z ↦ x (z + (a, 0)) := by
  rw [translateLp_apply]
  exact Lp.coeFn_compMeasurePreserving _ _

/-- Translation by `a`, then by `b`, is translation by `a + b`. -/
@[simp]
theorem translateLp_translateLp (a b : ℝ) (x : Lp E p stripMeasure) :
    translateLp a (translateLp b x) = translateLp (a + b) x := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateLp a (translateLp b x), coeFn_translateLp (a + b) x,
    (measurePreserving_add_strip a).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateLp b x)] with z h₁ h₂ h₃
  simp only [Function.comp_apply] at h₃
  rw [h₁, h₂, h₃, add_assoc]
  simp

/-- Translation by `0` is the identity. -/
@[simp]
theorem translateLp_zero (x : Lp E p stripMeasure) : translateLp 0 x = x := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateLp 0 x] with z hz
  rwa [Prod.mk_zero_zero, add_zero] at hz

/-- The inverse of translation by `a` is translation by `-a`. -/
@[simp]
theorem translateLp_symm (a : ℝ) : (translateLp (E := E) (p := p) a).symm = translateLp (-a) :=
  LinearIsometryEquiv.ext fun x ↦ (LinearIsometryEquiv.symm_apply_eq _).2 <| by
    rw [translateLp_translateLp, add_neg_cancel, translateLp_zero]

/-- **Translation is strongly continuous** on `Lᵖ` of the strip for `p < ∞`: the translates
`translateLp a x` of a fixed `Lᵖ` class depend continuously on `a`. -/
theorem continuous_translateLp (hp : p ≠ ∞) (x : Lp E p stripMeasure) :
    Continuous fun a : ℝ ↦ translateLp a x := by
  let T : ℝ → C(ℝ × ℝ, ℝ × ℝ) := fun a ↦ ⟨(· + (a, 0)), by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <| by
    dsimp only [T, Function.uncurry_apply_pair, ContinuousMap.coe_mk]
    fun_prop
  simp only [translateLp_apply]
  -- `⇑(T a)` unfolds to the translation `(· + (a, 0))`.
  exact continuous_const.compMeasurePreservingLp hT (fun a ↦ measurePreserving_add_strip a) hp

end

/-- The jet of a compactly supported map has compact support: it vanishes off the support of the
map. -/
theorem hasCompactSupport_jet (hξ : HasCompactSupport ξ) : HasCompactSupport (jet ξ) := by
  refine hξ.mono' fun z hz ↦ ?_
  by_contra h
  exact hz (by simp [jet_apply, image_eq_zero_of_notMem_tsupport h,
    fderiv_of_notMem_tsupport ℝ h])

/-- A `C^n` map of the plane vanishing for `|s|` large agrees, near every point of the strip
`ℝ × [0, 1]`, with a compactly supported `C^n` map: multiply it by a bump function of `t` equal to
one near `[0, 1]`. -/
theorem exists_contDiff_hasCompactSupport_eventuallyEq {n : ℕ∞} (hξ : ContDiff ℝ n ξ) {R : ℝ}
    (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) :
    ∃ η : ℝ × ℝ → V, ContDiff ℝ n η ∧ HasCompactSupport η ∧
      ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, η =ᶠ[𝓝 z] ξ := by
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  refine ⟨fun z ↦ χ z.2 • ξ z, (χ.contDiff.comp contDiff_snd).smul hξ, ?_, fun z hz ↦ ?_⟩
  · refine HasCompactSupport.intro (K := Icc (-R) R ×ˢ Metric.closedBall (1 / 2) 2)
      (isCompact_Icc.prod (isCompact_closedBall _ _)) fun z hz ↦ ?_
    rw [mem_prod, not_and_or] at hz
    rcases hz with hz | hz
    · rw [hR z.1 z.2 (not_le.1 (mt abs_le.1 hz)).le, smul_zero]
    · rw [Function.notMem_support.1 fun h ↦ hz (Metric.ball_subset_closedBall
        (χ.support_eq ▸ h)), zero_smul]
  · have h1 : χ =ᶠ[𝓝 z.2] 1 := χ.eventuallyEq_one_of_mem_ball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.2.1, hz.2.2, show χ.rIn = 3 / 2 from rfl]
    filter_upwards [h1.comp_tendsto continuous_snd.continuousAt] with w hw
    simp only [Function.comp_apply, Pi.one_apply] at hw
    rw [hw, one_smul]

open scoped InnerProductSpace in
/-- For a locally integrable function `g`, a continuous coefficient field `M` and a compactly
supported `C¹` map `ξ`, the function `z ↦ ⟪g z, M z (jet ξ z)⟫` is integrable on the plane: it
vanishes off the support of `ξ`. -/
theorem integrable_inner_apply_jet {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hMc : Continuous M) {g : ℝ × ℝ → W}
    (hg : LocallyIntegrable g) (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) :
    Integrable fun z ↦ ⟪g z, M z (jet ξ z)⟫_ℝ := by
  set K := tsupport ξ
  have hK : IsCompact K := hξc
  have hMj : Continuous fun z ↦ M z (jet ξ z) := hMc.clm_apply (continuous_jet hξ)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hMj.continuousOn
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K) ?_ fun z hz ↦ ?_
  · refine ((hg.integrableOn_isCompact hK).norm.const_mul C).mono'
      (hg.aestronglyMeasurable.restrict.inner hMj.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    rw [Real.norm_eq_abs, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _))
  · have h0 : ξ =ᶠ[𝓝 z] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 hz
    simp [jet_apply, h0.fderiv_eq, h0.eq_of_nhds, Prod.mk_zero_zero]

/-- The jet of the translate of a map is the translate of its jet. -/
theorem jet_comp_add_right (ξ : ℝ × ℝ → V) (c : ℝ × ℝ) :
    jet (fun z ↦ ξ (z + c)) = fun z ↦ jet ξ (z + c) := by
  funext z
  simp [jet_apply, fderiv_comp_add_right]

/-- The squared norm of the jet is at most the pointwise `W^{1,2}` energy density. -/
theorem sq_norm_jet_le (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ‖jet ξ z‖ ^ 2 ≤ ‖fderiv ℝ ξ z (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ z (0, 1)‖ ^ 2 + ‖ξ z‖ ^ 2 := by
  have h : ‖jet ξ z‖ ≤ √(‖fderiv ℝ ξ z (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ z (0, 1)‖ ^ 2 + ‖ξ z‖ ^ 2) := by
    simp only [jet, Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_, ?_⟩ <;> refine Real.le_sqrt_of_sq_le ?_ <;> nlinarith [sq_nonneg ‖ξ z‖,
      sq_nonneg ‖fderiv ℝ ξ z (1, 0)‖, sq_nonneg ‖fderiv ℝ ξ z (0, 1)‖]
  calc ‖jet ξ z‖ ^ 2 ≤ (√(‖fderiv ℝ ξ z (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ z (0, 1)‖ ^ 2 +
        ‖ξ z‖ ^ 2)) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (by positivity)

/-- The pointwise `W^{1,2}` energy density `‖∂s ξ‖² + ‖∂t ξ‖² + ‖ξ‖²` of a `C¹` map is
continuous. -/
theorem continuous_norm_partialDeriv_sq_add_norm_sq (hξ : ContDiff ℝ 1 ξ) :
    Continuous fun z ↦ ‖fderiv ℝ ξ z (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ z (0, 1)‖ ^ 2 + ‖ξ z‖ ^ 2 := by
  have hd := hξ.continuous_fderiv one_ne_zero
  exact (((hd.clm_apply continuous_const).norm.pow 2).add
    ((hd.clm_apply continuous_const).norm.pow 2)).add (hξ.continuous.norm.pow 2)

/-- The pointwise `W^{1,2}` energy density `‖∂s ξ‖² + ‖∂t ξ‖² + ‖ξ‖²` vanishes where the jet
does. -/
theorem norm_partialDeriv_sq_add_norm_sq_eq_zero_of_jet_eq_zero {z : ℝ × ℝ} (hz : jet ξ z = 0) :
    ‖fderiv ℝ ξ z (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ z (0, 1)‖ ^ 2 + ‖ξ z‖ ^ 2 = 0 := by
  simp only [jet_apply, Prod.mk_eq_zero] at hz
  simp [hz]

omit [NormedSpace ℝ V] in
/-- The squared norm of a continuous section vanishing for `|s| ≥ R` is integrable on the
strip. -/
theorem integrable_norm_sq_of_continuous (hξ : Continuous ξ) {R : ℝ}
    (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) : Integrable (fun z ↦ ‖ξ z‖ ^ 2) stripMeasure :=
  (memLp_stripMeasure_of_continuous hξ (fun z hz ↦ hR z.1 z.2 hz.le) 2).integrable_norm_pow
    two_ne_zero

/-- The `Lᵖ` norm of a map is at most the `Lᵖ` norm of its jet. -/
theorem eLpNorm_le_eLpNorm_jet {μ : Measure (ℝ × ℝ)} (hξ : AEStronglyMeasurable ξ μ)
    (p : ℝ≥0∞) : eLpNorm ξ p μ ≤ eLpNorm (jet ξ) p μ :=
  eLpNorm_mono hξ (norm_le_norm_jet ξ)

/-- The `Lᵖ` norm of the `t`-derivative is at most the `Lᵖ` norm of the jet. -/
theorem eLpNorm_fderiv_zero_one_le_eLpNorm_jet {μ : Measure (ℝ × ℝ)}
    (hξ : AEStronglyMeasurable (fun z ↦ fderiv ℝ ξ z (0, 1)) μ) (p : ℝ≥0∞) :
    eLpNorm (fun z ↦ fderiv ℝ ξ z (0, 1)) p μ ≤ eLpNorm (jet ξ) p μ :=
  eLpNorm_mono hξ (norm_fderiv_zero_one_le_norm_jet ξ)

/-- The `Lᵖ` norm of the derivative is at most twice the `Lᵖ` norm of the jet. -/
theorem eLpNorm_fderiv_le_two_mul_eLpNorm_jet {μ : Measure (ℝ × ℝ)}
    (hξ : AEStronglyMeasurable (fderiv ℝ ξ) μ) (p : ℝ≥0∞) :
    eLpNorm (fderiv ℝ ξ) p μ ≤ 2 * eLpNorm (jet ξ) p μ :=
  (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hξ
    (.of_forall (norm_fderiv_le_two_mul_norm_jet ξ)) p).trans_eq (by simp)

/-- The directional derivatives of a map whose jet is in `Lᵖ` are in `Lᵖ`, in every direction. -/
theorem _root_.MeasureTheory.MemLp.fderiv_apply_of_jet {μ : Measure (ℝ × ℝ)} {p : ℝ≥0∞}
    (h : MemLp (jet ξ) p μ) (e : ℝ × ℝ) : MemLp (fun z ↦ fderiv ℝ ξ z e) p μ := by
  have he : e = e.1 • ((1 : ℝ), (0 : ℝ)) + e.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [he]
  simpa only [map_add, map_smul, jet_apply, Pi.add_def, Pi.smul_def] using
    (h.snd.fst.const_smul e.1).add (h.snd.snd.const_smul e.2)

/-! ### The `Lᵖ` jets of a space of sections and their closure -/

/-- A space `S` of maps `ξ : ℝ × ℝ → V` whose elements are differentiable with jet in `Lᵖ` of the
strip. For `1 ≤ p < ∞` the closure of their `Lᵖ` jets (`TauCeti.StripSobolev.jetClosure`) is a
Sobolev space `W^{1,p}` of sections over the strip, such as the space
`TauCeti.CylinderSobolev.W1p` of the cylinder and, for `p = 2`, the space
`TauCeti.StripSobolev.H1` of the strip with boundary conditions. For `p = ∞` it is only the
closure of the jets of `S`, a proper subspace of `W^{1,∞}` in general. -/
class HasLpJets (p : ℝ≥0∞) (S : Submodule ℝ (ℝ × ℝ → V)) : Prop where
  /-- The elements of `S` are differentiable. -/
  differentiable : ∀ ξ ∈ S, Differentiable ℝ ξ
  /-- The elements of `S` have jet in `Lᵖ` of the strip. -/
  memLp_jet : ∀ ξ ∈ S, MemLp (jet ξ) p stripMeasure

section JetLp

variable (p : ℝ≥0∞) (S : Submodule ℝ (ℝ × ℝ → V)) [HasLpJets p S]

/-- The `Lᵖ` jet `(ξ, ∂s ξ, ∂t ξ)` of the elements of a space `S` of sections with jets in `Lᵖ`,
as a linear map into `Lᵖ(ℝ × [0, 1], V × V × V)`. -/
def jetLp : S →ₗ[ℝ] Lp (V × V × V) p stripMeasure where
  toFun ξ := (HasLpJets.memLp_jet _ ξ.property).toLp (jet (ξ : ℝ × ℝ → V))
  map_add' ξ η := by
    simp only [Submodule.coe_add, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ by
      rw [jet_add (HasLpJets.differentiable p _ ξ.property)
        (HasLpJets.differentiable p _ η.property)])
  map_smul' c ξ := by
    simp only [SetLike.val_smul, RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ by rw [jet_smul])

variable {S}

/-- The `Lᵖ` jet of an element of `S` is represented by its jet. -/
theorem coeFn_jetLp (ξ : S) : jetLp p S ξ =ᵐ[stripMeasure] jet (ξ : ℝ × ℝ → V) :=
  MemLp.coeFn_toLp (HasLpJets.memLp_jet _ ξ.property)

/-- The `Lᵖ` jet of an element of `S` is the class of its jet. -/
theorem jetLp_apply (ξ : S) :
    jetLp p S ξ = (HasLpJets.memLp_jet _ ξ.property).toLp (jet (ξ : ℝ × ℝ → V)) :=
  (rfl)

variable {p} in
/-- The `Lᵖ` jet of a section does not depend on the space of sections it is regarded in. -/
theorem jetLp_inclusion {S' : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S'] (h : S ≤ S') (ξ : S) :
    jetLp p S' (Submodule.inclusion h ξ) = jetLp p S ξ := by
  rw [jetLp_apply, jetLp_apply]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ rfl)

/-- The norm of the `Lᵖ` jet of an element of `S` is the `Lᵖ` norm of its jet on the strip. -/
theorem norm_jetLp (ξ : S) :
    ‖jetLp p S ξ‖ = (eLpNorm (jet (ξ : ℝ × ℝ → V)) p stripMeasure).toReal := by
  rw [jetLp_apply, Lp.norm_toLp]

/-- The squared norm of the `L²` jet of an element of `S` is the integral of the squared norm of
its jet over the strip. -/
theorem sq_norm_jetLp [HasLpJets 2 S] (ξ : S) :
    ‖jetLp 2 S ξ‖ ^ 2 = ∫ z, ‖jet (ξ : ℝ × ℝ → V) z‖ ^ 2 ∂stripMeasure := by
  rw [jetLp_apply, MemLp.norm_toLp_sq]

/-- The squared norm of the `L²` jet of a `C¹` element of `S` is at most its `W^{1,2}` energy
`∫ (‖∂s ξ‖² + ‖∂t ξ‖² + ‖ξ‖²)` over the strip. -/
theorem sq_norm_jetLp_le_integral [HasLpJets 2 S] (ξ : S) (hξ : ContDiff ℝ 1 (ξ : ℝ × ℝ → V)) :
    ‖jetLp 2 S ξ‖ ^ 2 ≤ ∫ z, (‖fderiv ℝ (ξ : ℝ × ℝ → V) z (1, 0)‖ ^ 2 +
      ‖fderiv ℝ (ξ : ℝ × ℝ → V) z (0, 1)‖ ^ 2 + ‖(ξ : ℝ × ℝ → V) z‖ ^ 2) ∂stripMeasure := by
  have hjm := HasLpJets.memLp_jet (p := 2) _ ξ.property
  rw [sq_norm_jetLp]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z ↦ by positivity) ?_
    (Eventually.of_forall fun z ↦ sq_norm_jet_le _ z)
  refine ((hjm.integrable_norm_pow two_ne_zero).const_mul 3).mono' ?_
    (Eventually.of_forall fun z ↦ ?_)
  · exact (continuous_norm_partialDeriv_sq_add_norm_sq hξ).aestronglyMeasurable
  · have h₁ := norm_fderiv_one_zero_le_norm_jet (ξ : ℝ × ℝ → V) z
    have h₂ := norm_fderiv_zero_one_le_norm_jet (ξ : ℝ × ℝ → V) z
    have h₃ := norm_le_norm_jet (ξ : ℝ × ℝ → V) z
    rw [Real.norm_of_nonneg (by positivity)]
    linarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2, pow_le_pow_left₀ (norm_nonneg _) h₂ 2,
      pow_le_pow_left₀ (norm_nonneg _) h₃ 2]

/-- The squared norm of the restricted value of the jet of an element `ξ` of `S` is the integral
of `‖ξ‖²` over `[-T, T] × [0, 1]`. -/
theorem sq_norm_restrictValue_jetLp [HasLpJets 2 S] (T : ℝ) (ξ : S) :
    ‖restrictValue 2 T (jetLp 2 S ξ)‖ ^ 2 =
      ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖(ξ : ℝ × ℝ → V) z‖ ^ 2 := by
  -- On subsets of the strip, the strip measure is Lebesgue measure.
  have hμ : stripMeasure.restrict (Icc (-T) T ×ˢ Icc (0 : ℝ) 1) =
      volume.restrict (Icc (-T) T ×ˢ Icc (0 : ℝ) 1) := by
    rw [Measure.restrict_restrict (measurableSet_Icc.prod measurableSet_Icc),
      inter_eq_left.2 (prod_mono (subset_univ _) subset_rfl)]
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← hμ]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restrictValue 2 T (jetLp 2 S ξ), ae_restrict_of_ae (coeFn_jetLp 2 ξ)]
    with z h₁ h₂
  rw [h₁, h₂, jet_apply]

variable [Fact (1 ≤ p)]

variable (S) in
/-- The closure in `Lᵖ(ℝ × [0, 1], V × V × V)` of the jets of the elements of `S`, that is, the
completion of `S` in the `W^{1,p}` norm. -/
def jetClosure : Submodule ℝ (Lp (V × V × V) p stripMeasure) :=
  (LinearMap.range (jetLp p S)).topologicalClosure

variable (S) in
/-- The definition of `jetClosure`: the closure of the span of the jets of the elements of `S`. -/
theorem jetClosure_def : jetClosure p S = (LinearMap.range (jetLp p S)).topologicalClosure :=
  (rfl)

variable (S) in
/-- `jetClosure p S` is the closure of the set of jets of the elements of `S`. -/
theorem coe_jetClosure :
    (jetClosure p S : Set (Lp (V × V × V) p stripMeasure)) = closure (Set.range (jetLp p S)) := by
  rw [jetClosure_def, Submodule.topologicalClosure_coe, LinearMap.coe_range]

variable (S) in
/-- `jetClosure p S` is a closed subspace of `Lᵖ`. -/
theorem isClosed_jetClosure :
    IsClosed (jetClosure p S : Set (Lp (V × V × V) p stripMeasure)) :=
  Submodule.isClosed_topologicalClosure _

variable (S) in
/-- `jetClosure p S` is complete: it is a closed subspace of the complete space `Lᵖ`. -/
instance [CompleteSpace V] : CompleteSpace (jetClosure p S) :=
  Submodule.topologicalClosure.completeSpace _

variable {p}

/-- A closed set containing the jets of all elements of `S` contains `jetClosure p S`. -/
theorem jetClosure_subset_of_isClosed {s : Set (Lp (V × V × V) p stripMeasure)}
    (hs : IsClosed s) (h : Set.range (jetLp p S) ⊆ s) :
    (jetClosure p S : Set (Lp (V × V × V) p stripMeasure)) ⊆ s := by
  rw [coe_jetClosure]
  exact closure_minimal h hs

/-- The jet of an element of `S` lies in `jetClosure p S`. -/
theorem jetLp_mem_jetClosure (ξ : S) : jetLp p S ξ ∈ jetClosure p S :=
  Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ ξ)

/-- Enlarging the space of sections enlarges the closure of their jets. -/
theorem jetClosure_mono {S' : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S'] (h : S ≤ S') :
    jetClosure p S ≤ jetClosure p S' :=
  jetClosure_subset_of_isClosed (isClosed_jetClosure p S') <| by
    rintro _ ⟨ξ, rfl⟩
    rw [← jetLp_inclusion h]
    exact jetLp_mem_jetClosure _

variable (p S) in
/-- The jet of an element of `S`, as an element of `jetClosure p S`. -/
def toJetClosure : S →ₗ[ℝ] jetClosure p S :=
  (jetLp p S).codRestrict (jetClosure p S) jetLp_mem_jetClosure

/-- The jet of an element of `S` in `jetClosure p S` is its `Lᵖ` jet. -/
@[simp]
theorem coe_toJetClosure (ξ : S) :
    (toJetClosure p S ξ : Lp (V × V × V) p stripMeasure) = jetLp p S ξ :=
  (rfl)

/-- The jet of an element of `S` in `jetClosure p S` is its `Lᵖ` jet, with the proof that it lies
in `jetClosure p S`. -/
theorem toJetClosure_apply (ξ : S) :
    toJetClosure p S ξ = ⟨jetLp p S ξ, jetLp_mem_jetClosure ξ⟩ :=
  (rfl)

/-- The norm of the jet of an element of `S` in `jetClosure p S` is the `Lᵖ` norm of its jet on
the strip. -/
theorem norm_toJetClosure (ξ : S) :
    ‖toJetClosure p S ξ‖ = (eLpNorm (jet (ξ : ℝ × ℝ → V)) p stripMeasure).toReal := by
  rw [← Submodule.norm_coe, coe_toJetClosure, norm_jetLp]

variable (p S) in
/-- The jets of the elements of `S` are dense in `jetClosure p S`. -/
theorem denseRange_toJetClosure : DenseRange (toJetClosure p S) := by
  rw [DenseRange, Subtype.dense_iff, ← range_comp]
  exact (coe_jetClosure p S).subset

/-- A closed subset of `jetClosure p S` containing the jets of all elements of `S` is
everything. -/
@[elab_as_elim]
theorem jetClosure_induction {P : jetClosure p S → Prop} (hP : IsClosed {x | P x})
    (h : ∀ ξ : S, P (toJetClosure p S ξ)) (x : jetClosure p S) : P x :=
  (denseRange_toJetClosure p S).induction_on x hP h

/-- A closed relation between `jetClosure p S` and `jetClosure p S'` holding for the jets of all
pairs of elements of `S` and `S'` holds for all pairs. -/
theorem jetClosure_induction₂ {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {S' : Submodule ℝ (ℝ × ℝ → V')} [HasLpJets p S'] {P : jetClosure p S → jetClosure p S' → Prop}
    (hP : IsClosed {x : jetClosure p S × jetClosure p S' | P x.1 x.2})
    (h : ∀ (ξ : S) (η : S'), P (toJetClosure p S ξ) (toJetClosure p S' η)) (x : jetClosure p S)
    (y : jetClosure p S') : P x y :=
  ((denseRange_toJetClosure p S).prodMap (denseRange_toJetClosure p S')).induction_on
    (p := fun xy ↦ P xy.1 xy.2) (x, y) hP fun ξη ↦ h ξη.1 ξη.2

/-- Every element of `jetClosure p S` is the limit of the jets of a sequence of elements of
`S`. -/
theorem exists_seq_tendsto_toJetClosure (x : jetClosure p S) :
    ∃ ξ : ℕ → S, Tendsto (fun n ↦ toJetClosure p S (ξ n)) atTop (𝓝 x) := by
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_toJetClosure p S x)
  choose ξ hξ using hy
  exact ⟨ξ, by simpa only [hξ] using hlim⟩

/-- Limits of bounded continuous functions depending continuously on `x : jetClosure p S` pass
from the jets of the elements of `S` to all of `jetClosure p S`: if `T x` tends to `w` along `l`
whenever `x` is the jet of an element of `S`, then it does so for every `x`, since `T x` is a
uniform limit of such functions. -/
theorem tendsto_of_forall_tendsto_toJetClosure {X W : Type*} [TopologicalSpace X]
    [PseudoMetricSpace W] {T : jetClosure p S → X →ᵇ W} (hT : Continuous T) {l : Filter X}
    {w : W} (h : ∀ ξ : S, Tendsto (T (toJetClosure p S ξ)) l (𝓝 w)) (x : jetClosure p S) :
    Tendsto (T x) l (𝓝 w) := by
  obtain ⟨ξ, hξ⟩ := exists_seq_tendsto_toJetClosure x
  exact (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
    ((hT.tendsto x).comp hξ)).tendsto_of_eventually_tendsto (L := fun _ ↦ w)
    (Eventually.of_forall fun n ↦ h (ξ n)) tendsto_const_nhds

/-- Continuous representatives pass from the jets of the elements of `S` to all of
`jetClosure p S`: if `T x`, read through `φ`, agrees almost everywhere on the strip with the value
of `x`, the first component of its `Lᵖ` jet, whenever `x` is the jet of an element of `S`, then it
does so for every `x`. -/
theorem fst_ae_eq_of_forall_toJetClosure {X : Type*} [TopologicalSpace X]
    {T : jetClosure p S → X →ᵇ V} (hT : Continuous T) {φ : ℝ × ℝ → X}
    (h : ∀ ξ : S, (fun z ↦ ((toJetClosure p S ξ : Lp (V × V × V) p stripMeasure) z).1)
      =ᵐ[stripMeasure] fun z ↦ T (toJetClosure p S ξ) (φ z))
    (x : jetClosure p S) :
    (fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).1) =ᵐ[stripMeasure] fun z ↦ T x (φ z) :=
  ae_comp_eq_of_denseRange (denseRange_toJetClosure p S) continuous_subtypeVal
    (fun z ↦ hT.eval_const (φ z)) continuous_fst h x

/-- **Bounds on the values pass to the closure.** If the elements of `S` are bounded almost
everywhere on the strip by `C` times the `Lᵖ` norms of their jets, then the value, the first
component, of every element of `jetClosure p S` is bounded almost everywhere by `C` times its
norm. -/
theorem ae_norm_fst_le_of_mem_jetClosure {C : ℝ≥0}
    (hC : ∀ ξ : S, ∀ᵐ z ∂stripMeasure, ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (x : jetClosure p S) :
    ∀ᵐ z ∂stripMeasure, ‖((x : Lp (V × V × V) p stripMeasure) z).1‖ ≤ C * ‖x‖ := by
  obtain ⟨ξ, hξ⟩ := exists_seq_tendsto_toJetClosure x
  -- The jets converge in `Lᵖ`, so a subsequence converges almost everywhere.
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((continuous_subtypeVal.tendsto x).comp hξ)).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 fun n ↦ hC (ξ (ns n)),
    ae_all_iff.2 fun n ↦ coeFn_jetLp p (ξ (ns n))] with z hz hzC hzj
  refine le_of_tendsto_of_tendsto' (((continuous_norm.comp continuous_fst).tendsto _).comp hz)
    (((continuous_norm.tendsto x).comp (hξ.comp hmono.tendsto_atTop)).const_mul (C : ℝ))
    fun n ↦ ?_
  simpa [coe_toJetClosure, hzj n, jet_apply] using hzC n

end JetLp

/-! ### Spaces of sections invariant under translation -/

/-- A space `S` of maps `ξ : ℝ × ℝ → V` that is invariant under translation in the `s` direction,
`ξ ↦ ξ (· + a, ·)`. Translation then acts on `jetClosure p S` as a linear isometric equivalence
(`TauCeti.StripSobolev.translate`). -/
class IsTranslationInvariant (S : Submodule ℝ (ℝ × ℝ → V)) : Prop where
  /-- The translate `ξ (· + a, ·)` of an element of `S` lies in `S`. -/
  comp_add_right_mem : ∀ ξ ∈ S, ∀ a : ℝ, (fun z ↦ ξ (z + (a, 0))) ∈ S

section Translate

variable {p : ℝ≥0∞} {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] [IsTranslationInvariant S]

variable (p) in
/-- The translate of the `Lᵖ` jet of an element of `S` is the `Lᵖ` jet of its translate. -/
theorem translateLp_jetLp [Fact (1 ≤ p)] (a : ℝ) (ξ : S) :
    translateLp a (jetLp p S ξ) =
      jetLp p S ⟨_, IsTranslationInvariant.comp_add_right_mem _ ξ.property a⟩ := by
  refine Lp.ext_iff.2 ?_
  filter_upwards [coeFn_translateLp a (jetLp p S ξ),
    (measurePreserving_add_strip a).quasiMeasurePreserving.ae_eq_comp (coeFn_jetLp p ξ),
    coeFn_jetLp p ⟨_, IsTranslationInvariant.comp_add_right_mem _ ξ.property a⟩] with z h₁ h₂ h₃
  rw [h₁, h₃, jet_comp_add_right]
  exact h₂

variable [Fact (1 ≤ p)]

/-- Translation maps `jetClosure p S` into itself. -/
theorem translateLp_mem_jetClosure (a : ℝ) {f : Lp (V × V × V) p stripMeasure}
    (hf : f ∈ jetClosure p S) : translateLp a f ∈ jetClosure p S := by
  have h : (jetClosure p S : Set (Lp (V × V × V) p stripMeasure)) ⊆
      translateLp a ⁻¹' jetClosure p S :=
    jetClosure_subset_of_isClosed
      ((isClosed_jetClosure p S).preimage (translateLp a).continuous) <| by
      rintro _ ⟨ξ, rfl⟩
      rw [mem_preimage, translateLp_jetLp]
      exact jetLp_mem_jetClosure _
  exact h hf

/-- An `Lᵖ` jet lies in `jetClosure p S` exactly when its translate does: translation maps
`jetClosure p S` onto itself. -/
@[simp]
theorem translateLp_mem_jetClosure_iff (a : ℝ) {f : Lp (V × V × V) p stripMeasure} :
    translateLp a f ∈ jetClosure p S ↔ f ∈ jetClosure p S := by
  refine ⟨fun h ↦ ?_, translateLp_mem_jetClosure a⟩
  simpa using translateLp_mem_jetClosure (-a) h

variable (p S) in
/-- Translation by `a` in the `s` direction, `x ↦ x (· + a, ·)`, as a linear isometric
equivalence of `jetClosure p S`. Its inverse is translation by `-a`
(`TauCeti.StripSobolev.translate_symm`). -/
def translate (a : ℝ) : jetClosure p S ≃ₗᵢ[ℝ] jetClosure p S :=
  ((translateLp a).submoduleMap (jetClosure p S)).trans <|
    LinearIsometryEquiv.ofEq _ _ <| le_antisymm
      (Submodule.map_le_iff_le_comap.2 fun _ ↦ translateLp_mem_jetClosure a)
      fun f hf ↦ ⟨_, translateLp_mem_jetClosure (-a) hf, by simp⟩

/-- Translation on `jetClosure p S` is translation of `Lᵖ` jets. -/
@[simp]
theorem coe_translate (a : ℝ) (x : jetClosure p S) :
    (translate p S a x : Lp (V × V × V) p stripMeasure) = translateLp a x :=
  (rfl)

/-- Translation of the jet of an element of `S` is the jet of its translate. -/
@[simp]
theorem translate_toJetClosure (a : ℝ) (ξ : S) :
    translate p S a (toJetClosure p S ξ) =
      toJetClosure p S ⟨_, IsTranslationInvariant.comp_add_right_mem _ ξ.property a⟩ :=
  Subtype.ext <| by rw [coe_translate, coe_toJetClosure, coe_toJetClosure, translateLp_jetLp]

/-- The inverse of translation by `a` on `jetClosure p S` is translation by `-a`. -/
@[simp]
theorem translate_symm (a : ℝ) : (translate p S a).symm = translate p S (-a) :=
  LinearIsometryEquiv.ext fun x ↦ (translate p S a).symm_apply_eq.2 <| Subtype.ext <| by simp

variable (p) in
/-- **The `W^{1,p}` norm is translation invariant**: an element of `S` and its translate in the
`s` direction have `Lᵖ` jets of the same norm. -/
theorem norm_jetLp_comp_add_right (a : ℝ) (ξ : S) :
    ‖jetLp p S ⟨_, IsTranslationInvariant.comp_add_right_mem _ ξ.property a⟩‖ =
      ‖jetLp p S ξ‖ := by
  rw [← translateLp_jetLp, LinearIsometryEquiv.norm_map]

end Translate

end TauCeti.StripSobolev
