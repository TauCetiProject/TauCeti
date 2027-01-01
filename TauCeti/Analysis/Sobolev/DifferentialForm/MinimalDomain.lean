/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.Duality
public import TauCeti.Analysis.Sobolev.DifferentialForm.Zero
public import TauCeti.Analysis.Sobolev.LipschitzDomain.SegmentCondition
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Sobolev.DifferentialForm.Density
import TauCeti.Analysis.Sobolev.DifferentialForm.Localization
import TauCeti.Analysis.Sobolev.DifferentialForm.Multiplication
import TauCeti.Analysis.Sobolev.DifferentialForm.Pullback
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Topology.Algebra.Support

/-!
# The minimal exterior derivative and extension by zero

For finite exponents on a Lipschitz domain, a Sobolev form belongs to the minimal
domain of the exterior derivative precisely when extending it by zero commutes with
weak exterior differentiation. This detects the boundary term without requiring
traces of individual coefficients.
In complementary degrees, `Module.Basis.mem_wpForm0Submodule_iff_integral_wedge`
expresses this condition by integration against all forms smooth near the closure of
a bounded domain. These tests need not vanish at the boundary.

The key is to approximate a whole-space form supported in the closure by forms
supported in the open domain. After truncation and a smooth partition of unity, each
piece can be translated inwards. Translation is a pullback with identity derivative,
so it acts on both components of the jet by ordinary translation. Continuity in
the graph norm follows from `MeasureTheory.Measure.continuous_translateLp`.
The final interior approximation is `TauCeti.WpForm.mem_wpForm0Submodule_of_tsupport_subset`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {Ω : Opens V} {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : V → Covector V k}

namespace WpForm

private theorem exists_continuous_translate (hp : p ≠ ⊤) (v : WpForm μ ⊤ p k)
    (hv : value v =ᵐ[μ.restrict (⊤ : Opens V)] u) :
    ∃ T : V → WpForm μ ⊤ p k, Continuous T ∧ T 0 = v ∧
      ∀ a, value (T a) =ᵐ[μ.restrict (⊤ : Opens V)] fun x ↦ u (x + a) := by
  let ν := μ.restrict (⊤ : Opens V)
  have hν : ν = μ := by simp [ν]
  let : ν.IsAddHaarMeasure := hν.symm ▸ inferInstanceAs μ.IsAddHaarMeasure
  let J (a : V) := ν.translateLp p a v.val
  have hJ (a : V) : J a ∈ wpFormSubmodule μ ⊤ p k := by
    have hmap : ν.map (· + a) ≤ (1 : ℝ≥0∞) • ν := by
      rw [one_smul, (measurePreserving_add_right ν a).map_eq]
    have h := ((mem_wpFormSubmodule_iff _).mp v.property).pullback
      (isometry_add_right a).lipschitzWith.locallyLipschitz.locallyLipschitzOn
      (U := ⊤) (μ := μ) (fun _ _ ↦ trivial) ENNReal.one_ne_top hmap
    have he {j : ℕ} (g : V → Covector V j) : pullbackForm (· + a) g = fun x ↦ g (x + a) := by
      ext x w
      simp [fderiv_add_const]
    rw [he, he] at h
    apply (mem_wpFormSubmodule_iff _).mpr
    exact (h.congr_ae ((Measure.coeFn_translateLp (mu := ν) a v.val).symm.fun_comp
      WithLp.fst)).congr_ae_deriv ((Measure.coeFn_translateLp (mu := ν) a v.val).symm.fun_comp
        WithLp.snd)
  refine ⟨fun a ↦ ⟨J a, hJ a⟩, (Measure.continuous_translateLp (mu := ν) hp v.val).subtype_mk _,
    Subtype.ext (Measure.translateLp_zero _), fun a ↦ ?_⟩
  refine (coeFn_value _).trans ?_
  exact ((Measure.coeFn_translateLp (mu := ν) a v.val).fun_comp WithLp.fst).trans
    ((measurePreserving_add_right ν a).quasiMeasurePreserving.ae_eq_comp
      ((coeFn_value v).symm.trans hv))

private theorem mem_of_inward_translation (hp : p ≠ ⊤)
    (R : WpForm μ ⊤ p k →L[ℝ] WpForm μ Ω p k)
    (hR : ∀ v, value (R v) =ᵐ[μ.restrict Ω] value v)
    (v : WpForm μ ⊤ p k) (hv : value v =ᵐ[μ.restrict (⊤ : Opens V)] u) {d : V}
    (hd : ∀ᶠ t : ℝ in 𝓝[>] 0, MapsTo (· + t • d) (tsupport u) Ω) :
    R v ∈ wpForm0Submodule μ Ω p k := by
  obtain ⟨T, hT, h0, hval⟩ := exists_continuous_translate hp v hv
  have ht : Tendsto (fun t : ℝ ↦ -(t • d)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ)))).smul_const d |>.neg
  have hlim := (R.continuous.comp hT).continuousAt.tendsto.comp ht
  rw [Function.comp_apply, h0] at hlim
  refine (wpForm0Submodule μ Ω p k).isClosed.mem_of_tendsto hlim ?_
  filter_upwards [hd] with t ht
  refine mem_wpForm0Submodule_of_tsupport_subset hp (R (T (-(t • d))))
    ((hR _).trans (ae_restrict_of_ae_restrict_of_subset (subset_univ _) (hval _))) ?_
  rw [tsupport_comp_add_right]
  exact fun x hx ↦ by simpa using ht (mem_preimage.mp hx)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem mem_of_compact_support_in_closure (hp : p ≠ ⊤)
    (hΩ : (Ω : Set V).IsLipschitzDomain E)
    (R : WpForm μ ⊤ p k →L[ℝ] WpForm μ Ω p k)
    (hR : ∀ v, value (R v) =ᵐ[μ.restrict Ω] value v)
    (v : WpForm μ ⊤ p k) (hv : value v =ᵐ[μ.restrict (⊤ : Opens V)] u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ closure (Ω : Set V)) :
    R v ∈ wpForm0Submodule μ Ω p k := by
  choose U d ho hx hd using fun x : tsupport u ↦
    hΩ.exists_eventually_mapsTo_add_smul (hs x.property)
  have hcover : tsupport u ⊆ ⋃ i, U i := fun x hx' ↦ mem_iUnion.mpr ⟨⟨x, hx'⟩, hx _⟩
  obtain ⟨s, χ, hχ, -, -, hsum⟩ :=
    hc.isCompact.exists_contDiff_tsupport_subset_finset_sum_eq_one ho hcover
  choose w hw _ using fun i ↦ exists_value_extDeriv_ae_eq_smul v (hχ i).1.contDiffOn
    ((hχ i).1.continuous.memLp_of_hasCompactSupport (hχ i).2.1)
    (((hχ i).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hχ i).2.1.fderiv ℝ))
  have he (i) : value (w i) =ᵐ[μ.restrict (⊤ : Opens V)] fun x ↦ χ i x • u x :=
    (hw i).trans (EventuallyEq.rfl.smul hv)
  have hvsum : v = ∑ i ∈ s, w i := by
    apply ext
    rw [map_sum]
    apply Lp.ext
    refine hv.trans (EventuallyEq.symm ((Lp.coeFn_finsetSum s _).trans ?_))
    refine (eventuallyEq_sum fun i _ ↦ he i).trans (.of_forall fun x ↦ ?_)
    rw [Finset.sum_apply, ← Finset.sum_smul]
    by_cases hx' : x ∈ tsupport u
    · rw [hsum x hx', one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx', smul_zero]
  rw [hvsum, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ mem_of_inward_translation hp R hR (w i) (he i)
    (d := d i) ?_
  filter_upwards [hd i] with t ht
  exact ht.mono_left (subset_inter ((tsupport_smul_subset_right _ _).trans hs)
    ((tsupport_smul_subset_left _ _).trans (hχ i).2.2))

/-- The restriction of a whole-space Sobolev form supported in the closure of a Lipschitz
domain has zero boundary values there. Neither the support nor the domain need be bounded. -/
theorem mem_wpForm0Submodule_of_tsupport_subset_closure (hp : p ≠ ⊤)
    (hΩ : (Ω : Set V).IsLipschitzDomain E) (w : WpForm μ Ω p k)
    (v : WpForm μ ⊤ p k) (hv : value v =ᵐ[μ.restrict (⊤ : Opens V)] u)
    (hs : tsupport u ⊆ closure (Ω : Set V)) (hw : value w =ᵐ[μ.restrict Ω] u) :
    w ∈ wpForm0Submodule μ Ω p k := by
  obtain ⟨R, hR⟩ := exists_restrict_smul (μ := μ) (p := p) (k := k)
    (show Ω ≤ ⊤ from le_top) (ζ := fun _ ↦ 1) contDiffOn_const (memLp_top_const _)
    (by simp only [fderiv_fun_const]; exact memLp_top_const (0 : V →L[ℝ] ℝ))
  simp only [one_smul] at hR
  have he : w = R v := ext (Lp.ext (hw.trans ((hR v).trans
    (ae_restrict_of_ae_restrict_of_subset (subset_univ _) hv)).symm))
  obtain ⟨z, g, hz, hlim⟩ := exists_hasCompactSupport_approximation hp v hv
  rw [he]
  exact (wpForm0Submodule μ Ω p k).isClosed.mem_of_tendsto
    ((R.continuous.tendsto v).comp hlim) (.of_forall fun i ↦
      mem_of_compact_support_in_closure hp hΩ R hR (z i) (hz i).1 (hz i).2.1
        ((hz i).2.2.trans hs))

/-- **Zero extension criterion for the minimal domain.** A Sobolev form on a Lipschitz
domain has zero boundary values if and only if the weak exterior derivative of its zero
extension is the zero extension of its weak exterior derivative. -/
theorem mem_wpForm0Submodule_iff_hasWeakExtDerivOn_indicator (hp : p ≠ ⊤)
    (hΩ : (Ω : Set V).IsLipschitzDomain E) (v : WpForm μ Ω p k) :
    v ∈ wpForm0Submodule μ Ω p k ↔
      HasWeakExtDerivOn μ ⊤ ((Ω : Set V).indicator (value v))
        ((Ω : Set V).indicator (extDeriv v)) := by
  have hs := Ω.isOpen.nullMeasurableSet (μ := μ)
  have hsub : (Ω : Set V) ⊆ (⊤ : Opens V) := subset_univ _
  have hu := coeFn_extendByZeroLpₗᵢ ℝ hs hsub (value v)
  have hw := coeFn_extendByZeroLpₗᵢ ℝ hs hsub (extDeriv v)
  constructor
  · intro hv
    have h := hasWeakExtDerivOn
      (WpForm0.extendByZeroₗᵢ le_top (⟨v, hv⟩ : WpForm0 μ Ω p k) : WpForm μ ⊤ p k)
    rw [WpForm0.value_extendByZeroₗᵢ, WpForm0.extDeriv_extendByZeroₗᵢ] at h
    exact (h.congr_ae hu).congr_ae_deriv hw
  · intro h
    let z := mk _ _ ((h.congr_ae hu.symm).congr_ae_deriv hw.symm)
    refine mem_wpForm0Submodule_of_tsupport_subset_closure hp hΩ v z
      (u := (Ω : Set V).indicator (value v)) ?_ (closure_mono support_indicator_subset)
      (indicator_ae_eq_restrict hs).symm
    simp only [z, value_mk]
    exact hu

end WpForm

open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l n : ℕ}

/-- On a possibly unbounded Lipschitz domain the minimal boundary condition is equivalent
to the integration by parts identity against compactly supported tests on the **whole space**.
Their supports may meet the boundary. -/
theorem _root_.Module.Basis.mem_wpForm0Submodule_iff_integral_wedge_testFunction
    (b : Module.Basis (Fin n) ℝ V) (hkl : k + 1 + l = n) (hp : p ≠ ⊤)
    (hΩ : (Ω : Set V).IsLipschitzDomain E) (v : WpForm μ Ω p k) :
    v ∈ wpForm0Submodule μ Ω p k ↔ ∀ φ : 𝓓((⊤ : Opens V), V [⋀^Fin l]→L[ℝ] ℝ),
      ∫ x in Ω, (WpForm.extDeriv v x).ofCovector.wedge (φ x) (b ∘ Fin.cast hkl) ∂μ =
        (-1 : ℝ) ^ (k + 1) * ∫ x in Ω, (WpForm.value v x).ofCovector.wedge (extDeriv φ x)
          (b ∘ Fin.cast (by omega)) ∂μ := by
  have hloc {i : ℕ} (f : Lp (Covector V i) p (μ.restrict Ω)) :
      LocallyIntegrableOn ((Ω : Set V).indicator f) (⊤ : Opens V) μ :=
    (((memLp_indicator_iff_restrict Ω.isOpen.nullMeasurableSet).mpr
      (Lp.memLp f)).locallyIntegrable Fact.out).locallyIntegrableOn _
  have hind {i j : ℕ} (f : V → Covector V i) (g : V → V [⋀^Fin j]→L[ℝ] ℝ)
      (a : Fin (i + j) → V) :
      ∫ x, ((Ω : Set V).indicator f x).ofCovector.wedge (g x) a ∂μ =
        ∫ x in Ω, (f x).ofCovector.wedge (g x) a ∂μ := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω <;> simp [hx]
  rw [WpForm.mem_wpForm0Submodule_iff_hasWeakExtDerivOn_indicator hp hΩ,
    b.hasWeakExtDerivOn_iff_integral_wedge hkl (hloc _) (hloc _)]
  simp only [hind]

/-- **Weak characterization of zero tangential trace.** On a bounded Lipschitz domain, a
Sobolev form of finite exponent belongs to the closure of the test forms exactly when
`∫ du ∧ φ = (-1)^(k+1) ∫ u ∧ dφ` for every complementary form smooth on an open neighbourhood
of the closure. Both integrands are evaluated on the same basis. -/
theorem _root_.Module.Basis.mem_wpForm0Submodule_iff_integral_wedge
    (b : Module.Basis (Fin n) ℝ V) (hkl : k + 1 + l = n) (hp : p ≠ ⊤)
    (hΩ : (Ω : Set V).IsLipschitzDomain E) (hb : Bornology.IsBounded (Ω : Set V))
    (v : WpForm μ Ω p k) :
    v ∈ wpForm0Submodule μ Ω p k ↔
      ∀ (U : Opens V), closure (Ω : Set V) ⊆ U → ∀ φ : V → V [⋀^Fin l]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ φ U →
        ∫ x in Ω, (WpForm.extDeriv v x).ofCovector.wedge (φ x) (b ∘ Fin.cast hkl) ∂μ =
          (-1 : ℝ) ^ (k + 1) * ∫ x in Ω, (WpForm.value v x).ofCovector.wedge (extDeriv φ x)
            (b ∘ Fin.cast (by omega)) ∂μ := by
  rw [b.mem_wpForm0Submodule_iff_integral_wedge_testFunction hkl hp hΩ]
  constructor
  · intro h U hU φ hφ
    obtain ⟨g, hg, hc, -, -, he⟩ :=
      hφ.exists_contDiff_eventuallyEq_on_isCompact hb.isCompact_closure U.isOpen hU
    have htest := h ⟨g, hg, hc, subset_univ _⟩
    simp only [TestFunction.coe_mk] at htest
    refine Eq.trans (setIntegral_congr_fun Ω.isOpen.measurableSet ?_) (htest.trans ?_)
    · intro x hx
      simp only [(he x (subset_closure hx)).eq_of_nhds]
    · refine congrArg (_ * ·) (setIntegral_congr_fun Ω.isOpen.measurableSet ?_)
      intro x hx
      simp only [(he x (subset_closure hx)).extDeriv_eq]
  · exact fun h φ ↦ h ⊤ (subset_univ _) φ φ.contDiff.contDiffOn

end TauCeti
