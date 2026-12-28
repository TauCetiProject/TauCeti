/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.QuotientMeasure
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Energy
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Smoothness
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Quotient
import TauCeti.MeasureTheory.Group.FundamentalDomain.Unfolding
import TauCeti.Topology.Algebra.ConstMulAction.Support
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Periodization to `Γ \ ℍ` and the symmetry of the hyperbolic Laplacian

For a subgroup `Γ ≤ SL(2, ℤ)` and a function `h : ℍ → ℂ`, the *periodization* of `h` is the
function on the quotient `Γ \ ℍ` given by the orbit sum
`Γ z ↦ ∑_{g ∈ G} h (g • z)` over the effective image `G = Γ.map sl2zToPSL2R` of `Γ` in
`PSL(2, ℝ)`. Summing over `G` rather than over `Γ` counts each translate once even when
`-I ∈ Γ`. For `h` with compact support the sum is locally finite, since `G` acts properly
discontinuously, so periodization carries continuous functions to continuous functions and
functions of class `Cⁿ` to functions of class `Cⁿ`. Periodizations of compactly supported smooth
functions serve as the compactly supported smooth test functions of `Γ \ ℍ`.

Two identities connect periodizations with analysis on `ℍ`.

* **Unfolding.** For `f` locally integrable on `Γ \ ℍ` and `h` continuous with compact support,
  `∫_{Γ \ ℍ} f · periodize h dμ_Γ = ∫_ℍ f(Γ z) h(z) dμ`, where `μ_Γ` is the hyperbolic measure
  `Subgroup.quotientVolume` of `Γ \ ℍ`. The integral over a fundamental domain of the orbit sum is
  the sum over `G` of the integrals over the translated domains, which tile `ℍ`.
* **Commutation with the Laplacian.** The hyperbolic Laplacian `Δ = -y² (∂ₓ² + ∂ᵧ²)` commutes with
  every Möbius transformation, so `Δ (periodize h) = periodize (Δ h)` for `h` of class `C²` with
  compact support.

Together with Green's identity on `ℍ`, these give the symmetry of `Δ` on the periodizations in
`L²(Γ \ ℍ, μ_Γ)`: `⟨Δ u, v⟩ = ⟨u, Δ v⟩` for the periodizations `u, v` of compactly supported
`C²` functions. The Dirichlet integrand `y² (|∂ₓ u|² + |∂ᵧ u|²)` is invariant under Möbius
transformations, so unfolding once more identifies `⟨Δ u, u⟩` with the Dirichlet energy of `u` on
a fundamental domain, and in particular `Re ⟨Δ u, u⟩ ≥ 0`. Thus `Δ` is a nonnegative symmetric
operator on the compactly supported smooth functions of the quotient, the initial operator whose
closed form defines the Laplacian of `Γ \ ℍ`.

## Main declarations

* `Subgroup.periodize`: the periodization of a function on `ℍ` to `Γ \ ℍ`, additive and
  homogeneous on compactly supported functions (`Subgroup.periodize_add`,
  `Subgroup.periodize_const_smul`).
* `Subgroup.continuous_periodize`, `Subgroup.contDiffOn_periodize`: regularity of
  periodizations.
* `Subgroup.memLp_periodize`: the periodization of a continuous function with compact support lies
  in every `Lᵖ(Γ \ ℍ, μ_Γ)`; in particular it is integrable (`Subgroup.integrable_periodize`).
* `Subgroup.hyperbolicLaplacian_periodize`: `Δ (periodize h) = periodize (Δ h)`.
* `Subgroup.locallyIntegrable_comp_quotientMk`: the lift to `ℍ` of a locally integrable function on
  `Γ \ ℍ` is locally integrable, and conversely (`Subgroup.locallyIntegrable_of_comp_quotientMk`).
* `TauCeti.CongruenceSubgroup.periodize_Gamma0_mk`: for `Γ = Γ₀(N)` the periodization is the sum
  over the image of `Γ₀(N)` in `PSL(2, ℤ)`.
* `Subgroup.integral_mul_periodize`: the unfolding identity.
* `Subgroup.integral_periodize_hyperbolicLaplacian_mul_conj_eq_integral_mul_conj_periodize`: the
  symmetry of `Δ` on periodizations, `∫ periodize (Δ h₁) · conj (periodize h₂) dμ_Γ =
  ∫ periodize h₁ · conj (periodize (Δ h₂)) dμ_Γ`.
* `Subgroup.integrableOn_dirichletIntegrand_periodize`: the Dirichlet integrand of a periodization
  is integrable over every fundamental domain.
* `Subgroup.integral_periodize_hyperbolicLaplacian_mul_conj_self`: the energy identity
  `⟨Δ u, u⟩ = ∫_s y² (|∂ₓ u|² + |∂ᵧ u|²) dμ` over a fundamental domain `s`, and its consequence
  `Subgroup.re_integral_periodize_hyperbolicLaplacian_mul_conj_self_nonneg`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002, §§1.2 and 4.1.
* The unfolding argument adapts Mathlib's `QuotientGroup.integral_eq_integral_automorphize` from
  the quotient of a group by a subgroup to the quotient `Γ \ ℍ`.
-/

public section

noncomputable section

open MeasureTheory MulAction Set Filter Topology TauCeti.UpperHalfPlane
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups ComplexConjugate ENNReal

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ)) {E : Type*} [AddCommMonoid E] [TopologicalSpace E]

/-- **The periodization of `h : ℍ → E` to `Γ \ ℍ`**: the orbit sum `Γ z ↦ ∑_g h (g • z)` over the
effective image `Γ.map sl2zToPSL2R` of `Γ` in `PSL(2, ℝ)`. It is well defined on orbits since
reindexing the sum by a group element does not change it; when the sum does not converge, the
value is `0`. Mathlib's `MulAction.automorphize` sums over the acting group itself, which for
`Γ ∋ -I` counts every translate twice; here the sum runs over the effective image while the
quotient remains the quotient by `Γ`, which carries the measure `Subgroup.quotientVolume`. -/
def periodize (h : ℍ → E) : orbitRel.Quotient Γ ℍ → E :=
  Quotient.lift (fun z ↦ ∑' g : Γ.map sl2zToPSL2R, h (g • z)) fun z w hzw ↦ by
    obtain ⟨g, rfl⟩ : ∃ g : Γ.map sl2zToPSL2R, g • w = z := by
      obtain ⟨γ, rfl⟩ := hzw
      exact ⟨⟨sl2zToPSL2R γ, mem_map_of_mem _ γ.property⟩, sl2zToPSL2R_smul γ w⟩
    simp_rw [smul_smul]
    exact (Equiv.mulRight g).tsum_eq fun g' ↦ h (g' • w)

/-- The periodization at the orbit of `z` is the orbit sum at `z`. -/
@[simp]
theorem periodize_mk (h : ℍ → E) (z : ℍ) :
    Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z) = ∑' g : Γ.map sl2zToPSL2R, h (g • z) :=
  (rfl)

/-- The periodization of the zero function vanishes. -/
@[simp]
theorem periodize_zero : Γ.periodize (0 : ℍ → E) = 0 := by
  funext x
  induction x using Quotient.inductionOn with | _ z =>
  simp

/-- Periodization commutes with complex conjugation. -/
@[simp]
theorem periodize_conj (h : ℍ → ℂ) (x : orbitRel.Quotient Γ ℍ) :
    Γ.periodize (fun z ↦ conj (h z)) x = conj (Γ.periodize h x) := by
  induction x using Quotient.inductionOn with | _ z =>
  rw [periodize_mk, periodize_mk, Complex.conj_tsum]

variable {Γ}

/-- Near each point, the periodization of a compactly supported function is a finite sum of
translates, over a finite set of group elements outside of which every translate vanishes. -/
theorem exists_finset_eventually_periodize_eq_sum {h : ℍ → E} (hh : HasCompactSupport h)
    (z₀ : ℍ) :
    ∃ s : Finset (Γ.map sl2zToPSL2R), ∀ᶠ z in 𝓝 z₀, (∀ g ∉ s, h (g • z) = 0) ∧
      Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z) = ∑ g ∈ s, h (g • z) :=
  TauCeti.exists_finset_eventually_tsum_eq_sum_comp_smul hh z₀

/-- The orbit sum defining the periodization of a compactly supported function is summable: it
has only finitely many nonzero terms. -/
theorem summable_periodize_apply_smul {h : ℍ → E} (hh : HasCompactSupport h) (z : ℍ) :
    Summable fun g : Γ.map sl2zToPSL2R ↦ h (g • z) := by
  obtain ⟨s, hs⟩ := exists_finset_eventually_periodize_eq_sum (Γ := Γ) hh z
  exact summable_of_ne_finset_zero fun g hg ↦ hs.self_of_nhds.1 g hg

/-- Periodization is additive on compactly supported functions. -/
theorem periodize_add [ContinuousAdd E] [T2Space E] {h₁ h₂ : ℍ → E}
    (hh₁ : HasCompactSupport h₁) (hh₂ : HasCompactSupport h₂) :
    Γ.periodize (h₁ + h₂) = Γ.periodize h₁ + Γ.periodize h₂ := by
  funext x
  induction x using Quotient.inductionOn with | _ z =>
  simp only [periodize_mk, Pi.add_apply]
  exact (summable_periodize_apply_smul hh₁ z).tsum_add (summable_periodize_apply_smul hh₂ z)

/-- Periodization commutes with scalar multiplication on compactly supported functions. -/
theorem periodize_const_smul {R : Type*} [Monoid R] [DistribMulAction R E]
    [ContinuousConstSMul R E] [T2Space E] (c : R) {h : ℍ → E} (hh : HasCompactSupport h) :
    Γ.periodize (c • h) = c • Γ.periodize h := by
  funext x
  induction x using Quotient.inductionOn with | _ z =>
  simp only [periodize_mk, Pi.smul_apply]
  exact (summable_periodize_apply_smul hh z).tsum_const_smul c

/-- The periodization of a continuous function with compact support is continuous on `Γ \ ℍ`. -/
theorem continuous_periodize [ContinuousAdd E] {h : ℍ → E} (hh : HasCompactSupport h)
    (hc : Continuous h) : Continuous (Γ.periodize h) := by
  refine Continuous.quotient_lift (continuous_iff_continuousAt.2 fun z₀ ↦ ?_) _
  obtain ⟨s, hs⟩ := exists_finset_eventually_periodize_eq_sum (Γ := Γ) hh z₀
  refine ContinuousAt.congr ?_ (hs.mono fun z hz ↦ hz.2.symm)
  exact (continuous_finsetSum s fun g _ ↦ hc.comp (continuous_const_smul g)).continuousAt

/-- The periodization of `h` vanishes off the image in `Γ \ ℍ` of the support of `h`: at a point
of `Γ \ ℍ` outside that image, every translate of `h` vanishes. -/
theorem support_periodize_subset (h : ℍ → E) :
    Function.support (Γ.periodize h) ⊆ Quotient.mk (orbitRel Γ ℍ) '' Function.support h := by
  intro x hx
  induction x using Quotient.inductionOn with | _ z =>
  by_contra hz
  refine hx ?_
  rw [periodize_mk, tsum_congr fun g ↦ Function.notMem_support.mp fun hg ↦
    hz ⟨g • z, hg, Γ.quotientMk_smul g z⟩, tsum_zero]

/-- The periodization of a compactly supported function on `ℍ` has compact support in `Γ \ ℍ`. -/
theorem hasCompactSupport_periodize {h : ℍ → E} (hh : HasCompactSupport h) :
    HasCompactSupport (Γ.periodize h) :=
  .of_support_subset_isCompact (hh.isCompact.image continuous_quotient_mk')
    ((Γ.support_periodize_subset h).trans (image_mono (subset_tsupport h)))

variable {h : ℍ → ℂ}

/-- The periodization of a continuous function with compact support on `ℍ` lies in every
`Lᵖ(Γ \ ℍ, μ_Γ)`: it is bounded, and it vanishes off the image of a compact set, whose measure is
at most the finite area of that set. -/
theorem memLp_periodize (hh : HasCompactSupport h) (hc : Continuous h) (p : ℝ≥0∞) :
    MemLp (Γ.periodize h) p Γ.quotientVolume := by
  set A := Quotient.mk (orbitRel Γ ℍ) '' tsupport h
  have hA : MeasurableSet A := Γ.measurableSet_image_quotientMk (isClosed_tsupport h).measurableSet
  have hAfin : Γ.quotientVolume A < ∞ :=
    (Γ.quotientVolume_image_quotientMk_le _).trans_lt hh.isCompact.measure_lt_top
  have hcont : Continuous fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z) :=
    (continuous_periodize hh hc).comp continuous_quotient_mk'
  obtain ⟨C, hC⟩ := hh.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  have hsupp : Function.support (Γ.periodize h) ⊆ A :=
    (Γ.support_periodize_subset h).trans (image_mono (subset_tsupport h))
  -- off `A` the periodization vanishes, and on `A` it takes the values of its lift on `tsupport h`
  have hbound (x : orbitRel.Quotient Γ ℍ) : ‖Γ.periodize h x‖ ≤ max C 0 := by
    by_cases hx : x ∈ A
    · obtain ⟨z, hz, rfl⟩ := hx
      exact (hC z hz).trans (le_max_left _ _)
    · rw [Function.notMem_support.mp fun h' ↦ hx (hsupp h'), norm_zero]
      exact le_max_right _ _
  have : IsFiniteMeasure (Γ.quotientVolume.restrict A) := isFiniteMeasure_restrict.mpr hAfin.ne
  rw [← indicator_eq_self.mpr hsupp, memLp_indicator_iff_restrict hA.nullMeasurableSet]
  exact MemLp.of_bound (measurable_from_quotient.mpr hcont.measurable).aestronglyMeasurable
    (max C 0) (ae_of_all _ hbound)

/-- Read through `ofComplex`, the periodization of a compactly supported function is a finite sum
of translates near each point of `ℍ`, over a finite set of group elements outside of which no
translate has that point in its support. -/
private theorem exists_finset_eventuallyEq_comp_ofComplex (hh : HasCompactSupport h) (z₀ : ℍ) :
    ∃ s : Finset (Γ.map sl2zToPSL2R), (∀ g ∉ s, z₀ ∉ tsupport fun z ↦ h (g • z)) ∧
      (fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex =ᶠ[𝓝 (z₀ : ℂ)]
        (fun z ↦ ∑ g ∈ s, h (g • z)) ∘ ofComplex := by
  obtain ⟨s, hs⟩ := exists_finset_eventually_periodize_eq_sum (Γ := Γ) hh z₀
  refine ⟨s, fun g hg ↦ notMem_tsupport_iff_eventuallyEq.2 ?_, EventuallyEq.comp_ofComplex ?_⟩ <;>
    filter_upwards [hs] with z hz
  · exact hz.1 g hg
  · exact hz.2

/-- The periodization of a compactly supported function of class `Cⁿ` on `ℍ`, read through
`ofComplex`, is of class `Cⁿ` on `ℍ`. -/
theorem contDiffOn_periodize {n : WithTop ℕ∞} (hh : HasCompactSupport h)
    (hC : ContDiffOn ℝ n (h ∘ ofComplex) upperHalfPlaneSet) :
    ContDiffOn ℝ n ((fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex)
      upperHalfPlaneSet := by
  suffices H : ∀ z₀ : ℍ, ContDiffAt ℝ n
      ((fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex) z₀ from
    fun w hw ↦ (H ⟨w, hw⟩).contDiffWithinAt
  intro z₀
  obtain ⟨s, -, hs⟩ := exists_finset_eventuallyEq_comp_ofComplex (Γ := Γ) hh z₀
  refine ContDiffAt.congr_of_eventuallyEq ?_ hs
  exact ContDiffAt.sum fun g _ ↦ contDiffAt_comp_psl_smul (g : PSL(2, ℝ))
    (hC.contDiffAt_coe_upperHalfPlane _)

/-- **The hyperbolic Laplacian commutes with periodization**: for `h` of class `C²` on `ℍ` with
compact support, `Δ (periodize h) = periodize (Δ h)`. -/
theorem hyperbolicLaplacian_periodize (hh : HasCompactSupport h)
    (hC : ContDiffOn ℝ 2 (h ∘ ofComplex) upperHalfPlaneSet) :
    hyperbolicLaplacian (fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) =
      fun z ↦ Γ.periodize (hyperbolicLaplacian h) (Quotient.mk (orbitRel Γ ℍ) z) := by
  funext z₀
  have hC' (g : PSL(2, ℝ)) : ContDiffAt ℝ 2 (h ∘ ofComplex) (g • z₀ : ℍ) :=
    hC.contDiffAt_coe_upperHalfPlane _
  obtain ⟨s, hzero, hs⟩ := exists_finset_eventuallyEq_comp_ofComplex (Γ := Γ) hh z₀
  rw [hyperbolicLaplacian_congr_nhds hs,
    hyperbolicLaplacian_fun_sum (s := s) (f := fun (g : Γ.map sl2zToPSL2R) τ ↦ h (g • τ))
      fun g _ ↦ contDiffAt_comp_psl_smul (g : PSL(2, ℝ)) (hC' g),
    periodize_mk, tsum_eq_sum fun g hg ↦ ?_]
  · exact Finset.sum_congr rfl fun g _ ↦ hyperbolicLaplacian_comp_psl_smul (g : PSL(2, ℝ)) (hC' g)
  · -- a translate vanishing near `z₀` has vanishing Laplacian at `z₀`
    rw [Subgroup.smul_def]
    exact (hyperbolicLaplacian_comp_psl_smul (g : PSL(2, ℝ)) (hC' g)).symm.trans
      (hyperbolicLaplacian_eq_zero_of_notMem_tsupport (hzero g hg))

variable (Γ)

/-- The periodization of a continuous function with compact support is integrable on `Γ \ ℍ`. -/
theorem integrable_periodize (hh : HasCompactSupport h) (hc : Continuous h) :
    Integrable (Γ.periodize h) Γ.quotientVolume :=
  memLp_one_iff_integrable.mp (Γ.memLp_periodize hh hc 1)

/-- For `f` locally integrable on `Γ \ ℍ` and `h` continuous with compact support on `ℍ`, the
product of `h` with the lift of `f` is integrable on `ℍ`. -/
theorem integrable_comp_quotientMk_mul {f : orbitRel.Quotient Γ ℍ → ℂ}
    (hf : LocallyIntegrable f Γ.quotientVolume) (hh : HasCompactSupport h) (hc : Continuous h) :
    Integrable fun z ↦ f (Quotient.mk (orbitRel Γ ℍ) z) * h z := by
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  have hfm : AEStronglyMeasurable (fun z ↦ f (Quotient.mk (orbitRel Γ ℍ) z)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving Γ.quasiMeasurePreserving_quotientMk
  refine ⟨hfm.mul hc.aestronglyMeasurable, ?_⟩
  -- The periodization of `|h|` is bounded and vanishes off a compact set, on which `f` is
  -- integrable.
  set k : ℍ → ℂ := fun z ↦ (‖h z‖ : ℂ)
  have hk : HasCompactSupport k := hh.comp_left (g := fun w ↦ (‖w‖ : ℂ)) (by simp)
  have hkc : Continuous k := Complex.continuous_ofReal.comp hc.norm
  set A := Quotient.mk (orbitRel Γ ℍ) '' tsupport k
  have hsupp : Function.support (fun x ↦ f x * Γ.periodize k x) ⊆ A :=
    (Function.support_mul_subset_right _ _).trans <|
      (Γ.support_periodize_subset k).trans (image_mono (subset_tsupport k))
  have hfA : IntegrableOn f A Γ.quotientVolume :=
    hf.integrableOn_isCompact (hk.isCompact.image continuous_quotient_mk')
  have hfk : Integrable (fun x ↦ f x * Γ.periodize k x) Γ.quotientVolume :=
    (integrableOn_iff_integrable_of_support_subset hsupp).mp <|
      hfA.mul_of_top_left ((Γ.memLp_periodize hk hkc ∞).restrict A)
  -- Unfolding identifies the integral of `|f| · periodize |h|` with the one of `|f| |h|` on `ℍ`.
  have henorm (z : ℍ) : ‖Γ.periodize k (Quotient.mk (orbitRel Γ ℍ) z)‖ₑ =
      ∑' g : Γ.map sl2zToPSL2R, ‖h (g • z)‖ₑ := by
    have hsum := summable_periodize_apply_smul (Γ := Γ) hh.norm z
    rw [periodize_mk, ← Complex.ofReal_tsum, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]
    simp only [ofReal_norm]
  have hfin := hfk.2
  rw [hasFiniteIntegral_def, Γ.lintegral_quotientVolume hs hfk.1.eNorm] at hfin
  rw [hasFiniteIntegral_def, hs.lintegral_eq_tsum'', ← lintegral_tsum]
  · refine lt_of_eq_of_lt (lintegral_congr fun z ↦ ?_) hfin
    simp only [eNorm_mul, quotientMk_smul, henorm, ENNReal.tsum_mul_left]
  · exact fun g ↦ ((hfm.mul hc.aestronglyMeasurable).comp_quasiMeasurePreserving
      (measurePreserving_smul g volume).quasiMeasurePreserving).eNorm.restrict

/-- The lift to `ℍ` of a locally integrable function on `Γ \ ℍ` is locally integrable. -/
theorem locallyIntegrable_comp_quotientMk {f : orbitRel.Quotient Γ ℍ → ℂ}
    (hf : LocallyIntegrable f Γ.quotientVolume) :
    LocallyIntegrable fun z ↦ f (Quotient.mk (orbitRel Γ ℍ) z) := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  obtain ⟨h, hh1, -, hh, -⟩ := exists_continuous_one_zero_of_isCompact hK
    isClosed_empty (disjoint_empty K)
  refine ((Γ.integrable_comp_quotientMk_mul hf (h := fun z ↦ (h z : ℂ))
    (hh.comp_left Complex.ofReal_zero) (by fun_prop)).integrableOn (s := K)).congr_fun
      (fun z hz ↦ ?_) hK.measurableSet
  simp [hh1 hz]

/-- A function on `Γ \ ℍ` is almost everywhere strongly measurable if its lift to `ℍ` is. The null
set on which the lift differs from a strongly measurable function has a null image in `Γ \ ℍ`; off
the preimage of this image the lift is strongly measurable, hence so is `f` off the image. -/
theorem aestronglyMeasurable_of_comp_quotientMk {E : Type*} [NormedAddCommGroup E]
    {f : orbitRel.Quotient Γ ℍ → E}
    (hf : AEStronglyMeasurable fun z ↦ f (Quotient.mk (orbitRel Γ ℍ) z)) :
    AEStronglyMeasurable f Γ.quotientVolume := by
  obtain ⟨g, hg, hfg⟩ := hf
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.1 hfg)
  have hAm := Γ.measurableSet_image_quotientMk hZm
  set A := Quotient.mk (orbitRel Γ ℍ) '' Z
  have hA0 : Γ.quotientVolume A = 0 :=
    nonpos_iff_eq_zero.1 ((Γ.quotientVolume_image_quotientMk_le Z).trans_eq hZ0)
  have hlift : (Aᶜ.indicator f) ∘ Quotient.mk (orbitRel Γ ℍ) =
      (Quotient.mk (orbitRel Γ ℍ) ⁻¹' A)ᶜ.indicator g := by
    funext z
    by_cases hz : Quotient.mk (orbitRel Γ ℍ) z ∈ A
    · simp [hz]
    · have : f (Quotient.mk (orbitRel Γ ℍ) z) = g z := by
        by_contra h
        exact hz (mem_image_of_mem _ (hZ h))
      simp [hz, this]
  have hmeas : StronglyMeasurable (Aᶜ.indicator f) := by
    have h := hg.indicator (measurable_quotient_mk'' hAm).compl
    rw [← hlift] at h
    exact stronglyMeasurable_from_quotient.2 h
  refine ⟨_, hmeas, ?_⟩
  filter_upwards [compl_mem_ae_iff.2 hA0] with x hx
  exact (indicator_of_mem hx f).symm

/-- A function on `Γ \ ℍ` is locally integrable if its lift to `ℍ` is: the image in `Γ \ ℍ` of a
subset of `ℍ` has at most its hyperbolic area. -/
theorem locallyIntegrable_of_comp_quotientMk {E : Type*} [NormedAddCommGroup E]
    {f : orbitRel.Quotient Γ ℍ → E}
    (hf : LocallyIntegrable fun z ↦ f (Quotient.mk (orbitRel Γ ℍ) z)) :
    LocallyIntegrable f Γ.quotientVolume := by
  intro x
  induction x using Quotient.inductionOn with | _ z =>
  obtain ⟨U, hU, hfU⟩ := hf z
  refine ⟨_, isOpenQuotientMap_quotientMk.isOpenMap.image_mem_nhds hU,
    (Γ.aestronglyMeasurable_of_comp_quotientMk hf.aestronglyMeasurable).restrict, ?_⟩
  have hle : Γ.quotientVolume.restrict (Quotient.mk (orbitRel Γ ℍ) '' U) ≤
      (volume.restrict U).map (Quotient.mk (orbitRel Γ ℍ)) := Measure.le_iff.2 fun A hA ↦ by
    rw [Measure.restrict_apply hA, Measure.map_apply measurable_quotient_mk'' hA,
      Measure.restrict_apply (measurable_quotient_mk'' hA), ← image_preimage_inter]
    exact Γ.quotientVolume_image_quotientMk_le _
  rw [hasFiniteIntegral_def]
  exact (lintegral_mono' hle le_rfl).trans_lt ((lintegral_map_le _
    measurable_quotient_mk''.aemeasurable).trans_lt hfU.2)

/-- **The unfolding identity.** For a locally integrable function `f` on `Γ \ ℍ`, for instance a
continuous function or one in `L²`, and a continuous function `h` on `ℍ` with compact support, the
integral of `f` against the periodization of `h` over `Γ \ ℍ` is the integral of the lift of `f`
against `h` over `ℍ`. -/
theorem integral_mul_periodize {f : orbitRel.Quotient Γ ℍ → ℂ}
    (hf : LocallyIntegrable f Γ.quotientVolume) (hh : HasCompactSupport h) (hc : Continuous h) :
    ∫ x, f x * Γ.periodize h x ∂Γ.quotientVolume =
      ∫ z, f (Quotient.mk (orbitRel Γ ℍ) z) * h z := by
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  have hmeas : AEStronglyMeasurable (fun x ↦ f x * Γ.periodize h x) Γ.quotientVolume :=
    hf.aestronglyMeasurable.mul (Γ.memLp_periodize hh hc 2).aestronglyMeasurable
  rw [Γ.integral_quotientVolume hs hmeas,
    hs.integral_eq_setIntegral_tsum (Γ.integrable_comp_quotientMk_mul hf hh hc)]
  refine setIntegral_congr_fun₀ hs.nullMeasurableSet fun z _ ↦ ?_
  simp only [periodize_mk, quotientMk_smul, tsum_mul_left]

variable {Γ}

/-- The pairing of the periodizations of `Δ h₁` and `h₂` over `Γ \ ℍ`, unfolded to `ℍ`. -/
private theorem integral_periodize_hyperbolicLaplacian_mul_conj_eq {h₁ h₂ : ℍ → ℂ}
    (hh₁ : HasCompactSupport h₁) (hC₁ : ContDiffOn ℝ 2 (h₁ ∘ ofComplex) upperHalfPlaneSet)
    (hh₂ : HasCompactSupport h₂) (hc₂ : Continuous h₂) :
    ∫ x, Γ.periodize (hyperbolicLaplacian h₁) x * conj (Γ.periodize h₂ x) ∂Γ.quotientVolume =
      ∫ z, hyperbolicLaplacian (fun z ↦ Γ.periodize h₁ (Quotient.mk (orbitRel Γ ℍ) z)) z *
        conj (h₂ z) := by
  simp_rw [← periodize_conj]
  rw [integral_mul_periodize Γ (h := fun z ↦ conj (h₂ z))
    (Γ.integrable_periodize hh₁.hyperbolicLaplacian
      (continuous_hyperbolicLaplacian hC₁)).locallyIntegrable
    (hh₂.comp_left (map_zero _)) (Complex.continuous_conj.comp hc₂),
    hyperbolicLaplacian_periodize hh₁ hC₁]

variable (Γ)

/-- **The hyperbolic Laplacian is symmetric on periodizations.** For functions `h₁, h₂` of class
`C²` on `ℍ` with compact support, the periodizations `u = periodize h₁` and `v = periodize h₂`
satisfy `⟨Δ u, v⟩ = ⟨u, Δ v⟩` in `L²(Γ \ ℍ, μ_Γ)`, where `Δ u = periodize (Δ h₁)` and
`Δ v = periodize (Δ h₂)` by `Subgroup.hyperbolicLaplacian_periodize`. -/
theorem integral_periodize_hyperbolicLaplacian_mul_conj_eq_integral_mul_conj_periodize
    {h₁ h₂ : ℍ → ℂ}
    (hh₁ : HasCompactSupport h₁) (hC₁ : ContDiffOn ℝ 2 (h₁ ∘ ofComplex) upperHalfPlaneSet)
    (hh₂ : HasCompactSupport h₂) (hC₂ : ContDiffOn ℝ 2 (h₂ ∘ ofComplex) upperHalfPlaneSet) :
    ∫ x, Γ.periodize (hyperbolicLaplacian h₁) x * conj (Γ.periodize h₂ x) ∂Γ.quotientVolume =
      ∫ x, Γ.periodize h₁ x * conj (Γ.periodize (hyperbolicLaplacian h₂) x)
        ∂Γ.quotientVolume := by
  rw [integral_periodize_hyperbolicLaplacian_mul_conj_eq hh₁ hC₁ hh₂
      (continuous_of_contDiffOn_comp_ofComplex hC₂),
    integral_hyperbolicLaplacian_mul_conj_eq_integral_mul_conj_hyperbolicLaplacian
      (fun z _ ↦ (contDiffOn_periodize hh₁ hC₁).contDiffAt_coe_upperHalfPlane z) hC₂ hh₂]
  simp_rw [← periodize_conj]
  exact (integral_mul_periodize Γ (h := fun z ↦ conj (hyperbolicLaplacian h₂ z))
    (Γ.integrable_periodize hh₁
      (continuous_of_contDiffOn_comp_ofComplex hC₁)).locallyIntegrable
    (hh₂.hyperbolicLaplacian.comp_left (map_zero _))
    (Complex.continuous_conj.comp (continuous_hyperbolicLaplacian hC₂))).symm

variable {Γ}

/-- The orbit sum of the Dirichlet integrand of the periodization `u` of `h` against the
translates of `h` is the Dirichlet integrand of `u` against itself. -/
private theorem tsum_dirichletIntegrand_smul (hh : HasCompactSupport h)
    (hC : ContDiffOn ℝ 1 (h ∘ ofComplex) upperHalfPlaneSet) (z : ℍ) :
    ∑' g : Γ.map sl2zToPSL2R,
        dirichletIntegrand (fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) h (g • z) =
      dirichletIntegrand (fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z))
        (fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) z := by
  set u : ℍ → ℂ := fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)
  have hu : ContDiffOn ℝ 1 (u ∘ ofComplex) upperHalfPlaneSet := contDiffOn_periodize hh hC
  have hhg (g : PSL(2, ℝ)) : DifferentiableAt ℝ ((fun τ ↦ h (g • τ)) ∘ ofComplex) z :=
    (contDiffAt_comp_psl_smul g (hC.contDiffAt_coe_upperHalfPlane _)).differentiableAt (by norm_num)
  -- by conformal invariance, each term is the integrand of `u` against a translate of `h` at `z`
  have hterm (g : Γ.map sl2zToPSL2R) :
      dirichletIntegrand u h (g • z) = dirichletIntegrand u (fun τ ↦ h (g • τ)) z := by
    have hinv : (fun τ ↦ u ((g : PSL(2, ℝ)) • τ)) = u :=
      funext fun τ ↦ congrArg (Γ.periodize h) (quotientMk_smul Γ g τ)
    have := dirichletIntegrand_comp_psl_smul (g : PSL(2, ℝ))
      ((hu.contDiffAt_coe_upperHalfPlane (g • z)).differentiableAt (by norm_num))
      ((hC.contDiffAt_coe_upperHalfPlane (g • z)).differentiableAt (by norm_num))
    rw [hinv] at this
    exact this.symm
  obtain ⟨s, hzero, hs⟩ := exists_finset_eventuallyEq_comp_ofComplex (Γ := Γ) hh z
  have hfd (e : ℂ) : fderiv ℝ (u ∘ ofComplex) z e =
      ∑ g ∈ s, fderiv ℝ ((fun τ ↦ h (g • τ)) ∘ ofComplex) z e := by
    have hsum := fderiv_fun_sum (𝕜 := ℝ) (x := (z : ℂ)) (u := s)
      (A := fun g ↦ (fun τ ↦ h (g • τ)) ∘ ofComplex) fun g _ ↦ hhg g
    rw [hs.fderiv_eq]
    simp only [Function.comp_def] at hsum ⊢
    simp [hsum]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := s) fun g hg ↦ ?_]
  · simp only [dirichletIntegrand_apply, hfd, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  · exact dirichletIntegrand_eq_zero_of_notMem_tsupport (hzero g hg)

/-- The Dirichlet integrand `y² (|∂ₓ u|² + |∂ᵧ u|²)` of the periodization `u` of a compactly
supported `C¹` function on `ℍ` is integrable over every fundamental domain. -/
theorem integrableOn_dirichletIntegrand_periodize (hh : HasCompactSupport h)
    (hC : ContDiffOn ℝ 1 (h ∘ ofComplex) upperHalfPlaneSet) {s : Set ℍ}
    (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s) :
    IntegrableOn (dirichletIntegrand (fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z))
      (fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z))) s := by
  have hu := contDiffOn_periodize (Γ := Γ) hh hC
  have hi := integrable_dirichletIntegrand hu hC hh
  refine ⟨(continuous_dirichletIntegrand hu hu).aestronglyMeasurable, lt_of_le_of_lt ?_ hi.2⟩
  have hm (g : Γ.map sl2zToPSL2R) : AEMeasurable (fun z ↦ ‖dirichletIntegrand
      (fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) h (g • z)‖ₑ) (volume.restrict s) :=
    (hi.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_smul g volume).quasiMeasurePreserving).eNorm.restrict
  rw [hs.lintegral_eq_tsum'', ← lintegral_tsum hm]
  refine lintegral_mono fun z ↦ ?_
  rw [← tsum_dirichletIntegrand_smul hh hC z]
  exact eNorm_tsum_le_tsum_eNorm

/-- **The energy identity on `Γ \ ℍ`.** For a function `h` of class `C²` on `ℍ` with compact
support, with periodization `u = periodize h`, and for any fundamental domain `s` of the effective
image of `Γ`, the quadratic form `⟨Δ u, u⟩` in `L²(Γ \ ℍ, μ_Γ)` is the Dirichlet energy
`∫_s (|∂ₓ u|² + |∂ᵧ u|²) dx dy = ∫_s y² (|∂ₓ u|² + |∂ᵧ u|²) dμ` of `u` on the fundamental
domain. -/
theorem integral_periodize_hyperbolicLaplacian_mul_conj_self (hh : HasCompactSupport h)
    (hC : ContDiffOn ℝ 2 (h ∘ ofComplex) upperHalfPlaneSet) {s : Set ℍ}
    (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s) :
    ∫ x, Γ.periodize (hyperbolicLaplacian h) x * conj (Γ.periodize h x) ∂Γ.quotientVolume =
      ((∫ z in s, z.im ^ 2 *
        (‖fderiv ℝ ((fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex) z 1‖ ^ 2 +
          ‖fderiv ℝ ((fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex) z I‖ ^
            2) : ℝ) : ℂ) := by
  have hu := contDiffOn_periodize (Γ := Γ) hh hC
  -- unfold to `ℍ`, apply Green's identity there, and fold the Dirichlet integrand back
  rw [integral_periodize_hyperbolicLaplacian_mul_conj_eq hh hC hh
      (continuous_of_contDiffOn_comp_ofComplex hC),
    integral_hyperbolicLaplacian_mul_conj (fun z _ ↦ hu.contDiffAt_coe_upperHalfPlane z)
      (hC.of_le one_le_two) hh,
    ← integral_dirichletIntegrand,
    hs.integral_eq_setIntegral_tsum (integrable_dirichletIntegrand (hu.of_le one_le_two)
      (hC.of_le one_le_two) hh),
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun₀ hs.nullMeasurableSet fun z _ ↦ ?_
  rw [tsum_dirichletIntegrand_smul hh (hC.of_le one_le_two) z, dirichletIntegrand_apply,
    Complex.mul_conj', Complex.mul_conj']
  push_cast
  ring

/-- **The hyperbolic Laplacian is nonnegative on periodizations**: for `h` of class `C²` on `ℍ`
with compact support and `u = periodize h`, the real part of `⟨Δ u, u⟩` in `L²(Γ \ ℍ, μ_Γ)` is
nonnegative. -/
theorem re_integral_periodize_hyperbolicLaplacian_mul_conj_self_nonneg (hh : HasCompactSupport h)
    (hC : ContDiffOn ℝ 2 (h ∘ ofComplex) upperHalfPlaneSet) :
    0 ≤ (∫ x, Γ.periodize (hyperbolicLaplacian h) x * conj (Γ.periodize h x)
      ∂Γ.quotientVolume).re := by
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  rw [integral_periodize_hyperbolicLaplacian_mul_conj_self hh hC hs, Complex.ofReal_re]
  exact integral_nonneg fun z ↦ by positivity

end Subgroup

namespace TauCeti.CongruenceSubgroup

/-- The images of `Γ₀(N)` in `PSL(2, ℝ)`, through `PSL(2, ℤ)` and through `SL(2, ℤ)`, agree. -/
theorem map_psl2zToPSL2R_Gamma0Projective (N : ℕ) :
    (Gamma0Projective N).map psl2zToPSL2R =
      (CongruenceSubgroup.Gamma0 N).map sl2zToPSL2R := by
  rw [Gamma0Projective_def, Subgroup.map_map]
  congr 1
  ext1 a
  exact psl2zToPSL2R_mk a

/-- The orbit sum over `Γ₀(N) / {±1}` of a function on `ℍ` is its periodization to
`Γ₀(N) \ ℍ`. -/
theorem periodize_Gamma0_mk {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (N : ℕ)
    (h : ℍ → E) (z : ℍ) :
    (CongruenceSubgroup.Gamma0 N).periodize h
        (Quotient.mk (orbitRel (CongruenceSubgroup.Gamma0 N) ℍ) z) =
      ∑' γ : Gamma0Projective N, h ((γ : PSL(2, ℤ)) • z) := by
  rw [Subgroup.periodize_mk, ← map_psl2zToPSL2R_Gamma0Projective,
    ← ((Gamma0Projective N).equivMapOfInjective _ psl2zToPSL2R_injective).toEquiv.tsum_eq]
  exact tsum_congr fun γ ↦ congrArg h (psl2zToPSL2R_smul _ z)

end TauCeti.CongruenceSubgroup
