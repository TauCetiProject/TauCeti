/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Distribution.Constancy.Basic
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
import TauCeti.Analysis.Distribution.AELeOfIntegral
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.OrderZero
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.MvPolynomial.Poincare
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Distributions with vanishing derivatives of high order are polynomials

A distribution on a connected open subset `Ω` of `EuclideanSpace ℝ ι` whose directional derivatives
of order `m + 1` all vanish is a polynomial function of total degree at most `m`
(`Distribution.exists_mem_polynomialsDegLE_eq_ofFun_of_forall_iteratedLineDerivOp_eq_zero`). For
`m = 0` this is the constancy theorem for distributions. In general, by induction, the coordinate
derivatives of the distribution are polynomials of degree at most `m - 1`; they form a closed
family because derivatives of distributions commute, so they have a polynomial potential, which
differs from the distribution by a constant.

For a measure `ν` the hypothesis says that the integral against `ν` of every derivative of order
`m + 1` of a test function on `Ω` vanishes. Then `ν` has on `Ω` a density with respect to Lebesgue
measure which is a polynomial of degree at most `m`, nonnegative on `Ω`
(`MeasureTheory.Measure.exists_mem_polynomialsDegLE_restrict_eq_withDensity`). The same holds on any
finite-dimensional real vector space, in the coordinates of a basis
(`MeasureTheory.Measure.exists_totalDegree_le_restrict_eq_map_withDensity`).

## Main results

* `Distribution.lineDerivOp_comm`: directional derivatives of a distribution commute.
* `Distribution.lineDerivOp_ofFun_of_contDiffOn`: the distributional derivative of a `C¹` function
  is its classical derivative.
* `Distribution.lineDerivOp_eq_zero_of_basis`: vanishing of all directional derivatives can be
  checked on a basis.
* `Distribution.exists_mem_polynomialsDegLE_eq_ofFun_of_forall_iteratedLineDerivOp_eq_zero`: a
  distribution with vanishing derivatives of order `m + 1` is a polynomial of degree at most `m`.
* `MeasureTheory.Measure.exists_mem_polynomialsDegLE_restrict_eq_withDensity`: the same for
  measures on Euclidean space.
* `MeasureTheory.Measure.exists_totalDegree_le_restrict_eq_map_withDensity`: the same for measures
  on a finite-dimensional vector space with a basis.

## References

* L. Schwartz, *Théorie des distributions*, Hermann, 1966, Chapitre II, §6.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer, 1990,
  Section 3.1.
-/

public section

open Set MeasureTheory TopologicalSpace LineDeriv
open scoped Distributions Topology ContDiff

namespace Distribution

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- Directional derivatives of a distribution commute. -/
theorem lineDerivOp_comm (T : 𝓓'(Ω, F)) (v w : E) : ∂_{v} (∂_{w} T) = ∂_{w} (∂_{v} T) := by
  ext φ
  simp only [lineDerivOp_apply_apply, map_neg, neg_neg, TestFunction.lineDerivOp_comm φ w v]

/-- **Classical derivatives are distributional derivatives.** For a function `f` of class `C¹` on
`Ω`, the derivative along `v` of the distribution `f` is the distribution `x ↦ f'(x) v`. -/
theorem lineDerivOp_ofFun_of_contDiffOn [FiniteDimensional ℝ E] [CompleteSpace F]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → F} (μ : Measure E) [μ.IsAddHaarMeasure] (hf : ContDiffOn ℝ 1 f Ω) (v : E) :
    ∂_{v} (ofFun Ω f μ ⊤) = ofFun Ω (fun x ↦ fderiv ℝ f x v) μ ⊤ := by
  have h := (hf.hasWeakFDerivOn_fderiv (μ := μ)).hasWeakLineDerivOn v
  obtain ⟨-, h₁, h₂, h⟩ := TauCeti.hasWeakLineDerivOn_iff_testFunction.1 h
  ext φ
  rw [lineDerivOp_apply_apply, map_neg, ofFun_apply h₁, ofFun_apply h₂, neg_eq_iff_eq_neg, ← h]
  simp only [TestFunction.lineDerivOp_apply]

/-- A distribution whose derivatives along the vectors of a basis vanish has vanishing directional
derivatives. -/
theorem lineDerivOp_eq_zero_of_basis {ι : Type*} (b : Module.Basis ι ℝ E) {T : 𝓓'(Ω, F)}
    (h : ∀ i, ∂_{b i} T = 0) (v : E) : ∂_{v} T = 0 := by
  let D : E →ₗ[ℝ] 𝓓'(Ω, F) :=
    { toFun := fun v ↦ ∂_{v} T
      map_add' := fun v w ↦ lineDerivOp_left_add v w T
      map_smul' := fun c v ↦ lineDerivOp_left_smul c v T }
  exact LinearMap.congr_fun (b.ext (f₁ := D) (f₂ := 0) h) v

end General

section Euclidean

variable {ι : Type*} [Fintype ι] {Ω : Opens (EuclideanSpace ℝ ι)}

open TauCeti

/-- **Distributions with vanishing derivatives of order `m + 1` are polynomials.** A distribution on
a connected open subset of Euclidean space, all of whose iterated directional derivatives of order
`m + 1` vanish, is integration against a polynomial function of total degree at most `m`, for any
additive Haar measure `μ`. -/
theorem exists_mem_polynomialsDegLE_eq_ofFun_of_forall_iteratedLineDerivOp_eq_zero
    (μ : Measure (EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure]
    (hΩ : IsConnected (Ω : Set (EuclideanSpace ℝ ι))) {m : ℕ} (T : 𝓓'(Ω, ℝ))
    (hT : ∀ v : Fin (m + 1) → EuclideanSpace ℝ ι, ∂^{v} T = 0) :
    ∃ q ∈ polynomialsDegLE ι m, T = ofFun Ω q μ ⊤ := by
  classical
  induction m generalizing T with
  | zero =>
    obtain ⟨c, hc, -⟩ := T.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero μ hΩ
      fun v ↦ by simpa [iteratedLineDerivOp_succ_left] using hT ![v]
    exact ⟨_, const_mem_polynomialsDegLE ι 0 c, hc⟩
  | succ m ih =>
    let e (i : ι) : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
    -- The coordinate derivatives are polynomials `q i` of degree `m`.
    choose q hq hqT using fun i ↦ ih (∂_{e i} T) fun v ↦ by
      simpa [iteratedLineDerivOp_succ_right] using hT (Fin.snoc v (e i))
    have hC (n) {f} {k} (hf : f ∈ polynomialsDegLE ι k) : ContDiff ℝ n f :=
      contDiff_of_mem_polynomialsDegLE hf
    have hloc {f} {k} (hf : f ∈ polynomialsDegLE ι k) : LocallyIntegrableOn f Ω μ :=
      (hC 0 hf).continuous.locallyIntegrable.locallyIntegrableOn _
    -- They form a closed family of polynomials, since derivatives of `T` commute.
    have hclosed (i j x) : fderiv ℝ (q i) x (e j) = fderiv ℝ (q j) x (e i) := by
      have h := T.lineDerivOp_comm (e j) (e i)
      rw [hqT i, hqT j, lineDerivOp_ofFun_of_contDiffOn μ (hC 1 (hq i)).contDiffOn,
        lineDerivOp_ofFun_of_contDiffOn μ (hC 1 (hq j)).contDiffOn] at h
      have hi := fderiv_apply_mem_polynomialsDegLE (hq i) (e j)
      have hj := fderiv_apply_mem_polynomialsDegLE (hq j) (e i)
      exact congrFun (eq_of_mem_polynomialsDegLE_of_ae_eq_isOpen (mu := μ) hi hj Ω.isOpen
        hΩ.nonempty (ofFun_injective (hloc hi) (hloc hj) h)) x
    obtain ⟨Q, hQ, hQq⟩ := exists_mem_polynomialsDegLE_fderiv_single_eq hq hclosed
    -- `T` and the potential `Q` have the same derivatives, so they differ by a constant.
    have hd (i : ι) : ∂_{e i} (T - ofFun Ω Q μ ⊤) = 0 := by
      rw [lineDerivOp_eq_lineDerivCLM, map_sub, ← lineDerivOp_eq_lineDerivCLM,
        ← lineDerivOp_eq_lineDerivCLM, hqT i,
        lineDerivOp_ofFun_of_contDiffOn μ (hC 1 hQ).contDiffOn, funext (hQq i), sub_self]
    obtain ⟨c, hc, -⟩ := existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero
      (T - ofFun Ω Q μ ⊤) μ hΩ fun v ↦ lineDerivOp_eq_zero_of_basis
        (EuclideanSpace.basisFun ι ℝ).toBasis (fun i ↦ by simpa using hd i) v
    refine ⟨Q + fun _ ↦ c, add_mem hQ (const_mem_polynomialsDegLE ι _ c), ?_⟩
    rw [ofFun_add (hloc hQ) (hloc (const_mem_polynomialsDegLE ι 0 c)), ← hc, add_sub_cancel]

end Euclidean

end Distribution

namespace MeasureTheory.Measure

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- A locally finite measure whose integrals of test functions on `Ω` are those of a continuous
density `q`, nonnegative on `Ω`, has density `q` on `Ω`. -/
private theorem restrict_eq_withDensity_of_forall_integral_eq
    {μ ν : Measure (EuclideanSpace ℝ ι)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {q : EuclideanSpace ℝ ι → ℝ} (hq : Continuous q)
    (hq0 : ∀ x ∈ Ω, 0 ≤ q x)
    (h : ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, φ x ∂ν = ∫ x, φ x * q x ∂μ) :
    ν.restrict Ω = (μ.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (q x) := by
  let U : Opens (EuclideanSpace ℝ ι) := ⟨Ω, hΩ⟩
  -- Two measures on `Ω` with the same integrals of test functions agree.
  have hofReal : Measurable fun x ↦ ENNReal.ofReal (q x) :=
    ENNReal.measurable_ofReal.comp hq.measurable
  have : IsLocallyFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (q x)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hq
  have hemb : MeasurableEmbedding ((↑) : U → EuclideanSpace ℝ ι) := .subtypeVal hΩ.measurableSet
  have := hΩ.locallyCompactSpace
  have hfin (ρ : Measure (EuclideanSpace ℝ ι)) [IsLocallyFiniteMeasure ρ] :
      IsFiniteMeasureOnCompacts (ρ.comap ((↑) : U → EuclideanSpace ℝ ι)) :=
    IsFiniteMeasureOnCompacts.comap' ρ continuous_subtypeVal hemb
  have := hfin ν
  have := hfin (μ.withDensity fun x ↦ ENNReal.ofReal (q x))
  rw [← restrict_withDensity hΩ.measurableSet, ← map_comap_subtypeVal hΩ.measurableSet,
    ← map_comap_subtypeVal hΩ.measurableSet]
  refine congrArg _ (ext_of_integral_eq_on_testFunction (Ω := U) fun φ ↦ ?_)
  have hoff (x) (hx : x ∉ Ω) : φ x = 0 := φ.zero_on_compl hx
  refine (integral_subtype_comap hΩ.measurableSet φ).trans (Eq.trans ?_
    (integral_subtype_comap hΩ.measurableSet φ).symm)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset,
    integral_withDensity_eq_integral_toReal_smul hofReal (by simp)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ω
  · simp [ENNReal.toReal_ofReal (hq0 x hx), mul_comm]
  · simp [hoff x hx]

/-- **Measures with vanishing derivatives of order `m + 1` have polynomial density.** Let `ν` be a
locally finite measure on Euclidean space and `Ω` a preconnected open set such that
`∫ Dᵐ⁺¹φ(v₀, …, v_m) dν = 0` for every test function `φ` supported in `Ω` and all directions `vᵢ`.
Then the restriction of `ν` to `Ω` has a density `q` with respect to any additive Haar measure `μ`,
where `q` is a polynomial function of total degree at most `m`, nonnegative on `Ω`. -/
theorem exists_mem_polynomialsDegLE_restrict_eq_withDensity
    (μ : Measure (EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure] {ν : Measure (EuclideanSpace ℝ ι)}
    [IsLocallyFiniteMeasure ν] {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {m : ℕ}
    (h : ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ v, ∫ x, iteratedFDeriv ℝ (m + 1) φ x v ∂ν = 0) :
    ∃ q ∈ polynomialsDegLE ι m, (∀ x ∈ Ω, 0 ≤ q x) ∧
      ν.restrict Ω = (μ.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (q x) := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, zero_mem _, by simp, by simp⟩
  let U : Opens (EuclideanSpace ℝ ι) := ⟨Ω, hΩ⟩
  have h1 : LocallyIntegrableOn (fun _ ↦ (1 : ℝ)) (U : Set (EuclideanSpace ℝ ι)) ν :=
    (locallyIntegrable_const 1).locallyIntegrableOn _
  obtain ⟨q, hq, hT⟩ :=
    Distribution.exists_mem_polynomialsDegLE_eq_ofFun_of_forall_iteratedLineDerivOp_eq_zero (Ω := U)
      μ ⟨hne, hΩc⟩ (m := m) (Distribution.ofFun U (fun _ ↦ (1 : ℝ)) ν ⊤) fun v ↦ by
        ext φ
        rw [Distribution.iteratedLineDerivOp_apply_apply, Distribution.ofFun_apply h1]
        simp only [TestFunction.iteratedLineDerivOp_apply_eq_iteratedFDeriv, smul_eq_mul, mul_one]
        rw [h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset]
        simp
  have hqc : Continuous q := (contDiff_of_mem_polynomialsDegLE (n := 0) hq).continuous
  have hqi : LocallyIntegrableOn q (U : Set (EuclideanSpace ℝ ι)) μ :=
    hqc.locallyIntegrable.locallyIntegrableOn _
  -- Integration against `ν` is integration against `q dμ` on test functions.
  have hint (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφs : tsupport φ ⊆ Ω) : ∫ x, φ x ∂ν = ∫ x, φ x * q x ∂μ := by
    have := DFunLike.congr_fun hT (⟨φ, hφ, hφc, hφs⟩ : 𝓓(U, ℝ))
    rw [Distribution.ofFun_apply h1, Distribution.ofFun_apply hqi] at this
    simpa using this
  have hq0 (x) (hx : x ∈ Ω) : 0 ≤ q x := by
    refine nonneg_of_forall_integral_sq_smul_nonneg (μ := μ) hΩ hqc.continuousOn
      (fun ψ hψ hψc hψs ↦ ?_) hx
    have hs : tsupport (fun x ↦ ψ x ^ 2) ⊆ tsupport ψ :=
      closure_mono fun y hy h0 ↦ hy (by simp [h0])
    have := hint (fun x ↦ ψ x ^ 2) (hψ.pow 2) (hψc.of_isClosed_subset (isClosed_tsupport _) hs)
      (hs.trans hψs)
    simp only [smul_eq_mul, ← this]
    exact integral_nonneg fun x ↦ sq_nonneg _
  exact ⟨q, hq, hq0, restrict_eq_withDensity_of_forall_integral_eq hΩ hqc hq0 hint⟩

/-- **Measures with vanishing derivatives of order `m + 1` have polynomial density, in linear
coordinates.** Let `ν` be a locally finite measure on a finite-dimensional real vector space `V`
with basis `B`, and `Ω` a preconnected open set such that `∫ Dᵐ⁺¹φ(v₀, …, v_m) dν = 0` for every
test function `φ` supported in `Ω` and all directions `vᵢ`. Then there is a polynomial `Q` of total
degree at most `m`, nonnegative on `Ω`, such that the restriction of `ν` to `Ω` is the image under
`a ↦ ∑ᵢ aᵢ Bᵢ` of Lebesgue measure with density `Q(a)` on `{a | ∑ᵢ aᵢ Bᵢ ∈ Ω}`. -/
theorem exists_totalDegree_le_restrict_eq_map_withDensity
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    (B : Module.Basis ι ℝ V) {ν : Measure V} [IsLocallyFiniteMeasure ν] {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) {m : ℕ}
    (h : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ v, ∫ x, iteratedFDeriv ℝ (m + 1) φ x v ∂ν = 0) :
    ∃ Q : MvPolynomial ι ℝ, Q.totalDegree ≤ m ∧
      (∀ a : ι → ℝ, ∑ i, a i • B i ∈ Ω → 0 ≤ MvPolynomial.eval a Q) ∧
      ν.restrict Ω = (volume.withDensity fun a : ι → ℝ ↦ {a : ι → ℝ | ∑ i, a i • B i ∈ Ω}.indicator
        (fun a ↦ ENNReal.ofReal (MvPolynomial.eval a Q)) a).map fun a ↦ ∑ i, a i • B i := by
  have := B.finiteDimensional_of_finite
  -- `L a = ∑ᵢ aᵢ Bᵢ`, on Euclidean space.
  let L : EuclideanSpace ℝ ι ≃L[ℝ] V := (EuclideanSpace.equiv ι ℝ).trans B.equivFunL.symm
  have hL (a : EuclideanSpace ℝ ι) : L a = ∑ i, a i • B i := B.equivFun_symm_apply _
  let e : EuclideanSpace ℝ ι ≃ᵐ V := L.toHomeomorph.toMeasurableEquiv
  have hloc : IsLocallyFiniteMeasure (ν.map e.symm) := by
    have := isFiniteMeasureOnCompacts_map_of_isProperMap ν L.symm.toHomeomorph.isProperMap
    exact inferInstanceAs (IsLocallyFiniteMeasure (ν.map L.symm.toHomeomorph))
  obtain ⟨q, hq, hq0, hqν⟩ := exists_mem_polynomialsDegLE_restrict_eq_withDensity (m := m)
    volume (ν := ν.map e.symm) (hΩ.preimage L.continuous)
    (hΩc.preimage_of_isOpenMap L.injective L.toHomeomorph.isOpenMap
      (by simp [L.surjective.range_eq])) fun φ hφ hφc hφΩ v ↦ by
    -- The derivatives of `φ` at `L⁻¹ y` are those of `φ ∘ L⁻¹` at `y`.
    have hd (y : V) : iteratedFDeriv ℝ (m + 1) φ (L.symm y) v =
        iteratedFDeriv ℝ (m + 1) (φ ∘ L.symm) y (L ∘ v) := by
      have := L.symm.toContinuousLinearMap.iteratedFDeriv_comp_right hφ y
        (i := m + 1) (mod_cast le_top)
      simp only [ContinuousLinearEquiv.coe_coe] at this
      rw [this]
      simp [Function.comp_def]
    have hs : tsupport (φ ∘ L.symm) = L.symm ⁻¹' tsupport φ :=
      tsupport_comp_eq_preimage φ L.symm.toHomeomorph
    rw [integral_map_equiv]
    refine (integral_congr_ae (.of_forall hd)).trans (h _ (hφ.comp L.symm.contDiff)
      (hφc.comp_homeomorph L.symm.toHomeomorph) (fun y hy ↦ ?_) _)
    rw [hs] at hy
    simpa using hφΩ hy
  obtain ⟨Q, hQ, rfl⟩ := (mem_polynomialsDegLE_iff _).1 hq
  refine ⟨Q, hQ, fun a ha ↦ by simpa using hq0 (WithLp.toLp 2 a) (by simpa [hL] using ha), ?_⟩
  -- Push `ν = Q da` forward along `L`; Lebesgue measure is that of `ι → ℝ`.
  have hΩm : MeasurableSet (e ⁻¹' Ω) := (hΩ.preimage L.continuous).measurableSet
  have hsum : (fun a : ι → ℝ ↦ ∑ i, a i • B i) = e ∘ WithLp.toLp 2 :=
    funext fun a ↦ (hL (WithLp.toLp 2 a)).symm
  have hmap : ((ν.map e.symm).restrict (e ⁻¹' Ω)).map e = ((volume.restrict (e ⁻¹' Ω)).withDensity
      fun x ↦ ENNReal.ofReal (polynomialEvalₗ ι Q x)).map e := congrArg (map e) hqν
  have hp : MeasurableEmbedding (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
  rw [← e.restrict_map, e.map_map_symm, ← withDensity_indicator hΩm,
    ← (PiLp.volume_preserving_toLp ι).map_eq, ← hp.map_withDensity_comp,
    map_map e.measurable hp.measurable, ← hsum] at hmap
  rw [hmap]
  refine congrArg (map _) (congrArg volume.withDensity (funext fun a ↦ ?_))
  have ha : WithLp.toLp 2 a ∈ e ⁻¹' Ω ↔ ∑ i, a i • B i ∈ Ω := by
    rw [mem_preimage, ← Function.comp_apply (f := e), ← hsum]
  by_cases h : ∑ i, a i • B i ∈ Ω <;> simp [indicator, ha, h]

end MeasureTheory.Measure
