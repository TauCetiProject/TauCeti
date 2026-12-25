/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Measure
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Geometry.Manifold.Current.Mass.Compactness
import TauCeti.Geometry.Manifold.Current.Mass.DenseTests
import TauCeti.Geometry.Manifold.Current.Mass.Domination
import TauCeti.Geometry.Manifold.Current.SmulLeft
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.MeasureTheory.Integral.SmoothTests

/-!
# Currents given by a measure and a field of `k`-vectors

Let `M` be a manifold with a continuous Riemannian metric and `ν` a measure on `M`. A field `σ` of
continuous linear functionals `σ x` on the alternating `k`-forms of `T_x M`, that is a field of
`k`-vectors, which is locally integrable for the norm dual to the comass
(`TauCeti.IsLocallyIntegrableMultivector`), defines the `k`-current
`s ↦ ∫ σ x (s x) dν(x)` (`TauCeti.Current.ofMultivector`). It has locally finite mass, and its mass
measure is `‖σ‖ ν`.

Measurability of `σ` is asked of the functions `x ↦ σ x (s x)` for the test forms `s`. Countably
many test forms have dense values at every point
(`TauCeti.TestForm.exists_addMonoidHom_forall_denseRange`), so this gives measurability of the dual
norm `‖σ x‖`, and the integrals `∫ σ x (s x) dν(x)` determine `σ` almost everywhere.

## Main declarations

* `TauCeti.Current.continuous_of_forall_isCompact`: a linear functional on test forms that is
  bounded on the unit-comass tests supported in each compact set is continuous.
* `TauCeti.IsLocallyIntegrableMultivector`: locally integrable fields of `k`-vectors.
* `TauCeti.IsLocallyIntegrableMultivector.aemeasurable_enorm`: their dual norm is measurable.
* `TauCeti.IsLocallyIntegrableMultivector.ae_eq_of_forall_integral_eq`: they are determined almost
  everywhere by their integrals against test forms.
* `TauCeti.Current.ofMultivector`: the current of a measure and a field of `k`-vectors.
* `TauCeti.Current.massMeasure_ofMultivector`: its mass measure is `‖σ‖ ν`.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (currents representable by
  integration).
* L. Simon, *Introduction to Geometric Measure Theory*.
-/

public noncomputable section

open Bundle Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

section DenseRange

variable {W D : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A bound for a functional on a dense range of vectors is a bound for its norm. -/
private theorem norm_le_of_denseRange {e : D → W} (he : DenseRange e) {τ : StrongDual ℝ W} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ d, ‖τ (e d)‖ ≤ C * ‖e d‖) : ‖τ‖ ≤ C :=
  τ.opNorm_le_bound hC fun w ↦ he.induction_on w
    (isClosed_le (by fun_prop) (by fun_prop)) h

/-- The operator norm bound `|τ w| ≤ ‖τ‖ ‖w‖`, stated for a normed space so that it applies to the
fibres of the bundle of alternating forms. -/
private theorem enorm_apply_le (τ : StrongDual ℝ W) (w : W) : ‖τ w‖ₑ ≤ ‖τ‖ₑ * ‖w‖ₑ :=
  τ.le_opENorm w

/-- The norm of a functional is a supremum over a dense range of vectors. -/
private theorem enorm_eq_iSup_of_denseRange {e : D → W} (he : DenseRange e) (τ : StrongDual ℝ W) :
    ‖τ‖ₑ = ⨆ d, ‖τ (e d)‖ₑ / ‖e d‖ₑ := by
  refine le_antisymm ?_ (iSup_le fun d ↦ ENNReal.div_le_of_le_mul (τ.le_opENorm _))
  by_cases htop : ⨆ d, ‖τ (e d)‖ₑ / ‖e d‖ₑ = ⊤
  · exact htop ▸ le_top
  rw [← ENNReal.ofReal_toReal htop, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (norm_le_of_denseRange he ENNReal.toReal_nonneg fun d ↦ ?_)
  by_cases hd : e d = 0
  · simp [hd]
  rw [← div_le_iff₀ (norm_pos_iff.2 hd), ← toReal_eNorm, ← toReal_eNorm, ← ENNReal.toReal_div]
  exact ENNReal.toReal_mono htop (le_iSup (fun d ↦ ‖τ (e d)‖ₑ / ‖e d‖ₑ) d)

/-- The norm of a field of functionals is measurable if its values and the norms are measurable for
countably many fields of vectors with dense values. -/
private theorem aemeasurable_enorm_of_denseRange {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {ν : Measure X} {W : X → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, NormedSpace ℝ (W x)]
    {σ : ∀ x, StrongDual ℝ (W x)} {e : ι → ∀ x, W x} (he : ∀ x, DenseRange fun i ↦ e i x)
    (hσ : ∀ i, AEMeasurable (fun x ↦ ‖σ x (e i x)‖ₑ) ν)
    (hnorm : ∀ i, AEMeasurable (fun x ↦ ‖e i x‖ₑ) ν) : AEMeasurable (fun x ↦ ‖σ x‖ₑ) ν := by
  simp only [fun x ↦ enorm_eq_iSup_of_denseRange (he x) (σ x)]
  exact .iSup fun i ↦ (hσ i).div (hnorm i)

/-- The norm on the dual of a normed space `W`, with `W` an explicit argument. Instance search does
not unify the topologies involved when `W` is a space of alternating forms on a tangent space. -/
@[expose, implicit_reducible]
def strongDualNormedAddCommGroup (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    NormedAddCommGroup (StrongDual ℝ W) :=
  inferInstance

/-- The normed space structure on the dual of a normed space `W`, with `W` an explicit argument. -/
@[expose, implicit_reducible]
def strongDualNormedSpace (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    @NormedSpace ℝ (StrongDual ℝ W) _ (strongDualNormedAddCommGroup W).toSeminormedAddCommGroup :=
  inferInstance

end DenseRange

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {k : ℕ}

/-- The norm of a `k`-vector at `x`, a continuous linear functional on the alternating `k`-forms of
`T_x M`: it is dual to the comass. -/
instance instNormedAddCommGroupDualForm (x : M) :
    NormedAddCommGroup (StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :=
  strongDualNormedAddCommGroup (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)

/-- The `k`-vectors at a point form a normed space. -/
instance instNormedSpaceDualForm (x : M) :
    NormedSpace ℝ (StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :=
  strongDualNormedSpace (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)

/-! ### Continuity of functionals of locally finite mass -/

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Continuity along a family of test forms may be checked after multiplying the forms by a
function that does not change them. -/
-- The topology of `X` is an implicit argument rather than an instance: it is applied to the
-- fixed-support stages of test forms, whose frame topology is not an instance.
private theorem continuous_comp_of_smulLeftCLM_eq {X : Type*} {_ : TopologicalSpace X}
    {ι : X → TestForm I M k} (hι : Continuous ι) {χ : C^∞⟮I, M; ℝ⟯} {t : TestForm I M k → ℝ}
    (ht : Continuous fun s ↦ t (BundleTest.smulLeftCLM χ s))
    (hχ : ∀ σ, BundleTest.smulLeftCLM χ (ι σ) = ι σ) : Continuous (t ∘ ι) :=
  (ht.comp hι).congr fun σ ↦ congrArg t (hχ σ)

/-- **Functionals of order zero are continuous.** A linear functional on the test `k`-forms which,
for every compact set `K`, is bounded on the tests of comass at most one supported in `K` is
continuous for the test topology. -/
theorem Current.continuous_of_forall_isCompact [T2Space M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {t : TestForm I M k →ₗ[ℝ] ℝ}
    (ht : ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ s : TestForm I M k, closure {x | s x ≠ 0} ⊆ K →
      (∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) → |t s| ≤ C) :
    Continuous t := by
  refine (BundleTest.continuous_iff_continuous_comp t).2 fun K ↦ ?_
  -- Cut off by a smooth function which is one on `K`.
  obtain ⟨ρ, hρ, hone, hρc, -, hρ₁⟩ :=
    K.isCompact.exists_contMDiff_one_nhds_tsupport_subset I isOpen_univ (subset_univ _)
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨ρ, hρ⟩
  obtain ⟨C, hC⟩ := ht (tsupport ρ) hρc
  have hcont : Continuous (t ∘ₗ (BundleTest.smulLeftCLM χ).toLinearMap) := by
    refine Current.continuous_of_abs_apply_le (C := C) fun s hs ↦
      hC _ ((BundleTest.tsupport_smulLeftCLM_subset χ s).trans inter_subset_left) fun x ↦ ?_
    change ‖TestForm.formEquiv (BundleTest.smulLeftCLM χ s) x‖ ≤ 1
    rw [TestForm.norm_formEquiv_smulLeftCLM, abs_of_nonneg (show 0 ≤ χ x from (hρ₁ x).1)]
    exact (mul_le_of_le_one_left (norm_nonneg (TestForm.formEquiv s x)) (hρ₁ x).2).trans (hs x)
  refine continuous_comp_of_smulLeftCLM_eq (BundleTest.continuous_ofSupportedIn K) hcont
    fun s ↦ BundleTest.ext fun x ↦ (BundleTest.smulLeftCLM_apply χ _ x).trans ?_
  by_cases hx : x ∈ (K : Set M)
  · have h₁ : χ x = 1 := (eventually_nhdsSet_iff_forall.1 hone x hx).self_of_nhds
    rw [h₁, one_smul]
  · have h₀ := not_not.1 fun h ↦ hx (BundleTest.tsupport_ofSupportedIn_subset K s
      (subset_closure h))
    exact ((congrArg (χ x • ·) h₀).trans (smul_zero _)).trans h₀.symm

/-! ### Locally integrable fields of `k`-vectors -/

variable [MeasurableSpace M]

/-- A field `σ` of continuous linear functionals on the alternating `k`-forms of the tangent spaces,
that is a field of `k`-vectors, is **locally integrable** with respect to a measure `ν` if its
pairing with every test form is almost everywhere strongly measurable and the integral of its norm
over every compact set is finite. The norm of `σ x` is the one dual to the comass. -/
structure IsLocallyIntegrableMultivector (ν : Measure M)
    (σ : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) : Prop where
  /-- The pairing with a test form is measurable. -/
  aestronglyMeasurable_apply (s : TestForm I M k) :
    AEStronglyMeasurable (fun x ↦ σ x (TestForm.formEquiv s x)) ν
  /-- The norm has finite integral over every compact set. -/
  setLIntegral_enorm_lt_top {K : Set M} (hK : IsCompact K) : ∫⁻ x in K, ‖σ x‖ₑ ∂ν < ⊤

namespace IsLocallyIntegrableMultivector

variable {ν : Measure M} {σ σ' : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)}

/-- The pairing of a field of `k`-vectors with a test form is dominated by the norm of the field
times the comass of the form. -/
theorem lintegral_enorm_apply_le (ν : Measure M)
    (σ : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) (s : TestForm I M k) :
    ∫⁻ x, ‖σ x (TestForm.formEquiv s x)‖ₑ ∂ν ≤ ∫⁻ x, ‖σ x‖ₑ * ‖TestForm.formEquiv s x‖ₑ ∂ν :=
  lintegral_mono fun x ↦ enorm_apply_le (W := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (σ x) _

variable [BorelSpace M] [T2Space M]

omit [T2Space M] in
/-- If a test form is supported in `K` and has comass at most `C`, then its pairing with `σ` has
integral at most `C ∫_K ‖σ‖ dν`. -/
theorem lintegral_enorm_apply_le_mul (ν : Measure M)
    (σ : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) {s : TestForm I M k}
    {K : Set M} (hs : closure {x | s x ≠ 0} ⊆ K) {C : ℝ≥0}
    (hC : ∀ x, ‖TestForm.formEquiv s x‖ ≤ C) :
    ∫⁻ x, ‖σ x (TestForm.formEquiv s x)‖ₑ ∂ν ≤ C * ∫⁻ x in K, ‖σ x‖ₑ ∂ν := by
  have hK : MeasurableSet (closure {x | s x ≠ 0}) := isClosed_closure.measurableSet
  calc ∫⁻ x, ‖σ x (TestForm.formEquiv s x)‖ₑ ∂ν
      ≤ ∫⁻ x, (closure {x | s x ≠ 0}).indicator (fun x ↦ C * ‖σ x‖ₑ) x ∂ν := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ closure {x | s x ≠ 0}
        · rw [indicator_of_mem hx, mul_comm]
          refine
            (enorm_apply_le (W := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (σ x) _).trans
              (mul_le_mul_right ?_ _)
          rw [← ofReal_norm]
          exact (ENNReal.ofReal_le_ofReal (hC x)).trans_eq (ENNReal.ofReal_coe_nnreal)
        · have h₀ : TestForm.formEquiv s x = 0 := TestForm.formEquiv_apply_eq_zero_iff.2
            (not_not.1 fun h ↦ hx (subset_closure h))
          rw [h₀, map_zero, eNorm_zero]
          exact zero_le
    _ = C * ∫⁻ x in closure {x | s x ≠ 0}, ‖σ x‖ₑ ∂ν := by
        rw [lintegral_indicator hK, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ ≤ C * ∫⁻ x in K, ‖σ x‖ₑ ∂ν := by gcongr

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
/-- The pairing of a locally integrable field of `k`-vectors with a test form is integrable. -/
theorem integrable_apply (hσ : IsLocallyIntegrableMultivector ν σ) (s : TestForm I M k) :
    Integrable (fun x ↦ σ x (TestForm.formEquiv s x)) ν := by
  obtain ⟨C, hC⟩ := s.exists_bound_norm_formEquiv
  exact ⟨hσ.aestronglyMeasurable_apply s, (lintegral_enorm_apply_le_mul ν σ subset_rfl hC).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (hσ.setLIntegral_enorm_lt_top s.isCompact_tsupport))⟩

variable [I.Boundaryless] [SecondCountableTopology M]

omit [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- A property of a point and an alternating form which holds almost everywhere for each test form
holds almost everywhere for a sequence of forms with dense values, simultaneously. -/
private theorem ae_exists_denseRange {p : ∀ x : M, (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) → Prop}
    (h : ∀ s : TestForm I M k, ∀ᵐ x ∂ν, p x (TestForm.formEquiv s x)) :
    ∀ᵐ x ∂ν, ∃ e : (ℕ →₀ ℚ) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ, DenseRange e ∧ ∀ c, p x (e c) := by
  obtain ⟨Φ, hΦ⟩ := TestForm.exists_addMonoidHom_forall_denseRange (I := I) (M := M) (k := k)
  filter_upwards [ae_all_iff.2 fun c ↦ h (Φ c)] with x hx
  exact ⟨_, hΦ x, hx⟩

/-- **Measurability of the norm.** The norm dual to the comass of a field of `k`-vectors is
measurable when its pairings with test forms are. -/
theorem aemeasurable_enorm (hσ : ∀ s : TestForm I M k,
      AEStronglyMeasurable (fun x ↦ σ x (TestForm.formEquiv s x)) ν) :
    AEMeasurable (fun x ↦ ‖σ x‖ₑ) ν := by
  obtain ⟨Φ, hΦ⟩ := TestForm.exists_addMonoidHom_forall_denseRange (I := I) (M := M) (k := k)
  exact aemeasurable_enorm_of_denseRange (W := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    hΦ (fun c ↦ (hσ (Φ c)).eNorm) fun c ↦ (Φ c).measurable_enorm_formEquiv.aemeasurable

omit [BorelSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- A pointwise bound `|σ x (s x)| ≤ b x ‖s x‖` for every test form `s`, almost everywhere, bounds
the norm of `σ` almost everywhere. -/
theorem ae_norm_le_of_forall {b : M → ℝ} (hb : ∀ᵐ x ∂ν, 0 ≤ b x)
    (h : ∀ s : TestForm I M k, ∀ᵐ x ∂ν,
      ‖σ x (TestForm.formEquiv s x)‖ ≤ b x * ‖TestForm.formEquiv s x‖) :
    ∀ᵐ x ∂ν, ‖σ x‖ ≤ b x := by
  filter_upwards [hb, ae_exists_denseRange (p := fun x a ↦ ‖σ x a‖ ≤ b x * ‖a‖) h]
    with x hx ⟨e, he, hσe⟩
  exact norm_le_of_denseRange (W := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) he hx hσe

/-- **Fields of `k`-vectors are determined by their integrals.** Two locally integrable fields of
`k`-vectors with the same integrals against every test form agree almost everywhere. -/
theorem ae_eq_of_forall_integral_eq
    (hσ : IsLocallyIntegrableMultivector ν σ) (hσ' : IsLocallyIntegrableMultivector ν σ')
    (h : ∀ s : TestForm I M k, ∫ x, σ x (TestForm.formEquiv s x) ∂ν =
      ∫ x, σ' x (TestForm.formEquiv s x) ∂ν) :
    ∀ᵐ x ∂ν, σ x = σ' x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have key (s : TestForm I M k) : ∀ᵐ x ∂ν,
      σ x (TestForm.formEquiv s x) - σ' x (TestForm.formEquiv s x) = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      ((hσ.integrable_apply s).sub (hσ'.integrable_apply s)).locallyIntegrable fun g hg _ ↦ ?_
    let G : C^∞⟮I, M; ℝ⟯ := ⟨g, hg⟩
    have hG (τ : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) (x : M) :
        τ x (TestForm.formEquiv (BundleTest.smulLeftCLM G s) x) =
          g x * τ x (TestForm.formEquiv s x) :=
      TestForm.apply_formEquiv_smulLeftCLM G s (τ x)
    have hint {τ : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)}
        (hτ : IsLocallyIntegrableMultivector ν τ) :
        Integrable (fun x ↦ g x * τ x (TestForm.formEquiv s x)) ν :=
      (hτ.integrable_apply (BundleTest.smulLeftCLM G s)).congr (.of_forall (hG τ))
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub (hint hσ) (hint hσ'), sub_eq_zero]
    simpa only [hG] using h (BundleTest.smulLeftCLM G s)
  filter_upwards [ae_exists_denseRange (p := fun x a ↦ σ x a - σ' x a = 0) key] with x ⟨e, he, hx⟩
  exact DFunLike.coe_injective (he.equalizer (σ x).continuous (σ' x).continuous
    (funext fun c ↦ sub_eq_zero.1 (hx c)))

end IsLocallyIntegrableMultivector

/-! ### The current of a measure and a field of `k`-vectors -/

namespace Current

variable [BorelSpace M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {ν : Measure M}
  {σ : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)}

/-- The **current `σ ν`** of a measure `ν` and a locally integrable field `σ` of `k`-vectors: its
value on a test form `s` is `∫ σ x (s x) dν(x)`. -/
def ofMultivector (ν : Measure M) (σ : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))
    (hσ : IsLocallyIntegrableMultivector ν σ) : Current I M k :=
  let t : TestForm I M k →ₗ[ℝ] ℝ :=
    { toFun s := ∫ x, σ x (TestForm.formEquiv s x) ∂ν
      map_add' s s' := by
        rw [← integral_add (hσ.integrable_apply s) (hσ.integrable_apply s')]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [TestForm.formEquiv.map_add, BundleTest.add_apply, map_add]
      map_smul' a s := by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [TestForm.formEquiv.map_smul, BundleTest.smul_apply, map_smul] }
  { t with
    cont := continuous_of_forall_isCompact fun K hK ↦
      ⟨(∫⁻ x in K, ‖σ x‖ₑ ∂ν).toReal, fun s hs h₁ ↦ by
        have h := (eNorm_integral_le_lintegral_eNorm fun x ↦ σ x (TestForm.formEquiv s x)).trans
          (IsLocallyIntegrableMultivector.lintegral_enorm_apply_le_mul ν σ hs (C := 1) h₁)
        rw [ENNReal.coe_one, one_mul] at h
        rw [← Real.norm_eq_abs, ← toReal_eNorm]
        exact ENNReal.toReal_mono (hσ.setLIntegral_enorm_lt_top hK).ne h⟩ }

/-- The current `σ ν` evaluates a test form by integration. -/
theorem ofMultivector_apply (hσ : IsLocallyIntegrableMultivector ν σ) (s : TestForm I M k) :
    ofMultivector ν σ hσ s = ∫ x, σ x (TestForm.formEquiv s x) ∂ν :=
  (rfl)

/-- The local mass of `σ ν` on a set `U` contained in a set `K` is at most `∫_K ‖σ‖ dν`. -/
theorem localMass_ofMultivector_le (hσ : IsLocallyIntegrableMultivector ν σ) (K : Set M) :
    (ofMultivector ν σ hσ).localMass K ≤ ∫⁻ x in K, ‖σ x‖ₑ ∂ν := by
  refine localMass_le_iff.2 fun s hs h₁ ↦ ?_
  rw [ofMultivector_apply]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simpa using IsLocallyIntegrableMultivector.lintegral_enorm_apply_le_mul ν σ hs (C := 1) h₁

/-- The current `σ ν` has locally finite mass. -/
theorem hasLocallyFiniteMass_ofMultivector (hσ : IsLocallyIntegrableMultivector ν σ) :
    (ofMultivector ν σ hσ).HasLocallyFiniteMass :=
  hasLocallyFiniteMass_iff_localMass_ne_top.2 fun K hK ↦
    ne_top_of_le_ne_top (hσ.setLIntegral_enorm_lt_top hK).ne (localMass_ofMultivector_le hσ K)

variable [I.Boundaryless] [SecondCountableTopology M] [IsLocallyFiniteMeasure ν]

omit [IsLocallyFiniteMeasure ν] in
/-- The mass measure of `σ ν` is at most `‖σ‖ ν`. -/
private theorem massMeasure_ofMultivector_le (hσ : IsLocallyIntegrableMultivector ν σ) :
    (ofMultivector ν σ hσ).massMeasure ≤ ν.withDensity fun x ↦ ‖σ x‖ₑ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have hw := IsLocallyIntegrableMultivector.aemeasurable_enorm hσ.aestronglyMeasurable_apply
  have : IsFiniteMeasureOnCompacts (ν.withDensity fun x ↦ ‖σ x‖ₑ) := ⟨fun K hK ↦ by
    rw [withDensity_apply _ hK.measurableSet]
    exact hσ.setLIntegral_enorm_lt_top hK⟩
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  refine massMeasure_le_of_enorm_apply_le _ _ fun s ↦ ?_
  rw [ofMultivector_apply, lintegral_withDensity_eq_lintegral_mul₀ hw
    s.measurable_enorm_formEquiv.aemeasurable]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (IsLocallyIntegrableMultivector.lintegral_enorm_apply_le ν σ s)

/-- **The mass measure of `σ ν` is `‖σ‖ ν`**, for the norm of `k`-vectors dual to the comass. -/
theorem massMeasure_ofMultivector (hσ : IsLocallyIntegrableMultivector ν σ) :
    (ofMultivector ν σ hσ).massMeasure = ν.withDensity fun x ↦ ‖σ x‖ₑ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have hle := massMeasure_ofMultivector_le hσ
  refine le_antisymm hle ?_
  set S := ofMultivector ν σ hσ
  have hac : S.massMeasure ≪ ν :=
    hle.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  -- The density `r` of the mass measure with respect to `ν` bounds `‖σ‖`.
  let r (x : M) : ℝ := (S.massMeasure.rnDeriv ν x).toReal
  have hr : LocallyIntegrable r ν := locallyIntegrable_iff.2 fun K hK ↦
    Measure.integrableOn_toReal_rnDeriv hK.measure_lt_top.ne
  have hσr : ∀ᵐ x ∂ν, ‖σ x‖ ≤ r x := by
    refine IsLocallyIntegrableMultivector.ae_norm_le_of_forall
      (.of_forall fun _ ↦ ENNReal.toReal_nonneg) fun s ↦ ?_
    have hv : Integrable (fun x ↦ ‖TestForm.formEquiv s x‖ • r x) ν :=
      hr.integrable_smul_left_of_hasCompactSupport s.continuous_norm_formEquiv <|
        .intro s.isCompact_tsupport fun _ hx ↦
          TestForm.norm_formEquiv_eq_zero (not_not.1 fun h ↦ hx (subset_closure h))
    have hv' : LocallyIntegrable (fun x ↦ r x * ‖TestForm.formEquiv s x‖) ν :=
      (hv.congr (.of_forall fun x ↦ mul_comm _ _)).locallyIntegrable
    refine ae_abs_le_of_forall_abs_integral_contMDiff_mul_le I
      (hσ.integrable_apply s).locallyIntegrable hv' fun g hg _ ↦ ?_
    let G : C^∞⟮I, M; ℝ⟯ := ⟨g, hg⟩
    have h := abs_apply_le_integral_massMeasure (hasLocallyFiniteMass_ofMultivector hσ)
      (BundleTest.smulLeftCLM G s)
    rw [← integral_rnDeriv_smul hac, ofMultivector_apply] at h
    simp only [TestForm.norm_formEquiv_smulLeftCLM,
      fun x ↦ TestForm.apply_formEquiv_smulLeftCLM G s (σ x), smul_eq_mul] at h
    refine h.trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
    exact mul_left_comm _ _ _
  rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
  refine withDensity_mono ?_
  filter_upwards [hσr] with x hx
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal hx).trans ENNReal.ofReal_toReal_le

/-- The total mass of `σ ν` is the integral of `‖σ‖`. -/
theorem mass_ofMultivector (hσ : IsLocallyIntegrableMultivector ν σ) :
    (ofMultivector ν σ hσ).mass = ∫⁻ x, ‖σ x‖ₑ ∂ν := by
  rw [← massMeasure_univ _ (hasLocallyFiniteMass_ofMultivector hσ), massMeasure_ofMultivector,
    withDensity_apply _ .univ, Measure.restrict_univ]

end Current

end TauCeti
