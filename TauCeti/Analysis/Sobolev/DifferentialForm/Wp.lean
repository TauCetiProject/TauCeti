/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.WeakExtDeriv
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Sobolev spaces of differential forms

For an open set `Ω` of a finite-dimensional real inner product space `V`, a measure `μ` finite on
compact sets and `1 ≤ p ≤ ∞`, the space `WᵖΛᵏ(Ω)` consists of the `Lᵖ` differential `k`-forms on
`Ω` whose weak exterior derivative (`TauCeti.HasWeakExtDerivOn`) is again an `Lᵖ` form. Forms
carry the pointwise Gram norm of `TauCeti.Covector`, and only the exterior derivative, not the
full gradient, is required to be integrable: in dimension at least two the form `sign x₁ dx₁` has
weak exterior derivative zero but no weak gradient.

As for `TauCeti.W1p`, an element is recorded as an `Lᵖ` jet `(u, du)` valued in the Euclidean
product `WithLp 2 (Covector V k × Covector V (k + 1))`. Its norm is the `Lᵖ` norm of the pointwise
graph norm `√(‖u x‖² + ‖du x‖²)`, which lies between `max ‖u‖ₚ ‖du‖ₚ` and `‖u‖ₚ + ‖du‖ₚ`
(`TauCeti.WpForm.norm_value_le`, `TauCeti.WpForm.norm_extDeriv_le`,
`TauCeti.WpForm.norm_le_norm_value_add_norm_extDeriv`). The admissible jets are cut out by the
integration-by-parts identities against scalar test functions, each of which is a continuous linear
functional of the jet; hence they form a closed subspace (`TauCeti.wpFormSubmodule`), and
`TauCeti.WpForm` is a Banach space. At `p = 2` it is a Hilbert space with inner product
`⟪u, v⟫ + ⟪du, dv⟫` (`TauCeti.WpForm.inner_eq_inner_value_add_inner_extDeriv`); for Euclidean
space with Lebesgue measure this is the space `HΛᵏ(Ω)` on which the `L²` de Rham complex is
built.

## Main declarations

* `TauCeti.wpFormSubmodule`: the closed subspace of `Lᵖ` jets `J` with
  `HasWeakExtDerivOn μ Ω (J ·).fst (J ·).snd` (`TauCeti.mem_wpFormSubmodule_iff`).
* `TauCeti.WpForm`: the space `WᵖΛᵏ(Ω)`, complete in its graph norm, and `TauCeti.HForm`, its
  Hilbert case `HΛᵏ(Ω) = W²Λᵏ(Ω)`.
* `TauCeti.WpForm.value`, `TauCeti.WpForm.extDeriv`: the form and its weak exterior derivative,
  as continuous linear maps into the `Lᵖ` forms of degree `k` and `k + 1`.
* `TauCeti.WpForm.mk`: the element given by an `Lᵖ` form with an `Lᵖ` weak exterior derivative;
  `TauCeti.WpForm.ext` says that an element is determined by its form, and
  `TauCeti.WpForm.exists_value_eq_iff` that the forms arising are exactly the `Lᵖ` forms having an
  `Lᵖ` weak exterior derivative.
* `TauCeti.WpForm.extDerivForm`: `d` as a bounded map `WᵖΛᵏ(Ω) → WᵖΛᵏ⁺¹(Ω)`, whose image is
  weakly closed (`TauCeti.WpForm.extDeriv_extDerivForm`).
* `TauCeti.WpForm.valueEquivOfFinrankLE`: in top degree and above, every locally integrable form
  is weakly closed, so the graph space is isometric to all of `Lᵖ`, even at `p = ∞`.

## References

* D. N. Arnold, R. S. Falk, R. Winther, *Finite element exterior calculus, homological techniques,
  and applications*, Acta Numerica 15 (2006), §2.
-/

public section

noncomputable section

open LineDeriv MeasureTheory TopologicalSpace
open scoped Distributions RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsFiniteMeasureOnCompacts μ]
  {Ω : Opens V} {p : ENNReal} [Fact (1 ≤ p)] {k : ℕ}

variable (V k) in
/-- The fibre of a jet of a differential `k`-form: the form and a candidate exterior derivative,
with the Euclidean product of the Gram norms. -/
abbrev FormJet := WithLp 2 (Covector V k × Covector V (k + 1))

/-- The continuous functional of a jet `J` whose vanishing is the integration-by-parts identity
of `HasWeakExtDerivOn` for `(J ·).fst` and `(J ·).snd`, tested against `φ` on the tuple `v`. -/
private def testFunctional (φ : 𝓓(Ω, ℝ)) (v : Fin (k + 1) → V) :
    Lp (FormJet V k) p (μ.restrict Ω) →L[ℝ] ℝ :=
  TestFunction.lpPairingCLM (ContinuousLinearMap.lsmul ℝ ℝ) p (μ.restrict Ω) φ ∘L
      ((Covector.coefficientCLM v).comp (WithLp.sndL 2 ℝ _ _)).compLpL p (μ.restrict Ω) +
    ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
      TestFunction.lpPairingCLM (ContinuousLinearMap.lsmul ℝ ℝ) p (μ.restrict Ω) (∂_{v i} φ) ∘L
        ((Covector.coefficientCLM (i.removeNth v)).comp (WithLp.fstL 2 ℝ _ _)).compLpL p
          (μ.restrict Ω)

private theorem testFunctional_apply (φ : 𝓓(Ω, ℝ)) (v : Fin (k + 1) → V)
    (J : Lp (FormJet V k) p (μ.restrict Ω)) :
    testFunctional φ v J = ∫ x, φ x • (J x).snd.ofCovector v ∂μ +
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
        ∫ x, lineDeriv ℝ (φ : V → ℝ) x (v i) • (J x).fst.ofCovector (i.removeNth v) ∂μ := by
  simp only [testFunctional, add_apply, ContinuousLinearMap.comp_apply,
    TestFunction.lpPairingCLM_apply, ContinuousLinearMap.lsmul_apply, sum_apply, smul_apply,
    TestFunction.lineDerivOp_apply]
  congr 1
  · rw [← setIntegral_smul_eq_integral_smul (w := fun x ↦ (J x).snd.ofCovector v)]
    refine integral_congr_ae ?_
    filter_upwards [((Covector.coefficientCLM v).comp (WithLp.sndL 2 ℝ _ _)).coeFn_compLpL
      (p := p) (μ := μ.restrict Ω) J] with x hx
    rw [hx]
    simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
      (w := fun x ↦ (J x).fst.ofCovector (i.removeNth v))]
    refine integral_congr_ae ?_
    filter_upwards [((Covector.coefficientCLM (i.removeNth v)).comp
      (WithLp.fstL 2 ℝ _ _)).coeFn_compLpL (p := p) (μ := μ.restrict Ω) J] with x hx
    rw [hx]
    simp

variable (μ Ω p k) in
/-- The closed subspace of `Lᵖ` jets of differential `k`-forms on `Ω` whose second component is
a weak exterior derivative of the first (`TauCeti.mem_wpFormSubmodule_iff`): the intersection of
the kernels of the integration-by-parts functionals. -/
def wpFormSubmodule : ClosedSubmodule ℝ (Lp (FormJet V k) p (μ.restrict Ω)) :=
  ⨅ φ : 𝓓(Ω, ℝ), ⨅ v : Fin (k + 1) → V,
    (⊥ : ClosedSubmodule ℝ ℝ).comap (testFunctional φ v)

/-- A jet lies in `wpFormSubmodule` exactly when its second component is a weak exterior
derivative of its first. -/
theorem mem_wpFormSubmodule_iff (J : Lp (FormJet V k) p (μ.restrict Ω)) :
    J ∈ wpFormSubmodule μ Ω p k ↔
      HasWeakExtDerivOn μ Ω (fun x ↦ (J x).fst) (fun x ↦ (J x).snd) := by
  have hJ := Lp.locallyIntegrableOn J (Fact.out : 1 ≤ p)
  have hfst : LocallyIntegrableOn (fun x ↦ (J x).fst) Ω μ := by
    simpa [Function.comp_def] using
      (WithLp.fstL 2 ℝ (Covector V k) (Covector V (k + 1))).locallyIntegrableOn_comp hJ
  have hsnd : LocallyIntegrableOn (fun x ↦ (J x).snd) Ω μ := by
    simpa [Function.comp_def] using
      (WithLp.sndL 2 ℝ (Covector V k) (Covector V (k + 1))).locallyIntegrableOn_comp hJ
  simp only [wpFormSubmodule, ClosedSubmodule.mem_iInf, ClosedSubmodule.mem_comap,
    ClosedSubmodule.mem_bot, testFunctional_apply, hasWeakExtDerivOn_iff_testFunction, hfst,
    hsnd, true_and, ← add_eq_zero_iff_eq_neg]

variable (μ Ω p k) in
/-- The Sobolev space `WᵖΛᵏ(Ω)` of `Lᵖ` differential `k`-forms on `Ω` whose weak exterior
derivative is an `Lᵖ` form, with the graph norm. -/
abbrev WpForm := (wpFormSubmodule μ Ω p k).toSubmodule

/-- `WᵖΛᵏ(Ω)` is complete in its graph norm. -/
instance : CompleteSpace (WpForm μ Ω p k) :=
  (wpFormSubmodule μ Ω p k).isClosed.completeSpace_coe

variable (μ Ω k) in
/-- The Hilbert space `HΛᵏ(Ω) := W²Λᵏ(Ω)`, whose inner product is `⟪u, v⟫ + ⟪du, dv⟫`
(`TauCeti.WpForm.inner_eq_inner_value_add_inner_extDeriv`). -/
abbrev HForm := WpForm μ Ω 2 k

namespace WpForm

/-- The `Lᵖ` form underlying an element of `WᵖΛᵏ(Ω)`, as a continuous linear map. -/
def value : WpForm μ Ω p k →L[ℝ] Lp (Covector V k) p (μ.restrict Ω) :=
  (WithLp.fstL 2 ℝ (Covector V k) (Covector V (k + 1))).compLpL p (μ.restrict Ω) ∘L
    (wpFormSubmodule μ Ω p k).toSubmodule.subtypeL

/-- The weak exterior derivative of an element of `WᵖΛᵏ(Ω)`, as a continuous linear map into the
`Lᵖ` forms of degree `k + 1`. -/
def extDeriv : WpForm μ Ω p k →L[ℝ] Lp (Covector V (k + 1)) p (μ.restrict Ω) :=
  (WithLp.sndL 2 ℝ (Covector V k) (Covector V (k + 1))).compLpL p (μ.restrict Ω) ∘L
    (wpFormSubmodule μ Ω p k).toSubmodule.subtypeL

/-- The form of an element is almost everywhere the first component of its jet. -/
theorem coeFn_value (u : WpForm μ Ω p k) :
    value u =ᵐ[μ.restrict Ω] fun x ↦ ((u : Lp (FormJet V k) p (μ.restrict Ω)) x).fst :=
  (WithLp.fstL 2 ℝ (Covector V k) (Covector V (k + 1))).coeFn_compLpL _

/-- The weak exterior derivative of an element is almost everywhere the second component of its
jet. -/
theorem coeFn_extDeriv (u : WpForm μ Ω p k) :
    extDeriv u =ᵐ[μ.restrict Ω] fun x ↦ ((u : Lp (FormJet V k) p (μ.restrict Ω)) x).snd :=
  (WithLp.sndL 2 ℝ (Covector V k) (Covector V (k + 1))).coeFn_compLpL _

/-- `WpForm.extDeriv u` is a weak exterior derivative of `WpForm.value u` on `Ω`. -/
theorem hasWeakExtDerivOn (u : WpForm μ Ω p k) :
    HasWeakExtDerivOn μ Ω (value u) (extDeriv u) :=
  (((mem_wpFormSubmodule_iff _).1 u.property).congr_ae (coeFn_value u).symm).congr_ae_deriv
    (coeFn_extDeriv u).symm

/-- The weak exterior derivative of an element is almost everywhere every weak exterior
derivative of its form. -/
theorem extDeriv_ae_eq {u : WpForm μ Ω p k} {w : V → Covector V (k + 1)}
    (h : HasWeakExtDerivOn μ Ω (value u) w) : extDeriv u =ᵐ[μ.restrict Ω] w :=
  (hasWeakExtDerivOn u).ae_eq h

/-- An element of `WᵖΛᵏ(Ω)` is determined by its form. -/
@[ext]
theorem ext {u v : WpForm μ Ω p k} (h : value u = value v) : u = v := by
  have hd : extDeriv u = extDeriv v :=
    Lp.ext (extDeriv_ae_eq (h ▸ hasWeakExtDerivOn v))
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [coeFn_value u, coeFn_value v, coeFn_extDeriv u, coeFn_extDeriv v,
    Lp.ext_iff.1 h, Lp.ext_iff.1 hd] with x hu hv hdu hdv hx hdx
  exact (WithLp.ext_iff 2).2
    (Prod.ext (hu.symm.trans (hx.trans hv)) (hdu.symm.trans (hdx.trans hdv)))

/-- An element of `WᵖΛᵏ(Ω)` is determined by its form. -/
theorem value_injective :
    Function.Injective (value : WpForm μ Ω p k → Lp (Covector V k) p (μ.restrict Ω)) :=
  fun _ _ ↦ ext

omit [BorelSpace V] [IsFiniteMeasureOnCompacts μ] [Fact (1 ≤ p)] in
/-- The jet of an `Lᵖ` form and an `Lᵖ` weak exterior derivative of it. -/
private theorem memLp_jet (u : Lp (Covector V k) p (μ.restrict Ω))
    (w : Lp (Covector V (k + 1)) p (μ.restrict Ω)) :
    MemLp (fun x ↦ WithLp.toLp 2 (u x, w x)) p (μ.restrict Ω) :=
  MemLp.of_fst_of_snd_prodLp ⟨by simpa using Lp.memLp u, by simpa using Lp.memLp w⟩

/-- The element of `WᵖΛᵏ(Ω)` given by an `Lᵖ` form `u` and an `Lᵖ` weak exterior derivative `w`
of it. -/
def mk (u : Lp (Covector V k) p (μ.restrict Ω)) (w : Lp (Covector V (k + 1)) p (μ.restrict Ω))
    (h : HasWeakExtDerivOn μ Ω u w) : WpForm μ Ω p k :=
  ⟨(memLp_jet u w).toLp (fun x ↦ WithLp.toLp 2 (u x, w x)), (mem_wpFormSubmodule_iff _).2 <| by
    have he := (memLp_jet u w).coeFn_toLp
    refine (h.congr_ae ?_).congr_ae_deriv ?_ <;> filter_upwards [he] with x hx <;> simp [hx]⟩

private theorem coe_mk (u : Lp (Covector V k) p (μ.restrict Ω))
    (w : Lp (Covector V (k + 1)) p (μ.restrict Ω)) (h : HasWeakExtDerivOn μ Ω u w) :
    (mk u w h : Lp (FormJet V k) p (μ.restrict Ω)) =
      (memLp_jet u w).toLp (fun x ↦ WithLp.toLp 2 (u x, w x)) := (rfl)

/-- The form of `WpForm.mk u w h` is `u`. -/
@[simp]
theorem value_mk (u : Lp (Covector V k) p (μ.restrict Ω))
    (w : Lp (Covector V (k + 1)) p (μ.restrict Ω)) (h : HasWeakExtDerivOn μ Ω u w) :
    value (mk u w h) = u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_value (mk u w h), (memLp_jet u w).coeFn_toLp] with x hx he
  rw [hx, coe_mk, he, WithLp.toLp_fst]

/-- The weak exterior derivative of `WpForm.mk u w h` is `w`. -/
@[simp]
theorem extDeriv_mk (u : Lp (Covector V k) p (μ.restrict Ω))
    (w : Lp (Covector V (k + 1)) p (μ.restrict Ω)) (h : HasWeakExtDerivOn μ Ω u w) :
    extDeriv (mk u w h) = w := by
  refine Lp.ext ?_
  filter_upwards [coeFn_extDeriv (mk u w h), (memLp_jet u w).coeFn_toLp] with x hx he
  rw [hx, coe_mk, he, WithLp.toLp_snd]

/-- Every element is `WpForm.mk` of its form and its weak exterior derivative. -/
@[simp]
theorem mk_value_extDeriv (u : WpForm μ Ω p k) :
    mk (value u) (extDeriv u) (hasWeakExtDerivOn u) = u :=
  ext (value_mk _ _ _)

/-- An `Lᵖ` form is the form of an element of `WᵖΛᵏ(Ω)` exactly when it has a weak exterior
derivative that is an `Lᵖ` form. -/
theorem exists_value_eq_iff (u : Lp (Covector V k) p (μ.restrict Ω)) :
    (∃ v : WpForm μ Ω p k, value v = u) ↔
      ∃ w : Lp (Covector V (k + 1)) p (μ.restrict Ω), HasWeakExtDerivOn μ Ω u w := by
  refine ⟨?_, fun ⟨w, h⟩ ↦ ⟨mk u w h, value_mk u w h⟩⟩
  rintro ⟨v, rfl⟩
  exact ⟨extDeriv v, hasWeakExtDerivOn v⟩

/-! ### Norms -/

/-- The `Lᵖ` norm of the form is at most the graph norm. -/
theorem norm_value_le (u : WpForm μ Ω p k) : ‖value u‖ ≤ ‖u‖ :=
  Lp.norm_le_norm_of_ae_le <| (coeFn_value u).mono fun x hx ↦ by
    rw [hx]
    exact WithLp.norm_fst_le (x := (u : Lp (FormJet V k) p (μ.restrict Ω)) x)

/-- The `Lᵖ` norm of the weak exterior derivative is at most the graph norm. -/
theorem norm_extDeriv_le (u : WpForm μ Ω p k) : ‖extDeriv u‖ ≤ ‖u‖ :=
  Lp.norm_le_norm_of_ae_le <| (coeFn_extDeriv u).mono fun x hx ↦ by
    rw [hx]
    exact WithLp.norm_snd_le (x := (u : Lp (FormJet V k) p (μ.restrict Ω)) x)

/-- The graph norm is at most the sum of the norms of the form and of its weak exterior
derivative. -/
theorem norm_le_norm_value_add_norm_extDeriv (u : WpForm μ Ω p k) :
    ‖u‖ ≤ ‖value u‖ + ‖extDeriv u‖ := by
  have hle : ∀ᵐ x ∂μ.restrict Ω, ‖(u : Lp (FormJet V k) p (μ.restrict Ω)) x‖ ≤
      1 * ‖value u x‖ + 1 * ‖extDeriv u x‖ := by
    filter_upwards [coeFn_value u, coeFn_extDeriv u] with x hv hd
    rw [one_mul, one_mul, hv, hd]
    exact WithLp.prod_norm_le_norm_fst_add_norm_snd _
  simpa using Lp.norm_le_add_of_ae_norm_le zero_le_one zero_le_one hle

/-- The jet map `u ↦ (u, du)` of `WᵖΛᵏ(Ω)` into pairs of `Lᵖ` forms is a closed embedding, as the
graph norm is at most the sum of the two `Lᵖ` norms. -/
theorem isClosedEmbedding_value_prod_extDeriv :
    Topology.IsClosedEmbedding (value.prod extDeriv : WpForm μ Ω p k →L[ℝ]
      Lp (Covector V k) p (μ.restrict Ω) × Lp (Covector V (k + 1)) p (μ.restrict Ω)) :=
  ContinuousLinearMap.isClosedEmbedding_prod_of_norm_le (C := 1) fun u ↦ by
    simpa only [one_mul] using norm_le_norm_value_add_norm_extDeriv u

/-- In top degree and above, the weak exterior derivative vanishes. -/
theorem extDeriv_eq_zero_of_finrank_le (hk : Module.finrank ℝ V ≤ k) (u : WpForm μ Ω p k) :
    extDeriv u = 0 := by
  refine Lp.eq_zero_iff_ae_eq_zero.2 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Pi.zero_apply]
  apply Covector.ext
  rw [Covector.ofCovector_zero]
  exact ContinuousAlternatingMap.eq_zero_of_finrank_lt _ (by simpa using Nat.lt_succ_of_le hk)

/-- In top degree and above, the `Lᵖ` norm of the form equals its graph norm. -/
theorem norm_value_of_finrank_le (hk : Module.finrank ℝ V ≤ k) (u : WpForm μ Ω p k) :
    ‖value u‖ = ‖u‖ := by
  refine le_antisymm (norm_value_le u) ?_
  simpa only [extDeriv_eq_zero_of_finrank_le hk u, norm_zero, add_zero] using
    norm_le_norm_value_add_norm_extDeriv u

/-- The graph space in top degree and above is isometric to the full space of `Lᵖ` forms. -/
def valueEquivOfFinrankLE (hk : Module.finrank ℝ V ≤ k) :
    WpForm μ Ω p k ≃ₗᵢ[ℝ] Lp (Covector V k) p (μ.restrict Ω) :=
  LinearIsometryEquiv.ofSurjective
    (⟨value.toLinearMap, norm_value_of_finrank_le hk⟩ :
      WpForm μ Ω p k →ₗᵢ[ℝ] Lp (Covector V k) p (μ.restrict Ω)) fun u ↦ by
    apply (exists_value_eq_iff u).mpr
    exact ⟨0, ((Lp.locallyIntegrableOn u (Fact.out : 1 ≤ p)).hasWeakExtDerivOn_zero_of_finrank_le
      hk).congr_ae_deriv (Lp.coeFn_zero _ _ _).symm⟩

@[simp]
theorem valueEquivOfFinrankLE_apply (hk : Module.finrank ℝ V ≤ k) (u : WpForm μ Ω p k) :
    valueEquivOfFinrankLE hk u = value u := by
  unfold valueEquivOfFinrankLE
  erw [LinearIsometryEquiv.coe_ofSurjective, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe]

@[simp]
theorem value_symm_valueEquivOfFinrankLE (hk : Module.finrank ℝ V ≤ k)
    (u : Lp (Covector V k) p (μ.restrict Ω)) :
    value ((valueEquivOfFinrankLE hk).symm u) = u := by
  rw [← valueEquivOfFinrankLE_apply hk, LinearIsometryEquiv.apply_symm_apply]

/-- At `p = 2`, the squared graph norm is the sum of the squared norms of the form and of its
weak exterior derivative. -/
theorem norm_sq_eq_norm_value_sq_add_norm_extDeriv_sq (u : HForm μ Ω k) :
    ‖u‖ ^ 2 = ‖value u‖ ^ 2 + ‖extDeriv u‖ ^ 2 := by
  rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq,
    ← Lp.integral_norm_sq_eq_norm_sq (value u), ← Lp.integral_norm_sq_eq_norm_sq (extDeriv u),
    ← integral_add (Lp.memLp (value u)).norm.integrable_sq
      (Lp.memLp (extDeriv u)).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_value u, coeFn_extDeriv u] with x hv hd
  rw [hv, hd]
  exact WithLp.prod_norm_sq_eq_of_L2 _

/-- At `p = 2`, the inner product of `WᵖΛᵏ(Ω)` is `⟪u, v⟫ + ⟪du, dv⟫`. -/
theorem inner_eq_inner_value_add_inner_extDeriv (u v : HForm μ Ω k) :
    ⟪u, v⟫ = ⟪value u, value v⟫ + ⟪extDeriv u, extDeriv v⟫ := by
  have h (w : HForm μ Ω k) := norm_sq_eq_norm_value_sq_add_norm_extDeriv_sq w
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← sq, h, map_add]
  ring

/-! ### The exterior derivative as a map of Sobolev spaces -/

/-- The weak exterior derivative of an element is weakly closed. -/
theorem hasWeakExtDerivOn_extDeriv_zero (u : WpForm μ Ω p k) :
    HasWeakExtDerivOn μ Ω (extDeriv u)
      (0 : Lp (Covector V (k + 1 + 1)) p (μ.restrict Ω)) :=
  (hasWeakExtDerivOn u).hasWeakExtDerivOn_deriv_zero.congr_ae_deriv (Lp.coeFn_zero _ _ _).symm

/-- The weak exterior derivative as a bounded map `WᵖΛᵏ(Ω) → WᵖΛᵏ⁺¹(Ω)`: the weak exterior
derivative of `du` is zero. -/
def extDerivForm : WpForm μ Ω p k →L[ℝ] WpForm μ Ω p (k + 1) :=
  LinearMap.mkContinuous
    { toFun u := mk (extDeriv u) 0 (hasWeakExtDerivOn_extDeriv_zero u)
      map_add' u v := ext (by simp)
      map_smul' c u := ext (by simp) }
    1 fun u ↦ by
      rw [one_mul]
      refine (norm_le_norm_value_add_norm_extDeriv _).trans ?_
      simpa using norm_extDeriv_le u

/-- The form of `extDerivForm u` is the weak exterior derivative of `u`. -/
@[simp]
theorem value_extDerivForm (u : WpForm μ Ω p k) : value (extDerivForm u) = extDeriv u :=
  value_mk _ _ (hasWeakExtDerivOn_extDeriv_zero u)

/-- **`d ∘ d = 0`** on `WᵖΛᵏ(Ω)`: the weak exterior derivative of `du` vanishes. -/
@[simp]
theorem extDeriv_extDerivForm (u : WpForm μ Ω p k) : extDeriv (extDerivForm u) = 0 :=
  extDeriv_mk _ _ (hasWeakExtDerivOn_extDeriv_zero u)

/-- The graph norm of `extDerivForm u` is the `Lᵖ` norm of the weak exterior derivative of `u`. -/
theorem norm_extDerivForm (u : WpForm μ Ω p k) : ‖extDerivForm u‖ = ‖extDeriv u‖ := by
  refine le_antisymm ?_ (by simpa using norm_value_le (extDerivForm u))
  simpa using norm_le_norm_value_add_norm_extDeriv (extDerivForm u)

end WpForm

end TauCeti
