/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Evaluating integrals of continuous bilinear and alternating maps

Integration of a curried continuous bilinear map commutes with evaluation in both arguments,
without a completeness assumption on the codomain
(`ContinuousLinearMap.integral_apply_apply`). Evaluation at a family of vectors passes under
the Bochner integral of continuous alternating maps with values in a complete space
(`ContinuousAlternatingMap.integral_apply`), as Mathlib's `ContinuousMultilinearMap.integral_apply`
does for multilinear maps.

Composing an integrable family `φ` of continuous linear maps with fixed continuous linear maps
`P` and `R` on both sides gives an integrable family (`MeasureTheory.Integrable.clm_comp_comp`),
whose integral is `P ∘ (∫ φ) ∘ R` (`ContinuousLinearMap.integral_comp_comp`). This moves a Bochner
integral of operators through fixed maps changing the source and the target, for instance the
inclusions and isomorphisms by which operators on Euclidean function spaces are read on a manifold.

A continuous linear map commutes with the average of an integrable function
(`ContinuousLinearMap.average_comp_comm`), as Mathlib's `ContinuousLinearMap.integral_comp_comm`
does with the integral. The mean of a pushforward commutes with the map even without second
countability of the target (`MeasureTheory.Integrable.integral_id_map`, generalizing Mathlib's
`ContinuousLinearMap.integral_id_map`).

Weighted bilinear integration of a family of bounded functions, given by measurable contractive
evaluation maps, defines `ContinuousLinearMap.integralBilinCLM`. This shared construction covers
both compact-domain continuous maps and bounded continuous functions on noncompact domains.

Applying a continuous linear map `L` to a function multiplies the integral of its squared norm by
at most `‖L‖²` (`ContinuousLinearMap.integral_norm_apply_sq_le`), as for the energy of a map
composed with a linear change of coordinates.

The Bochner integral of a function taking values almost everywhere in a closed submodule `K`
belongs to `K` (`MeasureTheory.integral_mem_of_isClosed`), proved by passing the quotient
projection `K.mkQL` under the integral. In particular an integral `∫ a, c a • w (f a)` of
multiples of the vectors `w i` lies in their closed span
(`MeasureTheory.integral_smul_mem_topologicalClosure_span`). Consequently, the Bochner integral of
any function with finite range taking values almost everywhere in an `R`-submodule `P` belongs to
`P` (`MeasureTheory.integral_mem_of_finite_range`), for any `[SMul ℝ R]` with
`[IsScalarTower ℝ R E]`, with no topology, integrability or completeness hypothesis.
A continuous linear map from a closed submodule `K` of a Banach space to a Banach space commutes
with the integral of an integrable `K`-valued function (`MeasureTheory.apply_integral_of_isClosed`).

The compact operators into a complete space form a closed submodule, so a Bochner integral of
operators that are compact almost everywhere is compact
(`ContinuousLinearMap.isCompactOperator_integral`).

For integrable real functions `f` and `g`, the integral of the complex function `f + g i` is
`∫ f + (∫ g) i` (`TauCeti.integral_ofReal_add_ofReal_mul_I`). Mathlib's `integral_re_add_im`
gives the same splitting starting from a complex-valued function.
-/

public section

open MeasureTheory

namespace ContinuousLinearMap

section WeightedIntegral

variable {α 𝕜 U E F G : Type*} [MeasurableSpace α] {μ : Measure α}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G] [SMulCommClass ℝ 𝕜 G]

/-- Weighted bilinear integration on a normed space of functions represented by contractive
linear evaluations. Measurability is supplied separately, so compact-domain evaluations need no
second-countability assumptions. No completeness or finiteness of the measure is required. -/
noncomputable def integralBilinCLM (B : E →L[𝕜] F →L[𝕜] G) (e : α → U →L[𝕜] E)
    (he : ∀ u x, ‖e x u‖ ≤ ‖u‖) (hm : ∀ u, AEStronglyMeasurable (fun x ↦ e x u) μ)
    {w : α → F} (hw : Integrable w μ) : U →L[𝕜] G :=
  LinearMap.mkContinuous
    { toFun u := ∫ x, B (e x u) (w x) ∂μ
      map_add' u v := by
        simp only [map_add, add_apply]
        exact integral_add
          (B.integrable_of_bilin_of_bdd_left ‖u‖ (hm u) (.of_forall (he u)) hw)
          (B.integrable_of_bilin_of_bdd_left ‖v‖ (hm v) (.of_forall (he v)) hw)
      map_smul' c u := by
        simp only [map_smul, smul_apply, RingHom.id_apply]
        exact integral_smul c _ }
    (‖B‖ * ∫ x, ‖w x‖ ∂μ) fun u ↦ by
      calc ‖∫ x, B (e x u) (w x) ∂μ‖
        _ ≤ ∫ x, (‖B‖ * ‖u‖) * ‖w x‖ ∂μ :=
          norm_integral_le_of_norm_le (hw.norm.const_mul (‖B‖ * ‖u‖)) <|
            .of_forall fun x ↦ (B.le_opNorm₂ (e x u) (w x)).trans <| by
              gcongr
              exact he u x
        _ = (‖B‖ * ∫ x, ‖w x‖ ∂μ) * ‖u‖ := by
          rw [integral_const_mul]
          ring

/-- The shared weighted integration operator evaluates the paired Bochner integral. -/
@[simp]
theorem integralBilinCLM_apply (B : E →L[𝕜] F →L[𝕜] G) (e : α → U →L[𝕜] E)
    (he : ∀ u x, ‖e x u‖ ≤ ‖u‖) (hm : ∀ u, AEStronglyMeasurable (fun x ↦ e x u) μ)
    {w : α → F} (hw : Integrable w μ) (u : U) :
    B.integralBilinCLM e he hm hw u = ∫ x, B (e x u) (w x) ∂μ := by
  simp only [integralBilinCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- The shared weighted integration operator is bounded by the pairing norm times the integral
of the weight's norm. -/
theorem norm_integralBilinCLM_le (B : E →L[𝕜] F →L[𝕜] G) (e : α → U →L[𝕜] E)
    (he : ∀ u x, ‖e x u‖ ≤ ‖u‖) (hm : ∀ u, AEStronglyMeasurable (fun x ↦ e x u) μ)
    {w : α → F} (hw : Integrable w μ) :
    ‖B.integralBilinCLM e he hm hw‖ ≤ ‖B‖ * ∫ x, ‖w x‖ ∂μ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (norm_nonneg B) (integral_nonneg fun _ ↦ norm_nonneg _)) _

end WeightedIntegral

variable {X H₁ H₂ E 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X}
  [RCLike 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- The integral of an integrable family of curried continuous bilinear maps can be evaluated
in two directions by integrating its pointwise evaluation. -/
theorem integral_apply_apply {φ : X → H₁ →L[𝕜] H₂ →L[𝕜] E}
    (hφ : Integrable φ μ) (v : H₁) (w : H₂) :
    (∫ x, φ x ∂μ) v w = ∫ x, φ x v w ∂μ := by
  rw [integral_apply hφ v, integral_apply (hφ.apply_continuousLinearMap v) w]

end ContinuousLinearMap

section Composition

variable {X 𝕜 E F G H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]

/-- Composing an integrable family `φ` of continuous linear maps with fixed continuous linear maps
on both sides gives an integrable family `x ↦ P ∘ φ x ∘ R`. -/
theorem MeasureTheory.Integrable.clm_comp_comp [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [NormedSpace 𝕜 H] (P : G →L[𝕜] H) (R : E →L[𝕜] F)
    {φ : X → F →L[𝕜] G} (hφ : Integrable φ μ) : Integrable (fun x ↦ P ∘L φ x ∘L R) μ :=
  (ContinuousLinearMap.compL 𝕜 E G H P).integrable_comp
    (((ContinuousLinearMap.compL 𝕜 E F G).flip R).integrable_comp hφ)

/-- **The integral commutes with fixed compositions.** For an integrable family `φ` of continuous
linear maps and fixed continuous linear maps `P` and `R`, `∫ P ∘ φ x ∘ R = P ∘ (∫ φ) ∘ R`. -/
theorem ContinuousLinearMap.integral_comp_comp [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    [NormedSpace 𝕜 G] [NormedSpace 𝕜 H] [NormedSpace ℝ G] [NormedSpace ℝ H] [CompleteSpace G]
    [CompleteSpace H] (P : G →L[𝕜] H) (R : E →L[𝕜] F) {φ : X → F →L[𝕜] G}
    (hφ : Integrable φ μ) : ∫ x, P ∘L φ x ∘L R ∂μ = P ∘L (∫ x, φ x ∂μ) ∘L R := by
  ext v
  rw [integral_apply (hφ.clm_comp_comp P R), comp_apply, comp_apply, integral_apply hφ,
    ← P.integral_comp_comm (hφ.apply_continuousLinearMap _)]
  simp only [comp_apply]

end Composition

/-- The mean of the image of a measure under a continuous linear map `L` is the image under `L` of
the mean. The target need not be second countable. -/
theorem MeasureTheory.Integrable.integral_id_map {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure E} (h : Integrable id μ) (L : E →L[𝕜] F) :
    ∫ x, x ∂(μ.map L) = L (∫ x, x ∂μ) := by
  have hL : Integrable (fun x ↦ L x) μ := L.integrable_comp h
  exact (integral_map hL.aemeasurable hL.aestronglyMeasurable.aestronglyMeasurable_id_map).trans
    (L.integral_comp_comm h)

namespace ContinuousLinearMap

variable {X E F 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- A continuous linear map commutes with the average of an integrable function. -/
theorem average_comp_comm (L : E →L[𝕜] F) {f : X → E} (hf : Integrable f μ) :
    ⨍ x, L (f x) ∂μ = L (⨍ x, f x ∂μ) :=
  L.integral_comp_comm hf.to_average

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {X 𝕜 F G : Type*} [MeasurableSpace X] {μ : Measure X} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Applying a continuous linear map `L` to a function `f` multiplies the integral of its squared
norm by at most `‖L‖²`: `∫ ‖L ∘ f‖² ≤ ‖L‖² ∫ ‖f‖²`. -/
theorem integral_norm_apply_sq_le (L : F →L[𝕜] G) {f : X → F}
    (hf : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) :
    ∫ x, ‖L (f x)‖ ^ 2 ∂μ ≤ ‖L‖ ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity) (hf.const_mul _)
    (ae_of_all _ fun x ↦ ?_)
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (f x)) 2

end ContinuousLinearMap

namespace ContinuousAlternatingMap

variable {X E F ι 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [CompleteSpace F] [Fintype ι]

/-- Evaluation of continuous alternating maps with values in a complete space passes under the
Bochner integral. -/
theorem integral_apply {φ : X → E [⋀^ι]→L[𝕜] F} (hφ : Integrable φ μ) (v : ι → E) :
    (∫ x, φ x ∂μ) v = ∫ x, φ x v ∂μ :=
  (((ContinuousMultilinearMap.apply 𝕜 (fun _ : ι ↦ E) F v).comp
    (toContinuousMultilinearMapCLM 𝕜)).integral_comp_comm hφ).symm

end ContinuousAlternatingMap

namespace MeasureTheory

/-- The Bochner integral of a function taking values almost everywhere in a closed submodule `K`
lies in `K`. If the function is not integrable or `E` is not complete, the integral is `0`. -/
theorem integral_mem_of_isClosed {E 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K : Submodule 𝕜 E} (hK : _root_.IsClosed (K : Set E)) {f : α → E}
    (hmem : ∀ᵐ a ∂μ, f a ∈ K) : ∫ a, f a ∂μ ∈ K := by
  by_cases hE : CompleteSpace E
  swap
  · rw [integral_of_not_completeSpace hE]
    exact K.zero_mem
  by_cases hf : Integrable f μ
  swap
  · rw [integral_undef hf]
    exact K.zero_mem
  -- Bring `hK` into typeclass scope for `Submodule.Quotient.normedAddCommGroup` used by `K.mkQL`.
  have : _root_.IsClosed (K : Set E) := hK
  have hmk_eq_zero (x : E) : K.mkQL x = 0 ↔ x ∈ K := by
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [← hmk_eq_zero, ← K.mkQL.integral_comp_comm hf]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hmem] with a ha
  exact (hmk_eq_zero (f a)).2 ha

/-- A continuous linear map `L` from a closed submodule `K` of a Banach space to a Banach space
commutes with the Bochner integral of an integrable function `f` with values in `K`:
`L (∫ f) = ∫ L ∘ f`. -/
theorem apply_integral_of_isClosed {E X 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [CompleteSpace X] {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {K : Submodule 𝕜 E} (hK : _root_.IsClosed (K : Set E))
    {f : α → E} (hf : Integrable f μ) (hfK : ∀ a, f a ∈ K) (L : K →L[𝕜] X) :
    L ⟨∫ a, f a ∂μ, integral_mem_of_isClosed hK (.of_forall hfK)⟩ = ∫ a, L ⟨f a, hfK a⟩ ∂μ := by
  have : CompleteSpace K := hK.completeSpace_coe
  have hi : Integrable (fun a ↦ (⟨f a, hfK a⟩ : K)) μ :=
    hf.mono (Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1 hf.1)
      (.of_forall fun _ ↦ le_rfl)
  refine Eq.trans (congrArg L (Subtype.ext ?_)) (L.integral_comp_comm hi).symm
  exact K.subtypeL.integral_comp_comm hi

/-- The Bochner integral of `a ↦ c a • w (f a)` lies in the closed span of the vectors `w i`, for
any scalar function `c` and any index map `f`, with no completeness or integrability hypothesis:
when `E` is not complete or the integrand is not integrable, the integral is `0`. -/
theorem integral_smul_mem_topologicalClosure_span {E 𝕜 α ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [MeasurableSpace α] {μ : Measure α} (c : α → 𝕜) (w : ι → E) (f : α → ι) :
    ∫ a, c a • w (f a) ∂μ ∈ (Submodule.span 𝕜 (Set.range w)).topologicalClosure :=
  integral_mem_of_isClosed (Submodule.isClosed_topologicalClosure _)
    (ae_of_all _ fun _ => Submodule.le_topologicalClosure _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))))

/-- The Bochner integral of a function with finite range taking values almost everywhere in an
`R`-submodule `P` lies in `P`, for any measure `μ` and any `[SMul ℝ R]` with
`[IsScalarTower ℝ R E]`. The integral lies in the finite-dimensional, hence closed, real span of
`Set.range f ∩ P`, which `P` contains. -/
theorem integral_mem_of_finite_range {X E R : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} [Semiring R] [Module R E] [SMul ℝ R] [IsScalarTower ℝ R E]
    {f : X → E} (hfin : (Set.range f).Finite) {P : Submodule R E} (hP : ∀ᵐ x ∂μ, f x ∈ P) :
    ∫ x, f x ∂μ ∈ P := by
  set S := Submodule.span ℝ (Set.range f ∩ P)
  have : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ (hfin.subset Set.inter_subset_left)
  have hS : ∫ x, f x ∂μ ∈ S := integral_mem_of_isClosed (𝕜 := ℝ) S.isClosed_of_finiteDimensional
    (hP.mono fun x hx ↦ Submodule.subset_span ⟨Set.mem_range_self x, hx⟩)
  exact (Submodule.span_le (p := P.restrictScalars ℝ)).2 Set.inter_subset_right hS

end MeasureTheory

namespace ContinuousLinearMap

variable {X 𝕜 E F : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [CompleteSpace F]

/-- A Bochner integral of almost everywhere compact operators is a compact operator. No
integrability is needed, since otherwise the integral is `0`. -/
theorem isCompactOperator_integral {T : X → E →L[𝕜] F} (hT : ∀ᵐ x ∂μ, IsCompactOperator (T x)) :
    IsCompactOperator (∫ x, T x ∂μ : E →L[𝕜] F) :=
  integral_mem_of_isClosed (K := compactOperator (RingHom.id 𝕜) E F)
    isClosed_setOfPred_isCompactOperator hT

end ContinuousLinearMap

namespace TauCeti

/-- The integral of `f + g i` for integrable real functions `f` and `g` is
`∫ f + (∫ g) i`. -/
theorem integral_ofReal_add_ofReal_mul_I {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, ((f x : ℂ) + (g x : ℂ) * Complex.I) ∂μ =
      (∫ x, f x ∂μ : ℝ) + (∫ x, g x ∂μ : ℝ) * Complex.I := by
  have hf' : Integrable (fun x ↦ (f x : ℂ)) μ := hf.ofReal
  have hg' : Integrable (fun x ↦ (g x : ℂ) * Complex.I) μ := hg.ofReal.mul_const Complex.I
  rw [integral_add hf' hg']
  simp [integral_mul_const, integral_complex_ofReal]

end TauCeti
