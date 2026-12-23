/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.BlowUp
public import TauCeti.Topology.Grassmannian.ImagePlane
public import TauCeti.Topology.Grassmannian.StarProjection.Jacobian
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Push-forward of varifolds in Euclidean spaces

Let `W` and `W'` be open subsets of Euclidean spaces `E` and `F`, `V` a `k`-varifold on `W` and
`f : W → W'` a `C¹` map. The push-forward `f_# V` is the `k`-varifold on `W'` with
`f_# V(A) = ∫ 1_A(f x, df_x(S)) J_S f(x) dV(x, S)`, where `J_S f(x)` is the Jacobian of `df_x` along
the plane `S` (`Euclidean.grassmannian.jacobian`). Where `J_S f(x) = 0` the image `df_x(S)` is not
a `k`-plane and the integrand is taken to be `0`. This is not the image of the measure `V` under a
map of pairs: the Jacobian accounts for the change of `k`-dimensional volume under `f`.

The definition makes sense for every `f`, and most identities hold for every `C¹` map. That `f` is
proper on the support of `V` is needed for `f_# V` to be finite on compact sets. It is stated as:
for every compact `K ⊆ W'`, the set `W ∩ f⁻¹ K ∩ spt ‖V‖` is compact. The dimension of `F` is
arbitrary; if it is less than `k` there are no `k`-planes in `F` and `f_# V = 0`.

A plane is recorded by the orthogonal projection onto it. The image pair
`Euclidean.pairImage f (x, P) = (f x, P_{df_x(range P)})` is therefore a point of `F × (F →L[ℝ] F)`
for every pair, and a point of `W' × G(F, k)` where the Jacobian does not vanish.

## Main declarations

* `Euclidean.pairImage`: the image of a pair. It depends continuously on the pair on the open set
  where the Jacobian does not vanish (`Euclidean.continuousOn_pairImage`,
  `Euclidean.isOpen_setOf_jacobian_fderiv_ne_zero`).
* `Euclidean.pushforward`: the push-forward `f_# V`.
* `Euclidean.lintegral_pushforward`, `Euclidean.integral_pushforward`: integrals against `f_# V`
  of functions of a position and a projection; `Euclidean.lintegral_pushforward_extend`,
  `Euclidean.integral_pushforward_extend` and `Euclidean.pushforward_apply` for functions and sets
  of `W' × G(F, k)`.
* `Euclidean.weight_pushforward_apply`: `‖f_# V‖(A) = ∫ J_S f(x) dV(x, S)` over `f x ∈ A`.
* `Euclidean.weight_pushforward_apply_le`: the bound `‖f_# V‖(A) ≤ Cᵏ ‖V‖(f⁻¹ A)`.
* `Euclidean.support_weight_pushforward_inter_subset`,
  `Euclidean.support_weight_pushforward_inter_eq`: the support of `f_# V`.
* `Euclidean.isFiniteMeasureOnCompacts_pushforward`: `f_# V` is a varifold when `f` is proper on the
  support of `V`.
* `Euclidean.pushforward_eq_zero_of_not_injOn`, `Euclidean.pushforward_eq_zero_of_finrank_lt`: the
  push-forward vanishes when `f` collapses the planes of `V` or `dim F < k`.
* `Euclidean.pushforward_id`, `Euclidean.pushforward_comp`: functoriality.
* `Euclidean.map_pushforward_of_isometry`: for isometric maps there is no density.
* `Euclidean.pushforward_dilation_eq_blowUp`: the push-forward along a dilation is
  `Euclidean.blowUp`.
* `Euclidean.varifoldTendsto_pushforward`: continuity under varifold convergence.

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), §3.
* L. Simon, *Lectures on Geometric Measure Theory*, §39.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology Function
open scoped ENNReal CompactlySupported

namespace Euclidean

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] {k : ℕ}
  {f : E → F} {g : F → G} {W : Opens E} {W' : Opens F} {W'' : Opens G}

/-! ### The image of a pair -/

/-- The image `(f x, P_{df_x(range P)})` of a pair `(x, P)` under a map `f`, read in
`F × (F →L[ℝ] F)`. It is a pair of `F × G(F, k)` only where `df_x` is injective on `range P`. -/
def pairImage (f : E → F) (p : W × grassmannian ℝ E k) : F × (F →L[ℝ] F) :=
  (f p.1, (fderiv ℝ f p.1 ∘L (p.2 : E →L[ℝ] E)).range.starProjection)

omit [FiniteDimensional ℝ F] in
/-- The defining formula of the image of a pair. -/
theorem pairImage_def (f : E → F) (p : W × grassmannian ℝ E k) :
    pairImage f p = (f p.1, (fderiv ℝ f p.1 ∘L (p.2 : E →L[ℝ] E)).range.starProjection) := (rfl)

omit [FiniteDimensional ℝ F] in
/-- The image of a pair `(x, P)` sits over `f x`. -/
@[simp]
theorem pairImage_fst (f : E → F) (p : W × grassmannian ℝ E k) : (pairImage f p).1 = f p.1 := by
  rw [pairImage_def]

omit [FiniteDimensional ℝ F] in
/-- The projection of the image of a pair `(x, P)` is the projection onto `df_x(range P)`. -/
@[simp]
theorem pairImage_snd (f : E → F) (p : W × grassmannian ℝ E k) :
    (pairImage f p).2 = (fderiv ℝ f p.1 ∘L (p.2 : E →L[ℝ] E)).range.starProjection := by
  rw [pairImage_def]

omit [FiniteDimensional ℝ F] in
private theorem continuous_comp_coe_fst (hf : ContDiffOn ℝ 1 f W) :
    Continuous fun p : W × grassmannian ℝ E k ↦ f p.1 :=
  hf.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_fst) fun p ↦ p.1.property

omit [FiniteDimensional ℝ F] in
private theorem continuous_fderiv_prodMk (hf : ContDiffOn ℝ 1 f W) :
    Continuous fun p : W × grassmannian ℝ E k ↦ (fderiv ℝ f p.1, p.2) :=
  ((hf.continuousOn_fderiv_of_isOpen W.isOpen le_rfl).comp_continuous
    (continuous_subtypeVal.comp continuous_fst) fun p ↦ p.1.property).prodMk continuous_snd

/-- For a `C¹` map `f` on `W`, the Jacobian `J_S f(x)` depends continuously on the pair `(x, S)`. -/
theorem continuous_jacobian_fderiv (hf : ContDiffOn ℝ 1 f W) :
    Continuous fun p : W × grassmannian ℝ E k ↦ grassmannian.jacobian (fderiv ℝ f p.1) p.2 :=
  grassmannian.continuous_jacobian.comp (continuous_fderiv_prodMk hf)

/-- For a `C¹` map `f` on `W`, the pairs `(x, S)` with `J_S f(x) ≠ 0`, for which `df_x(S)` is a
`k`-plane, form an open set. -/
theorem isOpen_setOf_jacobian_fderiv_ne_zero (hf : ContDiffOn ℝ 1 f W) :
    IsOpen {p : W × grassmannian ℝ E k | grassmannian.jacobian (fderiv ℝ f p.1) p.2 ≠ 0} :=
  isOpen_ne_fun (continuous_jacobian_fderiv hf) continuous_const

/-- Where the Jacobian does not vanish, the image plane `df_x(range P)` as a point of `G(F, k)`. -/
private def imagePlaneFDeriv (f : E → F)
    (p : {p : W × grassmannian ℝ E k // grassmannian.jacobian (fderiv ℝ f p.1) p.2 ≠ 0}) :
    grassmannian ℝ F k :=
  grassmannian.imagePlane E F k
    ⟨(fderiv ℝ f p.val.1, p.val.2), grassmannian.jacobian_ne_zero_iff.1 p.property⟩

private theorem coe_imagePlaneFDeriv
    (p : {p : W × grassmannian ℝ E k // grassmannian.jacobian (fderiv ℝ f p.1) p.2 ≠ 0}) :
    (imagePlaneFDeriv f p : F →L[ℝ] F) =
      (fderiv ℝ f p.val.1 ∘L (p.val.2 : E →L[ℝ] E)).range.starProjection :=
  grassmannian.coe_imagePlane_apply _

private theorem continuous_imagePlaneFDeriv (hf : ContDiffOn ℝ 1 f W) :
    Continuous (imagePlaneFDeriv (W := W) (k := k) f) :=
  (grassmannian.imagePlane E F k).continuous.comp
    (((continuous_fderiv_prodMk hf).comp continuous_subtypeVal).subtype_mk _)

private theorem mk_imagePlaneFDeriv_eq_pairImage
    (p : {p : W × grassmannian ℝ E k // grassmannian.jacobian (fderiv ℝ f p.1) p.2 ≠ 0}) :
    (f p.val.1, (imagePlaneFDeriv f p : F →L[ℝ] F)) = pairImage f p.val := by
  rw [pairImage_def, coe_imagePlaneFDeriv]

/-- For a `C¹` map `f` on `W`, the image `(f x, P_{df_x(range P)})` of a pair `(x, P)` depends
continuously on the pair where the Jacobian of `f` along `P` does not vanish. -/
theorem continuousOn_pairImage (hf : ContDiffOn ℝ 1 f W) :
    ContinuousOn (pairImage (W := W) (k := k) f)
      {p | grassmannian.jacobian (fderiv ℝ f p.1) p.2 ≠ 0} := by
  refine continuousOn_iff_continuous_domRestrict.2 <|
    (((continuous_comp_coe_fst hf).comp continuous_subtypeVal).prodMk
      (continuous_subtypeVal.comp (continuous_imagePlaneFDeriv hf))).congr fun p ↦ ?_
  rw [domRestrict_apply, pairImage_def, comp_apply, comp_apply, coe_imagePlaneFDeriv]

/-- Where the Jacobian does not vanish, the image of a pair is a pair of `W' × G(F, k)`. -/
private theorem exists_coe_eq_pairImage (hW : MapsTo f W W') {p : W × grassmannian ℝ E k}
    (hp : grassmannian.jacobian (fderiv ℝ f p.1) p.2 ≠ 0) :
    ∃ q : W' × grassmannian ℝ F k, ((q.1 : F), (q.2 : F →L[ℝ] F)) = pairImage f p :=
  ⟨(⟨f p.1, hW p.1.property⟩, imagePlaneFDeriv f ⟨p, hp⟩),
    mk_imagePlaneFDeriv_eq_pairImage ⟨p, hp⟩⟩

/-- A function on `W' × G(F, k)` extended by `0` vanishes off `W' × G(F, k)` and agrees with the
function on it. -/
private theorem extend_eq_zero_or {β : Type*} [Zero β] (φ : W' × grassmannian ℝ F k → β)
    (z : F × (F →L[ℝ] F)) :
    extend (fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))) φ 0 z = 0 ∨
      ∃ q : W' × grassmannian ℝ F k, ((q.1 : F), (q.2 : F →L[ℝ] F)) = z ∧
        extend (fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))) φ 0 z = φ q := by
  by_cases hz : ∃ q : W' × grassmannian ℝ F k, ((q.1 : F), (q.2 : F →L[ℝ] F)) = z
  · obtain ⟨q, rfl⟩ := hz
    have hinj : Injective fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F)) :=
      Subtype.val_injective.prodMap Subtype.val_injective
    exact .inr ⟨q, rfl, hinj.extend_apply _ _ _⟩
  · exact .inl (by rw [extend_apply' _ _ _ hz, Pi.zero_apply])

/-- Where the Jacobian does not vanish, a function of a position and a projection, restricted to
`W' × G(F, k)` and extended by `0`, takes its own value at the image of a pair. -/
private theorem extend_comp_pairImage {β : Type*} [Zero β] (hW : MapsTo f W W')
    (φ : F × (F →L[ℝ] F) → β) {p : W × grassmannian ℝ E k}
    (hp : grassmannian.jacobian (fderiv ℝ f p.1) p.2 ≠ 0) :
    extend (fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F)))
      (fun q ↦ φ (q.1, q.2)) 0 (pairImage f p) = φ (pairImage f p) := by
  obtain ⟨q, hq⟩ := exists_coe_eq_pairImage (W' := W') hW hp
  have hinj : Injective fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F)) :=
    Subtype.val_injective.prodMap Subtype.val_injective
  rw [← hq, hinj.extend_apply]

/-- The product of the Jacobian and a bounded continuous function of the image pair is continuous,
also at the pairs where the Jacobian vanishes and the image is not a plane. -/
private theorem continuous_jacobian_mul_extend (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W')
    {φ : W' × grassmannian ℝ F k → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ q, ‖φ q‖ ≤ C) :
    Continuous fun p : W × grassmannian ℝ E k ↦
      grassmannian.jacobian (fderiv ℝ f p.1) p.2 *
        extend (fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))) φ 0
          (pairImage f p) := by
  have hJ := continuous_jacobian_fderiv (k := k) hf
  let U : Set (W × grassmannian ℝ E k) := {p | grassmannian.jacobian (fderiv ℝ f p.1) p.2 ≠ 0}
  have hU : IsOpen U := isOpen_setOf_jacobian_fderiv_ne_zero hf
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : grassmannian.jacobian (fderiv ℝ f p.1) p.2 = 0
  · -- Near a zero of the Jacobian the product is small because `φ` is bounded.
    have hbound (z) : ‖extend (fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F)))
        φ 0 z‖ ≤ max C 0 := by
      rcases extend_eq_zero_or φ z with h | ⟨q, -, h⟩ <;> rw [h]
      · simp
      · exact (hC q).trans (le_max_left _ _)
    rw [ContinuousAt, hp, zero_mul]
    refine squeeze_zero_norm (a := fun p : W × grassmannian ℝ E k ↦
      grassmannian.jacobian (fderiv ℝ f p.1) p.2 * max C 0) (fun p ↦ ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (grassmannian.jacobian_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hbound _) (grassmannian.jacobian_nonneg _ _)
    · simpa [hp] using (hJ.tendsto p).mul_const (max C 0)
  · refine (ContinuousOn.continuousAt (s := U) ?_ (hU.mem_nhds hp))
    refine hJ.continuousOn.mul (continuousOn_iff_continuous_domRestrict.2 ?_)
    -- On `U` the image pair is `(f x, df_x(range P))`, which depends continuously on the pair.
    have hq : Continuous fun p : U ↦
        ((⟨f p.val.1, hW p.val.1.property⟩, imagePlaneFDeriv f p) : W' × grassmannian ℝ F k) :=
      (((continuous_comp_coe_fst hf).comp continuous_subtypeVal).subtype_mk _).prodMk
        (continuous_imagePlaneFDeriv hf)
    refine (hφ.comp hq).congr fun p ↦ ?_
    rw [domRestrict_apply, ← mk_imagePlaneFDeriv_eq_pairImage p, comp_apply]
    have hinj : Injective fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F)) :=
      Subtype.val_injective.prodMap Subtype.val_injective
    exact (hinj.extend_apply φ 0
      (⟨f p.val.1, hW p.val.1.property⟩, imagePlaneFDeriv f p)).symm

/-- If `f` is proper on `C`, then for a compact set `K` of pairs of `W' × G(F, k)` the positions
`A` of the pairs of `K` form a compact set, and so do the pairs of `W × G(E, k)` over the points of
`C` that `f` sends into `A`. -/
private theorem isCompact_image_coe_fst_and_setOf {C : Set E}
    (hprop : ∀ K ⊆ (W' : Set F), IsCompact K → IsCompact ((W : Set E) ∩ f ⁻¹' K ∩ C))
    {K : Set (W' × grassmannian ℝ F k)} (hK : IsCompact K) :
    IsCompact ((fun q : W' × grassmannian ℝ F k ↦ (q.1 : F)) '' K) ∧
      IsCompact {p : W × grassmannian ℝ E k | (p.1 : E) ∈
        (W : Set E) ∩ f ⁻¹' ((fun q : W' × grassmannian ℝ F k ↦ (q.1 : F)) '' K) ∩ C} := by
  have hA := hK.image (continuous_subtypeVal.comp continuous_fst)
  refine ⟨hA, isCompact_setOf_coe_fst_mem (hprop _ ?_ hA) fun x hx ↦ hx.1.1⟩
  rintro _ ⟨q, -, rfl⟩
  exact q.1.property

/-! ### The push-forward -/

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace G] [BorelSpace G] {V V₁ V₂ : Measure (W × grassmannian ℝ E k)}

variable (f W') in
/-- The **push-forward** `f_# V` of a `k`-varifold `V` on an open set `W` of `E` along a `C¹` map
`f` of `W` into an open set `W'` of `F`: the image of `J_S f(x) dV(x, S)` under
`(x, S) ↦ (f x, df_x(S))`, where `J_S f(x)` is the Jacobian of `df_x` along `S`. The pairs with
`J_S f(x) = 0`, for which `df_x(S)` is not a `k`-plane, do not contribute. -/
def pushforward (V : Measure (W × grassmannian ℝ E k)) : Measure (W' × grassmannian ℝ F k) :=
  ((V.withDensity fun p ↦ ENNReal.ofReal (grassmannian.jacobian (fderiv ℝ f p.1) p.2)).map
    (pairImage f)).comap fun q ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))

omit [BorelSpace E] [BorelSpace F] in
/-- The defining formula of the push-forward. -/
theorem pushforward_def (f : E → F) (W' : Opens F) (V : Measure (W × grassmannian ℝ E k)) :
    pushforward f W' V =
      ((V.withDensity fun p ↦ ENNReal.ofReal (grassmannian.jacobian (fderiv ℝ f p.1) p.2)).map
        (pairImage f)).comap fun q ↦ ((q.1 : F), (q.2 : F →L[ℝ] F)) := (rfl)

omit [BorelSpace E] [BorelSpace F] in
/-- The push-forward depends only on the values of `f` on `W`. -/
theorem pushforward_congr {f₁ f₂ : E → F} (h : EqOn f₁ f₂ W) :
    pushforward f₁ W' V = pushforward f₂ W' V := by
  have hd (p : W × grassmannian ℝ E k) : fderiv ℝ f₁ p.1 = fderiv ℝ f₂ p.1 :=
    (h.eventuallyEq_of_mem (W.isOpen.mem_nhds p.1.property)).fderiv_eq
  have hp : pairImage (W := W) (k := k) f₁ = pairImage f₂ :=
    funext fun p ↦ by rw [pairImage_def, pairImage_def, hd, h p.1.property]
  simp_rw [pushforward_def, hd, hp]

omit [MeasurableSpace F] [BorelSpace F] in
private theorem ae_jacobian_ne_zero (hf : ContDiffOn ℝ 1 f W) :
    ∀ᵐ p ∂V.withDensity fun p ↦ ENNReal.ofReal (grassmannian.jacobian (fderiv ℝ f p.1) p.2),
      grassmannian.jacobian (fderiv ℝ f p.1) p.2 ≠ 0 := by
  rw [ae_withDensity_iff (continuous_jacobian_fderiv hf).measurable.ennreal_ofReal]
  exact .of_forall fun p hp h ↦ hp (by rw [h, ENNReal.ofReal_zero])

private theorem aemeasurable_pairImage (hf : ContDiffOn ℝ 1 f W) :
    AEMeasurable (pairImage f)
      (V.withDensity fun p ↦ ENNReal.ofReal (grassmannian.jacobian (fderiv ℝ f p.1) p.2)) := by
  have h := Measure.restrict_eq_self_of_ae_mem
    (s := {p : W × grassmannian ℝ E k | grassmannian.jacobian (fderiv ℝ f p.1) p.2 ≠ 0})
    (ae_jacobian_ne_zero (V := V) hf)
  rw [← h]
  exact (continuousOn_pairImage hf).aemeasurable
    (isOpen_setOf_jacobian_fderiv_ne_zero hf).measurableSet

/-- Read in `F × (F →L[ℝ] F)`, the push-forward `f_# V` is the image of `J_S f(x) dV(x, S)` under
`(x, S) ↦ (f x, df_x(S))`. -/
theorem map_pushforward (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W') :
    (pushforward f W' V).map (fun q ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))) =
      (V.withDensity fun p ↦ ENNReal.ofReal (grassmannian.jacobian (fderiv ℝ f p.1) p.2)).map
        (pairImage f) := by
  have he := measurableEmbedding_prodMap_subtypeVal (W := W') (k := k)
  rw [pushforward_def]
  refine (he.map_comap _).trans (Measure.restrict_eq_self_of_ae_mem ?_)
  refine (ae_map_iff (aemeasurable_pairImage hf) he.measurableSet_range).2 ?_
  exact (ae_jacobian_ne_zero hf).mono fun p hp ↦ exists_coe_eq_pairImage hW hp

/-- **Integrals against a push-forward** of nonnegative functions `φ` on `W' × G(F, k)`:
`∫ φ d(f_# V) = ∫ J_S f(x) φ(f x, df_x(S)) dV(x, S)`, where `φ` is extended by `0` to the pairs of
`F × (F →L[ℝ] F)` that are not in `W' × G(F, k)`. -/
theorem lintegral_pushforward_extend (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W')
    {φ : W' × grassmannian ℝ F k → ℝ≥0∞} (hφ : AEMeasurable φ (pushforward f W' V)) :
    ∫⁻ q, φ q ∂pushforward f W' V =
      ∫⁻ p, ENNReal.ofReal (grassmannian.jacobian (fderiv ℝ f p.1) p.2) *
        extend (fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))) φ 0
          (pairImage f p) ∂V := by
  have he := measurableEmbedding_prodMap_subtypeVal (W := W') (k := k)
  set ι : W' × grassmannian ℝ F k → F × (F →L[ℝ] F) := fun q ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))
  have hφ' : AEMeasurable (extend ι φ 0) ((pushforward f W' V).map ι) := by
    rwa [he.aemeasurable_map_iff, extend_comp he.injective]
  have h := he.lintegral_map (μ := pushforward f W' V) (extend ι φ 0)
  simp only [he.injective.extend_apply] at h
  rw [map_pushforward hf hW] at h hφ'
  rw [← h, lintegral_map' hφ' (aemeasurable_pairImage hf)]
  exact lintegral_withDensity_eq_lintegral_mul₀'
    (continuous_jacobian_fderiv hf).measurable.ennreal_ofReal.aemeasurable
    (hφ'.comp_aemeasurable (aemeasurable_pairImage hf))

/-- **Integrals against a push-forward** of vector-valued functions `φ` on `W' × G(F, k)`:
`∫ φ d(f_# V) = ∫ J_S f(x) φ(f x, df_x(S)) dV(x, S)`, where `φ` is extended by `0` to the pairs of
`F × (F →L[ℝ] F)` that are not in `W' × G(F, k)`. -/
theorem integral_pushforward_extend (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W')
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : W' × grassmannian ℝ F k → H} (hφ : AEStronglyMeasurable φ (pushforward f W' V)) :
    ∫ q, φ q ∂pushforward f W' V =
      ∫ p, grassmannian.jacobian (fderiv ℝ f p.1) p.2 •
        extend (fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))) φ 0
          (pairImage f p) ∂V := by
  have he := measurableEmbedding_prodMap_subtypeVal (W := W') (k := k)
  set ι : W' × grassmannian ℝ F k → F × (F →L[ℝ] F) := fun q ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))
  have hφ' : AEStronglyMeasurable (extend ι φ 0) ((pushforward f W' V).map ι) := by
    rwa [he.aestronglyMeasurable_map_iff, extend_comp he.injective]
  have h := he.integral_map (μ := pushforward f W' V) (extend ι φ 0)
  simp only [he.injective.extend_apply] at h
  rw [map_pushforward hf hW] at h hφ'
  rw [← h, integral_map (aemeasurable_pairImage hf) hφ']
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_jacobian_fderiv hf).measurable.ennreal_ofReal (.of_forall fun _ ↦ by simp)]
  simp_rw [ENNReal.toReal_ofReal (grassmannian.jacobian_nonneg _ _)]

/-- **Integrals against a push-forward**: `∫ φ d(f_# V) = ∫ J_S f(x) φ(f x, df_x(S)) dV(x, S)` for
every nonnegative measurable function `φ` of a position and a projection. -/
theorem lintegral_pushforward (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W')
    {φ : F × (F →L[ℝ] F) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ q, φ (q.1, q.2) ∂pushforward f W' V =
      ∫⁻ p, ENNReal.ofReal (grassmannian.jacobian (fderiv ℝ f p.1) p.2) *
        φ (pairImage f p) ∂V := by
  have he := measurableEmbedding_prodMap_subtypeVal (W := W') (k := k)
  refine (lintegral_pushforward_extend hf hW (hφ.comp he.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : grassmannian.jacobian (fderiv ℝ f p.1) p.2 = 0
  · simp [hp]
  · exact congrArg _ (extend_comp_pairImage hW φ hp)

/-- **Integrals against a push-forward**, for vector-valued functions:
`∫ φ d(f_# V) = ∫ J_S f(x) φ(f x, df_x(S)) dV(x, S)`. -/
theorem integral_pushforward (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W')
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {φ : F × (F →L[ℝ] F) → H}
    (hφ : StronglyMeasurable φ) :
    ∫ q, φ (q.1, q.2) ∂pushforward f W' V =
      ∫ p, grassmannian.jacobian (fderiv ℝ f p.1) p.2 • φ (pairImage f p) ∂V := by
  have he := measurableEmbedding_prodMap_subtypeVal (W := W') (k := k)
  refine (integral_pushforward_extend hf hW
    (hφ.comp_measurable he.measurable).aestronglyMeasurable).trans ?_
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  by_cases hp : grassmannian.jacobian (fderiv ℝ f p.1) p.2 = 0
  · simp [hp]
  · exact congrArg _ (extend_comp_pairImage hW φ hp)

/-- **The push-forward of a set**: `f_# V(s)` is the integral of `J_S f(x)` over the pairs `(x, S)`
whose image pair `(f x, df_x(S))` lies in `s`. -/
theorem pushforward_apply (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W')
    {s : Set (W' × grassmannian ℝ F k)} (hs : MeasurableSet s) :
    pushforward f W' V s =
      ∫⁻ p, ENNReal.ofReal (grassmannian.jacobian (fderiv ℝ f p.1) p.2) *
        ((fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))) '' s).indicator 1
          (pairImage f p) ∂V := by
  have he := measurableEmbedding_prodMap_subtypeVal (W := W') (k := k)
  rw [← lintegral_pushforward hf hW (measurable_one.indicator (he.measurableSet_image.2 hs)),
    ← lintegral_indicator_one hs]
  refine lintegral_congr fun q ↦ ?_
  have hmem : ((q.1 : F), (q.2 : F →L[ℝ] F)) ∈
      (fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))) '' s ↔ q ∈ s :=
    he.injective.mem_set_image
  by_cases hq : q ∈ s
  · rw [indicator_of_mem hq, indicator_of_mem (hmem.2 hq), Pi.one_apply, Pi.one_apply]
  · rw [indicator_of_notMem hq, indicator_of_notMem (mt hmem.1 hq)]

/-! ### Weight -/

/-- **The weight of a push-forward** is the image under `f` of `J_S f(x) dV(x, S)`. -/
theorem weight_pushforward (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W') :
    weight (pushforward f W' V) =
      (V.withDensity fun p ↦ ENNReal.ofReal (grassmannian.jacobian (fderiv ℝ f p.1) p.2)).map
        fun p ↦ f p.1 := by
  have he := measurableEmbedding_prodMap_subtypeVal (W := W') (k := k)
  have h := congrArg (Measure.map Prod.fst) (map_pushforward (V := V) hf hW)
  rw [Measure.map_map measurable_fst he.measurable,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (aemeasurable_pairImage hf)] at h
  simpa only [weight_def, comp_def, pairImage_fst] using h

omit [FiniteDimensional ℝ F] in
private theorem measurable_comp_coe_fst (hf : ContDiffOn ℝ 1 f W) :
    Measurable fun p : W × grassmannian ℝ E k ↦ f p.1 :=
  (continuous_comp_coe_fst hf).measurable

/-- **Weight formula**: `‖f_# V‖(A) = ∫ J_S f(x) dV(x, S)` over the pairs with `f x ∈ A`. -/
theorem weight_pushforward_apply (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W') {A : Set F}
    (hA : MeasurableSet A) :
    weight (pushforward f W' V) A =
      ∫⁻ p in {p : W × grassmannian ℝ E k | f p.1 ∈ A},
        ENNReal.ofReal (grassmannian.jacobian (fderiv ℝ f p.1) p.2) ∂V := by
  have hm := measurable_comp_coe_fst (k := k) hf
  have hpre : (fun p : W × grassmannian ℝ E k ↦ f p.1) ⁻¹' A = {p | f p.1 ∈ A} :=
    Set.ext fun _ ↦ mem_preimage
  rw [weight_pushforward hf hW, Measure.map_apply hm hA, withDensity_apply _ (hm hA), hpre]

/-! ### Vanishing -/

omit [BorelSpace E] [BorelSpace F] in
/-- If `df_x` is not injective on `S` for almost every pair `(x, S)`, then `f_# V = 0`. -/
theorem pushforward_eq_zero_of_not_injOn
    (h : ∀ᵐ p ∂V, ¬ InjOn (fderiv ℝ f p.1) ((p.2 : E →L[ℝ] E).range : Set E)) :
    pushforward f W' V = 0 := by
  have h0 : (fun p : W × grassmannian ℝ E k ↦
      ENNReal.ofReal (grassmannian.jacobian (fderiv ℝ f p.1) p.2)) =ᵐ[V] 0 := by
    filter_upwards [h] with p hp
    rw [grassmannian.jacobian_eq_zero_iff.2 hp, ENNReal.ofReal_zero, Pi.zero_apply]
  rw [pushforward_def, withDensity_congr_ae h0, withDensity_zero, Measure.map_zero,
    Measure.comap_zero]

omit [BorelSpace E] [BorelSpace F] in
/-- A space of dimension less than `k` carries no nonzero `k`-varifold, so every push-forward into
it is zero. -/
theorem pushforward_eq_zero_of_finrank_lt (f : E → F) (W' : Opens F)
    (V : Measure (W × grassmannian ℝ E k)) (hk : Module.finrank ℝ F < k) :
    pushforward f W' V = 0 := by
  have : IsEmpty (grassmannian ℝ F k) := by
    rw [grassmannian_eq_empty hk]
    infer_instance
  exact Measure.eq_zero_of_isEmpty _

/-! ### Constant Jacobian: the identity, isometric maps and dilations -/

omit [BorelSpace E] in
/-- If the Jacobian of `f` along every plane is the constant `c`, then `f_# V` is `c` times the
image of `V` under the map `Φ` induced by `f` on pairs. -/
theorem pushforward_eq_smul_map {c : ℝ} (hc : ∀ p : W × grassmannian ℝ E k,
    grassmannian.jacobian (fderiv ℝ f p.1) p.2 = c)
    {Φ : W × grassmannian ℝ E k → W' × grassmannian ℝ F k} (hΦ : Measurable Φ)
    (h : ∀ p, pairImage f p = (((Φ p).1 : F), ((Φ p).2 : F →L[ℝ] F))) :
    pushforward f W' V = ENNReal.ofReal c • V.map Φ := by
  have he := measurableEmbedding_prodMap_subtypeVal (W := W') (k := k)
  have hp : pairImage f = (fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))) ∘ Φ :=
    funext fun p ↦ by rw [h, comp_apply]
  have h₁ : (V.map Φ).map (fun q ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))) = V.map (pairImage f) := by
    rw [hp, Measure.map_map he.measurable hΦ]
  rw [pushforward_def]
  simp_rw [hc]
  rw [withDensity_const, Measure.map_smul _ (hp ▸ he.measurable.comp hΦ).aemeasurable, ← h₁,
    ← Measure.map_smul _ he.measurable.aemeasurable]
  exact he.comap_map _

omit [MeasurableSpace E] [BorelSpace E] in
/-- If `df_x` maps the plane of `p = (x, P)` onto itself, the image of `p` is `(f x, P)`. -/
private theorem pairImage_eq_of_range_eq {u : E → E} {p : W × grassmannian ℝ E k}
    (h : (fderiv ℝ u p.1 ∘L (p.2 : E →L[ℝ] E)).range = (p.2 : E →L[ℝ] E).range) :
    pairImage u p = (u p.1, (p.2 : E →L[ℝ] E)) := by
  obtain ⟨_, hP⟩ := grassmannian.eq_starProjection_range p.2.property
  rw [pairImage_def]
  simp only [h]
  exact Prod.ext rfl hP.symm

/-- **The identity**: `id_# V = V`. -/
@[simp]
theorem pushforward_id (V : Measure (W × grassmannian ℝ E k)) : pushforward id W V = V := by
  rw [pushforward_eq_smul_map (c := 1) (Φ := id) (fun p ↦ ?_) measurable_id fun p ↦ ?_]
  · simp
  · rw [fderiv_id, grassmannian.jacobian_id]
  · exact pairImage_eq_of_range_eq (by rw [fderiv_id, ContinuousLinearMap.id_comp])

/-- **Isometric maps**: if every differential of `f` on `W` is a linear isometry, then `f_# V` is
the image of `V` under `(x, P) ↦ (f x, df_x P df_x*)`, without any density. Both sides are read in
`F × (F →L[ℝ] F)`. -/
theorem map_pushforward_of_isometry (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W')
    (h : ∀ x ∈ W, Isometry (fderiv ℝ f x)) :
    (pushforward f W' V).map (fun q ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))) =
      V.map fun p ↦ (f p.1, fderiv ℝ f p.1 ∘L (p.2 : E →L[ℝ] E) ∘L (fderiv ℝ f p.1).adjoint) := by
  refine (map_pushforward hf hW).trans ?_
  have hJ (p : W × grassmannian ℝ E k) : grassmannian.jacobian (fderiv ℝ f p.1) p.2 = 1 :=
    grassmannian.jacobian_eq_one_of_isometry (h _ p.1.property) _
  simp_rw [hJ, ENNReal.ofReal_one]
  rw [withDensity_const, one_smul]
  congr 1
  funext p
  rw [pairImage_def, ContinuousLinearMap.comp_comp_adjoint_eq_starProjection_range_comp
    (h _ p.1.property) (grassmannian.isStarProjection p.2.property)]

/-- **Dilations**: the push-forward along `η_{x,r}(y) = r⁻¹ (y - x)` is the dilation `V_{x,r}` of
`Euclidean.blowUp`. -/
theorem pushforward_dilation_eq_blowUp (V : Measure (W × grassmannian ℝ E k)) (x : E) {r : ℝ}
    (hr : 0 < r) :
    pushforward (fun y ↦ r⁻¹ • (y - x)) ⊤ V = blowUp V x r := by
  have hd (y : E) : fderiv ℝ (fun y ↦ r⁻¹ • (y - x)) y = r⁻¹ • ContinuousLinearMap.id ℝ E := by
    have h : HasFDerivAt (fun y : E ↦ y - x) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const x
    exact (h.const_smul r⁻¹).fderiv
  have hΦ : Measurable fun p : W × grassmannian ℝ E k ↦
      ((⟨r⁻¹ • ((p.1 : E) - x), Opens.mem_top _⟩, p.2) : (⊤ : Opens E) × grassmannian ℝ E k) :=
    (((measurable_subtypeVal.comp measurable_fst).sub_const x).const_smul r⁻¹).subtype_mk.prodMk
      measurable_snd
  rw [blowUp_def, pushforward_eq_smul_map (c := (r⁻¹) ^ k) (fun p ↦ ?_) hΦ fun p ↦ ?_]
  · rw [ENNReal.ofReal_pow (inv_nonneg.2 hr.le), ENNReal.ofReal_inv_of_pos hr]
  · rw [hd, grassmannian.jacobian_smul, grassmannian.jacobian_id, mul_one,
      abs_of_pos (inv_pos.2 hr)]
  · refine pairImage_eq_of_range_eq ?_
    rw [hd, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
    exact LinearMap.range_smul _ _ (inv_ne_zero hr.ne')

/-! ### Algebra and functoriality -/

private theorem ext_of_lintegral_coe {μ ν : Measure (W' × grassmannian ℝ F k)}
    (h : ∀ φ : F × (F →L[ℝ] F) → ℝ≥0∞, Measurable φ →
      ∫⁻ q, φ (q.1, q.2) ∂μ = ∫⁻ q, φ (q.1, q.2) ∂ν) : μ = ν := by
  have he := measurableEmbedding_prodMap_subtypeVal (W := W') (k := k)
  refine Measure.ext_of_lintegral _ fun ψ hψ ↦ ?_
  have := h (extend (fun q ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))) ψ 0)
    (he.measurable_extend hψ measurable_const)
  simpa only [he.injective.extend_apply] using this

omit [BorelSpace E] [BorelSpace F] in
/-- The push-forward of the zero varifold is zero. -/
@[simp]
theorem pushforward_zero (f : E → F) (W' : Opens F) :
    pushforward f W' (0 : Measure (W × grassmannian ℝ E k)) = 0 := by
  rw [pushforward, withDensity_zero_left, Measure.map_zero, Measure.comap_zero]

/-- The push-forward is additive in the varifold. -/
theorem pushforward_add (hf : ContDiffOn ℝ 1 f W) (W' : Opens F) :
    pushforward f W' (V₁ + V₂) = pushforward f W' V₁ + pushforward f W' V₂ := by
  rw [pushforward_def, pushforward_def, pushforward_def, withDensity_add_measure,
    (aemeasurable_pairImage hf).map_add₀ (aemeasurable_pairImage hf),
    measurableEmbedding_prodMap_subtypeVal.comap_add]

/-- The push-forward commutes with multiplication by a constant. -/
theorem pushforward_smul (hf : ContDiffOn ℝ 1 f W) (W' : Opens F) (c : ℝ≥0∞) :
    pushforward f W' (c • V) = c • pushforward f W' V := by
  rw [pushforward_def, pushforward_def, withDensity_smul_measure,
    Measure.map_smul c (aemeasurable_pairImage hf), Measure.comap_smul]

private theorem aemeasurable_jacobian_mul_comp_pairImage (hf : ContDiffOn ℝ 1 f W)
    {φ : F × (F →L[ℝ] F) → ℝ≥0∞} (hφ : Measurable φ) :
    AEMeasurable (fun p ↦ ENNReal.ofReal (grassmannian.jacobian (fderiv ℝ f p.1) p.2) *
      φ (pairImage f p)) V :=
  (aemeasurable_withDensity_ennreal_iff'
    (f := fun p : W × grassmannian ℝ E k ↦
      (grassmannian.jacobian (fderiv ℝ f p.1) p.2).toNNReal)
    (continuous_jacobian_fderiv hf).measurable.real_toNNReal.aemeasurable).1
    (hφ.comp_aemeasurable (aemeasurable_pairImage hf))

/-- **Functoriality**: `(g ∘ f)_# V = g_# (f_# V)`. No properness is needed for this identity of
measures. -/
theorem pushforward_comp (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W')
    (hg : ContDiffOn ℝ 1 g W') (hW' : MapsTo g W' W'') :
    pushforward (g ∘ f) W'' V = pushforward g W'' (pushforward f W' V) := by
  refine ext_of_lintegral_coe fun φ hφ ↦ ?_
  have hinj := (measurableEmbedding_prodMap_subtypeVal (W := W') (k := k)).injective
  rw [lintegral_pushforward (hg.comp hf hW) (hW'.comp hW) hφ, lintegral_pushforward hg hW' hφ,
    lintegral_pushforward_extend hf hW (aemeasurable_jacobian_mul_comp_pairImage hg hφ)]
  refine lintegral_congr fun p ↦ ?_
  have hd : fderiv ℝ (g ∘ f) p.1 = fderiv ℝ g (f p.1) ∘L fderiv ℝ f p.1 :=
    fderiv_comp _ ((hg.contDiffAt (W'.isOpen.mem_nhds (hW p.1.property))).differentiableAt
      one_ne_zero) ((hf.contDiffAt (W.isOpen.mem_nhds p.1.property)).differentiableAt one_ne_zero)
  by_cases hp : grassmannian.jacobian (fderiv ℝ f p.1) p.2 = 0
  · rw [hd, grassmannian.jacobian_comp_eq_zero _ hp, hp]
    simp
  obtain ⟨q, hq⟩ := exists_coe_eq_pairImage (W' := W') hW hp
  have hq₁ : (q.1 : F) = f p.1 := by rw [← pairImage_fst f p, ← hq]
  have hq₂ : (q.2 : F →L[ℝ] F).range = (fderiv ℝ f p.1 ∘L (p.2 : E →L[ℝ] E)).range := by
    rw [show (q.2 : F →L[ℝ] F) = (pairImage f p).2 by rw [← hq], pairImage_snd]
    exact Submodule.range_starProjection _
  have himage : pairImage g q = pairImage (g ∘ f) p := by
    have hrange : (fderiv ℝ g (f p.1) ∘L (q.2 : F →L[ℝ] F)).range =
        ((fderiv ℝ g (f p.1) ∘L fderiv ℝ f p.1) ∘L (p.2 : E →L[ℝ] E)).range := by
      have h := congrArg (Submodule.map (fderiv ℝ g (f p.1)).toLinearMap) hq₂
      rw [← LinearMap.range_comp, ← LinearMap.range_comp] at h
      simpa only [ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc] using h
    rw [pairImage_def, pairImage_def, hd, hq₁]
    simp only [hrange, comp_apply]
  rw [← hq, hinj.extend_apply, himage, hq₁, hd, grassmannian.jacobian_comp _ _ hq₂,
    ENNReal.ofReal_mul (grassmannian.jacobian_nonneg _ _)]
  ring

/-! ### Mass bound, support and local finiteness -/

/-- **Mass bound**: if `‖df_x‖ ≤ C` at the points `x` of the support of `V` with `f x ∈ A`, then
`‖f_# V‖(A) ≤ Cᵏ ‖V‖(f⁻¹ A)`. -/
theorem weight_pushforward_apply_le (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W') {A : Set F}
    (hA : MeasurableSet A) {C : ℝ}
    (hC : ∀ x ∈ W, x ∈ (weight V).support → f x ∈ A → ‖fderiv ℝ f x‖ ≤ C) :
    weight (pushforward f W' V) A ≤ ENNReal.ofReal (C ^ k) * weight V (W ∩ f ⁻¹' A) := by
  have hWA : MeasurableSet ((W : Set E) ∩ f ⁻¹' A) := by
    rw [inter_comm]
    exact hf.continuousOn.measurableSet_preimage_inter W.isOpen.measurableSet hA
  have hset : Prod.fst ⁻¹' (Subtype.val ⁻¹' ((W : Set E) ∩ f ⁻¹' A)) =
      {p : W × grassmannian ℝ E k | f p.1 ∈ A} :=
    Set.ext fun p ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨p.1.property, h⟩⟩
  rw [weight_pushforward_apply hf hW hA,
    weight_apply hWA, hset, ← setLIntegral_const]
  refine setLIntegral_mono_ae' (measurable_comp_coe_fst hf hA) ?_
  filter_upwards [ae_mem_support_weight (V := V)] with p hp hpA
  exact ENNReal.ofReal_le_ofReal ((grassmannian.jacobian_le_norm_pow _ _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hC _ p.1.property hp hpA) k))

/-- If `f` is proper on the support of `V`, the support of `f_# V` in `W'` is contained in the
image of the support of `V`. -/
theorem support_weight_pushforward_inter_subset (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W')
    (hprop : ∀ K ⊆ (W' : Set F), IsCompact K →
      IsCompact ((W : Set E) ∩ f ⁻¹' K ∩ (weight V).support)) :
    (weight (pushforward f W' V)).support ∩ W' ⊆ f '' (W ∩ (weight V).support) := by
  rintro y ⟨hy, hyW⟩
  by_contra hne
  obtain ⟨K, hK, hyK, hKW⟩ := exists_compact_subset W'.isOpen hyW
  let C : Set E := (W : Set E) ∩ f ⁻¹' K ∩ (weight V).support
  have hC : IsCompact (f '' C) := (hprop K hKW hK).image_of_continuousOn
    (hf.continuousOn.mono fun x hx ↦ hx.1.1)
  have hU : IsOpen (interior K \ f '' C) := isOpen_interior.sdiff hC.isClosed
  have hyU : y ∈ interior K \ f '' C :=
    ⟨hyK, fun ⟨x, hx, hxy⟩ ↦ hne ⟨x, ⟨hx.1.1, hx.2⟩, hxy⟩⟩
  refine (Measure.notMem_support_iff_exists.2 ⟨_, hU.mem_nhds hyU, ?_⟩) hy
  rw [weight_pushforward_apply hf hW hU.measurableSet]
  refine setLIntegral_measure_zero _ _ ?_
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_mem_support_weight (V := V)] with p hp hpU
  exact hpU.2 ⟨p.1, ⟨⟨p.1.property, (interior_subset hpU.1 : f p.1 ∈ K)⟩, hp⟩, rfl⟩

/-- If `df_x` is injective on `S` for almost every pair `(x, S)`, as it is for an immersion, then
the image of the support of `V` lies in the support of `f_# V`. -/
theorem image_support_subset_support_weight_pushforward (hf : ContDiffOn ℝ 1 f W)
    (hW : MapsTo f W W')
    (hinj : ∀ᵐ p ∂V, InjOn (fderiv ℝ f p.1) ((p.2 : E →L[ℝ] E).range : Set E)) :
    f '' (W ∩ (weight V).support) ⊆ (weight (pushforward f W' V)).support ∩ W' := by
  rintro _ ⟨x, ⟨hxW, hx⟩, rfl⟩
  refine ⟨?_, hW hxW⟩
  by_contra hne
  obtain ⟨U, hU, hU0⟩ := Measure.notMem_support_iff_exists.1 hne
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
  have hO0 := measure_mono_null hOU hU0
  rw [weight_pushforward_apply hf hW hO.measurableSet] at hO0
  replace hO0 := (setLIntegral_eq_zero_iff (measurable_comp_coe_fst hf hO.measurableSet)
    (continuous_jacobian_fderiv hf).measurable.ennreal_ofReal).1 hO0
  have hopen : IsOpen ((W : Set E) ∩ f ⁻¹' O) := hf.continuousOn.isOpen_inter_preimage W.isOpen hO
  refine (Measure.notMem_support_iff_exists.2 ⟨_, hopen.mem_nhds ⟨hxW, hxO⟩, ?_⟩) hx
  rw [weight_apply hopen.measurableSet]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hO0, hinj] with p hp hpinj hpO
  exact (ENNReal.ofReal_pos.2 ((grassmannian.jacobian_nonneg _ _).lt_of_ne'
    (grassmannian.jacobian_ne_zero_iff.2 hpinj))).ne' (hp hpO.2)

/-- If `f` is proper on the support of `V` and `df_x` is injective on `S` for almost every pair
`(x, S)`, as it is for an immersion, then the support of `f_# V` in `W'` is the image of the support
of `V`. -/
theorem support_weight_pushforward_inter_eq (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W')
    (hprop : ∀ K ⊆ (W' : Set F), IsCompact K →
      IsCompact ((W : Set E) ∩ f ⁻¹' K ∩ (weight V).support))
    (hinj : ∀ᵐ p ∂V, InjOn (fderiv ℝ f p.1) ((p.2 : E →L[ℝ] E).range : Set E)) :
    (weight (pushforward f W' V)).support ∩ W' = f '' (W ∩ (weight V).support) :=
  (support_weight_pushforward_inter_subset hf hW hprop).antisymm
    (image_support_subset_support_weight_pushforward hf hW hinj)

/-- **The push-forward is a varifold**: if `f` is proper on the support of `V`, that is, the points
of the support that `f` sends into a compact subset of `W'` form a compact set, then `f_# V` is
finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_pushforward [IsFiniteMeasureOnCompacts V]
    (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W')
    (hprop : ∀ K ⊆ (W' : Set F), IsCompact K →
      IsCompact ((W : Set E) ∩ f ⁻¹' K ∩ (weight V).support)) :
    IsFiniteMeasureOnCompacts (pushforward f W' V) := by
  refine ⟨fun K hK ↦ ?_⟩
  let A : Set F := (fun q : W' × grassmannian ℝ F k ↦ (q.1 : F)) '' K
  let S : Set (W × grassmannian ℝ E k) :=
    {p | (p.1 : E) ∈ (W : Set E) ∩ f ⁻¹' A ∩ (weight V).support}
  obtain ⟨hA, hS⟩ : IsCompact A ∧ IsCompact S := isCompact_image_coe_fst_and_setOf hprop hK
  have hKA : K ⊆ Prod.fst ⁻¹' (Subtype.val ⁻¹' A) := fun q hq ↦ ⟨q, hq, rfl⟩
  refine (measure_mono hKA).trans_lt ?_
  rw [← weight_apply hA.measurableSet, weight_pushforward_apply hf hW hA.measurableSet]
  have hle : V.restrict {p : W × grassmannian ℝ E k | f p.1 ∈ A} ≤ V.restrict S := by
    refine Measure.restrict_mono_ae ?_
    filter_upwards [ae_mem_support_weight (V := V)] with p hp hpA
    exact ⟨⟨p.1.property, hpA⟩, hp⟩
  refine (lintegral_mono' hle le_rfl).trans_lt ?_
  exact ((continuous_jacobian_fderiv hf).continuousOn.integrableOn_compact hS).lintegral_lt_top

/-! ### Continuity under varifold convergence -/

/-- **Continuity of the push-forward under varifold convergence.** Let `V_n → V` be varifolds on `W`
whose supports all lie in a set `C` on which `f` is proper: the points of `C` that `f` sends into a
compact subset of `W'` form a compact set. Then `f_# V_n → f_# V`. -/
theorem varifoldTendsto_pushforward {V : ℕ → Measure (W × grassmannian ℝ E k)}
    {V₀ : Measure (W × grassmannian ℝ E k)} (h : TauCeti.VarifoldTendsto V V₀)
    (hf : ContDiffOn ℝ 1 f W) (hW : MapsTo f W W') {C : Set E}
    (hprop : ∀ K ⊆ (W' : Set F), IsCompact K → IsCompact ((W : Set E) ∩ f ⁻¹' K ∩ C))
    (hV : ∀ n, (weight (V n)).support ⊆ C) (hV₀ : (weight V₀).support ⊆ C) :
    TauCeti.VarifoldTendsto (fun n ↦ pushforward f W' (V n)) (pushforward f W' V₀) := by
  refine TauCeti.varifoldTendsto_iff.2 fun φ ↦ ?_
  let A : Set F := (fun q : W' × grassmannian ℝ F k ↦ (q.1 : F)) '' tsupport φ
  -- The pairs of `C` that `f` sends over the support of `φ` form a compact set; cut off outside it.
  obtain ⟨χ, hχ, -, hχc, -⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_image_coe_fst_and_setOf (k := k) hprop φ.hasCompactSupport.isCompact).2
    isClosed_empty (disjoint_empty _)
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let T : C_c(W × grassmannian ℝ E k, ℝ) :=
    ⟨⟨fun p ↦ χ p *
        (grassmannian.jacobian (fderiv ℝ f p.1) p.2 *
          extend (fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))) φ 0
            (pairImage f p)),
      χ.continuous.mul (continuous_jacobian_mul_extend hf hW φ.continuous hM)⟩, hχc.mul_right⟩
  have key (U : Measure (W × grassmannian ℝ E k)) (hU : (weight U).support ⊆ C) :
      ∫ q, φ q ∂pushforward f W' U = ∫ p, T p ∂U := by
    have hφ : Continuous fun q ↦ φ q := φ.continuous
    refine (integral_pushforward_extend hf hW hφ.aestronglyMeasurable).trans ?_
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_support_weight (V := U)] with p hp
    simp only [T, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
    by_cases hpA : f p.1 ∈ A
    · rw [hχ ⟨⟨p.1.property, hpA⟩, hU hp⟩, Pi.one_apply, one_mul, smul_eq_mul]
    · have h0 : extend (fun q : W' × grassmannian ℝ F k ↦ ((q.1 : F), (q.2 : F →L[ℝ] F))) φ 0
          (pairImage f p) = 0 := by
        rcases extend_eq_zero_or φ (pairImage f p) with h | ⟨q, hq, h⟩
        · exact h
        · rw [h]
          exact image_eq_zero_of_notMem_tsupport fun hmem ↦
            hpA ⟨q, hmem, by rw [← pairImage_fst f p, ← hq]⟩
      rw [h0, smul_zero, mul_zero, mul_zero]
  simp_rw [key _ (hV _), key _ hV₀]
  exact h.tendsto_integral T

end Euclidean
