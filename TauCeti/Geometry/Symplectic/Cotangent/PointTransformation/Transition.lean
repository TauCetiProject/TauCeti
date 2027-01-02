/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.PointTransformation.Derivative
public import TauCeti.Analysis.Calculus.FDeriv.Equiv.LocalInverse
import TauCeti.Analysis.LocallyConvex.Transpose

/-!
# Cotangent transitions on open chart overlaps

A change of field coordinates lifts over its full source, with no restriction on
the momentum. A nonzero change of density coordinate is allowed. The lift of
a C¹ change of coordinates is continuous, and its derivative is invertible
where the derivative of the inverse field chart is differentiable.
-/

public section

noncomputable section

open TauCeti Filter Topology
open scoped ContDiff

namespace OpenPartialHomeomorph

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  (e : OpenPartialHomeomorph E F) (r : ℝ)

/-- Dense range of the inverse derivative is enough to recover a momentum.
This does not require differentiability of the forward chart. -/
theorem cotangentPointTransform_inj {r : ℝ} (hr : r ≠ 0)
    {u v : E × StrongDual ℝ E} (hu : u.1 ∈ e.source)
    (hv : v.1 ∈ e.source) (hd : DenseRange (fderiv ℝ e.symm (e u.1))) :
    cotangentPointTransform e e.symm r u = cotangentPointTransform e e.symm r v ↔ u = v := by
  refine ⟨fun h ↦ ?_, congrArg _⟩
  have he := congrArg Prod.fst h
  simp only [cotangentPointTransform_fst] at he
  refine Prod.ext (e.injOn hu hv he) (ContinuousLinearMap.injective_precomp_of_denseRange hd ?_)
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hp := congrArg (fun y : F × StrongDual ℝ F ↦ y.2 w) h
  simp only [cotangentPointTransform_snd_apply, ← he] at hp
  simpa only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply] using
    mul_left_cancel₀ hr hp

/-- On the full inverse image of the chart source, the lift has the regularity
of the forward chart if the inverse has one extra derivative. -/
theorem contDiffOn_cotangentPointTransform {m n : ℕ∞ω} (he : ContDiffOn ℝ m e e.source)
    (hes : ContDiffOn ℝ n e.symm e.target) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (cotangentPointTransform e e.symm r) (Prod.fst ⁻¹' e.source) :=
  fun _ hz ↦ (contDiffAt_cotangentPointTransform r
    (he.contDiffAt (e.open_source.mem_nhds hz))
    (hes.contDiffAt (e.open_target.mem_nhds (e.map_source hz))) hmn).contDiffWithinAt

private theorem left_inv_cotangentPointTransform (hr : r ≠ 0)
    (he : ContDiffOn ℝ 1 e e.source) (hes : ContDiffOn ℝ 1 e.symm e.target)
    {z : E × StrongDual ℝ E} (hz : z.1 ∈ e.source) :
    cotangentPointTransform e.symm e r⁻¹ (cotangentPointTransform e e.symm r z) = z := by
  obtain ⟨hf, hg⟩ := e.differentiableAt_and_differentiableAt_symm_of_contDiffOn
    he hes one_ne_zero hz
  exact cotangentPointTransform_inv_cotangentPointTransform r hr hf hg
    (e.eventually_left_inverse hz)

/-- Lift a field chart change to the corresponding cotangent-density coordinates. -/
def cotangentLift (hr : r ≠ 0) (he : ContDiffOn ℝ 1 e e.source)
    (hes : ContDiffOn ℝ 1 e.symm e.target) :
    OpenPartialHomeomorph (E × StrongDual ℝ E) (F × StrongDual ℝ F) where
  toFun := cotangentPointTransform e e.symm r
  invFun := cotangentPointTransform e.symm e r⁻¹
  source := Prod.fst ⁻¹' e.source
  target := Prod.fst ⁻¹' e.target
  map_source' _ hz := by
    simp only [Set.mem_preimage, cotangentPointTransform_fst]
    exact e.map_source hz
  map_target' _ hz := by
    simp only [Set.mem_preimage, cotangentPointTransform_fst]
    exact e.map_target hz
  left_inv' _ hz := e.left_inv_cotangentPointTransform r hr he hes hz
  right_inv' y hy := by
    simpa only [inv_inv, symm_symm] using
      e.symm.left_inv_cotangentPointTransform r⁻¹ (inv_ne_zero hr) hes he (z := y) hy
  open_source := e.open_source.preimage continuous_fst
  open_target := e.open_target.preimage continuous_fst
  continuousOn_toFun := (e.contDiffOn_cotangentPointTransform r
    (he.of_le zero_le_one) hes (by simp)).continuousOn
  continuousOn_invFun := (e.symm.contDiffOn_cotangentPointTransform r⁻¹
    (hes.of_le zero_le_one) he (by simp)).continuousOn

variable (hr : r ≠ 0) (he : ContDiffOn ℝ 1 e e.source) (hes : ContDiffOn ℝ 1 e.symm e.target)

/-- The lift acts by the cotangent transform with the given multiplier. -/
@[simp]
theorem coe_cotangentLift :
    ⇑(e.cotangentLift r hr he hes) = cotangentPointTransform e e.symm r :=
  (rfl)

/-- The inverse acts by the reverse cotangent transform with reciprocal multiplier. -/
theorem coe_cotangentLift_symm :
    ⇑(e.cotangentLift r hr he hes).symm = cotangentPointTransform e.symm e r⁻¹ :=
  (rfl)

/-- The lifted source allows every momentum over the source of the chart. -/
@[simp]
theorem cotangentLift_source :
    (e.cotangentLift r hr he hes).source = Prod.fst ⁻¹' e.source :=
  (rfl)

/-- The lifted target allows every momentum over the target of the chart. -/
@[simp]
theorem cotangentLift_target :
    (e.cotangentLift r hr he hes).target = Prod.fst ⁻¹' e.target :=
  (rfl)

/-- The unit-multiplier lift of the identity on an open set fixes all momenta over it. -/
@[simp]
theorem cotangentLift_ofSet (s : Set E) (hs : IsOpen s) :
    (ofSet s hs).cotangentLift 1 one_ne_zero contDiffOn_id contDiffOn_id =
      ofSet (Prod.fst ⁻¹' s) (hs.preimage continuous_fst) := by
  apply OpenPartialHomeomorph.ext
  · intro z
    change cotangentPointTransform (id : E → E) id 1 z = z
    exact cotangentPointTransform_id z
  · intro z
    change cotangentPointTransform (id : E → E) id (1 : ℝ)⁻¹ z = z
    rw [inv_one, cotangentPointTransform_id]
  · rfl

/-- With unit multiplier the identity chart lifts to the identity of phase space. -/
@[simp]
theorem cotangentLift_refl (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (OpenPartialHomeomorph.refl E).cotangentLift 1 one_ne_zero contDiffOn_id contDiffOn_id =
      OpenPartialHomeomorph.refl (E × StrongDual ℝ E) := by
  simpa only [ofSet_univ_eq_refl, Set.preimage_univ] using
    cotangentLift_ofSet (Set.univ : Set E) isOpen_univ

/-- Equivalent field charts with the same density multiplier have equivalent lifts.
On the open target their inverse maps agree in a neighbourhood of each point. -/
theorem EqOnSource.cotangentLift {e e' : OpenPartialHomeomorph E F} {r : ℝ}
    (h : e ≈ e') (hr : r ≠ 0) (he : ContDiffOn ℝ 1 e e.source)
    (hes : ContDiffOn ℝ 1 e.symm e.target) :
    e.cotangentLift r hr he hes ≈ e'.cotangentLift r hr
      (by
        rw [← h.source_eq]
        exact he.congr fun _ hx ↦ (h.eqOn hx).symm)
      (by
        rw [← h.target_eq]
        exact hes.congr fun _ hy ↦ (h.symm_eqOn_target hy).symm) := by
  refine ⟨by simp only [cotangentLift_source, h.source_eq], ?_⟩
  intro z hz
  rw [cotangentLift_source] at hz
  have hx : z.1 ∈ e.source := hz
  have hd := h.symm_eqOn_target.eventuallyEq_of_mem (e.open_target.mem_nhds (e.map_source hx))
  simp only [coe_cotangentLift]
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun v ↦ ?_)
  · simpa only [cotangentPointTransform_fst] using h.eqOn hx
  · simp only [cotangentPointTransform_snd_apply]
    rw [hd.fderiv_eq, h.eqOn hx]

/-- Inverting the lift exchanges the charts and inverts the density multiplier. -/
@[simp]
theorem cotangentLift_symm :
    (e.cotangentLift r hr he hes).symm = e.symm.cotangentLift r⁻¹ (inv_ne_zero hr) hes he := by
  apply OpenPartialHomeomorph.ext
  · exact congrFun (e.coe_cotangentLift_symm r hr he hes)
  · intro x
    rw [symm_symm, e.coe_cotangentLift r hr he hes,
      e.symm.coe_cotangentLift_symm r⁻¹ (inv_ne_zero hr) hes he, inv_inv, symm_symm]
  · exact e.cotangentLift_target r hr he hes

/-- On a triple overlap the two successive transitions agree with the direct one. -/
theorem cotangentLift_trans_apply (d : OpenPartialHomeomorph F G) (s : ℝ) (hs : s ≠ 0)
    (hd : ContDiffOn ℝ 1 d d.source) (hds : ContDiffOn ℝ 1 d.symm d.target)
    {z : E × StrongDual ℝ E} (hz : z.1 ∈ (e.trans d).source) :
    d.cotangentLift s hs hd hds (e.cotangentLift r hr he hes z) =
      cotangentPointTransform (e.trans d) (e.trans d).symm (s * r) z := by
  rw [trans_source] at hz
  rw [coe_cotangentLift, coe_cotangentLift, coe_trans, coe_trans_symm]
  exact cotangentPointTransform_comp r s
    ((hes.differentiableOn one_ne_zero).differentiableAt
      (e.open_target.mem_nhds (e.map_source hz.1)))
    ((hds.differentiableOn one_ne_zero).differentiableAt
      (d.open_target.mem_nhds (d.map_source hz.2))) (d.left_inv hz.2)

/-- Two successive lifts have the same source as the lift of the composite and
agree on this source. The density multipliers multiply in composition order. -/
theorem cotangentLift_trans (d : OpenPartialHomeomorph F G) (s : ℝ) (hs : s ≠ 0)
    (hd : ContDiffOn ℝ 1 d d.source) (hds : ContDiffOn ℝ 1 d.symm d.target) :
    (e.cotangentLift r hr he hes).trans (d.cotangentLift s hs hd hds) ≈
      (e.trans d).cotangentLift (s * r) (mul_ne_zero hs hr)
        (by
          rw [coe_trans, trans_source]
          exact hd.comp (he.mono Set.inter_subset_left) fun _ hx ↦ hx.2)
        (by
          rw [coe_trans_symm, trans_target]
          exact hes.comp (hds.mono Set.inter_subset_left) fun _ hy ↦ hy.2) := by
  have hsource : ((e.cotangentLift r hr he hes).trans (d.cotangentLift s hs hd hds)).source =
      Prod.fst ⁻¹' (e.trans d).source := by
    ext z
    simp only [trans_source, cotangentLift_source, Set.mem_inter_iff, Set.mem_preimage,
      coe_cotangentLift, cotangentPointTransform_fst]
  refine ⟨hsource.trans (cotangentLift_source _ _ _ _ _).symm, ?_⟩
  intro z hz
  rw [hsource] at hz
  rw [coe_trans, Function.comp_apply, coe_cotangentLift (e.trans d)]
  exact e.cotangentLift_trans_apply r hr he hes d s hs hd hds hz

/-- The derivative at `z` is invertible for a nonzero multiplier when both charts
are differentiable at the corresponding points and `D(e.symm)` is differentiable
at `e z.1`. -/
theorem isInvertible_fderiv_cotangentPointTransform (hr : r ≠ 0)
    {z : E × StrongDual ℝ E} (hz : z.1 ∈ e.source) (hf : DifferentiableAt ℝ e z.1)
    (hg : DifferentiableAt ℝ e.symm (e z.1)) (hA : DifferentiableAt ℝ (fderiv ℝ e.symm) (e z.1)) :
    (fderiv ℝ (cotangentPointTransform e e.symm r) z).IsInvertible := by
  let A := fderiv ℝ e z.1
  let B := fderiv ℝ e.symm (e z.1)
  let L := ContinuousLinearEquiv.ofContinuousLinearMap A B
    (e.fderiv_comp_fderiv_symm_of_mem_source hz hf hg)
    (e.fderiv_symm_comp_fderiv_of_mem_source hz hf hg)
  let C := (ContinuousLinearMap.compL ℝ F E ℝ z.2).comp
    (fderiv ℝ (fderiv ℝ e.symm) (e z.1))
  let D := Units.mk0 r hr • L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  refine ⟨L.skewProd D (r • C.comp A), ContinuousLinearMap.ext fun v ↦ ?_⟩
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.skewProd_apply,
    fderiv_cotangentPointTransform_apply r hf hA, smul_add, add_comm]
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun w ↦ ?_)
  · simp only [L, ContinuousLinearEquiv.coe_ofContinuousLinearMap, A]
  · simp only [D, L, A, B, C, ContinuousLinearEquiv.smul_apply, Units.val_mk0, add_apply,
      smul_apply, ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.symm_ofContinuousLinearMap,
      ContinuousLinearEquiv.coe_ofContinuousLinearMap, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply]

/-- For a lifted `C¹` chart, differentiability of the inverse derivative at the
transformed point makes the derivative of the lift invertible. -/
theorem isInvertible_fderiv_cotangentLift {z : E × StrongDual ℝ E} (hz : z.1 ∈ e.source)
    (hA : DifferentiableAt ℝ (fderiv ℝ e.symm) (e z.1)) :
    (fderiv ℝ (e.cotangentLift r hr he hes) z).IsInvertible := by
  obtain ⟨hf, hg⟩ := e.differentiableAt_and_differentiableAt_symm_of_contDiffOn
    he hes one_ne_zero hz
  rw [coe_cotangentLift]
  exact e.isInvertible_fderiv_cotangentPointTransform r hr hz hf hg hA

/-- Change of the differential, including at a point where both totalized derivatives
are zero by failure of differentiability. -/
theorem fderiv_apply_fderiv_cotangentLift_apply {r : ℝ} (hr : r ≠ 0)
    (he : ContDiffOn ℝ 1 e e.source) (hg : ContDiffOn ℝ 1 e.symm e.target)
    {z : E × StrongDual ℝ E} (hz : z.1 ∈ e.source)
    (hA : DifferentiableAt ℝ (fderiv ℝ e.symm) (e z.1))
    {H : E × StrongDual ℝ E → ℝ} {K : F × StrongDual ℝ F → ℝ}
    (h : K ∘ e.cotangentLift r hr he hg =ᶠ[𝓝 z] r • H)
    (v : E × StrongDual ℝ E) :
    let T := e.cotangentLift r hr he hg
    fderiv ℝ K (T z) (fderiv ℝ T z v) = r * fderiv ℝ H z v := by
  let t := e.cotangentLift r hr he hg
  have hzt : z ∈ t.source := by rwa [cotangentLift_source]
  have hi := e.isInvertible_fderiv_cotangentLift r hr he hg hz hA
  have hd := t.fderiv_comp_of_isInvertible hzt hi K
  rw [h.fderiv_eq, fderiv_const_smul_field] at hd
  exact DFunLike.congr_fun hd.symm v

end OpenPartialHomeomorph

namespace TauCeti

variable {S E F : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The field chart change over the spatial substitution `σ`, acting on phase coordinates
at a fixed spatial point. -/
def cotangentChartChange (σ : S → S) (f : S → E → F) (g : S → F → E) (x : S) :
    E × StrongDual ℝ E → F × StrongDual ℝ F :=
  cotangentPointTransform (f x) (g x) |(fderiv ℝ σ x).det|

/-- At a fixed spatial point the multiplier is the absolute Jacobian of `σ`. -/
@[simp]
theorem cotangentChartChange_apply (σ : S → S) (f : S → E → F) (g : S → F → E) (x : S) :
    cotangentChartChange σ f g x =
      cotangentPointTransform (f x) (g x) |(fderiv ℝ σ x).det| :=
  (rfl)

end TauCeti
