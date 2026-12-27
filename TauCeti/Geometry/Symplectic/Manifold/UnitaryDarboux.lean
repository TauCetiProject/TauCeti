/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Symplectic.AlmostComplex.Frame
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.Geometry.Symplectic.Darboux.Basis
import TauCeti.Geometry.Symplectic.Manifold.Darboux
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Uniform unitary Darboux charts

Let `(M, ω)` be a symplectic manifold with a compatible almost complex structure `J` and metric
`g = ω(·, J ·)`, and let `W` be a real inner product space of the same dimension with an orthogonal
complex structure `J₀`. Darboux's theorem gives charts `e` into `W` pulling the constant form
`⟪J₀ ·, ·⟫` back to `ω`, but in general `J` and `g` are not constant in them. This file adds the
missing data: a *unitary coframe*, a smooth field `S` of linear symplectomorphisms of `W` over the
target of `e` such that `S (e y) ∘ de_y` carries `J` to `J₀` and `g` to the inner product of `W`.
Estimates for the flat structure `(W, ⟪J₀ ·, ·⟫, J₀)` can then be applied at `y` in the coframe
`S (e y) ∘ de_y`, and closed forms on `M` stay closed when read in the chart.

If the chart is centred at `z` and `S 0 = 1`, the error made by replacing `S` with the identity is
`O(‖x‖)`. The main result is that this holds with uniform constants: over a compact set of centres
`z`, there are such charts whose domains contain balls of a fixed radius, which are bi-Lipschitz
with a fixed constant for the distance of any continuous Riemannian metric, and with
`‖S x - 1‖ ≤ L ‖x‖` for a fixed `L`. This is the form in which Taubes uses Darboux charts to
prove local estimates at every point of a closed symplectic four-manifold.

For the proof, let `K` be the structure `J` read in a single Darboux chart `e` near a point `p`. For
`a = e z` near `e p`, the inverse `T = √(-J₀ K(a))` of the canonical unitary frame of `K(a)`
(`TauCeti.SymplecticForm.unitaryFrame`) is a linear symplectomorphism carrying `K(a)` to `J₀`, so
`y ↦ T (e y - a)` is a Darboux chart centred at `z` in which `J` is standard at the origin. The
coframe is the inverse unitary frame of the structure read in this new chart, and all constants
depend only on Lipschitz constants and bounds for `e`, `e⁻¹` and `K` near `p`. Compactness finishes
the proof.

Since a unitary coframe is symplectic it has determinant one, so Darboux coordinates carry the
Riemannian volume of `g` to Lebesgue measure exactly, in every unitary Darboux chart.

## Main definitions

* `TauCeti.SmoothTwoForm.IsUnitaryDarbouxChart`: a Darboux chart with a smooth unitary coframe.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.exists_forall_isUnitaryDarbouxChart`: uniform unitary
  Darboux charts centred at the points of a compact set.
* `TauCeti.SmoothTwoForm.IsUnitaryDarbouxChart.inner_coframe_mvfderiv`: the unitary coframe is an
  isometry for the compatible metric.
* `TauCeti.SmoothTwoForm.IsUnitaryDarbouxChart.riemannianJacobian_symm_eq_one`: Darboux
  coordinates have unit Jacobian.
* `TauCeti.SmoothTwoForm.IsUnitaryDarbouxChart.setLIntegral_inter_preimage`,
  `TauCeti.SmoothTwoForm.IsUnitaryDarbouxChart.riemannianVolume_inter_preimage` and
  `TauCeti.SmoothTwoForm.IsUnitaryDarbouxChart.withDensity_inter_preimage`: integrals and measures
  on `M` read in Darboux coordinates.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), Section 3.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Sections 2.5 and 3.2.
-/

public section

noncomputable section

open Bundle MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

namespace TauCeti

/-! ### Recentring and shrinking a chart -/

section Recentre

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {e : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞}

/-- The affine automorphism `x ↦ T (x - a)` as a partial diffeomorphism. -/
private def affineDiffeomorph (a : W) (T : W ≃L[ℝ] W) :
    PartialDiffeomorph 𝓘(ℝ, W) 𝓘(ℝ, W) W W ∞ where
  toPartialEquiv := ((Equiv.subRight a).trans T.toEquiv).toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (T.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffOn
  contMDiffOn_invFun := (T.symm.contDiff.add contDiff_const).contMDiff.contMDiffOn

variable (e) in
/-- The chart `y ↦ T (e y - a)`. -/
private def recentre (a : W) (T : W ≃L[ℝ] W) : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞ :=
  e.trans (affineDiffeomorph a T)

variable {a : W} {T : W ≃L[ℝ] W}

private theorem recentre_apply (y : M) : recentre e a T y = T (e y - a) := rfl

private theorem recentre_symm_apply (x : W) :
    (recentre e a T).symm x = e.symm (T.symm x + a) := rfl

private theorem recentre_source : (recentre e a T).source = e.source := by
  rw [recentre, PartialDiffeomorph.trans_source]
  exact inter_eq_left.2 fun _ _ ↦ mem_univ _

private theorem mem_recentre_target {x : W} :
    x ∈ (recentre e a T).target ↔ T.symm x + a ∈ e.target := by
  rw [recentre, PartialDiffeomorph.trans_target]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩

private theorem mvfderiv_recentre {y : M} (hy : y ∈ e.source) (v : TangentSpace I y) :
    mvfderiv I (recentre e a T) y v = T (mvfderiv I e y v) := by
  have h := mvfderiv_comp_apply_of_differentiableAt (φ := fun x ↦ T (x - a))
    (T.differentiableAt.comp _ (differentiableAt_id.sub_const a))
    (e.mdifferentiableAt (by simp) hy) v
  have hf : fderiv ℝ (fun x ↦ T (x - a)) (e y) = (T : W →L[ℝ] W) := by
    rw [fderiv_comp_sub (f := T)]
    exact T.fderiv
  rw [hf] at h
  exact h

variable (e) in
/-- The restriction of a chart to the points sent into an open set `s`. -/
private def shrink (s : Set W) (hs : IsOpen s) : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞ :=
  (e.symm.restrOpen s hs).symm

private theorem coe_shrink {s : Set W} {hs : IsOpen s} : ⇑(shrink e s hs) = e :=
  PartialDiffeomorph.coe_restrOpen_symm _ _

private theorem coe_shrink_symm {s : Set W} {hs : IsOpen s} : ⇑(shrink e s hs).symm = e.symm :=
  PartialDiffeomorph.coe_restrOpen _ _

private theorem mem_source_shrink {s : Set W} {hs : IsOpen s} {y : M} :
    y ∈ (shrink e s hs).source ↔ y ∈ e.source ∧ e y ∈ s := by
  change y ∈ (e.symm.restrOpen s hs).target ↔ _
  rw [PartialDiffeomorph.restrOpen_target]
  rfl

private theorem mem_target_shrink {s : Set W} {hs : IsOpen s} {x : W} :
    x ∈ (shrink e s hs).target ↔ x ∈ e.target ∧ x ∈ s := by
  change x ∈ (e.symm.restrOpen s hs).source ↔ _
  rw [PartialDiffeomorph.restrOpen_source]
  rfl

end Recentre

namespace SmoothTwoForm

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {J₀ : AlmostComplexStructure W} {e : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞}
  {S : W → W →L[ℝ] W}

/-- `J` as a continuous endomorphism. -/
local notation "op(" J ")" => LinearMap.toContinuousLinearMap (AlmostComplexStructure.toLinearMap J)

variable (form J J₀ e S) in
/-- The partial diffeomorphism `e` is a Darboux chart for `form`, pulling back the constant form
`⟪J₀ ·, ·⟫`, and `S` is a smooth field of linear maps over its target that is a **unitary coframe**:
each `S x` is a linear symplectomorphism of the constant form, and `S (e y) ∘ de_y` carries `J`
to `J₀`. -/
structure IsUnitaryDarbouxChart : Prop where
  /-- The chart pulls the constant form `⟪J₀ ·, ·⟫` back to `form`. -/
  eval₂_eq : ∀ y ∈ e.source, ∀ v w : TangentSpace I y,
    form.eval₂ y v w = ⟪J₀ (mvfderiv I e y v), mvfderiv I e y w⟫
  /-- The coframe is smooth. -/
  contDiffOn_coframe : ContDiffOn ℝ ∞ S e.target
  /-- The coframe is symplectic. -/
  inner_coframe : ∀ x ∈ e.target, ∀ u v, ⟪J₀ (S x u), S x v⟫ = ⟪J₀ u, v⟫
  /-- The coframe is surjective, so it is invertible since it preserves a nondegenerate form. -/
  surjective_coframe : ∀ x ∈ e.target, Function.Surjective (S x)
  /-- The coframe carries `J` to `J₀`. -/
  coframe_mvfderiv : ∀ y ∈ e.source, ∀ v : TangentSpace I y,
    S (e y) (mvfderiv I e y (J y v)) = J₀ (S (e y) (mvfderiv I e y v))

namespace IsUnitaryDarbouxChart

/-- The unitary coframe pulls the inner product of `W` back to the compatible metric
`form(·, J ·)`. -/
theorem inner_coframe_mvfderiv (h : IsUnitaryDarbouxChart form J J₀ e S)
    (hJ₀ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫) {y : M} (hy : y ∈ e.source) (v w : TangentSpace I y) :
    ⟪S (e y) (mvfderiv I e y v), S (e y) (mvfderiv I e y w)⟫ = form.eval₂ y v (J y w) := by
  rw [h.eval₂_eq y hy, ← h.inner_coframe _ (e.map_source hy), h.coframe_mvfderiv y hy, hJ₀]

variable [FiniteDimensional ℝ W]

/-- The unitary coframe has determinant one, since it is symplectic. -/
theorem det_coframe (h : IsUnitaryDarbouxChart form J J₀ e S)
    (hJ₀ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫) {x : W} (hx : x ∈ e.target) :
    LinearMap.det (S x : W →ₗ[ℝ] W) = 1 := by
  have hS (u v : W) : J₀.symplecticForm hJ₀ (S x u) (S x v) = J₀.symplecticForm hJ₀ u v := by
    rw [AlmostComplexStructure.symplecticForm_apply, AlmostComplexStructure.symplecticForm_apply,
      h.inner_coframe x hx]
  rw [← SymplecticForm.coe_equivOfMapEq (J₀.symplecticForm hJ₀) (S x : W →ₗ[ℝ] W) hS]
  exact (SymplecticForm.isSymplectomorphism_equivOfMapEq _ _ hS).det_eq_one

section Volume

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (hg : ∀ (x : M) (u w : TangentSpace I x), ⟪u, w⟫ = form.eval₂ x u (J x w))

include hg

/-- **Darboux coordinates have unit Jacobian** for the metric `g = form(·, J ·)`. -/
theorem riemannianJacobian_symm_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : IsUnitaryDarbouxChart form J J₀ e S) (hJ₀ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫)
    (b : OrthonormalBasis ι ℝ W) {x : W} (hx : x ∈ e.target) :
    riemannianJacobian (I := I) b.toBasis e.symm x = 1 := by
  have hy : e.symm x ∈ e.source := e.map_target hx
  have hxy : e (e.symm x) = x := e.right_inv hx
  have hd (v : W) : mvfderiv I e (e.symm x) (mfderiv 𝓘(ℝ, W) I e.symm x v) = v :=
    e.mfderiv_apply_mfderiv_symm_apply (by simp) hx v
  have hinner (u v : W) : ⟪mfderiv 𝓘(ℝ, W) I e.symm x u, mfderiv 𝓘(ℝ, W) I e.symm x v⟫ =
      ⟪S x u, S x v⟫ := by
    have h' := h.inner_coframe_mvfderiv hJ₀ hy (mfderiv 𝓘(ℝ, W) I e.symm x u)
      (mfderiv 𝓘(ℝ, W) I e.symm x v)
    rw [hd, hd, hxy] at h'
    exact (hg _ _ _).trans h'.symm
  have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, W) I e.symm x (b.toBasis i)) =
      Matrix.gram ℝ (fun i ↦ (S x : W →ₗ[ℝ] W) (b i)) := by
    ext i j
    rw [Matrix.gram_apply, Matrix.gram_apply, hinner, b.coe_toBasis]
    rfl
  have hdet := LinearMap.normDet_sq_eq_det_gram (S x : W →ₗ[ℝ] W) b
  rw [LinearMap.normDet_eq_norm_det, h.det_coframe hJ₀ hx] at hdet
  rw [riemannianJacobian_eq_sqrt_det_gram, hgram, ← hdet]
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [MeasurableSpace W] [BorelSpace W]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Integration in Darboux coordinates.** For the Riemannian volume of the metric
`g = form(·, J ·)`, the integral of `φ` over the part of the chart lying over a measurable set `t`
is the Lebesgue integral of `φ` read in the chart. The function `φ` need not be measurable. -/
theorem setLIntegral_inter_preimage (h : IsUnitaryDarbouxChart form J J₀ e S)
    (hJ₀ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫) {t : Set W} (ht : MeasurableSet t) (hte : t ⊆ e.target)
    (φ : M → ℝ≥0∞) :
    ∫⁻ y in e.source ∩ e ⁻¹' t, φ y ∂riemannianVolume I M = ∫⁻ x in t, φ (e.symm x) := by
  have himg : e.symm '' t = e.source ∩ e ⁻¹' t :=
    e.toPartialEquiv.symm_image_eq_source_inter_preimage hte
  rw [← himg, IsLocalDiffeomorphOn.setLIntegral_riemannianVolume_image
    (fun x ↦ e.symm.isLocalDiffeomorphAt 𝓘(ℝ, W) I ∞ (hte x.property)) (by simp) ht
    (e.symm.toPartialEquiv.injOn.mono hte) (stdOrthonormalBasis ℝ W).toBasis,
    (stdOrthonormalBasis ℝ W).addHaar_eq_volume]
  refine setLIntegral_congr_fun ht fun x hx ↦ ?_
  simp only [h.riemannianJacobian_symm_eq_one hg hJ₀ _ (hte hx), ENNReal.ofReal_one, one_mul]

/-- Darboux charts carry the Riemannian volume of `g = form(·, J ·)` to Lebesgue measure. -/
theorem riemannianVolume_inter_preimage (h : IsUnitaryDarbouxChart form J J₀ e S)
    (hJ₀ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫) {t : Set W} (ht : MeasurableSet t)
    (hte : t ⊆ e.target) : riemannianVolume I M (e.source ∩ e ⁻¹' t) = volume t := by
  simpa using h.setLIntegral_inter_preimage hg hJ₀ ht hte 1

/-- Darboux charts carry a measure `δ dvol_g`, for `g = form(·, J ·)`, to the Lebesgue measure
weighted by `δ` read in the chart. -/
theorem withDensity_inter_preimage (h : IsUnitaryDarbouxChart form J J₀ e S)
    (hJ₀ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫) {t : Set W} (ht : MeasurableSet t)
    (hte : t ⊆ e.target) (δ : M → ℝ≥0∞) :
    (riemannianVolume I M).withDensity δ (e.source ∩ e ⁻¹' t) =
      (volume.withDensity fun x ↦ δ (e.symm x)) t := by
  have hm : MeasurableSet (e.source ∩ e ⁻¹' t) := by
    rw [inter_comm]
    exact e.contMDiffOn_toFun.continuousOn.measurableSet_preimage_inter
      e.open_source.measurableSet ht
  rw [withDensity_apply _ hm, withDensity_apply _ ht, h.setLIntegral_inter_preimage hg hJ₀ ht hte]

end Volume

end IsUnitaryDarbouxChart

/-! ### The complex structure read in a Darboux chart -/

section ChartStructure

variable [FiniteDimensional ℝ W] [I.Boundaryless]

variable (form J e) in
/-- The chart `e` is a Darboux chart for `form`, and `K` is the smooth family of complex structures
in which `J` reads in `e`. -/
private structure ReadsAs (hJ₀ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫) (K : W → AlmostComplexStructure W) :
    Prop where
  eval₂_eq : ∀ y ∈ e.source, ∀ v w : TangentSpace I y,
    form.eval₂ y v w = ⟪J₀ (mvfderiv I e y v), mvfderiv I e y w⟫
  contDiffOn : ContDiffOn ℝ ∞ (fun x ↦ op(K x)) e.target
  compatible : ∀ x ∈ e.target, (J₀.symplecticForm hJ₀).Compatible (K x)
  mvfderiv_apply : ∀ y ∈ e.source, ∀ v : TangentSpace I y,
    mvfderiv I e y (J y v) = K (e y) (mvfderiv I e y v)

/-- In a Darboux chart a compatible smooth almost complex structure `J` reads as a smooth family
of complex structures compatible with the constant form. -/
private theorem Compatible.exists_readsAs (hJ : form.Compatible J)
    (hJ₀ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫)
    (he : ∀ y ∈ e.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = ⟪J₀ (mvfderiv I e y v), mvfderiv I e y w⟫) :
    ∃ K : W → AlmostComplexStructure W, ReadsAs form J e hJ₀ K := by
  classical
  set ψ := e.toOpenPartialHomeomorph
  set P := J.chartPushforward ψ
  let K (x : W) : AlmostComplexStructure W :=
    if h : ∀ v, P x (P x v) = -v then .ofContinuousLinearMap (P x) h else J₀
  have hψ {y : M} (hy : y ∈ e.source) : MDifferentiableAt I 𝓘(ℝ, W) ψ y :=
    e.mdifferentiableAt (by simp) hy
  have hψs {x : W} (hx : x ∈ e.target) : MDifferentiableAt 𝓘(ℝ, W) I ψ.symm x :=
    e.symm.mdifferentiableAt (by simp) hx
  have hP {x : W} (hx : x ∈ e.target) (v : W) : P x (P x v) = -v := by
    have h := (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply ψ hx
      (hψ (e.map_target hx)) (hψs hx) v
    rwa [J.toContMDiff_chartPushforward] at h
  have hK {x : W} (hx : x ∈ e.target) : op(K x) = P x := by
    ext v
    simp [K, hP hx]
  have hKe {y : M} (hy : y ∈ e.source) (v : TangentSpace I y) :
      mvfderiv I e y (J y v) = K (e y) (mvfderiv I e y v) := by
    have h := congr($((J.toContMDiff ⊤).mfderiv_comp_toEndomorphism ψ hy (hψ hy)
      (hψs (e.map_source hy))) v)
    simp only [J.toContMDiff_chartPushforward, ContinuousLinearMap.comp_apply,
      SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] at h
    have hKy : K (e y) (mvfderiv I e y v) = P (e y) (mvfderiv I e y v) :=
      congr($(hK (e.map_source hy)) (mvfderiv I e y v))
    rw [hKy, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      NormedSpace.fromTangentSpace_apply]
    exact h
  refine ⟨K, he, ?_, fun x hx ↦ ?_, fun y hy v ↦ hKe hy v⟩
  · refine (J.contDiffOn_chartPushforward (ψ := ψ) e.contMDiffOn_toFun
      e.contMDiffOn_invFun).congr fun x hx ↦ hK hx
  · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ e.source, e y = x :=
      ⟨e.symm x, e.map_target hx, e.right_inv hx⟩
    have hsurj := (e.bijective_mvfderiv (by simp) hy).surjective
    refine .of_tames ((SymplecticForm.invariant_iff _ _).2 fun a b ↦ ?_) fun a ha ↦ ?_
    · obtain ⟨v, rfl⟩ := hsurj a
      obtain ⟨w, rfl⟩ := hsurj b
      rw [← hKe hy, ← hKe hy, AlmostComplexStructure.symplecticForm_apply,
        AlmostComplexStructure.symplecticForm_apply, ← he y hy, ← he y hy]
      simpa only [IsNondegenerate.symplecticFormAt_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
        (hJ.compatibleAt y).invariant_apply v w
    · obtain ⟨v, rfl⟩ := hsurj a
      rw [← hKe hy, AlmostComplexStructure.symplecticForm_apply, ← he y hy]
      simpa only [IsNondegenerate.symplecticFormAt_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
        (hJ.compatibleAt y).tames v fun hv ↦ ha (by rw [hv, map_zero])

omit [I.Boundaryless] in
/-- Shrinking a chart to the points sent into an open set `s`. -/
private theorem ReadsAs.shrink {hJ₀ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫}
    {K : W → AlmostComplexStructure W} (h : ReadsAs form J e hJ₀ K) {s : Set W} (hs : IsOpen s) :
    ReadsAs form J (shrink e s hs) hJ₀ K where
  eval₂_eq y hy := by
    rw [coe_shrink]
    exact h.eval₂_eq y (mem_source_shrink.1 hy).1
  contDiffOn := h.contDiffOn.mono fun _ hx ↦ (mem_target_shrink.1 hx).1
  compatible x hx := h.compatible x (mem_target_shrink.1 hx).1
  mvfderiv_apply y hy := by
    rw [coe_shrink]
    exact h.mvfderiv_apply y (mem_source_shrink.1 hy).1

end ChartStructure

/-! ### Recentring a Darboux chart -/

section Recentre

variable {a : W} {T : W ≃L[ℝ] W} [FiniteDimensional ℝ W]

/-- **Recentring a Darboux chart.** Let the smooth family `K` be the complex structure read in a
Darboux chart. The inverse unitary frame `T` of `K a` is a linear symplectomorphism, and
`y ↦ T (e y - a)` is a Darboux chart in which the complex structure is standard at the origin. -/
private theorem isUnitaryDarbouxChart_recentre (hJ₀ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫)
    {K : W → AlmostComplexStructure W} (hK : ReadsAs form J e hJ₀ K) (ha : a ∈ e.target)
    (hT : T = (hK.compatible a ha).unitaryFrameEquiv.symm) :
    IsUnitaryDarbouxChart form J J₀ (recentre e a T) fun x ↦
      ((J₀.symplecticForm hJ₀).unitaryFrame
        ((K (T.symm x + a)).transport T.toLinearEquiv)).inverse := by
  have hg (v w : W) : J₀.symplecticForm hJ₀ v (J₀ w) = ⟪v, w⟫ := by
    rw [AlmostComplexStructure.symplecticForm_apply, hJ₀]
  have hc (x : W) (hx : x ∈ (recentre e a T).target) :
      (J₀.symplecticForm hJ₀).Compatible ((K (T.symm x + a)).transport T.toLinearEquiv) := by
    rw [hT]
    exact (hK.compatible a ha).transport_unitaryFrameEquiv_symm hg
      (hT ▸ hK.compatible _ (mem_recentre_target.1 hx))
  refine ⟨fun y hy v w ↦ ?_, .inverse_unitaryFrame ?_ hc, fun x hx u v ↦ ?_, fun x hx ↦ ?_,
    fun y hy v ↦ ?_⟩
  · rw [recentre_source] at hy
    have h := (hK.compatible a ha).apply_unitaryFrameEquiv_symm_unitaryFrameEquiv_symm hg
      (mvfderiv I e y v) (mvfderiv I e y w)
    rw [AlmostComplexStructure.symplecticForm_apply, AlmostComplexStructure.symplecticForm_apply,
      ← hT] at h
    rw [mvfderiv_recentre hy, mvfderiv_recentre hy, hK.eval₂_eq y hy, h]
  · have hK' (x : W) : op((K (T.symm x + a)).transport T.toLinearEquiv) =
        (T : W →L[ℝ] W) ∘L op(K (T.symm x + a)) ∘L (T.symm : W →L[ℝ] W) :=
      ContinuousLinearMap.ext fun v ↦ rfl
    simp only [hK']
    refine contDiffOn_const.clm_comp (ContDiffOn.clm_comp ?_ contDiffOn_const)
    exact hK.contDiffOn.comp (T.symm.contDiff.add contDiff_const).contDiffOn fun x hx ↦
      mem_recentre_target.1 hx
  · have h := (hc x hx).apply_unitaryFrameEquiv_symm_unitaryFrameEquiv_symm hg u v
    rwa [AlmostComplexStructure.symplecticForm_apply, AlmostComplexStructure.symplecticForm_apply,
      ← ContinuousLinearEquiv.coe_coe, ← (hc x hx).inverse_unitaryFrame] at h
  · rw [(hc x hx).inverse_unitaryFrame]
    exact (hc x hx).unitaryFrameEquiv.symm.surjective
  · have hx := (recentre e a T).map_source hy
    have h := (hc _ hx).unitaryFrameEquiv_symm_apply_apply hg (mvfderiv I (recentre e a T) y v)
    rw [← ContinuousLinearEquiv.coe_coe, ← (hc _ hx).inverse_unitaryFrame] at h
    rw [recentre_source] at hy
    have hy' : T.symm (recentre e a T y) + a = e y := by
      rw [recentre_apply, T.symm_apply_apply, sub_add_cancel]
    rw [← h, mvfderiv_recentre hy, mvfderiv_recentre hy, hK.mvfderiv_apply y hy,
      AlmostComplexStructure.transport_apply, hy']
    exact congrArg (fun w ↦ ((J₀.symplecticForm hJ₀).unitaryFrame
      ((K (e y)).transport T.toLinearEquiv)).inverse (T (K (e y) w)))
        (T.symm_apply_apply _).symm

end Recentre

/-! ### Uniform charts on compact sets -/

section Uniform

variable {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {e : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞}

variable (form J J₀) in
/-- There is a unitary Darboux chart centred at `z` with the bounds `R`, `ρ`, `L`, `Λ`. -/
private def HasChart (R ρ : ℝ) (L Λ : ℝ≥0) (z : M) : Prop :=
  ∃ (e : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞) (S : W → W →L[ℝ] W),
    IsUnitaryDarbouxChart form J J₀ e S ∧ z ∈ e.source ∧ e z = 0 ∧
    ball 0 R ⊆ e.target ∧ closedBall z ρ ⊆ e.source ∧
    LipschitzOnWith Λ e e.source ∧ LipschitzOnWith Λ e.symm e.target ∧
    ∀ x ∈ e.target, ‖S x - 1‖ ≤ L * ‖x‖

private theorem HasChart.mono {R R' ρ ρ' : ℝ} {L L' Λ Λ' : ℝ≥0} {z : M}
    (h : HasChart J₀ form J R ρ L Λ z) (hR : R' ≤ R) (hρ : ρ' ≤ ρ) (hL : L ≤ L') (hΛ : Λ ≤ Λ') :
    HasChart J₀ form J R' ρ' L' Λ' z := by
  obtain ⟨e, S, h, hz, hz0, hR₁, hρ₁, h₁, h₂, h₃⟩ := h
  exact ⟨e, S, h, hz, hz0, (ball_subset_ball hR).trans hR₁, (closedBall_subset_closedBall hρ).trans
    hρ₁, h₁.weaken hΛ, h₂.weaken hΛ, fun x hx ↦ (h₃ x hx).trans (by gcongr)⟩

variable [FiniteDimensional ℝ W]

/-- Recentring a single Darboux chart at `a = e z`, with the constants expressed through bounds on
the chart. -/
private theorem hasChart_of_ball_subset (hJ₀ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫)
    {K : W → AlmostComplexStructure W} (hK : ReadsAs form J e hJ₀ K)
    {B C C₁ C₂ : ℝ≥0} (hB0 : 0 < B) (hB : ∀ x ∈ e.target, ‖op(K x) - op(J₀)‖ + 1 ≤ B)
    (hC : LipschitzOnWith C (fun x ↦ op(K x)) e.target) (hC₁ : LipschitzOnWith C₁ e e.source)
    (hC₂ : LipschitzOnWith C₂ e.symm e.target) {z : M} (hz : z ∈ e.source) {r ρ : ℝ}
    (hr : ball (e z) r ⊆ e.target) (hρ : closedBall z ρ ⊆ e.source) :
    HasChart J₀ form J (r / B) ρ (B ^ 3 * C) (B * max C₁ C₂) z := by
  have ha := e.map_source hz
  have hg (v w : W) : J₀.symplecticForm hJ₀ v (J₀ w) = ⟪v, w⟫ := by
    rw [AlmostComplexStructure.symplecticForm_apply, hJ₀]
  have hc := hK.compatible _ ha
  obtain ⟨T, hT⟩ : ∃ T, T = hc.unitaryFrameEquiv.symm := ⟨_, rfl⟩
  have hSB := (hc.norm_unitaryFrameEquiv_symm_le hg).trans (hB _ ha)
  have hTB (v : W) : ‖T v‖ ≤ B * ‖v‖ := by
    rw [hT]
    exact ContinuousLinearMap.le_of_opNorm_le _ hSB v
  have hTs (v : W) : ‖T.symm v‖ ≤ B * ‖v‖ := by
    rw [hT, ContinuousLinearEquiv.symm_symm, hc.unitaryFrameEquiv_apply]
    exact ContinuousLinearMap.le_of_opNorm_le _ ((hc.norm_unitaryFrame_le hg).trans hSB) v
  refine ⟨recentre e (e z) T, _, isUnitaryDarbouxChart_recentre hJ₀ hK ha hT,
    by rwa [recentre_source], by rw [recentre_apply, sub_self, map_zero], fun x hx ↦ ?_,
    by rwa [recentre_source], ?_, ?_, fun x hx ↦ ?_⟩
  · refine mem_recentre_target.2 (hr ?_)
    rw [mem_ball_zero_iff, lt_div_iff₀ (by exact_mod_cast hB0), mul_comm] at hx
    rw [mem_ball_iff_norm, add_sub_cancel_right]
    exact (hTs x).trans_lt hx
  · refine LipschitzOnWith.of_dist_le_mul fun y hy w hw ↦ ?_
    rw [recentre_source] at hy hw
    rw [recentre_apply, recentre_apply, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right]
    refine (hTB _).trans ?_
    rw [← dist_eq_norm, NNReal.coe_mul, mul_assoc]
    gcongr
    exact (hC₁.dist_le_mul y hy w hw).trans (by gcongr; exact le_max_left _ _)
  · refine LipschitzOnWith.of_dist_le_mul fun x hx w hw ↦ ?_
    rw [recentre_symm_apply, recentre_symm_apply]
    refine (hC₂.dist_le_mul _ (mem_recentre_target.1 hx) _ (mem_recentre_target.1 hw)).trans ?_
    rw [dist_add_right, dist_eq_norm, ← map_sub, dist_eq_norm, NNReal.coe_mul, mul_comm (B : ℝ),
      mul_assoc]
    gcongr
    · exact le_max_right _ _
    · exact hTs _
  · have hx' := mem_recentre_target.1 hx
    subst hT
    rw [(hc.transport_unitaryFrameEquiv_symm hg (hK.compatible _ hx')).inverse_unitaryFrame]
    refine (hc.norm_unitaryFrameEquiv_symm_transport_sub_one_le hg (hK.compatible _ hx')).trans ?_
    have h := hC.dist_le_mul _ hx' _ ha
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_right] at h
    calc _ ≤ (B : ℝ) ^ 2 * (C * (B * ‖x‖)) := by
          gcongr
          exact h.trans (by gcongr; exact hTs x)
      _ = (B ^ 3 * C : ℝ≥0) * ‖x‖ := by push_cast; ring

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- Around every point there is a Darboux chart that is Lipschitz with its inverse and in which the
complex structure is bounded and Lipschitz. -/
private theorem IsSymplectic.exists_readsAs_lipschitzOnWith (hform : form.IsSymplectic)
    (hJ : form.Compatible J) (hJ₀ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫)
    (hW : Module.finrank ℝ W = Module.finrank ℝ E) (p : M) :
    ∃ (e : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞) (K : W → AlmostComplexStructure W)
      (B C C₁ C₂ : ℝ≥0), ReadsAs form J e hJ₀ K ∧ p ∈ e.source ∧ 0 < B ∧
        (∀ x ∈ e.target, ‖op(K x) - op(J₀)‖ + 1 ≤ B) ∧
        LipschitzOnWith C (fun x ↦ op(K x)) e.target ∧ LipschitzOnWith C₁ e e.source ∧
        LipschitzOnWith C₂ e.symm e.target := by
  obtain ⟨e, hp, -, he⟩ :=
    hform.exists_darbouxChart_of_symplecticForm_of_finrank_eq hW (J₀.symplecticForm hJ₀) p
  simp only [AlmostComplexStructure.symplecticForm_apply] at he
  obtain ⟨K, hK⟩ := hJ.exists_readsAs hJ₀ he
  have hpt := e.open_target.mem_nhds (e.map_source hp)
  have hinv := e.contMDiffOn_invFun.contMDiffAt hpt
  have hKp := hK.contDiffOn.contDiffAt hpt
  obtain ⟨C, t, ht, hC⟩ := (hKp.of_le (by simp)).exists_lipschitzOnWith
  have : IsContinuousRiemannianBundle W (fun x : W ↦ TangentSpace 𝓘(ℝ, W) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, W)) (n := ∞)
  obtain ⟨C₁, t₁, ht₁, hC₁⟩ := ((e.contMDiffOn_toFun.contMDiffAt
    (e.open_source.mem_nhds hp)).of_le (by simp)).exists_lipschitzOnWith
  obtain ⟨r₂, hr₂, C₂, hC₂⟩ := IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt
    (hinv.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
  set B : ℝ≥0 := ‖op(K (e p)) - op(J₀)‖₊ + 2
  have hB : ∀ᶠ x in 𝓝 (e p), ‖op(K x) - op(J₀)‖ + 1 < B :=
    ((hKp.continuousAt.sub_const _).norm.add_const _).eventually_lt_const (by
      simp only [B, NNReal.coe_add, coe_nnNorm, NNReal.coe_ofNat]
      linarith)
  have ht₁' : ∀ᶠ x in 𝓝 (e p), e.symm x ∈ t₁ :=
    hinv.continuousAt.eventually_mem (by rwa [show e.invFun (e p) = p from e.left_inv hp])
  -- Shrink the chart to a neighbourhood of `p` on which all four bounds hold.
  obtain ⟨s, hs, hso, hps⟩ := _root_.eventually_nhds_iff.1
    (((Filter.eventually_mem_set.2 ht).and ht₁').and
      (hB.and (Filter.eventually_mem_set.2 (ball_mem_nhds _ hr₂))))
  refine ⟨shrink e s hso, K, B, C, C₁, C₂, hK.shrink hso,
    mem_source_shrink.2 ⟨hp, hps⟩, by positivity,
    fun x hx ↦ (hs x (mem_target_shrink.1 hx).2).2.1.le,
    hC.mono fun x hx ↦ (hs x (mem_target_shrink.1 hx).2).1.1, ?_, ?_⟩
  swap
  · rw [coe_shrink_symm]
    exact hC₂.mono fun x hx ↦ (hs x (mem_target_shrink.1 hx).2).2.2
  rw [coe_shrink]
  refine hC₁.mono fun y hy ↦ ?_
  obtain ⟨hy, hys⟩ := mem_source_shrink.1 hy
  have h := (hs _ hys).1.2
  rwa [show e.symm (e y) = y from e.left_inv hy] at h

/-- Near every point there are unitary Darboux charts centred at all nearby points, with common
constants. -/
private theorem IsSymplectic.exists_eventually_hasChart (hform : form.IsSymplectic)
    (hJ : form.Compatible J) (hJ₀ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫)
    (hW : Module.finrank ℝ W = Module.finrank ℝ E) (p : M) :
    ∃ R > 0, ∃ ρ > 0, ∃ L Λ : ℝ≥0, ∀ᶠ z in 𝓝 p, HasChart J₀ form J R ρ L Λ z := by
  obtain ⟨e, K, B, C, C₁, C₂, hK, hp, hB0, hB, hC, hC₁, hC₂⟩ :=
    hform.exists_readsAs_lipschitzOnWith hJ hJ₀ hW p
  have hps := e.open_source.mem_nhds hp
  have hcont : ContinuousAt e p := (e.contMDiffOn_toFun.contMDiffAt hps).continuousAt
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hp))
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 hps
  refine ⟨r / 2 / B, by positivity, ρ / 2, by positivity, B ^ 3 * C, B * max C₁ C₂, ?_⟩
  filter_upwards [hps, ball_mem_nhds p (half_pos hρ),
    hcont.preimage_mem_nhds (ball_mem_nhds _ (half_pos hr))] with z hz hzp hzr
  refine hasChart_of_ball_subset hJ₀ hK hB0 hB hC hC₁ hC₂ hz ((ball_subset ?_).trans hrt)
    fun y hy ↦ hρs ?_
  · have h : dist (e z) (e p) < r / 2 := hzr
    linarith
  · have h₁ := mem_closedBall.1 hy
    have h₂ := mem_ball.1 hzp
    exact mem_ball.2 ((dist_triangle _ z _).trans_lt (by linarith))

/-- **Uniform unitary Darboux charts.** Let `J` be a smooth almost complex structure compatible
with a symplectic form on a boundaryless manifold `M`, let `M` carry the distance of any
continuous Riemannian metric, and let `J₀` be an orthogonal complex structure on an inner product
space `W` of the dimension of `M`. For every compact set `K` there are radii `R, ρ > 0` and
constants `L, Λ` such that every `z ∈ K` is the centre of a Darboux chart `e` with a unitary
coframe `S` satisfying

* the target of `e` contains `ball 0 R` and its source contains `closedBall z ρ`,
* `e` and `e.symm` are `Λ`-Lipschitz,
* `‖S x - 1‖ ≤ L ‖x‖`. -/
theorem IsSymplectic.exists_forall_isUnitaryDarbouxChart (hform : form.IsSymplectic)
    (hJ : form.Compatible J) (hJ₀ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫)
    (hW : Module.finrank ℝ W = Module.finrank ℝ E) {K : Set M} (hK : IsCompact K) :
    ∃ R > 0, ∃ ρ > 0, ∃ L Λ : ℝ≥0, ∀ z ∈ K,
      ∃ (e : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞) (S : W → W →L[ℝ] W),
        IsUnitaryDarbouxChart form J J₀ e S ∧ z ∈ e.source ∧ e z = 0 ∧
        ball 0 R ⊆ e.target ∧ closedBall z ρ ⊆ e.source ∧
        LipschitzOnWith Λ e e.source ∧ LipschitzOnWith Λ e.symm e.target ∧
        ∀ x ∈ e.target, ‖S x - 1‖ ≤ L * ‖x‖ := by
  refine hK.induction_on (p := fun s ↦ ∃ R > 0, ∃ ρ > 0, ∃ L Λ : ℝ≥0, ∀ z ∈ s,
    HasChart J₀ form J R ρ L Λ z) ⟨1, one_pos, 1, one_pos, 0, 0, by simp⟩ ?_ ?_ fun p _ ↦ ?_
  · rintro s t hst ⟨R, hR, ρ, hρ, L, Λ, h⟩
    exact ⟨R, hR, ρ, hρ, L, Λ, fun z hz ↦ h z (hst hz)⟩
  · rintro s t ⟨R, hR, ρ, hρ, L, Λ, h⟩ ⟨R', hR', ρ', hρ', L', Λ', h'⟩
    refine ⟨min R R', lt_min hR hR', min ρ ρ', lt_min hρ hρ', max L L', max Λ Λ', ?_⟩
    rintro z (hz | hz)
    · exact (h z hz).mono (min_le_left _ _) (min_le_left _ _) (le_max_left _ _) (le_max_left _ _)
    · exact (h' z hz).mono (min_le_right _ _) (min_le_right _ _) (le_max_right _ _)
        (le_max_right _ _)
  · obtain ⟨R, hR, ρ, hρ, L, Λ, h⟩ := hform.exists_eventually_hasChart hJ hJ₀ hW p
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, R, hR, ρ, hρ, L, Λ, fun z hz ↦ hz⟩

end Uniform

end SmoothTwoForm

end TauCeti
