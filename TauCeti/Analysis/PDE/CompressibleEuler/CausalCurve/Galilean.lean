/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Affine.Galilean
public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence
import TauCeti.Analysis.Convex.Measure
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Galilean covariance of causal curves and domains of dependence

A Galilean transformation `φ (t, x) = (t + a₀, R x + t w + a')` of the spacetime `ℝ × E`, with `R` a
linear isometry of space, `w` a boost velocity and `(a₀, a')` a translation, carries the causal
curves of a cone field `(c, v)` on `D` to the causal curves of the field `(c, R v + w) ∘ φ⁻¹` on
`φ(D)`. This is the action of `φ` on the acoustical field of a solution of the compressible Euler
equations. A boost changes the field, so its action is not an isometry of one field.

## Main definitions

* `TauCeti.CompressibleEuler.galileanCurve`: the space component of the image under `φ` of the graph
  of a curve.

## Main results

* `TauCeti.CompressibleEuler.isCausalCurve_galilean_iff` and
  `TauCeti.CompressibleEuler.isPastCausalCurve_galilean_iff`: covariance of causal curves.
* `TauCeti.CompressibleEuler.isPastInextendible_galilean_iff`: covariance of past-inextendibility.
* `TauCeti.CompressibleEuler.futureDomainOfDependence_galilean`: the domain of dependence of `φ(S)`
  in `φ(D)` for the transformed field is the image under `φ` of the domain of dependence of `S` in
  `D`.
* `TauCeti.CompressibleEuler.add_mem_futureDomainOfDependence_iff`: domains of dependence of
  periodic cone fields are periodic.

## References

* Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*, Surveys of
  Modern Mathematics 9, 2014 (arXiv:1212.2867).
-/

public section

open Set Filter Topology MeasureTheory

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D S : Set (ℝ × E)} {p : ℝ × E} {J : Set ℝ} {x : ℝ → E}

/-! ### Curves -/

/-- The Galilean transform of a curve `x`: the image of the graph of `x` under
`(t, x) ↦ (t + a₀, R x + t w + a')` is the graph of this curve. -/
def galileanCurve (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) (x : ℝ → E) : ℝ → E :=
  fun s ↦ R (x (s - a.1)) + (s - a.1) • w + a.2

/-- The value of the Galilean transform of a curve. -/
theorem galileanCurve_apply (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) (x : ℝ → E) (s : ℝ) :
    galileanCurve R w a x s = R (x (s - a.1)) + (s - a.1) • w + a.2 := (rfl)

/-- The value of the Galilean transform of a curve at a transformed time. -/
@[simp]
theorem galileanCurve_add (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) (x : ℝ → E) (t : ℝ) :
    galileanCurve R w a x (t + a.1) = R (x t) + t • w + a.2 := by
  simp [galileanCurve_apply]

/-- The points of the transformed curve are the images of the points of the curve. -/
theorem galileanEquiv_mk_apply (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) (x : ℝ → E) (s : ℝ) :
    galileanEquiv R w a (s - a.1, x (s - a.1)) = (s, galileanCurve R w a x s) := by
  simp [galileanCurve_apply]

/-- The transform by the inverse Galilean transformation is inverse to the transform. -/
theorem galileanCurve_symm_galileanCurve (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) (x : ℝ → E) :
    galileanCurve R.symm (-R.symm w) (-a.1, a.1 • R.symm w - R.symm a.2)
      (galileanCurve R w a x) = x := by
  ext t
  simp only [galileanCurve_apply, sub_neg_eq_add, add_sub_cancel_right, map_add, map_smul,
    LinearIsometryEquiv.symm_apply_apply]
  module

/-- The Galilean transform is injective on curves, over corresponding sets of times. -/
theorem eqOn_galileanCurve_iff (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) {x y : ℝ → E} :
    EqOn (galileanCurve R w a x) (galileanCurve R w a y) ((· - a.1) ⁻¹' J) ↔ EqOn x y J := by
  refine ⟨fun h t ht ↦ ?_, fun h s hs ↦ by simp only [galileanCurve_apply, h hs]⟩
  simpa using h (show t + a.1 ∈ (· - a.1) ⁻¹' J by simpa using ht)

/-- Every curve is the Galilean transform of a curve. -/
theorem galileanCurve_surjective (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) :
    Function.Surjective (galileanCurve R w a) := fun y ↦
  ⟨fun t ↦ R.symm (y (t + a.1) - t • w - a.2), funext fun s ↦ by
    simp only [galileanCurve_apply, sub_add_cancel, LinearIsometryEquiv.apply_symm_apply]
    abel⟩

/-! ### Causal curves -/

/-- The Galilean transform of a causal curve is a causal curve of the transformed field. -/
theorem IsCausalCurve.galilean (hx : IsCausalCurve κ D J x) (R : E ≃ₗᵢ[ℝ] E) (w : E)
    (a : ℝ × E) : IsCausalCurve (fun q ↦ ((κ ((galileanEquiv R w a).symm q)).1,
      R (κ ((galileanEquiv R w a).symm q)).2 + w)) (galileanEquiv R w a '' D)
        ((· - a.1) ⁻¹' J) (galileanCurve R w a x) := by
  have hJ : ((· - a.1) ⁻¹' J).OrdConnected :=
    hx.ordConnected.preimage_mono fun s t hst ↦ sub_le_sub_right hst _
  refine ⟨hJ, fun s hs ↦ ⟨_, hx.mem _ hs, galileanEquiv_mk_apply R w a x s⟩, ?_, ?_⟩
  · have hshift : LipschitzWith 1 fun s : ℝ ↦ s - a.1 := by
      simpa using LipschitzWith.id.sub (LipschitzWith.const (X := ℝ) a.1)
    have hcomp : LocallyLipschitzOn ((· - a.1) ⁻¹' J) (x ∘ fun s ↦ s - a.1) :=
      hx.locallyLipschitzOn.comp hshift.locallyLipschitz.locallyLipschitzOn fun _ hs ↦ hs
    have hmotion : LipschitzWith ‖w‖₊ fun s : ℝ ↦ (s - a.1) • w := LipschitzWith.of_dist_le_mul
      fun s t ↦ by
        rw [dist_eq_norm, ← sub_smul, norm_smul, mul_comm, sub_sub_sub_cancel_right, coe_nnNorm,
          Real.dist_eq, Real.norm_eq_abs]
    intro s hs
    obtain ⟨K, t, ht, hK⟩ := hcomp hs
    exact ⟨_, t, ht, ((R.isometry.lipschitzWith.comp_lipschitzOnWith hK).add
      hmotion.lipschitzOnWith).add (LipschitzWith.const a.2).lipschitzOnWith⟩
  · filter_upwards [(measurePreserving_sub_right volume a.1).quasiMeasurePreserving.ae
      hx.ae_norm_sub_le, hJ.convex.ae_mem_interior] with s hs hint hsJ
    obtain ⟨hd, hw⟩ := hs hsJ
    have hy : HasDerivWithinAt (galileanCurve R w a x) (R (derivWithin x J (s - a.1)) + w)
        ((· - a.1) ⁻¹' J) s := by
      have h₁ := hd.hasDerivWithinAt.scomp s ((hasDerivAt_id s).sub_const a.1).hasDerivWithinAt
        (mapsTo_preimage _ _)
      have h₂ := R.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivWithinAt s h₁
      have h₃ := (((hasDerivAt_id s).sub_const a.1).smul_const w).hasDerivWithinAt
        (s := (· - a.1) ⁻¹' J)
      exact ((h₂.add h₃).add_const a.2).congr_deriv (by simp)
    refine ⟨hy.differentiableWithinAt, ?_⟩
    rw [hy.derivWithin (uniqueDiffWithinAt_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hint hsJ))),
      ← galileanEquiv_mk_apply, ContinuousAffineEquiv.symm_apply_apply, add_sub_add_right_eq_sub,
      ← map_sub, R.norm_map]
    exact hw

/-- **Galilean covariance of causal curves.** A curve is causal in `D` for the field `(c, v)`
exactly when its image under `φ (t, x) = (t + a₀, R x + t w + a')` is causal in `φ(D)` for the field
`(c, R v + w) ∘ φ⁻¹`. -/
theorem isCausalCurve_galilean_iff (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) :
    IsCausalCurve (fun q ↦ ((κ ((galileanEquiv R w a).symm q)).1,
      R (κ ((galileanEquiv R w a).symm q)).2 + w)) (galileanEquiv R w a '' D)
        ((· - a.1) ⁻¹' J) (galileanCurve R w a x) ↔ IsCausalCurve κ D J x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.galilean R w a⟩
  have h' := h.galilean R.symm (-R.symm w) (-a.1, a.1 • R.symm w - R.symm a.2)
  rw [← galileanEquiv_symm, galileanCurve_symm_galileanCurve] at h'
  simpa [-galileanEquiv_apply, -galileanEquiv_symm_apply, preimage_preimage] using h'

/-- **Galilean covariance of past causal curves.** -/
theorem isPastCausalCurve_galilean_iff (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) :
    IsPastCausalCurve (fun q ↦ ((κ ((galileanEquiv R w a).symm q)).1,
      R (κ ((galileanEquiv R w a).symm q)).2 + w)) (galileanEquiv R w a '' D)
        (galileanEquiv R w a p) ((· - a.1) ⁻¹' J) (galileanCurve R w a x) ↔
      IsPastCausalCurve κ D p J x := by
  have hgreat : IsGreatest ((· - a.1) ⁻¹' J) (galileanEquiv R w a p).1 ↔ IsGreatest J p.1 := by
    simp only [IsGreatest, upperBounds, mem_preimage, galileanEquiv_apply, add_sub_cancel_right,
      mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨fun h t ht ↦ ?_, fun h s hs ↦ by linarith [h hs]⟩
    linarith [h (show t + a.1 - a.1 ∈ J by simpa using ht)]
  have hend : galileanCurve R w a x (galileanEquiv R w a p).1 = (galileanEquiv R w a p).2 ↔
      x p.1 = p.2 := by simp
  exact ⟨fun h ↦ ⟨(isCausalCurve_galilean_iff R w a).1 h.toIsCausalCurve, hgreat.1 h.isGreatest,
    hend.1 h.apply_fst⟩, fun h ↦ ⟨(isCausalCurve_galilean_iff R w a).2 h.toIsCausalCurve,
    hgreat.2 h.isGreatest, hend.2 h.apply_fst⟩⟩

/-- **Galilean covariance of past-inextendibility.** -/
theorem isPastInextendible_galilean_iff (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) :
    IsPastInextendible (fun q ↦ ((κ ((galileanEquiv R w a).symm q)).1,
      R (κ ((galileanEquiv R w a).symm q)).2 + w)) (galileanEquiv R w a '' D)
        (galileanEquiv R w a p) ((· - a.1) ⁻¹' J) (galileanCurve R w a x) ↔
      IsPastInextendible κ D p J x := by
  have hsurj : Function.Surjective fun s : ℝ ↦ s - a.1 := (Equiv.subRight a.1).surjective
  have hsets : Function.Surjective (preimage fun s : ℝ ↦ s - a.1) :=
    (Equiv.subRight a.1).injective.preimage_surjective
  rw [isPastInextendible_iff, isPastInextendible_iff, hsets.forall]
  refine forall_congr' fun J' ↦ (galileanCurve_surjective R w a).forall.trans
    (forall_congr' fun y ↦ ?_)
  simp only [isPastCausalCurve_galilean_iff,
    hsurj.preimage_subset_preimage_iff, eqOn_galileanCurve_iff, hsurj.preimage_injective.eq_iff]

/-! ### Domains of dependence -/

/-- **Galilean covariance of domains of dependence.** For the Galilean transformation
`φ (t, x) = (t + a₀, R x + t w + a')`, the domain of dependence of `φ(S)` in `φ(D)` for the field
`(c, R v + w) ∘ φ⁻¹` is the image of the domain of dependence of `S` in `D` for the field
`(c, v)`. -/
theorem futureDomainOfDependence_galilean (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) :
    futureDomainOfDependence (fun q ↦ ((κ ((galileanEquiv R w a).symm q)).1,
      R (κ ((galileanEquiv R w a).symm q)).2 + w)) (galileanEquiv R w a '' D)
        (galileanEquiv R w a '' S) = galileanEquiv R w a '' futureDomainOfDependence κ D S := by
  have hsurj : Function.Surjective fun s : ℝ ↦ s - a.1 := (Equiv.subRight a.1).surjective
  have hsets : Function.Surjective (preimage fun s : ℝ ↦ s - a.1) :=
    (Equiv.subRight a.1).injective.preimage_surjective
  have hmeets (J : Set ℝ) (x : ℝ → E) :
      (∃ s ∈ (· - a.1) ⁻¹' J, (s, galileanCurve R w a x s) ∈ galileanEquiv R w a '' S) ↔
        ∃ t ∈ J, (t, x t) ∈ S := by
    simp only [← galileanEquiv_mk_apply, (galileanEquiv R w a).injective.mem_set_image]
    exact (hsurj.exists (p := fun t ↦ t ∈ J ∧ (t, x t) ∈ S)).symm
  ext q
  obtain ⟨p, rfl⟩ := (galileanEquiv R w a).surjective q
  rw [(galileanEquiv R w a).injective.mem_set_image]
  rw [mem_futureDomainOfDependence, mem_futureDomainOfDependence,
    (galileanEquiv R w a).injective.mem_set_image, hsets.forall]
  refine and_congr_right fun _ ↦ forall_congr' fun J ↦
    (galileanCurve_surjective R w a).forall.trans (forall_congr' fun x ↦ ?_)
  rw [isPastCausalCurve_galilean_iff, isPastInextendible_galilean_iff, hmeets]

/-- **Domains of dependence of periodic cone fields.** If the sets `D` and `S` are invariant under
the translation by `b`, for example by an element of a period lattice, and the cone field is
invariant under it on `D`, then the domain of dependence of `S` in `D` is invariant under it. The
values of the field outside `D` do not matter. -/
theorem add_mem_futureDomainOfDependence_iff {b q : ℝ × E} (hκ : ∀ q ∈ D, κ (q + b) = κ q)
    (hD : ∀ q, q + b ∈ D ↔ q ∈ D) (hS : ∀ q, q + b ∈ S ↔ q ∈ S) :
    q + b ∈ futureDomainOfDependence κ D S ↔ q ∈ futureDomainOfDependence κ D S := by
  have h := futureDomainOfDependence_comp_smul_add (κ := κ) (D := D) (S := S) one_pos b
  simp only [one_smul] at h
  rw [show (· + b) ⁻¹' D = D from ext hD, show (· + b) ⁻¹' S = S from ext hS] at h
  -- The translated field and `κ` agree on `D`, so they have the same past causal curves in `D`.
  have hcurve (p : ℝ × E) (J : Set ℝ) (x : ℝ → E) :
      IsPastCausalCurve (fun q ↦ κ (q + b)) D p J x ↔ IsPastCausalCurve κ D p J x := by
    constructor <;> refine fun hx ↦ ⟨⟨hx.ordConnected, hx.mem, hx.locallyLipschitzOn, ?_⟩,
      hx.isGreatest, hx.apply_fst⟩ <;>
    · filter_upwards [hx.ae_norm_sub_le] with t ht htJ
      simpa only [hκ _ (hx.mem t htJ)] using ht htJ
  rw [← mem_preimage (f := (· + b)), ← h]
  simp only [mem_futureDomainOfDependence, isPastInextendible_iff, hcurve]

end TauCeti.CompressibleEuler
