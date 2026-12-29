/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.Lorentzian.Restriction
public import TauCeti.Geometry.Manifold.Lorentzian.TimeOrientation
public import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Pullback

/-!
# Pulling back Lorentzian metrics and time orientations

Let `g` and `g'` be Lorentzian metrics on `M` and `N`, of any classes `C^k`, continuous metrics
included, and let `f : M → N` be a `C¹` map whose differential is invertible at every point and
pulls `g'` back to `g`:

`g'_{f x}(df_x v, df_x w) = g_x(v, w)`.

A smooth local isometry `ContMDiffNondegenerateMetric.IsLocalIsometry` between smooth Lorentzian
metrics is such a map, and so is the inclusion of an open submanifold with the restricted metric.
If `f` is of class `C^(k+1)` with invertible differentials and `g'` is of class `C^k`, then the
pullback `TauCeti.Manifold.LorentzianMetric.pullback` of `g'` is such a metric `g`.
A timelike vector field `T` of `g'` then pulls back to the timelike vector field
`x ↦ (df_x)⁻¹ (T (f x))` of `g`, which is continuous because the inverse of the differential of a
`C¹` map depends continuously on the point. Equivalent fields have equivalent pullbacks, so every
time orientation `τ'` of `g'` pulls back to a time orientation of `g`. It is the only time
orientation for which the differential of `f` maps future-directed timelike vectors to
future-directed timelike vectors, and a vector is future-directed causal (resp. timelike) for it
exactly when its image under the differential is so for `τ'`. Pulling back commutes with
reversal of the time orientation and is functorial.

A time orientation of `M` restricts to an open submanifold `U`, with the restricted metric
`TauCeti.Manifold.LorentzianMetric.restrictOpenTangentSpace`, by pulling back along the inclusion.
On a preconnected manifold, pulling back along a map from a nonempty manifold, and in particular
restriction to a nonempty open set, loses no information.

## Main definitions

* `TauCeti.Manifold.LorentzianMetric.pullback`: the pullback of a Lorentzian metric.
* `TauCeti.Manifold.LorentzianMetric.TimelikeVectorField.pullback`: the pullback of a timelike
  vector field.
* `TauCeti.Manifold.LorentzianMetric.TimelikeVectorField.restrict`: the restriction of a timelike
  vector field to an open submanifold.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.pullback`: the pullback of a time orientation.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.restrict`: the restriction of a time
  orientation to an open submanifold.

## Main results

* `TauCeti.Manifold.LorentzianMetric.pullback_id` and
  `TauCeti.Manifold.LorentzianMetric.pullback_comp`: pulling back Lorentzian metrics is functorial.
* `TauCeti.Manifold.LorentzianMetric.isTimelike_pullback_iff` and
  `TauCeti.Manifold.LorentzianMetric.isCausal_pullback_iff`: a tangent vector is timelike (resp.
  causal) for the pullback metric exactly when its image under the differential is.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureCausal_pullback_iff` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureTimelike_pullback_iff`: the
  future-directed vectors of the pullback are those whose image under the differential is
  future-directed.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.eq_pullback_iff`: the pullback is the only
  time orientation whose future timelike vectors the differential maps to future timelike vectors.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.pullback_neg`,
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.pullback_id` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.pullback_comp`: reversal and functoriality.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.pullback_injective` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.pullback_injective_of_preconnectedSpace`:
  pulling back along a surjective map, or into a preconnected manifold from a nonempty one, is
  injective.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureCausal_restrict_iff`,
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.eq_restrict_iff`,
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.restrict_neg` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.restrict_injective`: restriction to open
  submanifolds.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 5, the section on
  timecones and time orientations.
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), §1.7.
* `TauCeti.Geometry.Manifold.Orientation.Pullback`: the pullback of orientations along `C¹` maps
  with invertible differential, whose interface this file follows.
-/

public section

noncomputable section

open Bundle Set TopologicalSpace VectorField
open scoped ContDiff Manifold

namespace TauCeti.Manifold.LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}

/-! ### Pullback of Lorentzian metrics -/

section Metric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {f : M → N}

/-- The pullback of a Lorentzian metric `g` of class `C^k` along a map `f` of class `C^(k+1)` with
invertible differentials: the Lorentzian metric pairing `v` and `w` as `g` pairs `df_x v` and
`df_x w`. -/
def pullback (g : LorentzianMetric J N k) (hf : ContMDiff I J (k + 1) f)
    (hdf : ∀ x, (mfderiv I J f x).IsInvertible) : LorentzianMetric I M k :=
  ⟨g.val.pullback hf hdf, (ContMDiffNondegenerateMetric.isLorentzian_iff_signature _).mpr
    fun x ↦ by
      rw [ContMDiffNondegenerateMetric.signature_pullback]
      exact (g.val.isLorentzian_iff_signature.mp g.property) (f x)⟩

variable (g : LorentzianMetric J N k) (hf : ContMDiff I J (k + 1) f)
  (hdf : ∀ x, (mfderiv I J f x).IsInvertible)

/-- The nondegenerate metric underlying the pullback of a Lorentzian metric is the pullback of the
underlying nondegenerate metric. -/
@[simp]
theorem val_pullback : (g.pullback hf hdf).val = g.val.pullback hf hdf :=
  (rfl)

/-- The pullback metric pairs two tangent vectors as `g` pairs their images under the
differential. -/
@[simp]
theorem pullback_apply (x : M) (v w : TangentSpace I x) :
    g.pullback hf hdf x v w = g (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  rw [← val_apply, val_pullback, ContMDiffNondegenerateMetric.pullback_apply, val_apply]

/-- A tangent vector is timelike for the pullback metric exactly when its image under the
differential is timelike. -/
@[simp]
theorem isTimelike_pullback_iff {x : M} {v : TangentSpace I x} :
    (g.pullback hf hdf x).toBilinForm.IsTimelike v ↔
      (g (f x)).toBilinForm.IsTimelike (mfderiv I J f x v) := by
  simp only [LinearMap.BilinForm.isTimelike_iff, ContinuousLinearMap.toBilinForm_apply,
    pullback_apply]

/-- A tangent vector is causal for the pullback metric exactly when its image under the
differential is causal. -/
@[simp]
theorem isCausal_pullback_iff {x : M} {v : TangentSpace I x} :
    (g.pullback hf hdf x).toBilinForm.IsCausal v ↔
      (g (f x)).toBilinForm.IsCausal (mfderiv I J f x v) := by
  simp only [LinearMap.BilinForm.isCausal_iff, ContinuousLinearMap.toBilinForm_apply,
    pullback_apply, ne_eq, map_eq_zero_iff _ (hdf x).injective]

/-- Pulling back along the identity does nothing. -/
@[simp]
theorem pullback_id (g : LorentzianMetric I M k) (hf : ContMDiff I I (k + 1) (id : M → M))
    (hdf : ∀ x, (mfderiv I I (id : M → M) x).IsInvertible) : g.pullback hf hdf = g :=
  Subtype.ext (by rw [val_pullback, ContMDiffNondegenerateMetric.pullback_id])

/-- Pulling back along a composite is pulling back successively. -/
theorem pullback_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
    (g : LorentzianMetric K P k) {f' : N → P} (hf' : ContMDiff J K (k + 1) f')
    (hdf' : ∀ y, (mfderiv J K f' y).IsInvertible) :
    (g.pullback hf' hdf').pullback hf hdf =
      g.pullback (hf'.comp hf) fun x ↦ isInvertible_mfderiv_comp (hdf' (f x)) (hdf x) :=
  Subtype.ext (by simp only [val_pullback, ContMDiffNondegenerateMetric.pullback_comp])

end Metric

variable [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {k' : ℕ∞ω}
  {g : LorentzianMetric I M k} {g' : LorentzianMetric J N k'} {f : M → N}

/-! ### Pullback of timelike vector fields -/

namespace TimelikeVectorField

/-- The pullback `x ↦ (df_x)⁻¹ (T (f x))` of a timelike vector field `T` of `g'` along a `C¹` map
`f` whose differential is invertible everywhere and pulls `g'` back to `g`. -/
def pullback (T : g'.TimelikeVectorField) (hf : ContMDiff I J 1 f)
    (hdf : ∀ x, (mfderiv I J f x).IsInvertible)
    (hfg : ∀ x v w, g' (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g x v w) :
    g.TimelikeVectorField where
  toFun := mpullback I J f T
  continuous_toFun :=
    contMDiff_zero_iff.mp <| ContMDiff.mpullback_vectorField
      (contMDiff_zero_iff.mpr T.continuous) hf hdf (by simp)
  isTimelike_toFun x := by
    rw [LinearMap.BilinForm.isTimelike_iff, ContinuousLinearMap.toBilinForm_apply, ← hfg,
      mpullback_apply, (hdf x).self_apply_inverse]
    exact T.apply_self_neg (f x)

variable (T : g'.TimelikeVectorField) (hf : ContMDiff I J 1 f)
  (hdf : ∀ x, (mfderiv I J f x).IsInvertible)
  (hfg : ∀ x v w, g' (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g x v w)

/-- The pullback of `T` at `x` is the vector field pullback `(df_x)⁻¹ (T (f x))`. -/
theorem pullback_apply (x : M) : T.pullback hf hdf hfg x = mpullback I J f T x :=
  (rfl)

/-- The differential of `f` carries the pullback of `T` at `x` to `T (f x)`. -/
@[simp]
theorem mfderiv_pullback_apply (x : M) : mfderiv I J f x (T.pullback hf hdf hfg x) = T (f x) :=
  (hdf x).self_apply_inverse _

/-- Pairing a tangent vector with the pullback of `T` is pairing its image under the differential
with `T`. -/
theorem apply_pullback (x : M) (v : TangentSpace I x) :
    g x v (T.pullback hf hdf hfg x) = g' (f x) (mfderiv I J f x v) (T (f x)) := by
  rw [← hfg, mfderiv_pullback_apply]

/-- Pulling back the opposite field gives the opposite of the pullback. -/
@[simp]
theorem pullback_neg : (-T).pullback hf hdf hfg = -T.pullback hf hdf hfg :=
  ext fun x ↦ by simp [pullback_apply, mpullback_apply]

/-- The restriction of a timelike vector field `T` of `g` to an open submanifold `U`: its pullback
along the inclusion `U → M`. -/
def restrict (T : g.TimelikeVectorField) (U : Opens M) :
    (g.restrictOpenTangentSpace U).TimelikeVectorField :=
  T.pullback contMDiff_subtypeVal isInvertible_mfderiv_subtype_val (apply_mfderiv_subtype_val g U)

/-- The restriction of `T` at `x ∈ U` is `T x` read through the canonical identification of
`T_x M` with `T_x U`. -/
@[simp]
theorem restrict_apply (T : g.TimelikeVectorField) (U : Opens M) (x : U) :
    T.restrict U x = (tangentSpaceOpenEquiv (I := I) x).symm (T x) := by
  rw [restrict, pullback_apply, mpullback_apply, mfderiv_subtype_val,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]

/-- Restricting the opposite field gives the opposite of the restriction. -/
@[simp]
theorem restrict_neg (T : g.TimelikeVectorField) (U : Opens M) : (-T).restrict U = -T.restrict U :=
  pullback_neg ..

end TimelikeVectorField

/-! ### Pullback of time orientations -/

namespace TimeOrientation

open TimelikeVectorField

/-- The pullback of a time orientation `τ'` of `g'` along a `C¹` map `f` whose differential is
invertible everywhere and pulls `g'` back to `g`: the class of the pullbacks of the fields
representing `τ'`. A smooth local isometry
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry` between smooth Lorentzian metrics
satisfies the three hypotheses. It is the only time orientation whose future-directed timelike
vectors the differential of `f` maps to future-directed timelike vectors (`eq_pullback_iff`). -/
def pullback (τ' : g'.TimeOrientation) (hf : ContMDiff I J 1 f)
    (hdf : ∀ x, (mfderiv I J f x).IsInvertible)
    (hfg : ∀ x v w, g' (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g x v w) :
    g.TimeOrientation :=
  lift (fun T ↦ mk (T.pullback hf hdf hfg)) (fun T T' h ↦ mk_eq_mk_iff.mpr fun x ↦ by
    rw [apply_pullback, mfderiv_pullback_apply]
    exact equiv_iff.mp h (f x)) τ'

variable (τ' : g'.TimeOrientation) (hf : ContMDiff I J 1 f)
  (hdf : ∀ x, (mfderiv I J f x).IsInvertible)
  (hfg : ∀ x v w, g' (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g x v w)

/-- The pullback of the time orientation of `T` is the time orientation of the pullback of `T`. -/
@[simp]
theorem pullback_mk (T : g'.TimelikeVectorField) :
    (mk T).pullback hf hdf hfg = mk (T.pullback hf hdf hfg) :=
  lift_mk _ _ T

/-- **A tangent vector is future-directed causal for the pullback orientation iff its image under
the differential is future-directed causal.** -/
@[simp]
theorem isFutureCausal_pullback_iff {x : M} {v : TangentSpace I x} :
    (τ'.pullback hf hdf hfg).IsFutureCausal v ↔ τ'.IsFutureCausal (mfderiv I J f x v) := by
  induction τ' using TimeOrientation.ind with | h T => ?_
  have hinj := (hdf x).injective
  simp only [pullback_mk, isFutureCausal_mk_iff, LinearMap.BilinForm.isCausal_iff,
    ContinuousLinearMap.toBilinForm_apply, apply_pullback, hfg, ne_eq,
    map_eq_zero_iff _ hinj]

/-- A tangent vector is future-directed timelike for the pullback orientation iff its image under
the differential is future-directed timelike. -/
@[simp]
theorem isFutureTimelike_pullback_iff {x : M} {v : TangentSpace I x} :
    (τ'.pullback hf hdf hfg).IsFutureTimelike v ↔ τ'.IsFutureTimelike (mfderiv I J f x v) := by
  simp only [isFutureTimelike_iff, isFutureCausal_pullback_iff, LinearMap.BilinForm.isTimelike_iff,
    ContinuousLinearMap.toBilinForm_apply, hfg]

/-- **The pullback is the only time orientation whose future-directed timelike vectors the
differential maps to future-directed timelike vectors.** -/
theorem eq_pullback_iff {τ : g.TimeOrientation} :
    τ = τ'.pullback hf hdf hfg ↔
      ∀ x (v : TangentSpace I x), τ.IsFutureTimelike v →
        τ'.IsFutureTimelike (mfderiv I J f x v) := by
  refine ⟨fun h x v hv ↦ (isFutureTimelike_pullback_iff τ' hf hdf hfg).mp (h ▸ hv), fun h ↦ ?_⟩
  induction τ using TimeOrientation.ind with | h T => ?_
  induction τ' using TimeOrientation.ind with | h T' => ?_
  rw [pullback_mk, mk_eq_mk_iff]
  intro x
  rw [apply_pullback]
  exact (isFutureTimelike_mk_iff.mp (h x (T x) (isFutureTimelike_mk_apply T x))).2

/-- Pulling back the opposite time orientation gives the opposite of the pullback. -/
@[simp]
theorem pullback_neg : (-τ').pullback hf hdf hfg = -τ'.pullback hf hdf hfg := by
  induction τ' using TimeOrientation.ind with | h T => ?_
  simp

/-- Pulling back along the identity does nothing. -/
@[simp]
theorem pullback_id (τ : g.TimeOrientation) (hf : ContMDiff I I 1 (id : M → M))
    (hdf : ∀ x, (mfderiv I I (id : M → M) x).IsInvertible)
    (hfg : ∀ x v w, g (id x) (mfderiv I I id x v) (mfderiv I I id x w) = g x v w) :
    τ.pullback hf hdf hfg = τ :=
  ((eq_pullback_iff τ hf hdf hfg).mpr fun x v hv ↦ by simpa using hv).symm

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P] {k'' : ℕ∞ω}
  {g'' : LorentzianMetric K P k''} [CompleteSpace F]

/-- Pulling back along a composite is pulling back successively. -/
theorem pullback_comp (τ'' : g''.TimeOrientation) {f' : N → P} (hf' : ContMDiff J K 1 f')
    (hdf' : ∀ y, (mfderiv J K f' y).IsInvertible)
    (hfg' : ∀ y v w, g'' (f' y) (mfderiv J K f' y v) (mfderiv J K f' y w) = g' y v w) :
    (τ''.pullback hf' hdf' hfg').pullback hf hdf hfg =
      τ''.pullback (hf'.comp hf) (fun x ↦ isInvertible_mfderiv_comp (hdf' (f x)) (hdf x))
        (fun x v w ↦ by
          simp only [Function.comp_apply,
            mfderiv_comp_apply x (mdifferentiableAt_of_isInvertible_mfderiv (hdf' (f x)))
              (mdifferentiableAt_of_isInvertible_mfderiv (hdf x)), hfg', hfg]) := by
  refine (eq_pullback_iff τ'' _ _ _).mpr fun x v hv ↦ ?_
  rw [mfderiv_comp_apply x (mdifferentiableAt_of_isInvertible_mfderiv (hdf' (f x)))
    (mdifferentiableAt_of_isInvertible_mfderiv (hdf x))]
  exact (isFutureTimelike_pullback_iff τ'' hf' hdf' hfg').mp
    ((isFutureTimelike_pullback_iff _ hf hdf hfg).mp hv)

omit [CompleteSpace F] in
/-- Pulling back time orientations along a surjective map is injective. -/
theorem pullback_injective (hsurj : Function.Surjective f) :
    Function.Injective fun τ' : g'.TimeOrientation ↦ τ'.pullback hf hdf hfg := by
  intro τ₁ τ₂ h
  induction τ₁ using TimeOrientation.ind with | h T₁ => ?_
  induction τ₂ using TimeOrientation.ind with | h T₂ => ?_
  have h' := mk_eq_mk_iff.mp (by simpa only [pullback_mk] using h)
  refine mk_eq_mk_iff.mpr fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  simpa only [apply_pullback, mfderiv_pullback_apply] using h' x

omit [CompleteSpace F] in
/-- Pulling back time orientations from a preconnected manifold to a nonempty one is injective. -/
theorem pullback_injective_of_preconnectedSpace [PreconnectedSpace N] [Nonempty M] :
    Function.Injective fun τ' : g'.TimeOrientation ↦ τ'.pullback hf hdf hfg := by
  intro τ₁ τ₂ h
  rcases eq_or_eq_neg τ₁ τ₂ with h' | h'
  · exact h'.symm
  · subst h'
    exact absurd (by simpa only [pullback_neg] using h.symm) (neg_ne_self (τ₁.pullback hf hdf hfg))

/-! ### Restriction of time orientations to open submanifolds -/

/-- The restriction of a time orientation of `g` to an open submanifold `U`: its pullback along
the inclusion `U → M`. -/
def restrict (τ : g.TimeOrientation) (U : Opens M) :
    (g.restrictOpenTangentSpace U).TimeOrientation :=
  τ.pullback contMDiff_subtypeVal isInvertible_mfderiv_subtype_val (apply_mfderiv_subtype_val g U)

/-- The restriction of the time orientation of `T` is the time orientation of the restriction of
`T`. -/
@[simp]
theorem restrict_mk (T : g.TimelikeVectorField) (U : Opens M) :
    (mk T).restrict U = mk (T.restrict U) :=
  pullback_mk ..

/-- A tangent vector of `U` is future-directed causal for the restricted orientation iff it is
future-directed causal for `τ` as a tangent vector of `M`. -/
@[simp]
theorem isFutureCausal_restrict_iff {τ : g.TimeOrientation} {U : Opens M} {x : U}
    {v : TangentSpace I x} :
    (τ.restrict U).IsFutureCausal v ↔ τ.IsFutureCausal (tangentSpaceOpenEquiv (I := I) x v) := by
  rw [restrict, isFutureCausal_pullback_iff, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]

/-- A tangent vector of `U` is future-directed timelike for the restricted orientation iff it is
future-directed timelike for `τ` as a tangent vector of `M`. -/
@[simp]
theorem isFutureTimelike_restrict_iff {τ : g.TimeOrientation} {U : Opens M} {x : U}
    {v : TangentSpace I x} :
    (τ.restrict U).IsFutureTimelike v ↔
      τ.IsFutureTimelike (tangentSpaceOpenEquiv (I := I) x v) := by
  rw [restrict, isFutureTimelike_pullback_iff, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]

/-- The restriction is the only time orientation of `U` whose future-directed timelike vectors are
future-directed timelike for `τ` as tangent vectors of `M`. -/
theorem eq_restrict_iff {τ : g.TimeOrientation} {U : Opens M}
    {τU : (g.restrictOpenTangentSpace U).TimeOrientation} :
    τU = τ.restrict U ↔
      ∀ x (v : TangentSpace I x), τU.IsFutureTimelike v →
        τ.IsFutureTimelike (tangentSpaceOpenEquiv (I := I) x v) := by
  simp only [restrict, eq_pullback_iff, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]

/-- Restricting the opposite time orientation gives the opposite of the restriction. -/
@[simp]
theorem restrict_neg (τ : g.TimeOrientation) (U : Opens M) : (-τ).restrict U = -τ.restrict U :=
  pullback_neg ..

/-- An open submanifold of a time-orientable manifold is time-orientable. -/
instance [Nonempty g.TimeOrientation] (U : Opens M) :
    Nonempty (g.restrictOpenTangentSpace U).TimeOrientation :=
  ⟨(Classical.arbitrary g.TimeOrientation).restrict U⟩

/-- **On a preconnected manifold, a time orientation is determined by its restriction to any
nonempty open set.** -/
theorem restrict_injective [PreconnectedSpace M] {U : Opens M} (hU : (U : Set M).Nonempty) :
    Function.Injective fun τ : g.TimeOrientation ↦ τ.restrict U :=
  have : Nonempty U := hU.to_subtype
  pullback_injective_of_preconnectedSpace ..

end TimeOrientation

end TauCeti.Manifold.LorentzianMetric
