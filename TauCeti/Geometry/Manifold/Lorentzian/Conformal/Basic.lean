/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Conformal

/-!
# Conformal changes of Lorentzian metrics and transport of time orientations

Two Lorentzian metrics `g` and `ĝ` on the same manifold, of possibly different classes `C^k`, are
related by a *conformal change* with factor `Ω` if `Ω > 0` and `ĝ = Ω² g`. A conformal change keeps
the causal character of every tangent vector. So the timelike vector fields of `g` are those of
`ĝ`, and the identity on them identifies the time orientations of the two metrics, with the same
future-directed vectors. This identification is compatible with composition and inversion of
conformal changes, with reversal, and with pullback and restriction to open sets.

None of this uses the regularity of `Ω`. A positive factor `Ω` of class `C^l`, `l ≤ k`, defines a
conformal change `Ω² g` of a `C^k` metric `g`, which is of class `C^l`; for `l = 0` the factor is
only continuous.

## Main definitions

* `TauCeti.Manifold.LorentzianMetric.IsConformalChange`: the relation `ĝ = Ω² g`, `Ω > 0`.
* `TauCeti.Manifold.LorentzianMetric.rescaleSq`: the metric `Ω² g`.
* `TauCeti.Manifold.LorentzianMetric.TimelikeVectorField.conformal` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.conformal`: transport of timelike vector
  fields and of time orientations.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.conformalEquiv`: the transport of time
  orientations as an equivalence.

## Main results

* `TauCeti.Manifold.LorentzianMetric.IsConformalChange.isTimelike_iff` and its companions: the
  causal character of vectors does not change.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureCausal_conformal_iff` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureTimelike_conformal_iff`: neither do
  the future-directed vectors.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.conformal_self`,
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.conformal_conformal`,
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.conformal_symm_conformal`,
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.conformal_neg`,
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.pullback_conformal` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.restrict_conformal`: the laws of the
  transport.

## References

* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019).
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold.LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k k' k'' l : ℕ∞ω}

/-- The metric `g'` is the *conformal change* of `g` with factor `Ω`: the function `Ω` is positive
and `g' = Ω² g`. The metrics may be of different classes, and no regularity of `Ω` is recorded. -/
structure IsConformalChange (g : LorentzianMetric I M k) (g' : LorentzianMetric I M k')
    (Ω : M → ℝ) : Prop where
  /-- The conformal factor is positive. -/
  pos : ∀ x, 0 < Ω x
  /-- The metrics are related by `g' = Ω² g`. -/
  apply_eq : ∀ x (v w : TangentSpace I x), g' x v w = Ω x ^ 2 * g x v w

/-! ### The metric `Ω² g` -/

/-- The Lorentzian metric `Ω² g`, for a metric `g` of class `C^k` and a positive function `Ω` of
class `C^l` with `l ≤ k`. It is of class `C^l`; for `l = 0` the factor is only continuous. -/
def rescaleSq (g : LorentzianMetric I M k) (Ω : M → ℝ) (hΩ : ContMDiff I 𝓘(ℝ) l Ω)
    (hpos : ∀ x, 0 < Ω x) (hlk : l ≤ k) : LorentzianMetric I M l :=
  ⟨(g.val.ofLE hlk).rescale (fun x ↦ Ω x ^ 2) (hΩ.pow 2) fun x ↦ (pow_pos (hpos x) 2).ne', by
    rw [ContMDiffNondegenerateMetric.isLorentzian_iff_signature]
    intro x
    rw [ContMDiffNondegenerateMetric.signature_rescale_of_pos _ _ fun x ↦ pow_pos (hpos x) 2,
      ContMDiffNondegenerateMetric.signature_ofLE]
    exact g.val.isLorentzian_iff_signature.mp g.property x⟩

/-- The metric `Ω² g` pairs tangent vectors at `x` to `Ω(x)²` times their pairing for `g`. -/
@[simp]
theorem rescaleSq_apply (g : LorentzianMetric I M k) (Ω : M → ℝ) (hΩ : ContMDiff I 𝓘(ℝ) l Ω)
    (hpos : ∀ x, 0 < Ω x) (hlk : l ≤ k) (x : M) (v w : TangentSpace I x) :
    g.rescaleSq Ω hΩ hpos hlk x v w = Ω x ^ 2 * g x v w := by
  rw [← val_apply, rescaleSq, ContMDiffNondegenerateMetric.rescale_apply,
    ContMDiffNondegenerateMetric.ofLE_apply, val_apply]

/-- The metric `Ω² g` is the conformal change of `g` with factor `Ω`. -/
theorem isConformalChange_rescaleSq (g : LorentzianMetric I M k) {Ω : M → ℝ}
    (hΩ : ContMDiff I 𝓘(ℝ) l Ω) (hpos : ∀ x, 0 < Ω x) (hlk : l ≤ k) :
    g.IsConformalChange (g.rescaleSq Ω hΩ hpos hlk) Ω :=
  ⟨hpos, g.rescaleSq_apply Ω hΩ hpos hlk⟩

variable {g : LorentzianMetric I M k} {g' : LorentzianMetric I M k'}
  {g'' : LorentzianMetric I M k''} {Ω Ω' : M → ℝ}

/-- A metric whose underlying nondegenerate metric is `e^{2u} g`, as in
`TauCeti.Manifold.ContMDiffNondegenerateMetric.conformal`, is the conformal change of `g` with
factor `e^u`. -/
theorem isConformalChange_exp_of_val_eq_conformal {g' : LorentzianMetric I M k} {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) k u) (h : g'.val = g.val.conformal u hu) :
    g.IsConformalChange g' fun x ↦ Real.exp (u x) :=
  ⟨fun x ↦ Real.exp_pos _, fun x v w ↦ by
    rw [← val_apply, h, ContMDiffNondegenerateMetric.conformal_apply, val_apply,
      ← Real.exp_natCast_mul, Nat.cast_ofNat]⟩

namespace IsConformalChange

/-! ### Composition, inversion and pullback of conformal changes -/

/-- A metric is its own conformal change with factor `1`. -/
theorem refl (g : LorentzianMetric I M k) : g.IsConformalChange g fun _ ↦ 1 :=
  ⟨fun _ ↦ one_pos, fun x v w ↦ by simp⟩

/-- If `g' = Ω² g`, then `g = (Ω⁻¹)² g'`. -/
theorem symm (h : g.IsConformalChange g' Ω) : g'.IsConformalChange g fun x ↦ (Ω x)⁻¹ :=
  ⟨fun x ↦ inv_pos.mpr (h.pos x), fun x v w ↦ by
    rw [h.apply_eq, inv_pow, inv_mul_cancel_left₀ (pow_pos (h.pos x) 2).ne']⟩

/-- If `g' = Ω² g` and `g'' = Ω'² g'`, then `g'' = (Ω' Ω)² g`. -/
theorem trans (h : g.IsConformalChange g' Ω) (h' : g'.IsConformalChange g'' Ω') :
    g.IsConformalChange g'' fun x ↦ Ω' x * Ω x :=
  ⟨fun x ↦ mul_pos (h'.pos x) (h.pos x), fun x v w ↦ by
    rw [h'.apply_eq, h.apply_eq, mul_pow, mul_assoc]⟩

/-- The conformal factor is determined by the two metrics. -/
theorem factor_eq (h : g.IsConformalChange g' Ω) (h' : g.IsConformalChange g' Ω') : Ω = Ω' := by
  funext x
  obtain ⟨v, hv⟩ := (g.isLorentzian x).exists_apply_self_neg
  rw [ContinuousLinearMap.toBilinForm_apply] at hv
  have hsq := mul_right_cancel₀ hv.ne ((h.apply_eq x v v).symm.trans (h'.apply_eq x v v))
  exact (pow_left_inj₀ (h.pos x).le (h'.pos x).le two_ne_zero).mp hsq

/-- If a map `f` pulls the metrics `q` and `Θ² q` back to `g` and `g'`, then `g'` is the conformal
change of `g` with factor `Θ ∘ f`. -/
theorem pullback {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] {m m' : ℕ∞ω} {q : LorentzianMetric J N m}
    {q' : LorentzianMetric J N m'} {Θ : N → ℝ} (h : q.IsConformalChange q' Θ) {f : M → N}
    (hfg : ∀ x v w, q (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g x v w)
    (hfg' : ∀ x v w, q' (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g' x v w) :
    g.IsConformalChange g' fun x ↦ Θ (f x) :=
  ⟨fun x ↦ h.pos (f x), fun x v w ↦ by rw [← hfg', h.apply_eq, hfg]⟩

/-- The restriction of a conformal change to an open submanifold. -/
theorem restrict (h : g.IsConformalChange g' Ω) (U : Opens M) :
    (g.restrictOpenTangentSpace U).IsConformalChange (g'.restrictOpenTangentSpace U)
      fun x ↦ Ω x :=
  ⟨fun x ↦ h.pos x, fun x v w ↦ by
    rw [restrictOpenTangentSpace_apply, restrictOpenTangentSpace_apply, h.apply_eq]⟩

/-! ### Causal character -/

/-- The bilinear form of `Ω² g` at `x` is `Ω(x)²` times that of `g`. -/
theorem toBilinForm_eq (h : g.IsConformalChange g' Ω) (x : M) :
    (g' x).toBilinForm = Ω x ^ 2 • (g x).toBilinForm :=
  LinearMap.ext₂ fun v w ↦ by simp [h.apply_eq]

variable {x : M} {v : TangentSpace I x}

/-- A conformal change keeps the timelike vectors. -/
theorem isTimelike_iff (h : g.IsConformalChange g' Ω) :
    (g' x).toBilinForm.IsTimelike v ↔ (g x).toBilinForm.IsTimelike v := by
  rw [h.toBilinForm_eq, LinearMap.BilinForm.isTimelike_smul_form_iff (pow_pos (h.pos x) 2)]

/-- A conformal change keeps the null vectors. -/
theorem isNull_iff (h : g.IsConformalChange g' Ω) :
    (g' x).toBilinForm.IsNull v ↔ (g x).toBilinForm.IsNull v := by
  rw [h.toBilinForm_eq, LinearMap.BilinForm.isNull_smul_form_iff (pow_pos (h.pos x) 2).ne']

/-- A conformal change keeps the causal vectors. -/
theorem isCausal_iff (h : g.IsConformalChange g' Ω) :
    (g' x).toBilinForm.IsCausal v ↔ (g x).toBilinForm.IsCausal v := by
  rw [h.toBilinForm_eq, LinearMap.BilinForm.isCausal_smul_form_iff (pow_pos (h.pos x) 2)]

/-- A conformal change keeps the spacelike vectors. -/
theorem isSpacelike_iff (h : g.IsConformalChange g' Ω) :
    (g' x).toBilinForm.IsSpacelike v ↔ (g x).toBilinForm.IsSpacelike v := by
  rw [h.toBilinForm_eq, LinearMap.BilinForm.isSpacelike_smul_form_iff (pow_pos (h.pos x) 2)]

/-- A conformal change keeps the sign of the pairing of two vectors. -/
theorem apply_neg_iff (h : g.IsConformalChange g' Ω) {w : TangentSpace I x} :
    g' x v w < 0 ↔ g x v w < 0 := by
  rw [h.apply_eq, ← smul_eq_mul, smul_neg_iff_of_pos_left (pow_pos (h.pos x) 2)]

end IsConformalChange

/-! ### Transport of timelike vector fields and time orientations -/

namespace TimelikeVectorField

/-- A timelike vector field of `g`, as a timelike vector field of a conformal change of `g`. -/
def conformal (T : g.TimelikeVectorField) (h : g.IsConformalChange g' Ω) :
    g'.TimelikeVectorField where
  toFun := T
  continuous_toFun := T.continuous
  isTimelike_toFun x := h.isTimelike_iff.mpr (T.isTimelike x)

/-- The transport of a timelike vector field to a conformal change is the same vector field. -/
@[simp]
theorem conformal_apply (T : g.TimelikeVectorField) (h : g.IsConformalChange g' Ω) (x : M) :
    T.conformal h x = T x :=
  (rfl)

end TimelikeVectorField

namespace TimeOrientation

/-- The transport of a time orientation of `g` to a conformal change `g' = Ω² g`, by the identity on
timelike vector fields. -/
def conformal (τ : g.TimeOrientation) (h : g.IsConformalChange g' Ω) : g'.TimeOrientation :=
  lift (fun T ↦ mk (T.conformal h)) (fun _ _ hT ↦ mk_eq_mk_iff.mpr fun x ↦
    h.apply_neg_iff.mpr (TimelikeVectorField.equiv_iff.mp hT x)) τ

/-- The transport of the time orientation of `T` is the time orientation of `T`. -/
@[simp]
theorem conformal_mk (T : g.TimelikeVectorField) (h : g.IsConformalChange g' Ω) :
    (mk T).conformal h = mk (T.conformal h) :=
  lift_mk _ _ T

variable {τ : g.TimeOrientation} {x : M} {v : TangentSpace I x}

/-- **A conformal change keeps the future-directed causal vectors.** -/
@[simp]
theorem isFutureCausal_conformal_iff (h : g.IsConformalChange g' Ω) :
    (τ.conformal h).IsFutureCausal v ↔ τ.IsFutureCausal v := by
  induction τ using TimeOrientation.ind
  rw [conformal_mk, isFutureCausal_mk_iff, isFutureCausal_mk_iff, h.isCausal_iff,
    TimelikeVectorField.conformal_apply, h.apply_neg_iff]

/-- **A conformal change keeps the future-directed timelike vectors.** -/
@[simp]
theorem isFutureTimelike_conformal_iff (h : g.IsConformalChange g' Ω) :
    (τ.conformal h).IsFutureTimelike v ↔ τ.IsFutureTimelike v := by
  rw [isFutureTimelike_iff, isFutureTimelike_iff, h.isTimelike_iff, isFutureCausal_conformal_iff]

/-- The transported time orientation is the only one whose future-directed timelike vectors are
future-directed timelike for `τ`. -/
theorem eq_conformal_iff (h : g.IsConformalChange g' Ω) {τ' : g'.TimeOrientation} :
    τ' = τ.conformal h ↔
      ∀ x (v : TangentSpace I x), τ'.IsFutureTimelike v → τ.IsFutureTimelike v := by
  refine ⟨?_, fun hτ ↦ ?_⟩
  · rintro rfl x v hv
    exact (isFutureTimelike_conformal_iff h).mp hv
  · induction τ using TimeOrientation.ind with | h T => ?_
    induction τ' using TimeOrientation.ind with | h T' => ?_
    rw [conformal_mk, mk_eq_mk_iff]
    intro x
    rw [TimelikeVectorField.conformal_apply, h.apply_neg_iff]
    exact (isFutureTimelike_mk_iff.mp (hτ x (T' x) (isFutureTimelike_mk_apply T' x))).2

/-- **Identity law**: the transport along a conformal change of `g` to itself is the identity. -/
@[simp]
theorem conformal_self (τ : g.TimeOrientation) (h : g.IsConformalChange g Ω) : τ.conformal h = τ :=
  ((eq_conformal_iff h).mpr fun _ _ ↦ id).symm

/-- **Composition law**: transporting along two conformal changes is transporting along their
composite. -/
@[simp]
theorem conformal_conformal (τ : g.TimeOrientation) (h : g.IsConformalChange g' Ω)
    (h' : g'.IsConformalChange g'' Ω') :
    (τ.conformal h).conformal h' = τ.conformal (h.trans h') :=
  (eq_conformal_iff _).mpr fun x v hv ↦ by simpa using hv

/-- **Inverse law**: the transport along `g' = Ω² g` followed by the one along `g = (Ω⁻¹)² g'` is
the identity. -/
theorem conformal_symm_conformal (τ : g.TimeOrientation) (h : g.IsConformalChange g' Ω) :
    (τ.conformal h).conformal h.symm = τ := by
  rw [conformal_conformal, conformal_self]

/-- The transport of time orientations between `g` and a conformal change of `g`, as an
equivalence. -/
def conformalEquiv (h : g.IsConformalChange g' Ω) : g.TimeOrientation ≃ g'.TimeOrientation where
  toFun τ := τ.conformal h
  invFun τ' := τ'.conformal h.symm
  left_inv τ := τ.conformal_symm_conformal h
  right_inv τ' := by beta_reduce; rw [conformal_conformal, conformal_self]

@[simp]
theorem conformalEquiv_apply (h : g.IsConformalChange g' Ω) (τ : g.TimeOrientation) :
    conformalEquiv h τ = τ.conformal h :=
  (rfl)

@[simp]
theorem conformalEquiv_symm_apply (h : g.IsConformalChange g' Ω) (τ' : g'.TimeOrientation) :
    (conformalEquiv h).symm τ' = τ'.conformal h.symm :=
  (rfl)

/-- The transport of the opposite time orientation is the opposite of the transport. -/
@[simp]
theorem conformal_neg (τ : g.TimeOrientation) (h : g.IsConformalChange g' Ω) :
    (-τ).conformal h = -τ.conformal h := by
  refine ((eq_conformal_iff h).mpr fun x v hv ↦ ?_).symm
  rw [isFutureTimelike_neg_iff] at hv ⊢
  exact (isFutureTimelike_conformal_iff h).mp hv

section Pullback

variable [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {m m' : ℕ∞ω}
  {q : LorentzianMetric J N m} {q' : LorentzianMetric J N m'} {Θ : N → ℝ} {f : M → N}

/-- The transport of time orientations commutes with pullback: if `f` pulls the conformally related
metrics `q` and `q'` back to the conformally related metrics `g` and `g'`, then the pullback of the
transport is the transport of the pullback. The second relation follows from the first, by
`TauCeti.Manifold.LorentzianMetric.IsConformalChange.pullback`. -/
theorem pullback_conformal (τ : q.TimeOrientation) (h : q.IsConformalChange q' Θ)
    (h' : g.IsConformalChange g' Ω) (hf : ContMDiff I J 1 f)
    (hdf : ∀ x, (mfderiv I J f x).IsInvertible)
    (hfg : ∀ x v w, q (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g x v w)
    (hfg' : ∀ x v w, q' (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g' x v w) :
    (τ.conformal h).pullback hf hdf hfg' = (τ.pullback hf hdf hfg).conformal h' :=
  (eq_conformal_iff h').mpr fun x v hv ↦ by simpa using hv

/-- **Restriction law**: the transport of time orientations commutes with restriction to open
submanifolds. -/
@[simp]
theorem restrict_conformal (τ : g.TimeOrientation) (h : g.IsConformalChange g' Ω) (U : Opens M) :
    (τ.conformal h).restrict U = (τ.restrict U).conformal (h.restrict U) :=
  (eq_conformal_iff _).mpr fun _ _ hv ↦ isFutureTimelike_restrict_iff.mpr <|
    (isFutureTimelike_conformal_iff h).mp (isFutureTimelike_restrict_iff.mp hv)

end Pullback

end TimeOrientation

end TauCeti.Manifold.LorentzianMetric
