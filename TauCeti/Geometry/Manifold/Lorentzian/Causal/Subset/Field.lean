/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.TimeOrientation

/-!
# Time-oriented Lorentzian fields on subsets of a manifold

Let `D` be any subset of a manifold `M`, possibly with boundary or corners. A *time-oriented
Lorentzian field on `D`* consists of a Lorentzian form on `T_x M` and a timelike vector in `T_x M`
for each `x ∈ D`, both depending continuously on `x ∈ D`. No extension to a neighbourhood of `D` is
assumed. This is the structure needed for causal curves with values in `D`, for example in the
closure of a region on which a metric is only known to be continuous up to the boundary.

A tangent vector `v` at a point of `D` is *future-directed causal* (*timelike*) if it is causal
(timelike) for the form and pairs negatively with the time field. These vectors do not change if the
form is multiplied by a positive function, or if the time field is replaced by another one that
pairs negatively with it. For a Lorentzian metric `g` on `M` and a timelike vector field `T` they
are the future-directed vectors of the time orientation `[T]` at the points of `D`.

## Main definitions

* `TauCeti.Manifold.TimeOrientedLorentzianFieldOn I D`: time-oriented Lorentzian fields on `D`, with
  the opposite field `-𝔤`, which has the opposite time field.
* `TauCeti.Manifold.TimeOrientedLorentzianFieldOn.restrict`: restriction to a smaller subset.
* `TauCeti.Manifold.TimeOrientedLorentzianFieldOn.ofTimelikeVectorField`: the restriction of a
  Lorentzian metric with a timelike vector field.
* `TauCeti.Manifold.TimeOrientedLorentzianFieldOn.IsFutureCausal` and
  `TauCeti.Manifold.TimeOrientedLorentzianFieldOn.IsFutureTimelike`: future-directed vectors.

## Main results

* `TauCeti.Manifold.TimeOrientedLorentzianFieldOn.isFutureCausal_iff_of_form_eq_smul` and
  `TauCeti.Manifold.TimeOrientedLorentzianFieldOn.isFutureTimelike_iff_of_form_eq_smul`: the
  future-directed vectors depend only on the conformal class of the form and on the time cone of the
  time field.
* `TauCeti.Manifold.TimeOrientedLorentzianFieldOn.isFutureCausal_ofTimelikeVectorField_iff`: the
  comparison with the time orientation of a Lorentzian metric.
* `TauCeti.Manifold.TimeOrientedLorentzianFieldOn.isOpen_setOf_isFutureTimelike`: over an open set
  the future-directed timelike vectors form an open subset of the tangent bundle.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- A *time-oriented Lorentzian field on a subset* `D` of a manifold: a Lorentzian form and a
timelike vector on `T_x M` for every `x ∈ D`, both continuous on `D` as maps into the total spaces
of the bundles. -/
@[ext]
structure TimeOrientedLorentzianFieldOn [IsManifold I 1 M] (D : Set M) where
  /-- The bilinear forms on the tangent spaces at the points of `D`. -/
  form (x : D) : TangentSpace I (x : M) →L[ℝ] TangentSpace I (x : M) →L[ℝ] ℝ
  /-- The forms depend continuously on the point of `D`. -/
  continuous_form : Continuous fun x : D ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
    (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) (form x)
  /-- The forms are Lorentzian. -/
  isLorentzian (x : D) : (form x).toBilinForm.IsLorentzian
  /-- The time field: a tangent vector at every point of `D`. -/
  timeField (x : D) : TangentSpace I (x : M)
  /-- The time field is continuous on `D`. -/
  continuous_timeField :
    Continuous fun x : D ↦ TotalSpace.mk' E (E := TangentSpace I) (x : M) (timeField x)
  /-- The time field is timelike. -/
  isTimelike_timeField (x : D) : (form x).toBilinForm.IsTimelike (timeField x)

namespace TimeOrientedLorentzianFieldOn

section Basic

variable [IsManifold I 1 M] {D D' : Set M} (𝔤 𝔥 : TimeOrientedLorentzianFieldOn I D)

/-- The form of a time-oriented Lorentzian field is symmetric. -/
theorem form_apply_comm (x : D) (v w : TangentSpace I (x : M)) :
    𝔤.form x v w = 𝔤.form x w v := by
  simpa using (𝔤.isLorentzian x).isSymm.eq v w

/-- Pairing two continuous families of tangent vectors along a continuous family of points of `D`
gives a continuous function. -/
theorem continuous_form_apply {X : Type*} [TopologicalSpace X] {F : X → D}
    {Y Z : (y : X) → TangentSpace I (F y : M)}
    (hY : Continuous fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y : M) (Y y))
    (hZ : Continuous fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y : M) (Z y)) :
    Continuous fun y ↦ 𝔤.form (F y) (Y y) (Z y) := by
  have hF : Continuous F :=
    continuous_induced_rng.2 ((FiberBundle.continuous_proj E (TangentSpace I)).comp hY)
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  have h := (Trivial.homeomorphProd M ℝ).continuous.continuousAt.comp (x := y) <|
    ContinuousAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (E₃ := Trivial M ℝ)
      (𝔤.continuous_form.comp hF).continuousAt hY.continuousAt hZ.continuousAt
  simpa only [Function.comp_def, Trivial.homeomorphProd_apply] using
    continuous_snd.continuousAt.comp h

/-! ### Future-directed vectors -/

/-- A tangent vector is *future-directed causal* for a time-oriented Lorentzian field on `D` if it
is a vector at a point of `D`, causal for the form there, and pairs negatively with the time field.
-/
def IsFutureCausal {x : M} (v : TangentSpace I x) : Prop :=
  ∃ hx : x ∈ D, (𝔤.form ⟨x, hx⟩).toBilinForm.IsCausal v ∧
    𝔤.form ⟨x, hx⟩ v (𝔤.timeField ⟨x, hx⟩) < 0

/-- A tangent vector is *future-directed timelike* for a time-oriented Lorentzian field on `D` if it
is a vector at a point of `D`, timelike for the form there, and pairs negatively with the time
field. -/
def IsFutureTimelike {x : M} (v : TangentSpace I x) : Prop :=
  ∃ hx : x ∈ D, (𝔤.form ⟨x, hx⟩).toBilinForm.IsTimelike v ∧
    𝔤.form ⟨x, hx⟩ v (𝔤.timeField ⟨x, hx⟩) < 0

variable {𝔤 𝔥} {x : M} {v : TangentSpace I x}

/-- At a point of `D`, a vector is future-directed causal iff it is causal and pairs negatively with
the time field. -/
theorem isFutureCausal_iff (hx : x ∈ D) :
    𝔤.IsFutureCausal v ↔ (𝔤.form ⟨x, hx⟩).toBilinForm.IsCausal v ∧
      𝔤.form ⟨x, hx⟩ v (𝔤.timeField ⟨x, hx⟩) < 0 :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩

/-- At a point of `D`, a vector is future-directed timelike iff it is timelike and pairs negatively
with the time field. -/
theorem isFutureTimelike_iff (hx : x ∈ D) :
    𝔤.IsFutureTimelike v ↔ (𝔤.form ⟨x, hx⟩).toBilinForm.IsTimelike v ∧
      𝔤.form ⟨x, hx⟩ v (𝔤.timeField ⟨x, hx⟩) < 0 :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩

/-- Future-directed causal vectors are vectors at points of `D`. -/
theorem IsFutureCausal.mem (h : 𝔤.IsFutureCausal v) : x ∈ D :=
  h.1

/-- Future-directed timelike vectors are vectors at points of `D`. -/
theorem IsFutureTimelike.mem (h : 𝔤.IsFutureTimelike v) : x ∈ D :=
  h.1

/-- Future-directed timelike vectors are future-directed causal. -/
theorem IsFutureTimelike.isFutureCausal (h : 𝔤.IsFutureTimelike v) : 𝔤.IsFutureCausal v :=
  ⟨h.1, h.2.1.isCausal, h.2.2⟩

/-- Future-directed causal vectors are nonzero. -/
theorem IsFutureCausal.ne_zero (h : 𝔤.IsFutureCausal v) : v ≠ 0 :=
  h.2.1.ne_zero

/-- Future-directed timelike vectors are nonzero. -/
theorem IsFutureTimelike.ne_zero (h : 𝔤.IsFutureTimelike v) : v ≠ 0 :=
  h.isFutureCausal.ne_zero

/-- Positive multiples of future-directed causal vectors are future-directed causal. -/
theorem IsFutureCausal.smul {c : ℝ} (hc : 0 < c) (h : 𝔤.IsFutureCausal v) :
    𝔤.IsFutureCausal (c • v) := by
  obtain ⟨hx, hv, hvT⟩ := h
  refine ⟨hx, (LinearMap.BilinForm.isCausal_smul_iff hc.ne').2 hv, ?_⟩
  rw [map_smul, _root_.smul_apply, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hc hvT

/-- Positive multiples of future-directed timelike vectors are future-directed timelike. -/
theorem IsFutureTimelike.smul {c : ℝ} (hc : 0 < c) (h : 𝔤.IsFutureTimelike v) :
    𝔤.IsFutureTimelike (c • v) :=
  ⟨h.1, (LinearMap.BilinForm.isTimelike_smul_iff hc.ne').2 h.2.1, (h.isFutureCausal.smul hc).2.2⟩

variable (𝔤) in
/-- The time field is future-directed timelike. -/
theorem isFutureTimelike_timeField (x : D) : 𝔤.IsFutureTimelike (𝔤.timeField x) :=
  ⟨x.property, 𝔤.isTimelike_timeField x,
    by simpa using LinearMap.BilinForm.isTimelike_iff.1 (𝔤.isTimelike_timeField x)⟩

/-- **The future-directed causal vectors depend only on the cones.** At a point of `D`, two fields
have the same future-directed causal vectors if their forms are positive multiples of each other and
their time fields pair negatively. -/
theorem isFutureCausal_iff_of_form_eq_smul (hx : x ∈ D) {c : ℝ} (hc : 0 < c)
    (hform : 𝔥.form ⟨x, hx⟩ = c • 𝔤.form ⟨x, hx⟩)
    (hT : 𝔤.form ⟨x, hx⟩ (𝔤.timeField ⟨x, hx⟩) (𝔥.timeField ⟨x, hx⟩) < 0) :
    𝔥.IsFutureCausal v ↔ 𝔤.IsFutureCausal v := by
  have hb : (𝔥.form ⟨x, hx⟩).toBilinForm = c • (𝔤.form ⟨x, hx⟩).toBilinForm :=
    LinearMap.ext₂ fun v w ↦ by simp [hform]
  have hT' := 𝔥.isTimelike_timeField ⟨x, hx⟩
  rw [hb, LinearMap.BilinForm.isTimelike_smul_form_iff hc] at hT'
  rw [isFutureCausal_iff hx, isFutureCausal_iff hx, hb,
    LinearMap.BilinForm.isCausal_smul_form_iff hc, hform, _root_.smul_apply, _root_.smul_apply,
    smul_neg_iff_of_pos_left hc]
  refine and_congr_right fun hv ↦ ?_
  simpa using ((𝔤.isLorentzian ⟨x, hx⟩).apply_neg_iff_apply_neg hv
    (𝔤.isTimelike_timeField ⟨x, hx⟩) hT' (by simpa using hT)).symm

/-- **The future-directed timelike vectors depend only on the cones.** At a point of `D`, two fields
have the same future-directed timelike vectors if their forms are positive multiples of each other
and their time fields pair negatively. -/
theorem isFutureTimelike_iff_of_form_eq_smul (hx : x ∈ D) {c : ℝ} (hc : 0 < c)
    (hform : 𝔥.form ⟨x, hx⟩ = c • 𝔤.form ⟨x, hx⟩)
    (hT : 𝔤.form ⟨x, hx⟩ (𝔤.timeField ⟨x, hx⟩) (𝔥.timeField ⟨x, hx⟩) < 0) :
    𝔥.IsFutureTimelike v ↔ 𝔤.IsFutureTimelike v := by
  have hb : (𝔥.form ⟨x, hx⟩).toBilinForm = c • (𝔤.form ⟨x, hx⟩).toBilinForm :=
    LinearMap.ext₂ fun v w ↦ by simp [hform]
  have hv : (𝔥.form ⟨x, hx⟩).toBilinForm.IsTimelike v ↔
      (𝔤.form ⟨x, hx⟩).toBilinForm.IsTimelike v := by
    rw [hb, LinearMap.BilinForm.isTimelike_smul_form_iff hc]
  have hcausal := isFutureCausal_iff_of_form_eq_smul (v := v) hx hc hform hT
  exact ⟨fun h ↦ ⟨hx, hv.1 h.2.1, (hcausal.1 h.isFutureCausal).2.2⟩,
    fun h ↦ ⟨hx, hv.2 h.2.1, (hcausal.2 h.isFutureCausal).2.2⟩⟩

/-! ### The opposite time orientation -/

/-- The opposite field of a time-oriented Lorentzian field: the same form with the opposite time
field. -/
instance instNeg : Neg (TimeOrientedLorentzianFieldOn I D) where
  neg 𝔤 :=
    { form := 𝔤.form
      continuous_form := 𝔤.continuous_form
      isLorentzian := 𝔤.isLorentzian
      timeField x := -𝔤.timeField x
      continuous_timeField := 𝔤.continuous_timeField.neg_totalSpace ℝ
      isTimelike_timeField x := by
        simpa [LinearMap.BilinForm.isTimelike_iff] using 𝔤.isTimelike_timeField x }

variable (𝔤) in
@[simp]
theorem neg_form (x : D) : (-𝔤).form x = 𝔤.form x :=
  (rfl)

variable (𝔤) in
@[simp]
theorem neg_timeField (x : D) : (-𝔤).timeField x = -𝔤.timeField x :=
  (rfl)

instance instInvolutiveNeg : InvolutiveNeg (TimeOrientedLorentzianFieldOn I D) where
  neg_neg 𝔤 := TimeOrientedLorentzianFieldOn.ext (funext fun x ↦ by simp) (funext fun x ↦ by simp)

/-- A vector is future-directed causal for the opposite field iff its negative is future-directed
causal. -/
theorem isFutureCausal_neg_iff : (-𝔤).IsFutureCausal v ↔ 𝔤.IsFutureCausal (-v) :=
  exists_congr fun _ ↦ by simp [LinearMap.BilinForm.isCausal_iff]

/-- A vector is future-directed timelike for the opposite field iff its negative is future-directed
timelike. -/
theorem isFutureTimelike_neg_iff : (-𝔤).IsFutureTimelike v ↔ 𝔤.IsFutureTimelike (-v) :=
  exists_congr fun _ ↦ by simp [LinearMap.BilinForm.isTimelike_iff]

/-! ### Restriction to a smaller subset -/

variable (𝔤) in
/-- The restriction of a time-oriented Lorentzian field on `D` to a subset `D' ⊆ D`. -/
def restrict (h : D' ⊆ D) : TimeOrientedLorentzianFieldOn I D' where
  form x := 𝔤.form (inclusion h x)
  continuous_form := 𝔤.continuous_form.comp (continuous_inclusion h)
  isLorentzian x := 𝔤.isLorentzian (inclusion h x)
  timeField x := 𝔤.timeField (inclusion h x)
  continuous_timeField := 𝔤.continuous_timeField.comp (continuous_inclusion h)
  isTimelike_timeField x := 𝔤.isTimelike_timeField (inclusion h x)

variable (𝔤) in
@[simp]
theorem restrict_form (h : D' ⊆ D) (x : D') : (𝔤.restrict h).form x = 𝔤.form (inclusion h x) :=
  (rfl)

variable (𝔤) in
@[simp]
theorem restrict_timeField (h : D' ⊆ D) (x : D') :
    (𝔤.restrict h).timeField x = 𝔤.timeField (inclusion h x) :=
  (rfl)

variable (𝔤) in
/-- Restricting a time-oriented Lorentzian field on `D` to `D` does not change it. -/
@[simp]
theorem restrict_self (h : D ⊆ D) : 𝔤.restrict h = 𝔤 :=
  (rfl)

variable (𝔤) in
/-- Restricting twice is restricting once. -/
@[simp]
theorem restrict_restrict {D'' : Set M} (h : D' ⊆ D) (h' : D'' ⊆ D') :
    (𝔤.restrict h).restrict h' = 𝔤.restrict (h'.trans h) :=
  (rfl)

variable (𝔤) in
/-- Restriction commutes with reversing the time field. -/
@[simp]
theorem restrict_neg (h : D' ⊆ D) : (-𝔤).restrict h = -𝔤.restrict h :=
  (rfl)

/-- The future-directed causal vectors of a restriction are those at the points of the smaller
subset. -/
@[simp]
theorem isFutureCausal_restrict_iff (h : D' ⊆ D) :
    (𝔤.restrict h).IsFutureCausal v ↔ x ∈ D' ∧ 𝔤.IsFutureCausal v :=
  ⟨fun ⟨hx, hv⟩ ↦ ⟨hx, h hx, hv⟩, fun ⟨hx, _, hv⟩ ↦ ⟨hx, hv⟩⟩

/-- The future-directed timelike vectors of a restriction are those at the points of the smaller
subset. -/
@[simp]
theorem isFutureTimelike_restrict_iff (h : D' ⊆ D) :
    (𝔤.restrict h).IsFutureTimelike v ↔ x ∈ D' ∧ 𝔤.IsFutureTimelike v :=
  ⟨fun ⟨hx, hv⟩ ↦ ⟨hx, h hx, hv⟩, fun ⟨hx, _, hv⟩ ↦ ⟨hx, hv⟩⟩

/-! ### Openness of the future-directed timelike vectors -/

variable (𝔤) in
/-- **Over an open set the future-directed timelike vectors form an open subset of the tangent
bundle.** -/
theorem isOpen_setOf_isFutureTimelike (hD : IsOpen D) :
    IsOpen {p : TangentBundle I M | 𝔤.IsFutureTimelike p.snd} := by
  have hU : IsOpen {p : TangentBundle I M | p.proj ∈ D} :=
    hD.preimage (FiberBundle.continuous_proj E (TangentSpace I))
  let F : {p : TangentBundle I M | p.proj ∈ D} → D := fun p ↦ ⟨p.val.proj, p.property⟩
  have hF : Continuous F :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtypeVal).subtype_mk _
  have h₁ := 𝔤.continuous_form_apply (F := F) (Y := fun p ↦ p.val.snd) (Z := fun p ↦ p.val.snd)
    continuous_subtypeVal continuous_subtypeVal
  have h₂ := 𝔤.continuous_form_apply (F := F) (Y := fun p ↦ p.val.snd)
    (Z := fun p ↦ 𝔤.timeField (F p)) continuous_subtypeVal (𝔤.continuous_timeField.comp hF)
  have himage : {p : TangentBundle I M | 𝔤.IsFutureTimelike p.snd} = Subtype.val ''
      ({p | 𝔤.form (F p) p.val.snd p.val.snd < 0} ∩
        {p | 𝔤.form (F p) p.val.snd (𝔤.timeField (F p)) < 0}) := by
    ext p
    constructor
    · rintro ⟨hp, hv, hvT⟩
      exact ⟨⟨p, hp⟩, ⟨by simpa using LinearMap.BilinForm.isTimelike_iff.1 hv, hvT⟩, rfl⟩
    · rintro ⟨⟨q, hq⟩, ⟨hv, hvT⟩, rfl⟩
      exact ⟨hq, LinearMap.BilinForm.isTimelike_iff.2 (by simpa using hv), hvT⟩
  rw [himage]
  exact hU.isOpenMap_subtypeVal _
    ((isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ continuous_const))

end Basic

/-! ### Restriction of Lorentzian metrics -/

section Metric

variable [IsManifold I ∞ M] {k : ℕ∞ω} {g : LorentzianMetric I M k}

/-- The restriction to `D` of a Lorentzian metric `g` on `M` together with a timelike vector field
of `g`. -/
def ofTimelikeVectorField (T : g.TimelikeVectorField) (D : Set M) :
    TimeOrientedLorentzianFieldOn I D where
  form x := g x
  continuous_form := (g.val.contMDiff.continuous.comp continuous_subtypeVal).congr fun x ↦
    congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) (x : M)) (g.val_apply x)
  isLorentzian x := g.isLorentzian x
  timeField x := T x
  continuous_timeField := T.continuous.comp continuous_subtypeVal
  isTimelike_timeField x := T.isTimelike x

variable (T : g.TimelikeVectorField) {D D' : Set M}

@[simp]
theorem ofTimelikeVectorField_form (x : D) : (ofTimelikeVectorField T D).form x = g x :=
  (rfl)

@[simp]
theorem ofTimelikeVectorField_timeField (x : D) :
    (ofTimelikeVectorField T D).timeField x = T x :=
  (rfl)

/-- Restricting a metric with a timelike vector field to `D`, and then to `D' ⊆ D`, is restricting
it to `D'`. -/
@[simp]
theorem ofTimelikeVectorField_restrict (h : D' ⊆ D) :
    (ofTimelikeVectorField T D).restrict h = ofTimelikeVectorField T D' :=
  (rfl)

/-- The opposite of the restriction of `(g, T)` is the restriction of `(g, -T)`. -/
@[simp]
theorem neg_ofTimelikeVectorField :
    -ofTimelikeVectorField T D = ofTimelikeVectorField (-T) D :=
  (rfl)

variable {T} {x : M} {v : TangentSpace I x}

/-- **The future-directed causal vectors of the restriction of `(g, T)` to `D`** are those of the
time orientation `[T]` at the points of `D`. -/
@[simp]
theorem isFutureCausal_ofTimelikeVectorField_iff :
    (ofTimelikeVectorField T D).IsFutureCausal v ↔
      x ∈ D ∧ (LorentzianMetric.TimeOrientation.mk T).IsFutureCausal v := by
  rw [LorentzianMetric.TimeOrientation.isFutureCausal_mk_iff]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h⟩⟩

/-- The future-directed timelike vectors of the restriction of `(g, T)` to `D` are those of the time
orientation `[T]` at the points of `D`. -/
@[simp]
theorem isFutureTimelike_ofTimelikeVectorField_iff :
    (ofTimelikeVectorField T D).IsFutureTimelike v ↔
      x ∈ D ∧ (LorentzianMetric.TimeOrientation.mk T).IsFutureTimelike v := by
  rw [LorentzianMetric.TimeOrientation.isFutureTimelike_mk_iff]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h⟩⟩

end Metric

end TimeOrientedLorentzianFieldOn

end TauCeti.Manifold
