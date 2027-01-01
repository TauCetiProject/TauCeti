/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Geometry.Manifold.Lorentzian.Basic
public import TauCeti.Geometry.Manifold.VectorField.Regularity
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.TimeCone
public import TauCeti.Topology.VectorBundle.Section.Basic

/-!
# Time orientations of a Lorentzian metric

A *timelike vector field* of a Lorentzian metric `g` of any class `C^k`, continuous metrics
included, is a continuous section `T` of the tangent bundle with `g(T x, T x) < 0` at every point.
Two timelike fields `T`, `T'` are equivalent when `g(T x, T' x) < 0` everywhere, that is, when
they lie in the same time cone at every point; this is an equivalence relation by the
transitivity of lying in one time cone,
`LinearMap.BilinForm.IsLorentzian.neg_of_neg_of_neg`. A *time orientation* is an equivalence
class. The manifold is *time-orientable* when the type of time orientations is nonempty.

A time orientation `τ = [T]` makes a causal tangent vector `v` *future-directed* when
`g(v, T x) < 0`, which does not depend on the representative; the past-directed vectors are the
future-directed vectors of the opposite orientation `-τ = [-T]`. The future-directed timelike
vectors at `x` form the time cone of `T x`, so the cone and reverse-inequality API of
`LinearMap.BilinForm.timeCone` applies to them.

A timelike vector is orthogonal to no causal vector, so for two timelike fields the set where
they pair negatively is clopen. On a preconnected manifold two time orientations therefore agree
as soon as they agree at one point, and a connected time-orientable manifold has exactly two time
orientations, `τ` and `-τ`.

The time cones are convex, so on a Hausdorff σ-compact manifold a smooth partition of unity
replaces every timelike vector field by an equivalent `C^∞` one: every time orientation has a
smooth representative, whatever the regularity of the metric.

## Main definitions

* `TauCeti.Manifold.LorentzianMetric.TimelikeVectorField`: continuous timelike vector fields,
  with their negation, the equivalence relation `TimelikeVectorField.setoid`, and the constant
  fields `TimelikeVectorField.const` on a normed space.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation`: the time orientations, the quotient of the
  timelike fields, with the class `TimeOrientation.mk T` of a field, the descent
  `TimeOrientation.lift` of functions of fields constant on equivalent fields, and the opposite
  orientation `-τ`.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureCausal` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureTimelike`: future-directed causal
  and timelike tangent vectors.

## Main results

* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.mk_eq_mk_iff_apply_neg`: on a preconnected
  manifold, two timelike fields define the same time orientation iff they pair negatively at one
  point.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.eq_or_eq_neg`,
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.neg_ne_self` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.card_eq_two`: a connected time-orientable
  manifold has exactly the two time orientations `τ` and `-τ`.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureTimelike_mk_iff_mem_timeCone`: the
  future-directed timelike vectors of `[T]` at `x` are the time cone of `T x`.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureCausal_neg_iff_not` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureTimelike_neg_iff_not`: a causal
  (resp. timelike) vector is future-directed for exactly one of `τ` and `-τ`.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureCausal.apply_neg`: a future causal
  and a future timelike vector pair negatively, and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureCausal.add`: the sum of two future
  causal vectors is future causal.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureTimelike.isFutureCausal_iff` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureCausal_iff_forall`: the future causal
  vectors are the causal vectors pairing negatively with one, or with every, future timelike vector.
  `IsFutureTimelike.isFutureCausal_iff_apply_self_nonpos` states the first one with `g(v, v) ≤ 0` in
  place of causality.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isOpen_setOf_isFutureTimelike`: the
  future-directed timelike vectors form an open subset of the tangent bundle.
* `TauCeti.Manifold.LorentzianMetric.TimelikeVectorField.exists_contMDiff_equiv` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.exists_contMDiff_mk_eq`: on a Hausdorff
  σ-compact manifold, every timelike vector field is equivalent to a `C^∞` one, so every time
  orientation has a `C^∞` representative.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.existsUnique_isFutureTimelike_iff_mem`: on a
  paracompact Hausdorff manifold, a choice of a time cone at every point that locally contains the
  values of continuous vector fields comes from exactly one time orientation.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 5, the section on
  timecones and time orientations.
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), §1.7.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  (g : LorentzianMetric I M k)

/-- A *timelike vector field* of a Lorentzian metric `g`: a continuous section of the tangent
bundle that is timelike for `g` at every point. -/
structure TimelikeVectorField where
  /-- The underlying section of the tangent bundle. -/
  toFun : (x : M) → TangentSpace I x
  /-- The field is a continuous section of the tangent bundle. -/
  continuous_toFun : Continuous fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (toFun x)
  /-- The field is timelike at every point. -/
  isTimelike_toFun (x : M) : (g x).toBilinForm.IsTimelike (toFun x)

namespace TimelikeVectorField

variable {g}

instance : CoeFun g.TimelikeVectorField fun _ ↦ (x : M) → TangentSpace I x where
  coe := toFun

/-- A timelike vector field is a continuous section of the tangent bundle. -/
theorem continuous (T : g.TimelikeVectorField) :
    Continuous fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (T x) :=
  T.continuous_toFun

/-- A timelike vector field is timelike at every point. -/
theorem isTimelike (T : g.TimelikeVectorField) (x : M) : (g x).toBilinForm.IsTimelike (T x) :=
  T.isTimelike_toFun x

/-- A timelike vector field pairs negatively with itself. -/
theorem apply_self_neg (T : g.TimelikeVectorField) (x : M) : g x (T x) (T x) < 0 := by
  simpa using LinearMap.BilinForm.isTimelike_iff.mp (T.isTimelike x)

@[ext]
theorem ext {T T' : g.TimelikeVectorField} (h : ∀ x, T x = T' x) : T = T' := by
  cases T
  cases T'
  congr
  exact funext h

/-- The pairing of two timelike vector fields is continuous. -/
protected theorem continuous_apply (T T' : g.TimelikeVectorField) :
    Continuous fun x ↦ g x (T x) (T' x) := by
  simpa only [val_apply] using g.val.continuous_apply T.continuous T'.continuous

/-- Two timelike vector fields are nowhere orthogonal. -/
theorem apply_ne_zero (T T' : g.TimelikeVectorField) (x : M) : g x (T x) (T' x) ≠ 0 := by
  simpa using (g.isLorentzian x).apply_ne_zero (T.isTimelike x) (T'.isTimelike x).isCausal

/-- The set where two timelike vector fields pair negatively is clopen: the pairing is
continuous and never vanishes. -/
theorem isClopen_setOf_apply_neg (T T' : g.TimelikeVectorField) :
    IsClopen {x | g x (T x) (T' x) < 0} := by
  refine ⟨?_, isOpen_lt (T.continuous_apply T') continuous_const⟩
  have : {x | g x (T x) (T' x) < 0} = {x | g x (T x) (T' x) ≤ 0} :=
    Set.ext fun x ↦ (T.apply_ne_zero T' x).le_iff_lt.symm
  rw [this]
  exact isClosed_le (T.continuous_apply T') continuous_const

/-- The negative of a timelike vector field. -/
instance : Neg g.TimelikeVectorField where
  neg T :=
    { toFun := -⇑T
      continuous_toFun := T.continuous.neg_section ℝ
      isTimelike_toFun := fun x ↦ by
        simpa [LinearMap.BilinForm.isTimelike_iff] using T.isTimelike x }

@[simp]
theorem neg_apply (T : g.TimelikeVectorField) (x : M) : (-T) x = -T x :=
  (rfl)

instance : InvolutiveNeg g.TimelikeVectorField where
  neg_neg T := ext fun x ↦ by simp

/-- Two timelike vector fields are equivalent when they pair negatively at every point, that is,
when they lie in the same time cone at every point. -/
instance setoid : Setoid g.TimelikeVectorField where
  r T T' := ∀ x, g x (T x) (T' x) < 0
  iseqv :=
    { refl := fun T x ↦ T.apply_self_neg x
      symm := fun {T T'} h x ↦ by
        rw [g.apply_comm]
        exact h x
      trans := fun {T T' T''} h h' x ↦ by
        simpa using (g.isLorentzian x).neg_of_neg_of_neg (T.isTimelike x).isCausal
          (T'.isTimelike x) (T''.isTimelike x) (by simpa using h x) (by simpa using h' x) }

/-- Two timelike vector fields are equivalent iff they pair negatively at every point. -/
theorem equiv_iff {T T' : g.TimelikeVectorField} : T ≈ T' ↔ ∀ x, g x (T x) (T' x) < 0 :=
  Iff.rfl

section ModelSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a normed space `F`, viewed as a manifold modelled on itself, a vector `v : F` that is
timelike for a Lorentzian metric `g` at every point is a timelike vector field of `g`, the
constant field with value `v`. -/
def const (g : LorentzianMetric 𝓘(ℝ, F) F k) (v : F) (hv : ∀ x, (g x).toBilinForm.IsTimelike v) :
    g.TimelikeVectorField where
  toFun _ := v
  continuous_toFun :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, F) v 0).continuous
  isTimelike_toFun := hv

@[simp]
theorem const_apply (g : LorentzianMetric 𝓘(ℝ, F) F k) (v : F)
    (hv : ∀ x, (g x).toBilinForm.IsTimelike v) (x : F) : const g v hv x = v :=
  (rfl)

end ModelSpace

end TimelikeVectorField

/-- A *time orientation* of a Lorentzian metric: an equivalence class of timelike vector fields,
two fields being equivalent when they pair negatively at every point. -/
def TimeOrientation : Type _ :=
  Quotient (TimelikeVectorField.setoid (g := g))

namespace TimeOrientation

variable {g}

/-- The time orientation of a timelike vector field. -/
def mk (T : g.TimelikeVectorField) : g.TimeOrientation :=
  Quotient.mk _ T

/-- Two timelike vector fields define the same time orientation iff they pair negatively at
every point. -/
theorem mk_eq_mk_iff {T T' : g.TimelikeVectorField} :
    mk T = mk T' ↔ ∀ x, g x (T x) (T' x) < 0 :=
  Quotient.eq

/-- Every time orientation is the time orientation of a timelike vector field. -/
theorem exists_mk_eq (τ : g.TimeOrientation) : ∃ T, mk T = τ :=
  Quotient.exists_rep τ

/-- Induction principle for time orientations: it suffices to prove a property for the time
orientation of each timelike vector field. -/
@[elab_as_elim]
protected theorem ind {motive : g.TimeOrientation → Prop} (h : ∀ T, motive (mk T))
    (τ : g.TimeOrientation) : motive τ :=
  Quotient.ind h τ

/-- Define a function on time orientations from a function on timelike vector fields that takes
the same value on equivalent fields. -/
def lift {α : Sort*} (f : g.TimelikeVectorField → α) (hf : ∀ T T', T ≈ T' → f T = f T') :
    g.TimeOrientation → α :=
  Quotient.lift f hf

@[simp]
theorem lift_mk {α : Sort*} (f : g.TimelikeVectorField → α) (hf : ∀ T T', T ≈ T' → f T = f T')
    (T : g.TimelikeVectorField) : lift f hf (mk T) = f T :=
  (rfl)

/-- The opposite of a time orientation `[T]` is `[-T]`. -/
instance : Neg g.TimeOrientation where
  neg := lift (fun T ↦ mk (-T)) fun _ _ h ↦ mk_eq_mk_iff.mpr fun x ↦ by
    simpa using TimelikeVectorField.equiv_iff.mp h x

@[simp]
theorem neg_mk (T : g.TimelikeVectorField) : -mk T = mk (-T) :=
  lift_mk _ _ T

instance : InvolutiveNeg g.TimeOrientation where
  neg_neg τ := by
    induction τ using TimeOrientation.ind
    simp

/-- On a preconnected manifold, two timelike vector fields define the same time orientation as
soon as they pair negatively at one point. -/
theorem mk_eq_mk_iff_apply_neg [PreconnectedSpace M] {T T' : g.TimelikeVectorField} (x : M) :
    mk T = mk T' ↔ g x (T x) (T' x) < 0 := by
  refine ⟨fun h ↦ mk_eq_mk_iff.mp h x, fun h ↦ mk_eq_mk_iff.mpr fun y ↦ ?_⟩
  exact Set.eq_univ_iff_forall.mp ((T.isClopen_setOf_apply_neg T').eq_univ ⟨x, h⟩) y

/-- No time orientation of a nonempty manifold is its own opposite. -/
theorem neg_ne_self [Nonempty M] (τ : g.TimeOrientation) : -τ ≠ τ := by
  induction τ using TimeOrientation.ind with | h T => ?_
  intro h
  rw [neg_mk] at h
  obtain ⟨x⟩ := ‹Nonempty M›
  have := mk_eq_mk_iff.mp h x
  simp only [TimelikeVectorField.neg_apply, map_neg, neg_apply,
    neg_lt_zero] at this
  exact (T.apply_self_neg x).not_gt this

/-- On a preconnected manifold, every time orientation is `τ` or its opposite `-τ`. -/
theorem eq_or_eq_neg [PreconnectedSpace M] (τ τ' : g.TimeOrientation) : τ' = τ ∨ τ' = -τ := by
  induction τ using TimeOrientation.ind with | h T => ?_
  induction τ' using TimeOrientation.ind with | h T' => ?_
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · exact Or.inl (mk_eq_mk_iff.mpr fun y ↦ hM.elim y)
  rw [neg_mk, mk_eq_mk_iff_apply_neg x, mk_eq_mk_iff_apply_neg x]
  rcases (T'.apply_ne_zero T x).lt_or_gt with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa using h)

/-- **A connected time-orientable manifold has exactly two time orientations**, `τ` and `-τ`. -/
theorem card_eq_two [ConnectedSpace M] [Nonempty g.TimeOrientation] :
    Nat.card g.TimeOrientation = 2 := by
  obtain ⟨τ⟩ := ‹Nonempty g.TimeOrientation›
  refine Nat.card_eq_two_iff.mpr ⟨τ, -τ, (neg_ne_self τ).symm, eq_univ_of_forall fun τ' ↦ ?_⟩
  rcases eq_or_eq_neg τ τ' with rfl | rfl <;> simp

/-! ### Future-directed vectors -/

/-- A tangent vector `v` is *future-directed causal* for a time orientation `τ` when it is
causal and pairs negatively with a timelike vector field representing `τ`; by
`TimeOrientation.isFutureCausal_mk_iff` this does not depend on the representative. The
past-directed causal vectors are the future-directed causal vectors of `-τ`. -/
def IsFutureCausal (τ : g.TimeOrientation) {x : M} (v : TangentSpace I x) : Prop :=
  ∃ T : g.TimelikeVectorField, mk T = τ ∧ (g x).toBilinForm.IsCausal v ∧ g x v (T x) < 0

/-- A tangent vector is *future-directed timelike* for a time orientation when it is timelike
and future-directed causal. -/
def IsFutureTimelike (τ : g.TimeOrientation) {x : M} (v : TangentSpace I x) : Prop :=
  (g x).toBilinForm.IsTimelike v ∧ τ.IsFutureCausal v

variable {τ : g.TimeOrientation} {x : M} {v w : TangentSpace I x}

/-- A vector is future-directed timelike iff it is timelike and future-directed causal. -/
theorem isFutureTimelike_iff :
    τ.IsFutureTimelike v ↔ (g x).toBilinForm.IsTimelike v ∧ τ.IsFutureCausal v :=
  Iff.rfl

/-- A vector is future-directed causal for `[T]` iff it is causal and pairs negatively with
`T`. -/
@[simp]
theorem isFutureCausal_mk_iff {T : g.TimelikeVectorField} :
    (mk T).IsFutureCausal v ↔ (g x).toBilinForm.IsCausal v ∧ g x v (T x) < 0 := by
  refine ⟨fun ⟨T', hT', hv, hvT'⟩ ↦ ⟨hv, ?_⟩, fun h ↦ ⟨T, rfl, h⟩⟩
  exact (g.isLorentzian x).neg_of_neg_of_neg hv (T'.isTimelike x) (T.isTimelike x) hvT'
    (mk_eq_mk_iff.mp hT' x)

/-- A vector is future-directed timelike for `[T]` iff it is timelike and pairs negatively with
`T`. -/
@[simp]
theorem isFutureTimelike_mk_iff {T : g.TimelikeVectorField} :
    (mk T).IsFutureTimelike v ↔ (g x).toBilinForm.IsTimelike v ∧ g x v (T x) < 0 := by
  rw [isFutureTimelike_iff, isFutureCausal_mk_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.isCausal, h.2⟩⟩

/-- The future-directed timelike vectors of `[T]` at `x` are the time cone of `T x`. -/
theorem isFutureTimelike_mk_iff_mem_timeCone {T : g.TimelikeVectorField} :
    (mk T).IsFutureTimelike v ↔ v ∈ (g x).toBilinForm.timeCone (T x) := by
  rw [isFutureTimelike_mk_iff, LinearMap.BilinForm.mem_timeCone, g.toBilinForm_apply_comm]

/-- A timelike vector field is future-directed timelike for its own time orientation. -/
theorem isFutureTimelike_mk_apply (T : g.TimelikeVectorField) (x : M) :
    (mk T).IsFutureTimelike (T x) :=
  isFutureTimelike_mk_iff.mpr ⟨T.isTimelike x, T.apply_self_neg x⟩

theorem IsFutureCausal.isCausal (hv : τ.IsFutureCausal v) : (g x).toBilinForm.IsCausal v := by
  obtain ⟨T, rfl, hv, -⟩ := hv
  exact hv

theorem IsFutureTimelike.isTimelike (hv : τ.IsFutureTimelike v) :
    (g x).toBilinForm.IsTimelike v :=
  (isFutureTimelike_iff.mp hv).1

theorem IsFutureTimelike.isFutureCausal (hv : τ.IsFutureTimelike v) : τ.IsFutureCausal v :=
  (isFutureTimelike_iff.mp hv).2

/-- A future-directed causal vector is nonzero. -/
theorem IsFutureCausal.ne_zero (hv : τ.IsFutureCausal v) : v ≠ 0 :=
  hv.isCausal.ne_zero

/-- A future-directed timelike vector is nonzero. -/
theorem IsFutureTimelike.ne_zero (hv : τ.IsFutureTimelike v) : v ≠ 0 :=
  hv.isFutureCausal.ne_zero

/-- A vector is future-directed causal for the opposite orientation iff its negative is
future-directed causal. -/
theorem isFutureCausal_neg_iff : (-τ).IsFutureCausal v ↔ τ.IsFutureCausal (-v) := by
  induction τ using TimeOrientation.ind with | h T => ?_
  simp [LinearMap.BilinForm.isCausal_iff]

/-- A vector is future-directed timelike for the opposite orientation iff its negative is
future-directed timelike. -/
theorem isFutureTimelike_neg_iff : (-τ).IsFutureTimelike v ↔ τ.IsFutureTimelike (-v) := by
  simp only [isFutureTimelike_iff, isFutureCausal_neg_iff, LinearMap.BilinForm.isTimelike_iff,
    map_neg, LinearMap.neg_apply, neg_neg]

/-- **A causal vector is future-directed for exactly one of `τ` and `-τ`.** -/
theorem isFutureCausal_neg_iff_not (hv : (g x).toBilinForm.IsCausal v) :
    (-τ).IsFutureCausal v ↔ ¬τ.IsFutureCausal v := by
  induction τ using TimeOrientation.ind with | h T => ?_
  have h := (g.isLorentzian x).apply_ne_zero (T.isTimelike x) hv
  rw [g.toBilinForm_apply_comm] at h
  simp [hv, h.symm.le_iff_lt]

/-- **A timelike vector is future-directed for exactly one of `τ` and `-τ`.** -/
theorem isFutureTimelike_neg_iff_not (hv : (g x).toBilinForm.IsTimelike v) :
    (-τ).IsFutureTimelike v ↔ ¬τ.IsFutureTimelike v := by
  simp only [isFutureTimelike_iff, hv, true_and, isFutureCausal_neg_iff_not hv.isCausal]

/-- **A future-directed causal vector and a future-directed timelike vector pair
negatively.** -/
theorem IsFutureCausal.apply_neg (hv : τ.IsFutureCausal v) (hw : τ.IsFutureTimelike w) :
    g x v w < 0 := by
  induction τ using TimeOrientation.ind with | h T => ?_
  rw [isFutureCausal_mk_iff] at hv
  rw [isFutureTimelike_mk_iff] at hw
  exact (g.isLorentzian x).neg_of_neg_of_neg hv.1 (T.isTimelike x) hw.1 hv.2
    ((g.toBilinForm_apply_comm x _ _).trans_lt hw.2)

/-- Two future-directed causal vectors pair nonpositively. -/
theorem IsFutureCausal.apply_nonpos (hv : τ.IsFutureCausal v) (hw : τ.IsFutureCausal w) :
    g x v w ≤ 0 := by
  induction τ using TimeOrientation.ind with | h T => ?_
  rw [isFutureCausal_mk_iff, LinearMap.BilinForm.isCausal_iff] at hv hw
  exact (g.isLorentzian x).apply_nonpos_of_apply_neg_of_apply_neg (T.isTimelike x) hv.1.1 hw.1.1
    ((g.toBilinForm_apply_comm x _ _).trans_lt hv.2)
    ((g.toBilinForm_apply_comm x _ _).trans_lt hw.2)

/-- **The sum of two future-directed causal vectors is future-directed causal.** -/
theorem IsFutureCausal.add (hv : τ.IsFutureCausal v) (hw : τ.IsFutureCausal w) :
    τ.IsFutureCausal (v + w) := by
  induction τ using TimeOrientation.ind with | h T => ?_
  rw [isFutureCausal_mk_iff, LinearMap.BilinForm.isCausal_iff] at hv hw
  rw [isFutureCausal_mk_iff, map_add, add_apply]
  exact ⟨(g.isLorentzian x).isCausal_add_of_apply_neg_of_apply_neg (T.isTimelike x) hv.1.1 hw.1.1
    ((g.toBilinForm_apply_comm x _ _).trans_lt hv.2)
    ((g.toBilinForm_apply_comm x _ _).trans_lt hw.2), add_neg hv.2 hw.2⟩

/-- The sum of a future-directed timelike vector and a future-directed causal vector is
future-directed timelike. -/
theorem IsFutureTimelike.add (hv : τ.IsFutureTimelike v) (hw : τ.IsFutureCausal w) :
    τ.IsFutureTimelike (v + w) := by
  induction τ using TimeOrientation.ind with | h T => ?_
  rw [isFutureTimelike_mk_iff_mem_timeCone] at hv ⊢
  rw [isFutureCausal_mk_iff, LinearMap.BilinForm.isCausal_iff] at hw
  exact (g.isLorentzian x).add_mem_timeCone_of_apply_neg (T.isTimelike x) hv hw.1.1
    ((g.toBilinForm_apply_comm x _ _).trans_lt hw.2)

/-- Positive multiples of future-directed causal vectors are future-directed causal. -/
theorem IsFutureCausal.smul {c : ℝ} (hc : 0 < c) (hv : τ.IsFutureCausal v) :
    τ.IsFutureCausal (c • v) := by
  induction τ using TimeOrientation.ind with | h T => ?_
  rw [isFutureCausal_mk_iff] at hv ⊢
  refine ⟨(LinearMap.BilinForm.isCausal_smul_iff hc.ne').mpr hv.1, ?_⟩
  rw [map_smul, smul_apply, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hc hv.2

/-- A positive multiple of a vector is future-directed causal exactly when the vector is. -/
theorem isFutureCausal_smul_iff {c : ℝ} (hc : 0 < c) :
    τ.IsFutureCausal (c • v) ↔ τ.IsFutureCausal v := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv.smul hc⟩
  simpa only [inv_smul_smul₀ hc.ne'] using hv.smul (inv_pos.2 hc)

/-- Positive multiples of future-directed timelike vectors are future-directed timelike. -/
theorem IsFutureTimelike.smul {c : ℝ} (hc : 0 < c) (hv : τ.IsFutureTimelike v) :
    τ.IsFutureTimelike (c • v) :=
  isFutureTimelike_iff.mpr ⟨(LinearMap.BilinForm.isTimelike_smul_iff hc.ne').mpr hv.isTimelike,
    hv.isFutureCausal.smul hc⟩

/-- **The future-directed timelike vectors form an open subset of the tangent bundle**, for a
metric of any class `C^k`, continuous metrics included. -/
theorem isOpen_setOf_isFutureTimelike (τ : g.TimeOrientation) :
    IsOpen {p : TangentBundle I M | τ.IsFutureTimelike p.snd} := by
  induction τ using TimeOrientation.ind with | h T => ?_
  -- Pairing the fibre component of a point of `TM` with a continuous field along the projection.
  have hcont {Z : (p : TangentBundle I M) → TangentSpace I p.proj}
      (hZ : Continuous fun p ↦ TotalSpace.mk' E (E := TangentSpace I) p.proj (Z p)) :
      Continuous fun p : TangentBundle I M ↦ g p.proj p.snd (Z p) := by
    refine continuous_iff_continuousAt.2 fun p ↦ (continuousWithinAt_univ _ _).1 ?_
    simpa only [val_apply] using g.val.continuousWithinAt_apply_along (F := TotalSpace.proj)
      continuous_id.continuousWithinAt hZ.continuousWithinAt
  have hset : {p : TangentBundle I M | (mk T).IsFutureTimelike p.snd} =
      {p | g p.proj p.snd p.snd < 0} ∩ {p | g p.proj p.snd (T p.proj) < 0} := by
    ext p
    simp [LinearMap.BilinForm.isTimelike_iff]
  rw [hset]
  exact (isOpen_lt (hcont continuous_id) continuous_const).inter
    (isOpen_lt (hcont (T.continuous.comp (FiberBundle.continuous_proj E (TangentSpace I))))
      continuous_const)

end TimeOrientation

/-! ### Smooth representatives -/

section Smooth

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- **Every timelike vector field is equivalent to a smooth one** on a Hausdorff σ-compact
manifold: there is a `C^∞` timelike vector field lying in the time cone of `T` at every point. The
metric may be of any class `C^k`, continuous metrics included. -/
theorem TimelikeVectorField.exists_contMDiff_equiv (T : g.TimelikeVectorField) :
    ∃ T' : g.TimelikeVectorField,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (T' x)) ∧
        T' ≈ T := by
  -- The time cones of `T` are convex, so a smooth partition of unity glues local smooth fields
  -- lying in them. Near each `x₀`, the extension `FiberBundle.extend E (T x₀)` of `T x₀` by the
  -- tangent-bundle trivialization at `x₀` is such a local field.
  have hloc (x₀ : M) : ∃ U ∈ 𝓝 x₀, ∃ S : (x : M) → TangentSpace I x,
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) y (S y))
        U ∧ ∀ y ∈ U, S y ∈ (g y).toBilinForm.timeCone (T y) := by
    let S : (x : M) → TangentSpace I x := FiberBundle.extend E (T x₀)
    obtain ⟨U, hU, hS⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E (T x₀)
    have hcont := hS.continuousOn.continuousAt hU
    have hSS : ∀ᶠ y in 𝓝 x₀, g y (S y) (S y) < 0 := by
      simpa only [val_apply] using (g.val.continuousAt_apply hcont hcont).eventually_lt
        continuousAt_const (by simpa [S] using T.apply_self_neg x₀)
    have hTS : ∀ᶠ y in 𝓝 x₀, g y (T y) (S y) < 0 := by
      simpa only [val_apply] using
        (g.val.continuousAt_apply T.continuous.continuousAt hcont).eventually_lt
          continuousAt_const (by simpa [S] using T.apply_self_neg x₀)
    refine ⟨_, Filter.inter_mem hU (Filter.inter_mem hSS hTS), S, hS.mono inter_subset_left,
      fun y ⟨_, hy₁, hy₂⟩ ↦ ?_⟩
    simpa [LinearMap.BilinForm.mem_timeCone, LinearMap.BilinForm.isTimelike_iff] using
      ⟨hy₁, hy₂⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (F_fiber := E) (n := ⊤)
    (TangentSpace I : M → Type _) (fun x ↦ (g x).toBilinForm.timeCone (T x))
    (fun x ↦ (g.isLorentzian x).convex_timeCone (T.isTimelike x).isCausal) hloc
  refine ⟨⟨s, s.contMDiff.continuous, fun x ↦ (LinearMap.BilinForm.mem_timeCone.mp (hs x)).1⟩,
    s.contMDiff, fun x ↦ ?_⟩
  simpa [g.toBilinForm_apply_comm] using (LinearMap.BilinForm.mem_timeCone.mp (hs x)).2

/-- **Every time orientation has a smooth representative** on a Hausdorff σ-compact manifold:
it is the time orientation of a `C^∞` timelike vector field. -/
theorem TimeOrientation.exists_contMDiff_mk_eq (τ : g.TimeOrientation) :
    ∃ T : g.TimelikeVectorField,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (T x)) ∧
        TimeOrientation.mk T = τ := by
  induction τ using TimeOrientation.ind with | h T => ?_
  obtain ⟨T', hT', hT'T⟩ := T.exists_contMDiff_equiv
  exact ⟨T', hT', mk_eq_mk_iff.mpr (TimelikeVectorField.equiv_iff.mp hT'T)⟩

end Smooth

/-! ### Time orientations as continuous choices of time cones -/

/-- The set of points of an open set where a vector field continuous on this set is timelike is
open. -/
theorem isOpen_inter_setOf_isTimelike {U : Set M} (hU : IsOpen U) {S : (x : M) → TangentSpace I x}
    (hS : ContinuousOn (fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (S x)) U) :
    IsOpen (U ∩ {x | (g x).toBilinForm.IsTimelike (S x)}) := by
  simp only [LinearMap.BilinForm.isTimelike_iff, ContinuousLinearMap.toBilinForm_apply]
  refine ContinuousOn.isOpen_inter_preimage (f := fun x ↦ g x (S x) (S x)) (t := Iio 0)
    (fun x hx ↦ ?_) hU isOpen_Iio
  have hSx := hS.continuousAt (hU.mem_nhds hx)
  simpa only [val_apply] using (g.val.continuousAt_apply hSx hSx).continuousWithinAt

namespace TimeOrientation

variable {g}

/-- At every point some tangent vector is future-directed timelike. -/
theorem exists_isFutureTimelike (τ : g.TimeOrientation) (x : M) :
    ∃ v : TangentSpace I x, τ.IsFutureTimelike v := by
  induction τ using TimeOrientation.ind with | h T => ?_
  exact ⟨T x, isFutureTimelike_mk_apply T x⟩

/-- A vector is future-directed causal exactly when it is causal and pairs negatively with a given
future-directed timelike vector. -/
theorem IsFutureTimelike.isFutureCausal_iff {τ : g.TimeOrientation} {x : M}
    {v w : TangentSpace I x} (hw : τ.IsFutureTimelike w) :
    τ.IsFutureCausal v ↔ (g x).toBilinForm.IsCausal v ∧ g x v w < 0 := by
  refine ⟨fun hv ↦ ⟨hv.isCausal, hv.apply_neg hw⟩, fun ⟨hv, hvw⟩ ↦ ?_⟩
  induction τ using TimeOrientation.ind with | h T => ?_
  rw [isFutureTimelike_mk_iff] at hw
  exact isFutureCausal_mk_iff.mpr
    ⟨hv, (g.isLorentzian x).neg_of_neg_of_neg hv hw.1 (T.isTimelike x) hvw hw.2⟩

/-- A vector is future-directed causal exactly when its square is nonpositive and it pairs
negatively with a given future-directed timelike vector. -/
theorem IsFutureTimelike.isFutureCausal_iff_apply_self_nonpos {τ : g.TimeOrientation} {x : M}
    {v w : TangentSpace I x} (hw : τ.IsFutureTimelike w) :
    τ.IsFutureCausal v ↔ g x v v ≤ 0 ∧ g x v w < 0 := by
  rw [hw.isFutureCausal_iff, LinearMap.BilinForm.isCausal_iff]
  refine ⟨fun ⟨⟨h, _⟩, hvw⟩ ↦ ⟨h, hvw⟩, fun ⟨h, hvw⟩ ↦ ⟨⟨h, ?_⟩, hvw⟩⟩
  rintro rfl
  simp at hvw

/-- A vector is future-directed causal exactly when it is causal and pairs negatively with every
future-directed timelike vector. -/
theorem isFutureCausal_iff_forall {τ : g.TimeOrientation} {x : M} {v : TangentSpace I x} :
    τ.IsFutureCausal v ↔
      (g x).toBilinForm.IsCausal v ∧
        ∀ w : TangentSpace I x, τ.IsFutureTimelike w → g x v w < 0 := by
  obtain ⟨w, hw⟩ := τ.exists_isFutureTimelike x
  exact ⟨fun hv ↦ ⟨hv.isCausal, fun _ hu ↦ hv.apply_neg hu⟩,
    fun ⟨hv, h⟩ ↦ hw.isFutureCausal_iff.mpr ⟨hv, h w hw⟩⟩

/-- The future-directed timelike vectors at a point form the time cone of any one of them. -/
theorem setOf_isFutureTimelike_eq_timeCone {τ : g.TimeOrientation} {x : M} {v : TangentSpace I x}
    (hv : τ.IsFutureTimelike v) :
    {w : TangentSpace I x | τ.IsFutureTimelike w} = (g x).toBilinForm.timeCone v := by
  induction τ using TimeOrientation.ind with | h T => ?_
  rw [isFutureTimelike_mk_iff_mem_timeCone] at hv
  rw [(g.isLorentzian x).timeCone_eq_timeCone_of_mem
    (LinearMap.BilinForm.isTimelike_iff.mp (T.isTimelike x)).le hv]
  exact Set.ext fun w ↦ isFutureTimelike_mk_iff_mem_timeCone

/-- Two time orientations are equal if every future-directed timelike vector of the first is
future-directed timelike for the second. -/
theorem eq_of_forall_isFutureTimelike {τ τ' : g.TimeOrientation}
    (h : ∀ (x : M) (v : TangentSpace I x), τ.IsFutureTimelike v → τ'.IsFutureTimelike v) :
    τ = τ' := by
  induction τ using TimeOrientation.ind with | h T => ?_
  induction τ' using TimeOrientation.ind with | h T' => ?_
  exact mk_eq_mk_iff.mpr fun x ↦
    (isFutureTimelike_mk_iff.mp (h x (T x) (isFutureTimelike_mk_apply T x))).2

/-- **A continuous choice of time cones is a time orientation.** Let `C x` be a time cone of `g` at
every point `x` of a paracompact Hausdorff manifold, such that near every point there is a
continuous vector field with values in the cones `C`. Then there is exactly one time orientation
whose future-directed timelike vectors at `x` are the vectors of `C x`. The local fields are glued
by a partition of unity, the time cones being convex. -/
theorem existsUnique_isFutureTimelike_iff_mem [T2Space M] [ParacompactSpace M]
    (C : (x : M) → Set (TangentSpace I x))
    (hC : ∀ x, ∃ v, (g x).toBilinForm.IsTimelike v ∧ C x = (g x).toBilinForm.timeCone v)
    (hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ S : (x : M) → TangentSpace I x,
      ContinuousOn (fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (S x)) U ∧
        ∀ y ∈ U, S y ∈ C y) :
    ∃! τ : g.TimeOrientation, ∀ (x : M) (v : TangentSpace I x),
      τ.IsFutureTimelike v ↔ v ∈ C x := by
  have hconv (x : M) : Convex ℝ (C x) := by
    obtain ⟨v, hv, hCv⟩ := hC x
    rw [hCv]
    exact (g.isLorentzian x).convex_timeCone hv.isCausal
  obtain ⟨T, hT, hTC⟩ := exists_continuous_section_forall_mem_convex_of_local (F := E) C hconv hloc
  have key (x : M) : (g x).toBilinForm.IsTimelike (T x) ∧
      C x = (g x).toBilinForm.timeCone (T x) := by
    obtain ⟨v, hv, hCv⟩ := hC x
    have hTx : T x ∈ (g x).toBilinForm.timeCone v := hCv ▸ hTC x
    exact ⟨(LinearMap.BilinForm.mem_timeCone.mp hTx).1, hCv.trans
      ((g.isLorentzian x).timeCone_eq_timeCone_of_mem
        (LinearMap.BilinForm.isTimelike_iff.mp hv).le hTx).symm⟩
  refine ⟨mk ⟨T, hT, fun x ↦ (key x).1⟩, fun x v ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [(key x).2]
    exact isFutureTimelike_mk_iff_mem_timeCone
  · refine eq_of_forall_isFutureTimelike fun x v hv ↦ ?_
    rw [isFutureTimelike_mk_iff_mem_timeCone]
    exact (key x).2 ▸ (hτ x v).mp hv

end TimeOrientation

end TauCeti.Manifold.LorentzianMetric
