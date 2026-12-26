/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Convex
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Homotopy
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Closure
public import TauCeti.Geometry.Manifold.Riemannian.EVariationComparison
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Topology.MappingSpace.FreeLoop.Basic
public import TauCeti.Topology.PathComponent
public import TauCeti.Topology.Homotopy.Homotopic.With
public import TauCeti.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Piecewise
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Minimizer
public import TauCeti.Geometry.Manifold.Riemannian.SecondVariation.ClosedGeodesic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FixedNormal

/-!
# Auxiliary lemmas for local replacement

This module collects the periodic-lift definitions and the reusable proof steps for
`TauCeti.Geometry.Manifold.Riemannian.Synge.LocalReplacement`.

* `loopLift` and its basic properties describe the periodic lift of a free loop.
* `exists_geodesic_segment_piece` and `exists_joined_replacementLoop` are the two steps of the
  local replacement argument: a minimizing geodesic segment inside a strongly convex set, and the
  free homotopy obtained by replacing a subarc by that segment.
* `eVariationOn_Icc_eq_edist_of_joined` compares lengths along a free homotopy.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold.Synge

section Basics

variable {M : Type*} [MetricSpace M]

/-- The periodic lift of a loop to the real line: `t ↦ γ (exp (2π i t))`. -/
@[expose] def loopLift (γ : C(Circle, M)) : ℝ → M :=
  fun t ↦ γ (Circle.exp (2 * Real.pi * t))

/-- The periodic lift has period `1`. -/
theorem loopLift_periodic (γ : C(Circle, M)) : Function.Periodic (loopLift γ) 1 := by
  intro t
  simp only [loopLift]
  rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Circle.exp_add,
    Circle.exp_two_pi, mul_one]

/-- On the unit interval the periodic lift agrees with the loop composed with `unitToCircle`. -/
theorem loopLift_apply_unitInterval (γ : C(Circle, M)) (t : unitInterval) :
    loopLift γ t = γ (TauCeti.unitToCircle t) := by
  simp [loopLift, TauCeti.unitToCircle_apply]

/-- The periodic lift is continuous. -/
theorem continuous_loopLift (γ : C(Circle, M)) : Continuous (loopLift γ) :=
  γ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))

theorem loopLift_zero (γ : C(Circle, M)) : loopLift γ 0 = γ 1 := by
  simp [loopLift, Circle.exp_zero]

theorem loopLift_one (γ : C(Circle, M)) : loopLift γ 1 = γ 1 := by
  have h : 2 * Real.pi * 1 = 2 * Real.pi := by ring
  simp [loopLift, h, Circle.exp_two_pi]

theorem loopLift_zero_eq_one (γ : C(Circle, M)) : loopLift γ 0 = loopLift γ 1 := by
  rw [loopLift_zero, loopLift_one]

/-- The free-loop length is the total variation of the periodic lift on `[0, 1]`. -/
theorem freeLoopLength_eq_eVariationOn_loopLift (γ : C(Circle, M)) :
    freeLoopLength γ = eVariationOn (loopLift γ) (Icc 0 1) := by
  rw [TauCeti.freeLoopLength_def]
  have h := eVariationOn.comp_eq_of_monotoneOn (f := loopLift γ) (t := univ)
    (φ := (Subtype.val : unitInterval → ℝ)) (fun _ _ _ _ hxy ↦ hxy)
  have himg : (Subtype.val : unitInterval → ℝ) '' univ = Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨t, -, rfl⟩
      exact t.property
    · intro hx
      exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  rw [himg] at h
  have hcomp : (γ.comp TauCeti.unitToCircle : unitInterval → M) =
      loopLift γ ∘ Subtype.val := by
    funext t
    exact (loopLift_apply_unitInterval γ t).symm
  rw [hcomp, h]

/-- On a subinterval `[a,b] ⊆ [0,1]`, the variation of the periodic lift is the variation of the
closed unit-interval path. -/
lemma eVariationOn_loopLift_Icc_of_mem (γ : C(Circle, M)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    eVariationOn (loopLift γ) (Icc a b) =
      eVariationOn (γ.comp TauCeti.unitToCircle)
        (Icc (⟨a, ha⟩ : unitInterval) (⟨b, hb⟩ : unitInterval)) := by
  let aI : unitInterval := ⟨a, ha⟩
  let bI : unitInterval := ⟨b, hb⟩
  have h := eVariationOn.comp_eq_of_monotoneOn (f := loopLift γ) (t := Icc aI bI)
    (φ := (Subtype.val : unitInterval → ℝ))
    ((Subtype.val_monotone _).monotoneOn (Icc aI bI))
  have himg : (Subtype.val : unitInterval → ℝ) '' Icc aI bI = Icc a b := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht.1, ht.2⟩
    · intro hx
      have hx0 : 0 ≤ x := le_trans ha.1 hx.1
      have hx1 : x ≤ 1 := le_trans hx.2 hb.2
      refine ⟨⟨x, hx0, hx1⟩, ⟨?_, ?_⟩, rfl⟩
      · exact hx.1
      · exact hx.2
  rw [himg] at h
  have hcomp : (loopLift γ ∘ Subtype.val : unitInterval → M) =
      γ.comp TauCeti.unitToCircle := by
    funext t
    exact loopLift_apply_unitInterval γ t
  rw [hcomp] at h
  exact h.symm

end Basics

section Rotations

variable {M : Type*} [MetricSpace M]

/-- Precomposition of a loop with a rotation of the circle. -/
@[expose] def rotateLoop (θ : ℝ) (γ : C(Circle, M)) : C(Circle, M) :=
  γ.comp ⟨fun z ↦ Circle.exp (2 * Real.pi * θ) * z, continuous_const.mul continuous_id⟩

theorem loopLift_rotateLoop (θ : ℝ) (γ : C(Circle, M)) (t : ℝ) :
    loopLift (rotateLoop θ γ) t = loopLift γ (t + θ) := by
  simp only [loopLift, rotateLoop, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  have h : 2 * Real.pi * (t + θ) = 2 * Real.pi * t + 2 * Real.pi * θ := by ring
  rw [h, Circle.exp_add]
  rw [mul_comm (Circle.exp (2 * Real.pi * θ)) (Circle.exp (2 * Real.pi * t))]

/-- Shift invariance of the variation of the periodic lift under integer translations. -/
lemma eVariationOn_loopLift_Icc_add_int (γ : C(Circle, M)) (n : ℤ) (a b : ℝ) :
    eVariationOn (loopLift γ) (Icc (a + (n : ℝ)) (b + (n : ℝ))) =
      eVariationOn (loopLift γ) (Icc a b) := by
  simpa using (loopLift_periodic γ).eVariationOn_Icc_add_int_mul n a b

private lemma eVariationOn_loopLift_Icc_eq_of_subinterval_le
    (γ : C(Circle, M)) {L : ℝ}
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))))
    {a b : ℝ} {k : ℤ} (hab : a ≤ b) (hk_le : (k : ℝ) ≤ a)
    (hk_lt : a < (k : ℝ) + 1) (hle : b ≤ (k : ℝ) + 1) :
    eVariationOn (loopLift γ) (Icc a b) = ENNReal.ofReal (L * (b - a)) := by
  have ha0 : 0 ≤ a - k := by linarith
  have ha1 : a - k ≤ 1 := by linarith
  have hshift : eVariationOn (loopLift γ) (Icc a b) =
      eVariationOn (loopLift γ) (Icc (a - k) (b - k)) := by
    have h := eVariationOn_loopLift_Icc_add_int γ (-k) a b
    rw [show a + ((-k : ℤ) : ℝ) = a - k by push_cast; ring,
      show b + ((-k : ℤ) : ℝ) = b - k by push_cast; ring] at h
    exact h.symm
  have hb0 : 0 ≤ b - k := by linarith
  have hb1 : b - k ≤ 1 := by linarith
  let sI : unitInterval := ⟨a - k, ha0, ha1⟩
  let tI : unitInterval := ⟨b - k, hb0, hb1⟩
  have hst : sI ≤ tI := by
    change a - k ≤ b - k
    linarith
  have hv := hvar sI tI hst
  have hsub : (tI : ℝ) - (sI : ℝ) = b - a := by
    simp only [sI, tI]
    ring
  rw [hshift, hv, hsub]

private lemma eVariationOn_loopLift_Icc_eq_of_subinterval_gt
    (γ : C(Circle, M)) {L : ℝ} (hL : 0 ≤ L)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))))
    {a b : ℝ} {k : ℤ} (hba : b - a ≤ 1) (hk_le : (k : ℝ) ≤ a)
    (hk_lt : a < (k : ℝ) + 1) (hkb : (k : ℝ) + 1 < b) :
    eVariationOn (loopLift γ) (Icc a b) = ENNReal.ofReal (L * (b - a)) := by
  have ha0 : 0 ≤ a - k := by linarith [hk_le]
  have ha1 : a - k ≤ 1 := by linarith
  -- split the interval at `k + 1`
  have hsplit : eVariationOn (loopLift γ) (Icc a ((k : ℝ) + 1)) +
      eVariationOn (loopLift γ) (Icc ((k : ℝ) + 1) b) =
      eVariationOn (loopLift γ) (Icc a b) := by
    have h := eVariationOn.Icc_add_Icc (f := loopLift γ) (s := univ) (a := a)
      (b := (k : ℝ) + 1) (c := b) (by linarith) hkb.le (mem_univ _)
    simpa using h
  -- left piece: shift `[a, k+1]` to `[a-k, 1]`
  have hleft : eVariationOn (loopLift γ) (Icc a ((k : ℝ) + 1)) =
      eVariationOn (loopLift γ) (Icc (a - k) 1) := by
    have h := eVariationOn_loopLift_Icc_add_int γ (-k) a ((k : ℝ) + 1)
    rw [show a + ((-k : ℤ) : ℝ) = a - k by push_cast; ring,
      show (k : ℝ) + 1 + ((-k : ℤ) : ℝ) = 1 by push_cast; ring] at h
    exact h.symm
  let sI : unitInterval := ⟨a - k, ha0, ha1⟩
  have hleft_eq : eVariationOn (loopLift γ) (Icc a ((k : ℝ) + 1)) =
      ENNReal.ofReal (L * (1 - (a - k))) := by
    rw [hleft]
    have hv := hvar sI 1 (by change a - k ≤ 1; linarith)
    simpa [sI] using hv
  -- right piece: shift `[k+1, b]` to `[0, b-(k+1)]`
  have hright : eVariationOn (loopLift γ) (Icc ((k : ℝ) + 1) b) =
      eVariationOn (loopLift γ) (Icc 0 (b - (k + 1))) := by
    have h := eVariationOn_loopLift_Icc_add_int γ (-(k + 1)) ((k : ℝ) + 1) b
    rw [show (k : ℝ) + 1 + ((-(k + 1) : ℤ) : ℝ) = 0 by push_cast; ring,
      show b + ((-(k + 1) : ℤ) : ℝ) = b - (k + 1) by push_cast; ring] at h
    exact h.symm
  have hb0' : 0 ≤ b - (k + 1) := by linarith
  have hb1' : b - (k + 1) ≤ 1 := by linarith
  let tI : unitInterval := ⟨b - (k + 1), hb0', hb1'⟩
  have hright_eq : eVariationOn (loopLift γ) (Icc ((k : ℝ) + 1) b) =
      ENNReal.ofReal (L * (b - (k + 1))) := by
    rw [hright]
    have hv := hvar 0 tI (by change (0 : ℝ) ≤ b - (k + 1); linarith)
    simpa [tI] using hv
  rw [← hsplit, hleft_eq, hright_eq]
  have hnn1 : 0 ≤ L * (1 - (a - k)) := mul_nonneg hL (by linarith)
  have hnn2 : 0 ≤ L * (b - (k + 1)) := mul_nonneg hL (by linarith)
  rw [← ENNReal.ofReal_add hnn1 hnn2]
  congr 1
  ring

/-- The variation of the periodic lift on an arbitrary interval of length at most `1` is
determined by the constant-speed formula on subintervals of `[0, 1]`. -/
lemma eVariationOn_loopLift_Icc_eq_of_subinterval (γ : C(Circle, M)) {L : ℝ} (hL : 0 ≤ L)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))))
    {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ 1) :
    eVariationOn (loopLift γ) (Icc a b) = ENNReal.ofReal (L * (b - a)) := by
  let k : ℤ := ⌊a⌋
  have hk_le : (k : ℝ) ≤ a := Int.floor_le a
  have hk_lt : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  by_cases hle : b ≤ (k : ℝ) + 1
  · exact eVariationOn_loopLift_Icc_eq_of_subinterval_le γ hvar hab hk_le hk_lt hle
  · exact eVariationOn_loopLift_Icc_eq_of_subinterval_gt γ hL hvar hba hk_le hk_lt
      (lt_of_not_ge hle)

/-- Rotating a minimizer preserves the constant-speed variation formula on subintervals. -/
lemma eVariationOn_loopLift_rotateLoop (γ : C(Circle, M)) (θ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) :
    ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift (rotateLoop θ γ)) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))) := by
  intro s t hst
  have hstR : (s : ℝ) ≤ (t : ℝ) := hst
  have hfun : loopLift (rotateLoop θ γ) = fun u : ℝ ↦ loopLift γ (u + θ) := by
    funext u
    exact loopLift_rotateLoop θ γ u
  rw [hfun]
  have htrans : eVariationOn (fun u : ℝ ↦ loopLift γ (u + θ)) (Icc (s : ℝ) (t : ℝ)) =
      eVariationOn (loopLift γ) (Icc ((s : ℝ) + θ) ((t : ℝ) + θ)) := by
    have h := eVariationOn.comp_eq_of_monotoneOn (f := loopLift γ) (t := Icc (s : ℝ) (t : ℝ))
      (φ := fun u : ℝ ↦ u + θ) (by intro a _ b _ hab; linarith)
    have himg : (fun u : ℝ ↦ u + θ) '' Icc (s : ℝ) (t : ℝ) =
        Icc ((s : ℝ) + θ) ((t : ℝ) + θ) := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · intro hx
        refine ⟨x - θ, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
    rw [himg] at h
    exact h
  rw [htrans]
  have hgen := eVariationOn_loopLift_Icc_eq_of_subinterval γ hL hvar
    (a := (s : ℝ) + θ) (b := (t : ℝ) + θ)
    (by linarith [hstR])
    (by
      have hs0 : (0 : ℝ) ≤ s := s.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      linarith)
  rw [hgen]
  congr 1
  ring

end Rotations

section LocalReplacementHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- A homotopy of arcs on `[a, b]` is extended to a homotopy of the whole loop by keeping the
complement of `[a, b]` fixed. -/
@[expose] noncomputable def piecewiseHomotopy (γ : C(Circle, M)) {a b : ℝ}
    {f g : C(Icc a b, M)} {S : Set (Icc a b)}
    (H : ContinuousMap.HomotopyRel f g S) : unitInterval × unitInterval → M :=
  fun p ↦ if hp : (p.2 : ℝ) ∈ Icc a b then H (p.1, ⟨p.2, hp⟩) else loopLift γ p.2

omit [T2Space M] in
/-- On the region where the path variable lies in `[a, b]`, the piecewise extension agrees with
the original homotopy and is continuous. -/
private lemma continuousOn_piecewiseHomotopy_mem {γ : C(Circle, M)} {a b : ℝ}
    {f g : C(Icc a b, M)} {S : Set (Icc a b)} (H : ContinuousMap.HomotopyRel f g S) :
    ContinuousOn (piecewiseHomotopy γ H)
      {p : unitInterval × unitInterval | (p.2 : ℝ) ∈ Icc a b} := by
  classical
  let A : Set (unitInterval × unitInterval) := {p | (p.2 : ℝ) ∈ Icc a b}
  have hfun : A.domRestrict (piecewiseHomotopy γ H) =
      fun q : A ↦ H (q.val.1, (⟨q.val.2, q.property⟩ : Icc a b)) := by
    funext q
    unfold piecewiseHomotopy
    simp only [Set.domRestrict]
    have hq : (q.val.2 : ℝ) ∈ Icc a b := q.property
    rw [dite_eq_left hq]
  rw [continuousOn_iff_continuous_domRestrict, hfun]
  have h1 : Continuous fun q : A ↦ q.val.1 := by fun_prop
  have h2 : Continuous fun q : A ↦ (⟨q.val.2, q.property⟩ : Icc a b) :=
    Continuous.subtype_mk (by fun_prop : Continuous fun q : A ↦ (q.val.2 : ℝ))
      (fun q : A ↦ q.property)
  exact H.continuous.comp (h1.prodMk h2)

omit [T2Space M] in
/-- On the region where the path variable lies at or below `a`, the piecewise extension agrees
with the periodic lift. -/
private lemma piecewiseHomotopy_eqOn_of_le {γ : C(Circle, M)} {a b : ℝ}
    {f g : C(Icc a b, M)} {S : Set (Icc a b)} (H : ContinuousMap.HomotopyRel f g S)
    (hfS : ∀ z ∈ S, f z = loopLift γ z)
    (hS : ∀ z : Icc a b, (z : ℝ) = a ∨ (z : ℝ) = b → z ∈ S) :
    EqOn (piecewiseHomotopy γ H) (fun p : unitInterval × unitInterval ↦ loopLift γ p.2)
      {p | (p.2 : ℝ) ≤ a} := by
  intro p hp
  unfold piecewiseHomotopy
  dsimp only
  by_cases hmem : (p.2 : ℝ) ∈ Icc a b
  · rw [dite_eq_left hmem]
    have hpa : (p.2 : ℝ) = a := le_antisymm hp hmem.1
    have hmemS : (⟨p.2, hmem⟩ : Icc a b) ∈ S := hS _ (Or.inl hpa)
    rw [H.eq_fst p.1 hmemS, hfS _ hmemS]
  · rw [dite_eq_right hmem]

omit [T2Space M] in
/-- On the region where the path variable lies at or above `b`, the piecewise extension agrees
with the periodic lift. -/
private lemma piecewiseHomotopy_eqOn_of_ge {γ : C(Circle, M)} {a b : ℝ}
    {f g : C(Icc a b, M)} {S : Set (Icc a b)} (H : ContinuousMap.HomotopyRel f g S)
    (hgS : ∀ z ∈ S, g z = loopLift γ z)
    (hS : ∀ z : Icc a b, (z : ℝ) = a ∨ (z : ℝ) = b → z ∈ S) :
    EqOn (piecewiseHomotopy γ H) (fun p : unitInterval × unitInterval ↦ loopLift γ p.2)
      {p | b ≤ (p.2 : ℝ)} := by
  intro p hp
  unfold piecewiseHomotopy
  dsimp only
  by_cases hmem : (p.2 : ℝ) ∈ Icc a b
  · rw [dite_eq_left hmem]
    have hpb : (p.2 : ℝ) = b := le_antisymm hmem.2 hp
    have hmemS : (⟨p.2, hmem⟩ : Icc a b) ∈ S := hS _ (Or.inr hpb)
    rw [H.eq_snd p.1 hmemS, hgS _ hmemS]
  · rw [dite_eq_right hmem]

omit [T2Space M] in
/-- The piecewise extension of a homotopy of arcs is continuous when the arcs agree with the
periodic lift on the relative boundary set. -/
lemma continuous_piecewiseHomotopy {γ : C(Circle, M)} {a b : ℝ}
    {f g : C(Icc a b, M)} {S : Set (Icc a b)} (H : ContinuousMap.HomotopyRel f g S)
    (hfS : ∀ z ∈ S, f z = loopLift γ z) (hgS : ∀ z ∈ S, g z = loopLift γ z)
    (hS : ∀ z : Icc a b, (z : ℝ) = a ∨ (z : ℝ) = b → z ∈ S) :
    Continuous (piecewiseHomotopy γ H) := by
  classical
  let Hloop : unitInterval × unitInterval → M := piecewiseHomotopy γ H
  let A : Set (unitInterval × unitInterval) := {p | (p.2 : ℝ) ∈ Icc a b}
  let B : Set (unitInterval × unitInterval) := {p | (p.2 : ℝ) ≤ a}
  let C : Set (unitInterval × unitInterval) := {p | b ≤ (p.2 : ℝ)}
  have hsnd : Continuous fun p : unitInterval × unitInterval ↦ (p.2 : ℝ) :=
    (continuous_subtypeVal : Continuous (Subtype.val : unitInterval → ℝ)).comp continuous_snd
  have hclosedA : IsClosed A := isClosed_Icc.preimage hsnd
  have hclosedB : IsClosed B := isClosed_le hsnd continuous_const
  have hclosedC : IsClosed C := isClosed_le continuous_const hsnd
  have hcontA : ContinuousOn Hloop A := continuousOn_piecewiseHomotopy_mem H
  have hEqB : EqOn Hloop (fun p : unitInterval × unitInterval ↦ loopLift γ p.2) B :=
    piecewiseHomotopy_eqOn_of_le H hfS hS
  have hEqC : EqOn Hloop (fun p : unitInterval × unitInterval ↦ loopLift γ p.2) C :=
    piecewiseHomotopy_eqOn_of_ge H hgS hS
  have hcont_fun : Continuous fun p : unitInterval × unitInterval ↦ loopLift γ (p.2 : ℝ) :=
    (continuous_loopLift γ).comp hsnd
  have hcontB : ContinuousOn Hloop B :=
    ContinuousOn.congr (f := fun p : unitInterval × unitInterval ↦ loopLift γ (p.2 : ℝ))
      (g := Hloop) (s := B) hcont_fun.continuousOn hEqB
  have hcontC : ContinuousOn Hloop C :=
    ContinuousOn.congr (f := fun p : unitInterval × unitInterval ↦ loopLift γ (p.2 : ℝ))
      (g := Hloop) (s := C) hcont_fun.continuousOn hEqC
  have hcontAC : ContinuousOn Hloop (A ∪ C) := hcontA.union_of_isClosed hcontC hclosedA hclosedC
  have hcover : B ∪ (A ∪ C) = univ := by
    ext p
    simp only [mem_union, mem_univ, iff_true]
    rcases le_total (p.2 : ℝ) a with hp | hp
    · exact Or.inl hp
    · rcases le_total (p.2 : ℝ) b with hp' | hp'
      · exact Or.inr (Or.inl ⟨hp, hp'⟩)
      · exact Or.inr (Or.inr hp')
  have hcontAll : ContinuousOn Hloop univ := by
    rw [← hcover]
    exact hcontB.union_of_isClosed hcontAC hclosedB (hclosedA.union hclosedC)
  exact continuousOn_univ.mp hcontAll

omit [T2Space M] in
/-- At homotopy time `0`, the piecewise extension agrees with the periodic lift. -/
lemma piecewiseHomotopy_zero_t {γ : C(Circle, M)} {a b : ℝ}
    {f g : C(Icc a b, M)} {S : Set (Icc a b)} (H : ContinuousMap.HomotopyRel f g S)
    (hf : ∀ z : Icc a b, f z = loopLift γ z) (t : unitInterval) :
    piecewiseHomotopy γ H (0, t) = loopLift γ t := by
  unfold piecewiseHomotopy
  dsimp only
  by_cases hmem : (t : ℝ) ∈ Icc a b
  · rw [dite_eq_left hmem]
    exact (H.apply_zero (⟨t, hmem⟩ : Icc a b)).trans (hf (⟨t, hmem⟩ : Icc a b))
  · rw [dite_eq_right hmem]

omit [T2Space M] in
/-- At homotopy time `1`, the piecewise extension is the replacement loop path. -/
lemma piecewiseHomotopy_one_t {γ : C(Circle, M)} {a b : ℝ}
    {f g : C(Icc a b, M)} {S : Set (Icc a b)} (H : ContinuousMap.HomotopyRel f g S)
    (t : unitInterval) :
    piecewiseHomotopy γ H (1, t) =
      if ht : (t : ℝ) ∈ Icc a b then g ⟨t, ht⟩ else loopLift γ t := by
  unfold piecewiseHomotopy
  dsimp only
  by_cases hmem : (t : ℝ) ∈ Icc a b
  · rw [dite_eq_left hmem]
    rw [H.apply_one]
    rw [dite_eq_left hmem]
  · rw [dite_eq_right hmem]
    rw [dite_eq_right hmem]

omit [T2Space M] in
/-- At the basepoint `0` of the path variable, the piecewise extension stays constant in homotopy
time. -/
lemma piecewiseHomotopy_zero {γ : C(Circle, M)} {a b : ℝ} (ha : 0 ≤ a)
    {f g : C(Icc a b, M)} {S : Set (Icc a b)} (H : ContinuousMap.HomotopyRel f g S)
    (hf : ∀ z : Icc a b, f z = loopLift γ z)
    (hS : ∀ z : Icc a b, (z : ℝ) = a ∨ (z : ℝ) = b → z ∈ S) (s : unitInterval) :
    piecewiseHomotopy γ H (s, 0) = loopLift γ 0 := by
  unfold piecewiseHomotopy
  dsimp only
  by_cases hmem : ((0 : unitInterval) : ℝ) ∈ Icc a b
  · rw [dite_eq_left hmem]
    have ha0 : a = 0 := le_antisymm hmem.1 ha
    have hmemS : (⟨(0 : unitInterval), hmem⟩ : Icc a b) ∈ S :=
      hS _ (Or.inl (by simpa using ha0.symm))
    rw [H.eq_fst s hmemS, hf _]
    rfl
  · rw [dite_eq_right hmem]
    rfl

omit [T2Space M] in
/-- At the endpoint `1` of the path variable, the piecewise extension stays constant in homotopy
time. -/
lemma piecewiseHomotopy_one {γ : C(Circle, M)} {a b : ℝ} (hb : b ≤ 1)
    {f g : C(Icc a b, M)} {S : Set (Icc a b)} (H : ContinuousMap.HomotopyRel f g S)
    (hgS : ∀ z ∈ S, g z = loopLift γ z)
    (hS : ∀ z : Icc a b, (z : ℝ) = a ∨ (z : ℝ) = b → z ∈ S) (s : unitInterval) :
    piecewiseHomotopy γ H (s, 1) = loopLift γ 1 := by
  unfold piecewiseHomotopy
  dsimp only
  by_cases hmem : ((1 : unitInterval) : ℝ) ∈ Icc a b
  · rw [dite_eq_left hmem]
    have hb1 : b = 1 := le_antisymm hb hmem.2
    have hmemS : (⟨(1 : unitInterval), hmem⟩ : Icc a b) ∈ S :=
      hS _ (Or.inr (by simpa using hb1.symm))
    rw [H.eq_snd s hmemS, hgS _ hmemS]
    rfl
  · rw [dite_eq_right hmem]
    rfl

private lemma affine_Icc_reparam (a b : ℝ) (hab : a < b) :
    MapsTo (fun t : ℝ ↦ (t - a) / (b - a)) (Icc a b) (Icc (0 : ℝ) 1) ∧
      MonotoneOn (fun t : ℝ ↦ (t - a) / (b - a)) (Icc a b) ∧
      (fun t : ℝ ↦ (t - a) / (b - a)) '' Icc a b = Icc (0 : ℝ) 1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  let τ : ℝ → ℝ := fun t ↦ (t - a) / (b - a)
  have hτmaps : MapsTo τ (Icc a b) (Icc (0 : ℝ) 1) := by
    intro t ht
    constructor
    · exact div_nonneg (sub_nonneg.2 ht.1) hba.le
    · rw [div_le_one hba]
      linarith [ht.2]
  have hτmono : MonotoneOn τ (Icc a b) := by
    intro s _ t _ hst
    exact div_le_div_of_nonneg_right (sub_le_sub_right hst a) hba.le
  have hτimg : τ '' Icc a b = Icc (0 : ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hτmaps ht
    · intro hu
      refine ⟨a + u * (b - a), ⟨?_, ?_⟩, ?_⟩
      · nlinarith [hu.1, hba]
      · nlinarith [hu.2, hba]
      · simp only [τ]
        rw [add_sub_cancel_left, mul_div_cancel_right₀ u hba.ne']
  exact ⟨hτmaps, hτmono, hτimg⟩

omit [I.Boundaryless] [T2Space M] in
/-- A minimizing geodesic segment between two points of a strongly geodesically convex set,
reparametrized to `[a, b]`, has variation equal to the distance between its endpoints. -/
lemma exists_geodesic_segment_piece {a b : ℝ} (hab : a < b) {U : Set M}
    (hUconv : IsStronglyGeodesicallyConvex I U) {x y : M} (hxU : x ∈ U) (hyU : y ∈ U) :
    ∃ g : ℝ → M, g a = x ∧ g b = y ∧ ContinuousOn g (Icc a b) ∧
      MapsTo g (Icc a b) U ∧ eVariationOn g (Icc a b) = edist x y := by
  classical
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨σ, hσgeo, hσ0, hσ1, hσlen, hσmaps, -⟩ :=
    isStronglyGeodesicallyConvex_def.1 hUconv hxU hyU
  obtain ⟨hτmaps, hτmono, hτimg⟩ := affine_Icc_reparam a b hab
  have hba : 0 < b - a := sub_pos.2 hab
  let τ : ℝ → ℝ := fun t ↦ (t - a) / (b - a)
  let g : ℝ → M := fun t ↦ σ (τ t)
  have hg_a : g a = x := by
    simp only [g, τ, sub_self, zero_div]
    exact hσ0
  have hg_b : g b = y := by
    simp only [g, τ]
    rw [div_self hba.ne']
    exact hσ1
  have hτmono' : MonotoneOn τ (Icc a b) := by simpa only [τ] using hτmono
  have hτimg' : τ '' Icc a b = Icc (0 : ℝ) 1 := by simpa only [τ] using hτimg
  have hτmaps' : MapsTo τ (Icc a b) (Icc (0 : ℝ) 1) := by simpa only [τ] using hτmaps
  have hg_cont : ContinuousOn g (Icc a b) := by
    have hτcont : ContinuousOn τ (Icc a b) :=
      (by fun_prop : Continuous τ).continuousOn
    exact hσgeo.continuousOn.comp hτcont hτmaps'
  have hg_maps : MapsTo g (Icc a b) U := fun t ht ↦ hσmaps (hτmaps' ht)
  have hg_len : eVariationOn g (Icc a b) = edist x y := by
    have hcomp := eVariationOn.comp_eq_of_monotoneOn (f := σ) (t := Icc a b) (φ := τ) hτmono'
    rw [hτimg'] at hcomp
    have hσeq : eVariationOn σ (Icc (0 : ℝ) 1) = Manifold.pathELength I σ 0 1 :=
      TauCeti.Manifold.eVariationOn_eq_pathELength (I := I) (M := M)
        (hσgeo.contMDiffOn.of_le (by norm_num))
    change eVariationOn (σ ∘ τ) (Icc a b) = edist x y
    rw [hcomp, hσeq, hσlen]
  exact ⟨g, hg_a, hg_b, hg_cont, hg_maps, hg_len⟩

omit [T2Space M] in
/-- The piecewise replacement path is continuous on the unit interval. -/
private lemma continuousOn_replacementLoop {γ : C(Circle, M)} {g : ℝ → M} {a b : ℝ}
    (hab : a < b) (hg_cont : ContinuousOn g (Icc a b))
    (hg_a : g a = loopLift γ a) (hg_b : g b = loopLift γ b) :
    ContinuousOn (Set.piecewise (Icc a b) g (loopLift γ)) (Icc (0 : ℝ) 1) := by
  refine ContinuousOn.piecewise ?_ ?_ ?_
  · intro t ht
    have hfront : t ∈ ({a, b} : Set ℝ) := by
      have htf : t ∈ frontier (Icc a b) := ht.2
      rwa [frontier_Icc hab.le] at htf
    simp only [mem_insert_iff, mem_singleton_iff] at hfront
    rcases hfront with hta | htb
    · rw [hta]
      exact hg_a
    · rw [htb]
      exact hg_b
  · rw [closure_Icc]
    exact hg_cont.mono inter_subset_right
  · exact (continuous_loopLift γ).continuousOn.mono inter_subset_left

omit [T2Space M] in
/-- The piecewise replacement path takes the periodic-lift values at `0` and `1`. -/
private lemma replacementLoop_endpoints {γ : C(Circle, M)} {g : ℝ → M} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hg_a : g a = loopLift γ a) (hg_b : g b = loopLift γ b) :
    Set.piecewise (Icc a b) g (loopLift γ) 0 = loopLift γ 0 ∧
      Set.piecewise (Icc a b) g (loopLift γ) 1 = loopLift γ 1 := by
  constructor
  · by_cases hmem : (0 : ℝ) ∈ Icc a b
    · have ha0 : a = 0 := le_antisymm hmem.1 ha
      rw [show (0 : ℝ) = a from ha0.symm]
      have hmem' : a ∈ Icc a b := left_mem_Icc.2 hab.le
      simp [hmem', hg_a]
    · simp [hmem]
  · by_cases hmem : (1 : ℝ) ∈ Icc a b
    · have hb1 : b = 1 := le_antisymm hb hmem.2
      rw [show (1 : ℝ) = b from hb1.symm]
      have hmem' : b ∈ Icc a b := right_mem_Icc.2 hab.le
      simp [hmem', hg_b]
    · simp [hmem]

omit [T2Space M] in
/-- The reparametrized replacement arc agrees with the periodic lift on the boundary of
`[a, b]`. -/
private lemma arcReparam_eqOn_endpoints {γ : C(Circle, M)} {g : ℝ → M} {a b : ℝ}
    (hab : a < b) (hg_cont : ContinuousOn g (Icc a b))
    (hg_a : g a = loopLift γ a) (hg_b : g b = loopLift γ b) :
    ∀ z ∈ {z : Icc a b | (z : ℝ) = a ∨ (z : ℝ) = b},
      (⟨fun z : Icc a b ↦ g z,
        hg_cont.comp_continuous continuous_subtypeVal (fun z ↦ z.property)⟩ : C(Icc a b, M)) z =
        loopLift γ z := by
  intro z hz
  rcases hz with hza | hzb
  · have hz' : z = (⟨a, left_mem_Icc.2 hab.le⟩ : Icc a b) := Subtype.ext hza
    subst hz'
    change g a = loopLift γ a
    rw [hg_a]
  · have hz' : z = (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) := Subtype.ext hzb
    subst hz'
    change g b = loopLift γ b
    rw [hg_b]

omit [IsRiemannianManifold I M] in
/-- The two arcs over `[a, b]` are homotopic relative to the endpoints inside `U`. -/
private lemma exists_homotopicRel_subarc {γ : C(Circle, M)} {g : ℝ → M} {a b : ℝ}
    (hab : a < b) (hg_cont : ContinuousOn g (Icc a b))
    (hg_a : g a = loopLift γ a) (hg_b : g b = loopLift γ b)
    {U : Set M} (hUn : IsUniformlyNormal I U)
    (hmaps : MapsTo (loopLift γ) (Icc a b) U) (hg_maps : MapsTo g (Icc a b) U) :
    (⟨fun z : Icc a b ↦ loopLift γ z,
        (continuous_loopLift γ).comp continuous_subtypeVal⟩ : C(Icc a b, M)).HomotopicRel
      ⟨fun z : Icc a b ↦ g z,
        hg_cont.comp_continuous continuous_subtypeVal (fun z ↦ z.property)⟩
      {z : Icc a b | (z : ℝ) = a ∨ (z : ℝ) = b} := by
  let α : C(Icc a b, M) :=
    ⟨fun z ↦ loopLift γ z, (continuous_loopLift γ).comp continuous_subtypeVal⟩
  let β : C(Icc a b, M) :=
    ⟨fun z ↦ g z, hg_cont.comp_continuous continuous_subtypeVal (fun z ↦ z.property)⟩
  let S₀ : Set (Icc a b) := {z | (z : ℝ) = a ∨ (z : ℝ) = b}
  change α.HomotopicRel β S₀
  refine homotopicRel_of_forall_mem_riemannianExp_image_ball (I := I) (M := M)
    (r := hUn.normalRadius) (f := α) (g := β) (S := S₀) ?_ ?_ ?_
  · intro z
    exact hUn.isNormalDomain_ball (hmaps z.property)
  · intro z
    exact hUn.subset_image_riemannianExp_ball (hmaps z.property) (hg_maps z.property)
  · intro z hz
    rcases hz with hza | hzb
    · have hz' : z = (⟨a, left_mem_Icc.2 hab.le⟩ : Icc a b) := Subtype.ext hza
      subst hz'
      change loopLift γ a = g a
      rw [hg_a]
    · have hz' : z = (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) := Subtype.ext hzb
      subst hz'
      change loopLift γ b = g b
      rw [hg_b]

omit [T2Space M] in
/-- The periodic lift of the loop of a closed curve agrees with that curve on `[0, 1]`. -/
private lemma eqOn_loopLift_loopOfClosedCurve {γ : ℝ → M}
    (hcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hclosed : γ 0 = γ 1) :
    EqOn (loopLift (loopOfClosedCurve γ hcont hclosed.symm)) γ (Icc (0 : ℝ) 1) := by
  intro t ht
  have h1 : loopLift (loopOfClosedCurve γ hcont hclosed.symm) t =
      loopOfClosedCurve γ hcont hclosed.symm (TauCeti.unitToCircle ⟨t, ht⟩) := by
    exact loopLift_apply_unitInterval (loopOfClosedCurve γ hcont hclosed.symm) ⟨t, ht⟩
  rw [h1, loopOfClosedCurve_unitToCircle]

omit [T2Space M] in
/-- A continuous homotopy between closed paths, constant at the endpoints of each slice, yields a
free-loop homotopy. -/
private lemma joined_of_homotopyLoop {γ : C(Circle, M)} {δI : C(unitInterval, M)}
    (hδI : δI 0 = δI 1) {Hloop : unitInterval × unitInterval → M}
    (hcont : Continuous Hloop)
    (hH0 : ∀ t : unitInterval, Hloop (0, t) = loopLift γ t)
    (hH1 : ∀ t : unitInterval, Hloop (1, t) = δI t)
    (hHcl : ∀ s : unitInterval, Hloop (s, 0) = Hloop (s, 1)) :
    Joined γ (TauCeti.circleMapHomeomorphClosedUnitPath.symm ⟨δI, hδI⟩) := by
  let e := TauCeti.circleMapHomeomorphClosedUnitPath (Q := M)
  let γI : C(unitInterval, M) := (e γ).val
  have hγI_closed : γI 0 = γI 1 := (e γ).property
  let Hmap : C(unitInterval × unitInterval, M) := ⟨Hloop, hcont⟩
  have hclosed_s : ∀ s : unitInterval, (Hmap.curry s) 0 = (Hmap.curry s) 1 := by
    intro s
    simp only [ContinuousMap.curry_apply]
    change Hloop (s, 0) = Hloop (s, 1)
    exact hHcl s
  let loopFun : unitInterval → TauCeti.ClosedUnitPath M :=
    fun s ↦ ⟨Hmap.curry s, hclosed_s s⟩
  have hloopFun_cont : Continuous loopFun :=
    Hmap.curry.continuous.subtype_mk (fun s ↦ hclosed_s s)
  let loopPath : Path (⟨γI, hγI_closed⟩ : TauCeti.ClosedUnitPath M) ⟨δI, hδI⟩ :=
    { toFun := loopFun
      continuous_toFun := hloopFun_cont
      source' := by
        apply Subtype.ext
        ext t
        simp only [loopFun, ContinuousMap.coe_mk, Hmap, ContinuousMap.curry_apply]
        change Hloop (0, t) = γI t
        rw [hH0 t]
        change loopLift γ t = (e γ).val t
        rw [TauCeti.circleMapHomeomorphClosedUnitPath_apply]
        exact loopLift_apply_unitInterval γ t
      target' := by
        apply Subtype.ext
        ext t
        simp only [loopFun, ContinuousMap.coe_mk, Hmap, ContinuousMap.curry_apply]
        change Hloop (1, t) = δI t
        rw [hH1 t] }
  have hpath : Joined (⟨γI, hγI_closed⟩ : TauCeti.ClosedUnitPath M) ⟨δI, hδI⟩ :=
    ⟨loopPath⟩
  refine (Homeomorph.joined_iff e).1 ?_
  have hγeq : e γ = ⟨γI, hγI_closed⟩ := rfl
  have hδeq : e (TauCeti.circleMapHomeomorphClosedUnitPath.symm ⟨δI, hδI⟩) =
      ⟨δI, hδI⟩ :=
    e.apply_symm_apply _
  rw [hγeq, hδeq]
  exact hpath

omit [T2Space M] in
/-- The periodic lift of the loop `mkLoop` of the restricted path `δR` agrees with `δR` on
`[0, 1]`. -/
private lemma eqOn_loopLift_domRestrict {δR : ℝ → M}
    (hcont : ContinuousOn δR (Icc (0 : ℝ) 1)) (hclosed : δR 0 = δR 1) :
    EqOn (loopLift (TauCeti.circleMapHomeomorphClosedUnitPath.symm
        ⟨⟨(Icc (0 : ℝ) 1).domRestrict δR, hcont.domRestrict⟩,
          (by change δR 0 = δR 1; exact hclosed)⟩)) δR (Icc (0 : ℝ) 1) := by
  have h_eq : TauCeti.circleMapHomeomorphClosedUnitPath.symm
      ⟨⟨(Icc (0 : ℝ) 1).domRestrict δR, hcont.domRestrict⟩,
        (by change δR 0 = δR 1; exact hclosed)⟩ =
      loopOfClosedCurve δR hcont hclosed.symm := by
    apply ContinuousMap.ext_unitToCircle
    intro t
    rw [TauCeti.circleMapHomeomorphClosedUnitPath_symm_unitToCircle,
      loopOfClosedCurve_unitToCircle]
    rfl
  rw [h_eq]
  exact eqOn_loopLift_loopOfClosedCurve hcont hclosed

omit [IsRiemannianManifold I M] in
/-- Replacing a subarc of a free loop by the minimizing geodesic segment between its endpoints
produces a freely homotopic loop whose periodic lift agrees with the replacement on `[0, 1]`. -/
lemma exists_joined_replacementLoop {γ : C(Circle, M)} {g : ℝ → M} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_a : g a = loopLift γ a) (hg_b : g b = loopLift γ b)
    {U : Set M} (hUn : IsUniformlyNormal I U)
    (hmaps : MapsTo (loopLift γ) (Icc a b) U) (hg_maps : MapsTo g (Icc a b) U) :
    ∃ δ : C(Circle, M), Joined γ δ ∧
      EqOn (loopLift δ) (Set.piecewise (Icc a b) g (loopLift γ)) (Icc 0 1) := by
  classical
  let δR : ℝ → M := Set.piecewise (Icc a b) g (loopLift γ)
  have hδR_cont : ContinuousOn δR (Icc (0 : ℝ) 1) := by
    simpa only [δR] using continuousOn_replacementLoop hab hg_cont hg_a hg_b
  obtain ⟨hδR_zero, hδR_one⟩ := replacementLoop_endpoints ha hab hb hg_a hg_b
  have hδR_closed : δR 0 = δR 1 := by
    change Set.piecewise (Icc a b) g (loopLift γ) 0 =
      Set.piecewise (Icc a b) g (loopLift γ) 1
    rw [hδR_zero, hδR_one]
    exact loopLift_zero_eq_one γ
  let δI : C(unitInterval, M) :=
    ⟨(Icc (0 : ℝ) 1).domRestrict δR, hδR_cont.domRestrict⟩
  have hδI_closed : δI 0 = δI 1 := hδR_closed
  let δ : C(Circle, M) := TauCeti.circleMapHomeomorphClosedUnitPath.symm ⟨δI, hδI_closed⟩
  let S₀ : Set (Icc a b) := {z | (z : ℝ) = a ∨ (z : ℝ) = b}
  let α : C(Icc a b, M) :=
    ⟨fun z ↦ loopLift γ z, (continuous_loopLift γ).comp continuous_subtypeVal⟩
  let β : C(Icc a b, M) :=
    ⟨fun z ↦ g z, hg_cont.comp_continuous continuous_subtypeVal (fun z ↦ z.property)⟩
  obtain ⟨H⟩ := exists_homotopicRel_subarc hab hg_cont hg_a hg_b hUn hmaps hg_maps
  have hS₀ : ∀ z : Icc a b, (z : ℝ) = a ∨ (z : ℝ) = b → z ∈ S₀ := fun _ hz ↦ hz
  have hfS : ∀ z ∈ S₀, α z = loopLift γ z := fun _ _ ↦ rfl
  have hgS : ∀ z ∈ S₀, β z = loopLift γ z :=
    arcReparam_eqOn_endpoints hab hg_cont hg_a hg_b
  let Hloop : unitInterval × unitInterval → M := piecewiseHomotopy γ H
  have hHloop_cont : Continuous Hloop := continuous_piecewiseHomotopy H hfS hgS hS₀
  have hHloop_zero_t : ∀ t : unitInterval, Hloop (0, t) = loopLift γ t :=
    fun t ↦ piecewiseHomotopy_zero_t H (fun _ ↦ rfl) t
  have hHloop_one_t : ∀ t : unitInterval, Hloop (1, t) = δI t := by
    intro t
    change piecewiseHomotopy γ H (1, t) = δR t
    rw [piecewiseHomotopy_one_t H t]
    by_cases hmem : (t : ℝ) ∈ Icc a b
    · rw [dite_eq_left hmem]
      change g (t : ℝ) = δR (t : ℝ)
      simp [δR, hmem]
    · rw [dite_eq_right hmem]
      simp [δR, hmem]
  have hHcl : ∀ s : unitInterval, Hloop (s, 0) = Hloop (s, 1) := by
    intro s
    change piecewiseHomotopy γ H (s, 0) = piecewiseHomotopy γ H (s, 1)
    rw [piecewiseHomotopy_zero ha H (fun _ ↦ rfl) hS₀ s,
      piecewiseHomotopy_one hb H hgS hS₀ s]
    exact loopLift_zero_eq_one γ
  have hjoin : Joined γ δ :=
    joined_of_homotopyLoop hδI_closed hHloop_cont hHloop_zero_t hHloop_one_t hHcl
  have hδR_eq : EqOn (loopLift δ) δR (Icc (0 : ℝ) 1) :=
    eqOn_loopLift_domRestrict hδR_cont hδR_closed
  exact ⟨δ, hjoin, hδR_eq⟩

omit [T2Space M] in
/-- Splitting the variation of a curve over `[0, 1]` into the three pieces cut out by
`0 ≤ a < b ≤ 1`. -/
private lemma eVariationOn_Icc_split (f : ℝ → M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    eVariationOn f (Icc (0 : ℝ) 1) =
      eVariationOn f (Icc 0 a) + eVariationOn f (Icc a b) + eVariationOn f (Icc b 1) := by
  have h1 := eVariationOn.Icc_add_Icc (f := f) (s := univ) (a := (0 : ℝ)) (b := a) (c := b)
    ha hab.le (mem_univ a)
  have h2 := eVariationOn.Icc_add_Icc (f := f) (s := univ) (a := (0 : ℝ)) (b := b) (c := 1)
    (ha.trans hab.le) hb (mem_univ b)
  simp only [univ_inter] at h1 h2
  rw [← h2, ← h1]

omit [T2Space M] in
/-- The piecewise replacement path has the same variation as the periodic lift on `[0, a]` and
`[b, 1]`, and as `g` on `[a, b]`. -/
private lemma eVariationOn_piecewise_eq {γ : C(Circle, M)} {g : ℝ → M} {a b : ℝ}
    (hab : a < b)
    (hg_a : g a = loopLift γ a) (hg_b : g b = loopLift γ b) :
    eVariationOn (Set.piecewise (Icc a b) g (loopLift γ)) (Icc 0 a) =
        eVariationOn (loopLift γ) (Icc 0 a) ∧
      eVariationOn (Set.piecewise (Icc a b) g (loopLift γ)) (Icc b 1) =
        eVariationOn (loopLift γ) (Icc b 1) ∧
      eVariationOn (Set.piecewise (Icc a b) g (loopLift γ)) (Icc a b) =
        eVariationOn g (Icc a b) := by
  let δR : ℝ → M := Set.piecewise (Icc a b) g (loopLift γ)
  have hleft : eVariationOn δR (Icc 0 a) = eVariationOn (loopLift γ) (Icc 0 a) := by
    apply eVariationOn.congr
    intro t ht
    by_cases h : t ∈ Icc a b
    · have hta : t = a := le_antisymm ht.2 h.1
      rw [hta]
      have hmem : a ∈ Icc a b := left_mem_Icc.2 hab.le
      simp [δR, hmem, hg_a]
    · simp [δR, h]
  have hright : eVariationOn δR (Icc b 1) = eVariationOn (loopLift γ) (Icc b 1) := by
    apply eVariationOn.congr
    intro t ht
    by_cases h : t ∈ Icc a b
    · have htb : t = b := le_antisymm h.2 ht.1
      rw [htb]
      have hmem : b ∈ Icc a b := right_mem_Icc.2 hab.le
      simp [δR, hmem, hg_b]
    · simp [δR, h]
  have hmid : eVariationOn δR (Icc a b) = eVariationOn g (Icc a b) := by
    apply eVariationOn.congr
    intro t ht
    simp [δR, ht]
  exact ⟨hleft, hright, hmid⟩

omit [T2Space M] in
/-- Along a free homotopy replacing the subarc `[a, b]` by `g`, the variation of `[a, b]` equals
the distance between its endpoints. -/
lemma eVariationOn_Icc_eq_edist_of_joined {γ δ : C(Circle, M)} {g : ℝ → M} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hfin : freeLoopLength γ < ⊤)
    (hg_a : g a = loopLift γ a) (hg_b : g b = loopLift γ b)
    (hg_len : eVariationOn g (Icc a b) = edist (loopLift γ a) (loopLift γ b))
    (hjoin : Joined γ δ)
    (hδR_eq : EqOn (loopLift δ) (Set.piecewise (Icc a b) g (loopLift γ)) (Icc 0 1)) :
    eVariationOn (loopLift γ) (Icc a b) = edist (loopLift γ a) (loopLift γ b) := by
  let δR : ℝ → M := Set.piecewise (Icc a b) g (loopLift γ)
  have hδR_eq' : EqOn (loopLift δ) δR (Icc 0 1) := hδR_eq
  have hsplit : ∀ f : ℝ → M,
      eVariationOn f (Icc (0 : ℝ) 1) =
        eVariationOn f (Icc 0 a) + eVariationOn f (Icc a b) + eVariationOn f (Icc b 1) :=
    fun f ↦ eVariationOn_Icc_split f ha hab hb
  rcases eVariationOn_piecewise_eq hab hg_a hg_b with
    ⟨hpiece_left, hpiece_right, hpiece_mid⟩
  have hle : eVariationOn (loopLift γ) (Icc (0 : ℝ) 1) ≤
      eVariationOn (loopLift δ) (Icc (0 : ℝ) 1) := by
    have := hmin δ hjoin
    rwa [freeLoopLength_eq_eVariationOn_loopLift γ,
      freeLoopLength_eq_eVariationOn_loopLift δ] at this
  have hle' : eVariationOn (loopLift γ) (Icc (0 : ℝ) 1) ≤
      eVariationOn δR (Icc (0 : ℝ) 1) := by
    rwa [eVariationOn.congr hδR_eq'] at hle
  have hfin' : eVariationOn (loopLift γ) (Icc (0 : ℝ) 1) < ⊤ := by
    simpa [freeLoopLength_eq_eVariationOn_loopLift γ] using hfin
  rw [hsplit (loopLift γ), hsplit δR, hpiece_left, hpiece_right, hpiece_mid, hg_len] at hle'
  have hAfin : eVariationOn (loopLift γ) (Icc 0 a) < ⊤ :=
    lt_of_le_of_lt (eVariationOn.mono (loopLift γ)
      (Icc_subset_Icc le_rfl (hab.le.trans hb))) hfin'
  have hBfin : eVariationOn (loopLift γ) (Icc b 1) < ⊤ :=
    lt_of_le_of_lt (eVariationOn.mono (loopLift γ)
      (Icc_subset_Icc (ha.trans hab.le) le_rfl)) hfin'
  have hAM : eVariationOn (loopLift γ) (Icc 0 a) +
      eVariationOn (loopLift γ) (Icc a b) ≤
      eVariationOn (loopLift γ) (Icc 0 a) + edist (loopLift γ a) (loopLift γ b) := by
    apply (ENNReal.add_le_add_iff_right hBfin.ne).1
    simpa only [add_assoc] using hle'
  have hME : eVariationOn (loopLift γ) (Icc a b) ≤ edist (loopLift γ a) (loopLift γ b) :=
    (ENNReal.add_le_add_iff_left hAfin.ne).1 hAM
  have hEM : edist (loopLift γ a) (loopLift γ b) ≤ eVariationOn (loopLift γ) (Icc a b) :=
    eVariationOn.edist_le (loopLift γ) (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
  exact le_antisymm hME hEM

end LocalReplacementHelpers

end TauCeti.Manifold.Synge
