/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Convex
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Homotopy
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
public import TauCeti.Geometry.Manifold.Riemannian.EVariationComparison
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Topology.MappingSpace.FreeLoop.Length
public import TauCeti.Topology.PathComponent
public import TauCeti.Topology.Homotopy.Homotopic.With
public import TauCeti.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Piecewise

/-!
# Auxiliary lemmas for local replacement

This module collects the periodic-lift API, the reusable local replacement steps and the variation
comparison used by `TauCeti.Geometry.Manifold.Riemannian.Synge.LocalReplacement.Basic`.

The general free-loop API is stated in the `TauCeti` namespace, beside `TauCeti.freeLoopLength`:

* `loopLift` and `loopLift_apply` describe the periodic lift `t ↦ γ (exp (2π i t))` of a free
  loop, with the characteristic lemmas `loopLift_periodic`, `loopLift_zero`, `loopLift_one`,
  `loopLift_zero_eq_one`, `loopLift_apply_unitInterval` and `loopLift_rotateLoop`.
* `rotateLoop` rotates the parameter of a loop; `rotateLoop_apply`, `rotateLoop_zero` and
  `rotateLoop_rotateLoop` are its characteristic lemmas.
* `freeLoopLength_eq_eVariationOn_loopLift`, the `eVariationOn_loopLift_*` lemmas and
  `eVariationOn_Icc_eq_edist_of_joined` express the length of a free loop and its subarcs as
  variations of the periodic lift, and compare them along a free homotopy.
* `joined_of_homotopyLoop` and `eqOn_loopLift_loopOfClosedCurve` relate homotopies of closed
  unit-interval paths to the degree-one modelling of free loops.  The piecewise extension
  `piecewiseHomotopy` of a homotopy of arcs is private scaffolding for
  `exists_joined_replacementLoop`.

The Riemannian steps are stated in the `TauCeti.Manifold` namespace:

* `exists_isGeodesicCurveOn_Icc_eVariationOn_eq_edist` produces a minimizing geodesic segment
  inside a strongly geodesically convex set, reparametrized to a prescribed interval `[a, b]`.
* `exists_joined_replacementLoop` turns a replacement arc in a uniformly normal set into a freely
  homotopic loop whose periodic lift agrees with the replacement on `[0, 1]`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser 1992, Ch. 12, §2 (closed geodesics in free
  homotopy classes).
* R. L. Bishop, *Riemannian Geometry*, arXiv:1303.5390v2, Theorem 7.9 (the free-loop minimizer and
  fixed-normal-field route).
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti

section Basics

variable {M : Type*} [TopologicalSpace M]

/-- The periodic lift of a loop to the real line: `t ↦ γ (exp (2π i t))`. -/
def loopLift (γ : C(Circle, M)) : ℝ → M :=
  fun t ↦ γ (Circle.exp (2 * Real.pi * t))

/-- The periodic lift evaluated at a parameter: `loopLift γ t = γ (exp (2π i t))`. -/
theorem loopLift_apply (γ : C(Circle, M)) (t : ℝ) :
    loopLift γ t = γ (Circle.exp (2 * Real.pi * t)) :=
  (rfl)

/-- The periodic lift has period `1`. -/
theorem loopLift_periodic (γ : C(Circle, M)) : Function.Periodic (loopLift γ) 1 := by
  intro t
  rw [loopLift_apply, loopLift_apply]
  rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring_nf, Circle.exp_add,
    Circle.exp_two_pi, mul_one]

/-- On the unit interval the periodic lift agrees with the loop composed with `unitToCircle`. -/
@[simp]
theorem loopLift_apply_unitInterval (γ : C(Circle, M)) (t : unitInterval) :
    loopLift γ t = γ (TauCeti.unitToCircle t) := by
  rw [loopLift_apply, TauCeti.unitToCircle_apply]

/-- The periodic lift is continuous. -/
theorem continuous_loopLift (γ : C(Circle, M)) : Continuous (loopLift γ) := by
  have h : loopLift γ = fun t : ℝ ↦ γ (Circle.exp (2 * Real.pi * t)) := by
    funext t
    exact loopLift_apply γ t
  rw [h]
  exact γ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))

/-- The periodic lift at the left endpoint of the unit interval is the base point `γ 1`. -/
@[simp]
theorem loopLift_zero (γ : C(Circle, M)) : loopLift γ 0 = γ 1 := by
  rw [loopLift_apply]
  simp [Circle.exp_zero]

/-- The periodic lift at the right endpoint of the unit interval is the base point `γ 1`. -/
@[simp]
theorem loopLift_one (γ : C(Circle, M)) : loopLift γ 1 = γ 1 := by
  rw [loopLift_apply]
  have h : 2 * Real.pi * 1 = 2 * Real.pi := by ring_nf
  simp [h, Circle.exp_two_pi]

/-- The periodic lift takes the same value at `0` and `1`, so it descends to a closed loop. -/
theorem loopLift_zero_eq_one (γ : C(Circle, M)) : loopLift γ 0 = loopLift γ 1 := by
  rw [loopLift_zero, loopLift_one]

section MetricBasics

variable {M : Type*} [PseudoEMetricSpace M]

/-- The free-loop length is the total variation of the periodic lift on `[0, 1]`. -/
theorem freeLoopLength_eq_eVariationOn_loopLift (γ : C(Circle, M)) :
    freeLoopLength γ = eVariationOn (loopLift γ) (Icc 0 1) := by
  rw [TauCeti.freeLoopLength_def]
  have hcomp : (γ.comp TauCeti.unitToCircle : unitInterval → M) =
      loopLift γ ∘ Subtype.val := by
    funext t
    exact (loopLift_apply_unitInterval γ t).symm
  rw [hcomp, TauCeti.eVariationOn_comp_subtypeVal_unitInterval]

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
    simpa only [aI, bI] using Set.image_subtypeVal_Icc aI bI
  rw [himg] at h
  have hcomp : (loopLift γ ∘ Subtype.val : unitInterval → M) =
      γ.comp TauCeti.unitToCircle := by
    funext t
    exact loopLift_apply_unitInterval γ t
  rw [hcomp] at h
  exact h.symm

end MetricBasics

end Basics


section Rotations

variable {M : Type*} [TopologicalSpace M]

/-- Precomposition of a loop with a rotation of the circle. -/
def rotateLoop (θ : ℝ) (γ : C(Circle, M)) : C(Circle, M) :=
  γ.comp ⟨fun z ↦ Circle.exp (2 * Real.pi * θ) * z, continuous_const.mul continuous_id⟩

/-- The rotated loop evaluated at a point of the circle. -/
@[simp]
theorem rotateLoop_apply (θ : ℝ) (γ : C(Circle, M)) (z : Circle) :
    rotateLoop θ γ z = γ (Circle.exp (2 * Real.pi * θ) * z) :=
  (rfl)

/-- Rotating by zero leaves a loop unchanged. -/
@[simp]
theorem rotateLoop_zero (γ : C(Circle, M)) : rotateLoop 0 γ = γ := by
  ext z
  simp [rotateLoop_apply]

/-- Rotations of the circle compose by adding their angles. -/
theorem rotateLoop_rotateLoop (θ φ : ℝ) (γ : C(Circle, M)) :
    rotateLoop θ (rotateLoop φ γ) = rotateLoop (θ + φ) γ := by
  ext z
  simp only [rotateLoop_apply]
  rw [← mul_assoc, ← Circle.exp_add]
  congr 1
  ring_nf

/-- Rotating a loop shifts its periodic lift: `loopLift (rotateLoop θ γ) t = loopLift γ (t + θ)`. -/
@[simp]
theorem loopLift_rotateLoop (θ : ℝ) (γ : C(Circle, M)) (t : ℝ) :
    loopLift (rotateLoop θ γ) t = loopLift γ (t + θ) := by
  rw [loopLift_apply, loopLift_apply, rotateLoop_apply]
  have h : 2 * Real.pi * (t + θ) = 2 * Real.pi * t + 2 * Real.pi * θ := by ring_nf
  rw [h, Circle.exp_add]
  rw [mul_comm (Circle.exp (2 * Real.pi * θ)) (Circle.exp (2 * Real.pi * t))]

section MetricRotations

variable {M : Type*} [PseudoEMetricSpace M]

/-- Shift invariance of the variation of the periodic lift under integer translations. -/
lemma eVariationOn_loopLift_Icc_add_int (γ : C(Circle, M)) (n : ℤ) (a b : ℝ) :
    eVariationOn (loopLift γ) (Icc (a + (n : ℝ)) (b + (n : ℝ))) =
      eVariationOn (loopLift γ) (Icc a b) := by
  simpa using (loopLift_periodic γ).eVariationOn_Icc_add_int_mul n a b

/-- The variation of the periodic lift of a rotated loop is the variation of the original lift on
the translated interval. -/
lemma eVariationOn_loopLift_rotateLoop_Icc (γ : C(Circle, M)) (θ a b : ℝ) :
    eVariationOn (loopLift (rotateLoop θ γ)) (Icc a b) =
      eVariationOn (loopLift γ) (Icc (a + θ) (b + θ)) := by
  have hfun : loopLift (rotateLoop θ γ) = fun u : ℝ ↦ loopLift γ (u + θ) := by
    funext u
    exact loopLift_rotateLoop θ γ u
  rw [hfun]
  have h := eVariationOn.comp_eq_of_monotoneOn (f := loopLift γ) (t := Icc a b)
    (φ := fun u : ℝ ↦ u + θ) (by intro x _ y _ hxy; linarith)
  have himg : (fun u : ℝ ↦ u + θ) '' Icc a b = Icc (a + θ) (b + θ) := by
    simpa only using Set.image_add_const_Icc (a := θ) (b := a) (c := b)
  rwa [himg] at h

private lemma eVariationOn_loopLift_Icc_eq_of_subinterval_le
    (γ : C(Circle, M)) {L : ℝ}
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))))
    {a b : ℝ} {k : ℤ} (hab : a ≤ b) (hk_le : (k : ℝ) ≤ a)
    (hle : b ≤ (k : ℝ) + 1) :
    eVariationOn (loopLift γ) (Icc a b) = ENNReal.ofReal (L * (b - a)) := by
  have ha0 : 0 ≤ a - k := by linarith
  have ha1 : a - k ≤ 1 := by linarith
  have hshift : eVariationOn (loopLift γ) (Icc a b) =
      eVariationOn (loopLift γ) (Icc (a - k) (b - k)) := by
    have h := eVariationOn_loopLift_Icc_add_int γ (-k) a b
    rw [show a + ((-k : ℤ) : ℝ) = a - k by push_cast; ring_nf,
      show b + ((-k : ℤ) : ℝ) = b - k by push_cast; ring_nf] at h
    exact h.symm
  have hb0 : 0 ≤ b - k := by linarith
  have hb1 : b - k ≤ 1 := by linarith
  let sI : unitInterval := ⟨a - k, ha0, ha1⟩
  let tI : unitInterval := ⟨b - k, hb0, hb1⟩
  have hst : sI ≤ tI := Subtype.mk_le_mk.mpr (by linarith)
  have hv := hvar sI tI hst
  have hsub : (tI : ℝ) - (sI : ℝ) = b - a := by
    simp only [sI, tI]
    ring_nf
  rw [hshift, hv, hsub]

private lemma eVariationOn_loopLift_Icc_eq_of_subinterval_gt
    (γ : C(Circle, M)) {L : ℝ} (hL : 0 ≤ L)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))))
    {a b : ℝ} {k : ℤ} (hba : b - a ≤ 1)
    (hk_lt : a < (k : ℝ) + 1) (hkb : (k : ℝ) + 1 < b) :
    eVariationOn (loopLift γ) (Icc a b) = ENNReal.ofReal (L * (b - a)) := by
  have ha0 : 0 ≤ a - k := by linarith [hba, hkb]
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
    rw [show a + ((-k : ℤ) : ℝ) = a - k by push_cast; ring_nf,
      show (k : ℝ) + 1 + ((-k : ℤ) : ℝ) = 1 by push_cast; ring_nf] at h
    exact h.symm
  let sI : unitInterval := ⟨a - k, ha0, ha1⟩
  have hleft_eq : eVariationOn (loopLift γ) (Icc a ((k : ℝ) + 1)) =
      ENNReal.ofReal (L * (1 - (a - k))) := by
    rw [hleft]
    have hle1 : sI ≤ (1 : unitInterval) := Subtype.mk_le_mk.mpr (by linarith)
    have hv := hvar sI 1 hle1
    simpa [sI] using hv
  -- right piece: shift `[k+1, b]` to `[0, b-(k+1)]`
  have hright : eVariationOn (loopLift γ) (Icc ((k : ℝ) + 1) b) =
      eVariationOn (loopLift γ) (Icc 0 (b - (k + 1))) := by
    have h := eVariationOn_loopLift_Icc_add_int γ (-(k + 1)) ((k : ℝ) + 1) b
    rw [show (k : ℝ) + 1 + ((-(k + 1) : ℤ) : ℝ) = 0 by push_cast; ring_nf,
      show b + ((-(k + 1) : ℤ) : ℝ) = b - (k + 1) by push_cast; ring_nf] at h
    exact h.symm
  have hb0' : 0 ≤ b - (k + 1) := by linarith
  have hb1' : b - (k + 1) ≤ 1 := by linarith
  let tI : unitInterval := ⟨b - (k + 1), hb0', hb1'⟩
  have hright_eq : eVariationOn (loopLift γ) (Icc ((k : ℝ) + 1) b) =
      ENNReal.ofReal (L * (b - (k + 1))) := by
    rw [hright]
    have hle0 : (0 : unitInterval) ≤ tI := Subtype.mk_le_mk.mpr (by linarith)
    have hv := hvar 0 tI hle0
    simpa [tI] using hv
  rw [← hsplit, hleft_eq, hright_eq]
  have hnn1 : 0 ≤ L * (1 - (a - k)) := mul_nonneg hL (by linarith)
  have hnn2 : 0 ≤ L * (b - (k + 1)) := mul_nonneg hL (by linarith)
  rw [← ENNReal.ofReal_add hnn1 hnn2]
  congr 1
  ring_nf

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
  · exact eVariationOn_loopLift_Icc_eq_of_subinterval_le γ hvar hab hk_le hle
  · exact eVariationOn_loopLift_Icc_eq_of_subinterval_gt γ hL hvar hba hk_lt
      (lt_of_not_ge hle)

/-- Rotating a loop preserves the constant-speed variation formula on subintervals. -/
lemma eVariationOn_loopLift_rotateLoop (γ : C(Circle, M)) (θ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) :
    ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift (rotateLoop θ γ)) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))) := by
  intro s t hst
  have hstR : (s : ℝ) ≤ (t : ℝ) := hst
  rw [eVariationOn_loopLift_rotateLoop_Icc]
  have hgen := eVariationOn_loopLift_Icc_eq_of_subinterval γ hL hvar
    (a := (s : ℝ) + θ) (b := (t : ℝ) + θ)
    (by linarith [hstR])
    (by
      have hs0 : (0 : ℝ) ≤ s := s.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      linarith)
  rw [hgen]
  congr 1
  ring_nf

end MetricRotations

end Rotations


section TopologicalHelpers

variable {M : Type*} [TopologicalSpace M]

/-- The piecewise formula extending a homotopy of arcs on `[a, b]` to the whole loop by keeping
the complement of `[a, b]` fixed; see `continuous_piecewiseHomotopy` for the endpoint agreement
conditions under which this is continuous.  This is private scaffolding for
`exists_joined_replacementLoop`. -/
private noncomputable def piecewiseHomotopy (γ : C(Circle, M)) {a b : ℝ}
    {f g : C(Icc a b, M)} {S : Set (Icc a b)}
    (H : ContinuousMap.HomotopyRel f g S) : unitInterval × unitInterval → M :=
  fun p ↦ if hp : (p.2 : ℝ) ∈ Icc a b then H (p.1, ⟨p.2, hp⟩) else loopLift γ p.2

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

/-- The piecewise extension of a homotopy of arcs is continuous when the arcs agree with the
periodic lift on the relative boundary set. -/
private lemma continuous_piecewiseHomotopy {γ : C(Circle, M)} {a b : ℝ}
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

/-- At homotopy time `0`, the piecewise extension agrees with the periodic lift. -/
private lemma piecewiseHomotopy_zero_left {γ : C(Circle, M)} {a b : ℝ}
    {f g : C(Icc a b, M)} {S : Set (Icc a b)} (H : ContinuousMap.HomotopyRel f g S)
    (hf : ∀ z : Icc a b, f z = loopLift γ z) (t : unitInterval) :
    piecewiseHomotopy γ H (0, t) = loopLift γ t := by
  unfold piecewiseHomotopy
  dsimp only
  by_cases hmem : (t : ℝ) ∈ Icc a b
  · rw [dite_eq_left hmem]
    exact (H.apply_zero (⟨t, hmem⟩ : Icc a b)).trans (hf (⟨t, hmem⟩ : Icc a b))
  · rw [dite_eq_right hmem]

/-- At homotopy time `1`, the piecewise extension is the replacement loop path. -/
private lemma piecewiseHomotopy_one_left {γ : C(Circle, M)} {a b : ℝ}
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

/-- At the basepoint `0` of the path variable, the piecewise extension stays constant in homotopy
time. -/
private lemma piecewiseHomotopy_zero_right {γ : C(Circle, M)} {a b : ℝ} (ha : 0 ≤ a)
    {f g : C(Icc a b, M)} {S : Set (Icc a b)} (H : ContinuousMap.HomotopyRel f g S)
    (hfS : ∀ z ∈ S, f z = loopLift γ z)
    (hS : ∀ z : Icc a b, (z : ℝ) = a ∨ (z : ℝ) = b → z ∈ S) (s : unitInterval) :
    piecewiseHomotopy γ H (s, 0) = loopLift γ 0 := by
  have h0 : ((s, (0 : unitInterval)) : unitInterval × unitInterval).2 ≤ a := by
    simpa using ha
  simpa using piecewiseHomotopy_eqOn_of_le H hfS hS h0

/-- At the endpoint `1` of the path variable, the piecewise extension stays constant in homotopy
time. -/
private lemma piecewiseHomotopy_one_right {γ : C(Circle, M)} {a b : ℝ} (hb : b ≤ 1)
    {f g : C(Icc a b, M)} {S : Set (Icc a b)} (H : ContinuousMap.HomotopyRel f g S)
    (hgS : ∀ z ∈ S, g z = loopLift γ z)
    (hS : ∀ z : Icc a b, (z : ℝ) = a ∨ (z : ℝ) = b → z ∈ S) (s : unitInterval) :
    piecewiseHomotopy γ H (s, 1) = loopLift γ 1 := by
  have h1 : b ≤ ((s, (1 : unitInterval)) : unitInterval × unitInterval).2 := by
    simpa using hb
  simpa using piecewiseHomotopy_eqOn_of_ge H hgS hS h1

/-- The periodic lift of the loop of a closed curve agrees with that curve on `[0, 1]`. -/
theorem eqOn_loopLift_loopOfClosedCurve {γ : ℝ → M}
    (hcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hclosed : γ 0 = γ 1) :
    EqOn (loopLift (loopOfClosedCurve γ hcont hclosed.symm)) γ (Icc (0 : ℝ) 1) := by
  intro t ht
  rw [show loopLift (loopOfClosedCurve γ hcont hclosed.symm) t =
      loopOfClosedCurve γ hcont hclosed.symm (TauCeti.unitToCircle ⟨t, ht⟩) from
    loopLift_apply_unitInterval _ ⟨t, ht⟩, loopOfClosedCurve_unitToCircle]

/-- A continuous homotopy between closed paths, constant at the endpoints of each slice, yields a
free-loop homotopy. -/
theorem joined_of_homotopyLoop {γ δ : C(Circle, M)} {Hloop : unitInterval × unitInterval → M}
    (hcont : Continuous Hloop)
    (hH0 : ∀ t : unitInterval, Hloop (0, t) = loopLift γ t)
    (hH1 : ∀ t : unitInterval, Hloop (1, t) = loopLift δ t)
    (hHcl : ∀ s : unitInterval, Hloop (s, 0) = Hloop (s, 1)) :
    Joined γ δ := by
  let e := TauCeti.circleMapHomeomorphClosedUnitPath (Q := M)
  let γI : C(unitInterval, M) :=
    ⟨fun t ↦ loopLift γ t, (continuous_loopLift γ).comp continuous_subtypeVal⟩
  let δI : C(unitInterval, M) :=
    ⟨fun t ↦ loopLift δ t, (continuous_loopLift δ).comp continuous_subtypeVal⟩
  have hγI_closed : γI 0 = γI 1 := loopLift_zero_eq_one γ
  have hδI_closed : δI 0 = δI 1 := loopLift_zero_eq_one δ
  have hH : ContinuousMap.HomotopyWith γI δI (fun p : C(unitInterval, M) ↦ p 0 = p 1) :=
    { toFun := Hloop
      continuous_toFun := hcont
      map_zero_left := fun t ↦ hH0 t
      map_one_left := fun t ↦ hH1 t
      prop' := fun s ↦ by simpa only [ContinuousMap.coe_mk] using hHcl s }
  have hpath : Joined (⟨γI, hγI_closed⟩ : TauCeti.ClosedUnitPath M) ⟨δI, hδI_closed⟩ :=
    (ContinuousMap.homotopicWith_iff_joined hγI_closed hδI_closed).mp ⟨hH⟩
  have hγeq : e γ = ⟨γI, hγI_closed⟩ := by
    apply Subtype.ext
    ext t
    simp only [e, TauCeti.circleMapHomeomorphClosedUnitPath_apply, γI]
    exact (loopLift_apply_unitInterval γ t).symm
  have hδeq : e δ = ⟨δI, hδI_closed⟩ := by
    apply Subtype.ext
    ext t
    simp only [e, TauCeti.circleMapHomeomorphClosedUnitPath_apply, δI]
    exact (loopLift_apply_unitInterval δ t).symm
  rw [← e.joined_iff]
  rwa [hγeq, hδeq]

end TopologicalHelpers

section VariationComparison

variable {M : Type*} [PseudoEMetricSpace M]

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

/-- **Replacement of a subarc by an arc of distance-variation.** If `γ` is a finite-length
minimizer in its free homotopy class, and replacing its subarc on `[a, b]` by an arc `g` of
variation `edist (loopLift γ a) (loopLift γ b)` gives a loop freely homotopic to `γ`, then that
subarc has variation equal to the distance between its endpoints. -/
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
    fun f ↦ (eVariationOn.Icc_add_Icc_add_Icc (f := f) (a := (0 : ℝ)) (s := a) (t := b)
      (b := 1) ha hab.le hb).symm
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

end VariationComparison

section AffineInterval

/-- The affine map `t ↦ (t - a) / (b - a)` sends `[a, b]` into `[0, 1]` when `a < b`. -/
lemma affine_Icc_mapsTo (a b : ℝ) (hab : a < b) :
    MapsTo (fun t : ℝ ↦ (t - a) / (b - a)) (Icc a b) (Icc (0 : ℝ) 1) := by
  have hba : 0 < b - a := sub_pos.2 hab
  intro t ht
  constructor
  · exact div_nonneg (sub_nonneg.2 ht.1) hba.le
  · rw [div_le_one hba]
    linarith [ht.2]

/-- The affine map `t ↦ (t - a) / (b - a)` is monotone on `[a, b]` when `a < b`. -/
lemma affine_Icc_monotoneOn (a b : ℝ) (hab : a < b) :
    MonotoneOn (fun t : ℝ ↦ (t - a) / (b - a)) (Icc a b) := by
  have hba : 0 < b - a := sub_pos.2 hab
  intro s _ t _ hst
  exact div_le_div_of_nonneg_right (sub_le_sub_right hst a) hba.le

private lemma affine_eq_div (a b t : ℝ) (hb : b - a ≠ 0) :
    (1 / (b - a)) * t + (-a / (b - a)) = (t - a) / (b - a) := by
  field_simp
  ring_nf

/-- The affine map `t ↦ (t - a) / (b - a)` maps `[a, b]` onto `[0, 1]` when `a < b`. -/
lemma affine_Icc_image (a b : ℝ) (hab : a < b) :
    (fun t : ℝ ↦ (t - a) / (b - a)) '' Icc a b = Icc (0 : ℝ) 1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have h := Set.image_affine_Icc (a := 1 / (b - a)) (b := -a / (b - a)) (c := a) (d := b)
    (by positivity)
  have hfun : (fun t : ℝ ↦ (1 / (b - a)) * t + (-a / (b - a))) =
      fun t : ℝ ↦ (t - a) / (b - a) := by
    funext t
    exact affine_eq_div a b t hba.ne'
  have h0 : (1 / (b - a)) * a + (-a / (b - a)) = 0 := by
    field_simp [hba.ne']
    ring_nf
  have h1 : (1 / (b - a)) * b + (-a / (b - a)) = 1 := by
    field_simp [hba.ne']
    ring_nf
  rw [hfun, h0, h1] at h
  exact h

end AffineInterval

namespace Manifold

section LocalReplacementHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Reparametrizing a geodesic on `[0, 1]` by the affine map `t ↦ (t - a) / (b - a)` gives a
geodesic on `[a, b]`. -/
private lemma isGeodesicCurveOn_affine_Icc {σ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hσ : IsGeodesicCurveOn I σ (Icc (0 : ℝ) 1)) :
    IsGeodesicCurveOn I (fun t : ℝ ↦ σ ((t - a) / (b - a))) (Icc a b) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hmaps : MapsTo (fun t : ℝ ↦ (1 / (b - a)) * t + (-a / (b - a)))
      (Icc a b) (Icc (0 : ℝ) 1) := by
    intro t ht
    have h := affine_Icc_mapsTo a b hab ht
    have hfun : (fun t : ℝ ↦ (1 / (b - a)) * t + (-a / (b - a))) t =
        (t - a) / (b - a) := affine_eq_div a b t hba.ne'
    rwa [hfun]
  have h := hσ.comp_affine (1 / (b - a)) (-a / (b - a)) (uniqueDiffOn_Icc hab) hmaps
  have hfun : (σ ∘ fun t : ℝ ↦ (1 / (b - a)) * t + (-a / (b - a))) =
      fun t : ℝ ↦ σ ((t - a) / (b - a)) := by
    funext t
    simp only [Function.comp_apply]
    rw [affine_eq_div a b t hba.ne']
  rwa [hfun] at h

omit [I.Boundaryless] in
/-- A minimizing geodesic segment between two points of a strongly geodesically convex set,
reparametrized to `[a, b]`, is a geodesic on `[a, b]` and has variation equal to the distance
between its endpoints. -/
lemma exists_isGeodesicCurveOn_Icc_eVariationOn_eq_edist {a b : ℝ} (hab : a < b) {U : Set M}
    (hUconv : IsStronglyGeodesicallyConvex I U) {x y : M} (hxU : x ∈ U) (hyU : y ∈ U) :
    ∃ g : ℝ → M, g a = x ∧ g b = y ∧ IsGeodesicCurveOn I g (Icc a b) ∧
      ContinuousOn g (Icc a b) ∧ MapsTo g (Icc a b) U ∧ eVariationOn g (Icc a b) = edist x y := by
  classical
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨σ, hσgeo, hσ0, hσ1, hσlen, hσmaps, -⟩ :=
    isStronglyGeodesicallyConvex_def.1 hUconv hxU hyU
  have hba : 0 < b - a := sub_pos.2 hab
  let τ : ℝ → ℝ := fun t ↦ (t - a) / (b - a)
  let g : ℝ → M := fun t ↦ σ (τ t)
  have hτmaps : MapsTo τ (Icc a b) (Icc (0 : ℝ) 1) := affine_Icc_mapsTo a b hab
  have hτmono : MonotoneOn τ (Icc a b) := affine_Icc_monotoneOn a b hab
  have hτimg : τ '' Icc a b = Icc (0 : ℝ) 1 := affine_Icc_image a b hab
  have hg_a : g a = x := by
    simp only [g, τ, sub_self, zero_div]
    exact hσ0
  have hg_b : g b = y := by
    simp only [g, τ]
    rw [div_self hba.ne']
    exact hσ1
  have hg_cont : ContinuousOn g (Icc a b) := by
    have hτcont : ContinuousOn τ (Icc a b) :=
      (by fun_prop : Continuous τ).continuousOn
    exact hσgeo.continuousOn.comp hτcont hτmaps
  have hg_maps : MapsTo g (Icc a b) U := fun t ht ↦ hσmaps (hτmaps ht)
  have hg_len : eVariationOn g (Icc a b) = edist x y := by
    have hcomp := eVariationOn.comp_eq_of_monotoneOn (f := σ) (t := Icc a b) (φ := τ) hτmono
    rw [hτimg] at hcomp
    have hσeq : eVariationOn σ (Icc (0 : ℝ) 1) = Manifold.pathELength I σ 0 1 :=
      TauCeti.Manifold.eVariationOn_eq_pathELength (I := I) (M := M)
        (hσgeo.contMDiffOn.of_le (by norm_num))
    rw [show g = σ ∘ τ from rfl, hcomp, hσeq, hσlen]
  refine ⟨g, hg_a, hg_b, isGeodesicCurveOn_affine_Icc (I := I) (M := M) hab hσgeo, hg_cont,
    hg_maps, hg_len⟩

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
    simpa only [ContinuousMap.coe_mk, Subtype.coe_mk] using hg_a
  · have hz' : z = (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) := Subtype.ext hzb
    subst hz'
    simpa only [ContinuousMap.coe_mk, Subtype.coe_mk] using hg_b

omit [IsRiemannianManifold I M] in
/-- If the arcs over `[a, b]` both lie in a uniformly normal set `U`, they are homotopic relative
to their endpoints in the ambient manifold. -/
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
  -- The two displayed continuous maps are definitionally `α` and `β`; name them for the helper.
  change α.HomotopicRel β S₀
  refine homotopicRel_of_forall_mem_riemannianExp_image_ball (I := I) (M := M)
    (r := hUn.normalRadius) (f := α) (g := β) (S := S₀) ?_ ?_ ?_
  · intro z
    exact hUn.isNormalDomain_ball (hmaps z.property)
  · intro z
    exact hUn.subset_image_riemannianExp_ball (hmaps z.property) (hg_maps z.property)
  · intro z hz
    exact (arcReparam_eqOn_endpoints hab hg_cont hg_a hg_b z hz).symm

private lemma replacementLoop_zero_eq_one {γ : C(Circle, M)} {g : ℝ → M} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hg_a : g a = loopLift γ a) (hg_b : g b = loopLift γ b) :
    Set.piecewise (Icc a b) g (loopLift γ) 0 =
      Set.piecewise (Icc a b) g (loopLift γ) 1 := by
  obtain ⟨hzero, hone⟩ := replacementLoop_endpoints ha hab hb hg_a hg_b
  rw [hzero, hone]
  exact loopLift_zero_eq_one γ

omit [IsRiemannianManifold I M] in
/-- Replacing a subarc of a free loop by any continuous arc `g` in a uniformly normal set `U` with
the same endpoints produces a freely homotopic loop whose periodic lift agrees with the
replacement on `[0, 1]`. -/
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
  have hδR_closed : δR 0 = δR 1 := by
    simpa only [δR] using replacementLoop_zero_eq_one ha hab hb hg_a hg_b
  let δ : C(Circle, M) := loopOfClosedCurve δR hδR_cont hδR_closed.symm
  have hδR_eq : EqOn (loopLift δ) δR (Icc (0 : ℝ) 1) :=
    eqOn_loopLift_loopOfClosedCurve hδR_cont hδR_closed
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
  have hHloop_zero : ∀ t : unitInterval, Hloop (0, t) = loopLift γ t :=
    fun t ↦ piecewiseHomotopy_zero_left H (fun _ ↦ rfl) t
  have hHloop_one : ∀ t : unitInterval, Hloop (1, t) = loopLift δ t := by
    intro t
    rw [show Hloop (1, t) = piecewiseHomotopy γ H (1, t) from rfl,
      piecewiseHomotopy_one_left H t, hδR_eq t.property]
    by_cases hmem : (t : ℝ) ∈ Icc a b
    · rw [dite_eq_left hmem]
      simp [δR, hmem]
    · rw [dite_eq_right hmem]
      simp [δR, hmem]
  have hHcl : ∀ s : unitInterval, Hloop (s, 0) = Hloop (s, 1) := by
    intro s
    rw [show Hloop (s, 0) = piecewiseHomotopy γ H (s, 0) from rfl,
      show Hloop (s, 1) = piecewiseHomotopy γ H (s, 1) from rfl,
      piecewiseHomotopy_zero_right ha H hfS hS₀ s,
      piecewiseHomotopy_one_right hb H hgS hS₀ s]
    exact loopLift_zero_eq_one γ
  exact ⟨δ, joined_of_homotopyLoop hHloop_cont hHloop_zero hHloop_one hHcl, hδR_eq⟩

end LocalReplacementHelpers

end Manifold

end TauCeti
