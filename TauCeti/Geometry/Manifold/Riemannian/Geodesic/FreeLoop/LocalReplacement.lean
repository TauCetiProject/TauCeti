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
public import TauCeti.Topology.MappingSpace.FreeLoop.Length
public import TauCeti.Topology.PathComponent
public import TauCeti.Topology.Homotopy.Homotopic.With
public import TauCeti.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Topology.Piecewise

/-!
# Local replacement of a minimizing loop

Let `γ : C(Circle, M)` be a loop on a Riemannian manifold `M`, and let `g : ℝ → M` be a
continuous arc on a subinterval `[a, b] ⊆ [0, 1]` with the same endpoints as the periodic lift
`loopLift γ`. This file replaces the subarc of `γ` by `g`:

* `TauCeti.Manifold.exists_isGeodesicCurveOn_Icc_eVariationOn_eq_edist`: in a strongly
  geodesically convex set `U`, any two points are joined by a minimizing geodesic segment whose
  variation is the distance between the endpoints, reparametrized to a prescribed interval
  `[a, b]`.
* `TauCeti.Manifold.exists_joined_replacementLoop`: if the subarc and the replacement arc both
  lie in a uniformly normal set `U`, the piecewise replacement loop is freely homotopic to `γ` and
  its periodic lift agrees with the replacement on `[0, 1]`.
* `TauCeti.Manifold.eVariationOn_loopLift_Icc_eq_edist_of_mapsTo`: for a finite-length
  minimizer `γ` in its free homotopy class, if the image of `[a, b]` lies in a strongly
  geodesically convex uniformly normal set, the variation of the subarc equals the distance
  between its endpoints.

The general free-loop API is provided by
`TauCeti.Topology.MappingSpace.FreeLoop.PeriodicLift` and
`TauCeti.Topology.MappingSpace.FreeLoop.Length`; the metric comparison along a free homotopy is
`TauCeti.eVariationOn_Icc_eq_edist_of_joined`.

## References

* R. L. Bishop, *Riemannian Geometry*, arXiv:1303.5390v2, Theorem 7.9 (the free-loop minimizer and
  closed-geodesic route to Synge's theorem).
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser 1992, Ch. 12, §2 (closed geodesics in free
  homotopy classes).
-/

public section

open Bundle CovariantDerivative Filter Manifold Set
open TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

section LocalReplacement

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Reparametrizing a geodesic on `[0, 1]` by the normalization `t ↦ (t - a) / (b - a)` gives a
geodesic on `[a, b]`. -/
private lemma isGeodesicCurveOn_affine_Icc {σ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hσ : IsGeodesicCurveOn I σ (Icc (0 : ℝ) 1)) :
    IsGeodesicCurveOn I (fun t : ℝ ↦ σ ((t - a) / (b - a))) (Icc a b) := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hfun : (fun t : ℝ ↦ (1 / (b - a)) * t + (-a / (b - a))) =
      fun t : ℝ ↦ (t - a) / (b - a) := by
    funext t
    field_simp [hba]
    ring
  have hmaps : MapsTo (fun t : ℝ ↦ (1 / (b - a)) * t + (-a / (b - a)))
      (Icc a b) (Icc (0 : ℝ) 1) := by
    rw [hfun]
    exact mapsTo_sub_div_sub_Icc a b hab
  have h := hσ.comp_affine (1 / (b - a)) (-a / (b - a)) (uniqueDiffOn_Icc hab) hmaps
  have hcomp : (σ ∘ fun t : ℝ ↦ (1 / (b - a)) * t + (-a / (b - a))) =
      fun t : ℝ ↦ σ ((t - a) / (b - a)) := by
    funext t
    rw [Function.comp_apply, show (1 / (b - a)) * t + (-a / (b - a)) =
      (t - a) / (b - a) from congrFun hfun t]
  rwa [hcomp] at h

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
  have hτmaps : MapsTo τ (Icc a b) (Icc (0 : ℝ) 1) := mapsTo_sub_div_sub_Icc a b hab
  have hτmono : MonotoneOn τ (Icc a b) := monotoneOn_sub_div_sub_Icc a b hab
  have hτimg : τ '' Icc a b = Icc (0 : ℝ) 1 := image_sub_div_sub_Icc a b hab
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

end LocalReplacement

section ReplacementTopology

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

/-- The piecewise replacement path takes the same value at `0` and `1`. -/
private lemma replacementLoop_zero_eq_one {γ : C(Circle, M)} {g : ℝ → M} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hg_a : g a = loopLift γ a) (hg_b : g b = loopLift γ b) :
    Set.piecewise (Icc a b) g (loopLift γ) 0 =
      Set.piecewise (Icc a b) g (loopLift γ) 1 := by
  obtain ⟨hzero, hone⟩ := replacementLoop_endpoints ha hab hb hg_a hg_b
  rw [hzero, hone]
  exact loopLift_zero_eq_one γ

end ReplacementTopology

section ReplacementHomotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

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

end ReplacementHomotopy

section LocalReplacementTheorem

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Local replacement.** Let `γ` be a loop minimizing `freeLoopLength` in its free homotopy class
and assume it has finite length. If the image of a subinterval `[a,b] ⊆ [0,1]` lies in a set `U`
which is strongly geodesically convex and uniformly normal, then the variation of the subarc is
the distance between its endpoints. -/
theorem eVariationOn_loopLift_Icc_eq_edist_of_mapsTo
    {γ : C(Circle, M)}
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hfin : freeLoopLength γ < ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {U : Set M} (hUconv : IsStronglyGeodesicallyConvex I U) (hUn : IsUniformlyNormal I U)
    (hmaps : MapsTo (loopLift γ) (Icc a b) U) :
    eVariationOn (loopLift γ) (Icc a b) = edist (loopLift γ a) (loopLift γ b) := by
  classical
  have hxU : loopLift γ a ∈ U := hmaps (left_mem_Icc.2 hab.le)
  have hyU : loopLift γ b ∈ U := hmaps (right_mem_Icc.2 hab.le)
  obtain ⟨g, hg_a, hg_b, _hg_geo, hg_cont, hg_maps, hg_len⟩ :=
    exists_isGeodesicCurveOn_Icc_eVariationOn_eq_edist (I := I) (M := M) hab hUconv hxU hyU
  obtain ⟨δ, hjoin, hδR_eq⟩ :=
    exists_joined_replacementLoop (I := I) (M := M) ha hab hb hg_cont hg_a hg_b hUn hmaps hg_maps
  exact eVariationOn_Icc_eq_edist_of_joined ha hab hb hmin hfin hg_a hg_b hg_len hjoin hδR_eq

end LocalReplacementTheorem

end TauCeti.Manifold
