/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Lifting
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import Mathlib.Topology.Homotopy.Lifting

/-!
# Radial transport in a nonsingular exponential ball

Lifting radial paths from a second preimage of the center produces a continuous transport
that preserves the exponential value. Each iterate grows the norm by at most the norm of the
second preimage. A collision in a finite prefix of the orbit forces a local period on a ball.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Function Manifold Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem eqOn_of_riemannianExp_comp_eqOn {p : M} {R r : ℝ}
    (hinj : ∀ v ∈ ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v))
    {s t : TangentSpace I p → TangentSpace I p} {v : TangentSpace I p}
    (hs : ContinuousOn s (ball 0 r)) (ht : ContinuousOn t (ball 0 r))
    (hsR : MapsTo s (ball 0 r) (ball 0 R)) (htR : MapsTo t (ball 0 r) (ball 0 R))
    (hproj : EqOn (riemannianExp I M p ∘ s) (riemannianExp I M p ∘ t) (ball 0 r))
    (hv : v ∈ ball 0 r) (heq : s v = t v) : EqOn s t (ball 0 r) := by
  let U := ball (0 : TangentSpace I p) r
  let B := ball (0 : TangentSpace I p) R
  let F := B.domRestrict (riemannianExp I M p)
  let S : U → B := fun x ↦ ⟨s x, hsR x.property⟩
  let T : U → B := fun x ↦ ⟨t x, htR x.property⟩
  have hS : Continuous S := (hs.comp_continuous continuous_subtypeVal
    (fun x ↦ x.property)).subtype_mk _
  have hT : Continuous T := (ht.comp_continuous continuous_subtypeVal
    (fun x ↦ x.property)).subtype_mk _
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp
    (convex_ball _ _).isPreconnected
  have hcomp : F ∘ S = F ∘ T := by
    -- Evaluating the restrictions recovers the given equality on the ball.
    funext x
    simpa only [F, S, T, Set.domRestrict_apply, Function.comp_apply] using hproj x.property
  have he := (T2Space.isSeparatedMap F).eq_of_comp_eq
    (isLocalHomeomorph_riemannianExp_ball hinj).isLocallyInjective hS hT
    hcomp ⟨v, hv⟩ (Subtype.ext heq)
  exact fun x hx ↦ congrArg Subtype.val (congrFun he ⟨x, hx⟩)

private theorem exists_lift_riemannianExp_radial {p : M} {R : ℝ}
    {u v : TangentSpace I p} (hu : riemannianExp I M p u = p) (hv : ‖u‖ + ‖v‖ < R)
    (hinj : ∀ w ∈ ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w)) :
    ∃ l : ℝ → TangentSpace I p, ContDiffOn ℝ 1 l (Icc 0 1) ∧ l 0 = u ∧
      EqOn (riemannianExp I M p ∘ l) (fun t ↦ riemannianExp I M p (t • v)) (Icc 0 1) ∧
      MapsTo l (Icc 0 1) (closedBall 0 (‖u‖ + ‖v‖)) := by
  have hdom := ball_subset_expDomain_of_injective_mfderiv_riemannianExp hinj
  have hvdom := hdom (mem_ball_zero_iff.mpr ((le_add_of_nonneg_left (norm_nonneg u)).trans_lt hv))
  have hseg : MapsTo (fun t : ℝ ↦ t • v) (Icc 0 1) (expDomain I M p) :=
    fun _ ht ↦ (starConvex_expDomain p).smul_mem hvdom ht.1 ht.2
  apply exists_lift_riemannianExp_Icc_from (norm_nonneg v) hv hinj
    (((contMDiffOn_riemannianExp (I := I) p).of_le (by simp)).comp
      (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffOn hseg)
  · simpa only [Function.comp_apply, zero_smul, riemannianExp_zero] using hu
  · rw [Function.comp_def, pathELength_riemannianExp_smul_of_mem_geodesicInterval
      zero_mem_geodesicInterval
      (mem_expDomain_iff.mp hvdom), sub_zero, ENNReal.ofReal_one, mul_one, ← ofReal_norm]

omit [I.Boundaryless] in
private theorem eq_zero_of_radial_lift_endpoint {p : M} {R : ℝ} {v : TangentSpace I p}
    {L : C(unitInterval, ball (0 : TangentSpace I p) R)}
    (hF : IsLocalHomeomorph ((ball (0 : TangentSpace I p) R).domRestrict (riemannianExp I M p)))
    (hseg : MapsTo (fun t : ℝ ↦ t • v) (Icc 0 1) (ball 0 R))
    (hproj : ∀ t : unitInterval,
      riemannianExp I M p (L t) = riemannianExp I M p ((t : ℝ) • v))
    (hone : (L 1 : TangentSpace I p) = v) : (L 0 : TangentSpace I p) = 0 := by
  let F := (ball (0 : TangentSpace I p) R).domRestrict (riemannianExp I M p)
  let k : C(unitInterval, ball (0 : TangentSpace I p) R) :=
    ⟨fun t ↦ ⟨(t : ℝ) • v, hseg t.property⟩,
      (continuous_subtypeVal.smul continuous_const).subtype_mk _⟩
  have hk (t : unitInterval) : (k t : TangentSpace I p) = (t : ℝ) • v := by
    simp only [k, ContinuousMap.coe_mk]
  have hcomp : F ∘ ⇑L = F ∘ ⇑k := by
    funext t
    simpa only [F, Function.comp_apply, Set.domRestrict_apply, hk] using hproj t
  have hsame := (T2Space.isSeparatedMap F).eq_of_comp_eq hF.isLocallyInjective
    L.continuous k.continuous hcomp 1
    (Subtype.ext (by simpa only [hk, Set.Icc.coe_one, one_smul] using hone))
  simpa only [hk, Set.Icc.coe_zero, zero_smul] using congrArg Subtype.val (congrFun hsame 0)

/-- The lifted radial segments based at a second center preimage give a continuous motion
on the tangent vectors with enough radial margin. It preserves the exponential value, obeys
Gauss's radial bound, and cannot fix a vector when the initial preimage is nonzero. -/
theorem exists_continuous_radial_lift_riemannianExp {p : M} {R : ℝ} {u : TangentSpace I p}
    (hu : riemannianExp I M p u = p) (huR : ‖u‖ < R)
    (hinj : ∀ v ∈ ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v)) :
    let A := {v : TangentSpace I p // ‖u‖ + ‖v‖ < R}
    let B := ball (0 : TangentSpace I p) R
    ∃ D : C(A, B),
      (∀ v, riemannianExp I M p (D v) = riemannianExp I M p v) ∧
      (∀ v, ‖(D v : TangentSpace I p)‖ ≤ ‖u‖ + ‖(v : TangentSpace I p)‖) ∧
      (∀ v : A, (v : TangentSpace I p) = 0 → (D v : TangentSpace I p) = u) ∧
      (u ≠ 0 → ∀ v, (D v : TangentSpace I p) ≠ (v : TangentSpace I p)) := by
  dsimp only
  let A := {v : TangentSpace I p // ‖u‖ + ‖v‖ < R}
  let B := ball (0 : TangentSpace I p) R
  let f := riemannianExp I M p
  let F := B.domRestrict f
  have hdom : B ⊆ expDomain I M p := ball_subset_expDomain_of_injective_mfderiv_riemannianExp hinj
  have hF : IsLocalHomeomorph F := isLocalHomeomorph_riemannianExp_ball hinj
  let uB : B := ⟨u, mem_ball_zero_iff.mpr huR⟩
  have hvB (v : A) : (v : TangentSpace I p) ∈ B :=
    mem_ball_zero_iff.mpr ((le_add_of_nonneg_left (norm_nonneg u)).trans_lt v.property)
  have hseg (v : A) : MapsTo (fun t : ℝ ↦ t • (v : TangentSpace I p)) (Icc 0 1) B :=
    fun _ ht ↦ ((convex_ball (0 : TangentSpace I p) R).starConvex
      (mem_ball_self ((norm_nonneg u).trans_lt huR))).smul_mem (hvB v) ht.1 ht.2
  choose l hl h0 hp hm using fun v : A ↦ exists_lift_riemannianExp_radial hu v.property hinj
  let L (v : A) : C(unitInterval, B) :=
    ⟨fun t ↦ ⟨l v t, closedBall_subset_ball v.property (hm v t.property)⟩,
      ((hl v).continuousOn.comp_continuous continuous_subtypeVal
        (fun t ↦ t.property)).subtype_mk _⟩
  let G : C(unitInterval × A, M) :=
    ⟨fun tv ↦ f ((tv.1 : ℝ) • (tv.2 : TangentSpace I p)),
      (continuousOn_riemannianExp (I := I) p).comp_continuous
        ((continuous_subtypeVal.comp continuous_fst).smul
          (continuous_subtypeVal.comp continuous_snd))
        (fun tv ↦ hdom (hseg tv.2 tv.1.property))⟩
  have hL0 (v : A) : L v 0 = uB :=
    Subtype.ext (by simpa only [L, uB, ContinuousMap.coe_mk, Set.Icc.coe_zero] using h0 v)
  have hproj (v : A) (t : unitInterval) : F (L v t) = G (t, v) := by
    simpa only [F, L, G, f, Set.domRestrict_apply, ContinuousMap.coe_mk,
      Function.comp_apply] using hp v t.property
  have hj : Continuous (fun tv : unitInterval × A ↦ L tv.2 tv.1) :=
    hF.continuous_lift (T2Space.isSeparatedMap F) G
      (funext fun tv ↦ hproj tv.2 tv.1)
      (by simpa only [hL0] using (continuous_const : Continuous (fun _ : A ↦ uB)))
      (fun v ↦ (L v).continuous)
  let D : C(A, B) := ⟨fun v ↦ L v 1, hj.comp (continuous_const.prodMk continuous_id)⟩
  have hD (v : A) : (D v : TangentSpace I p) = l v 1 := by
    simp only [D, L, ContinuousMap.coe_mk, Set.Icc.coe_one]
  refine ⟨D, ?_, fun v ↦ by rw [hD]; exact mem_closedBall_zero_iff.mp (hm v unitInterval.one_mem),
    ?_, ?_⟩
  · intro v
    simpa only [hD, Function.comp_apply, one_smul] using hp v unitInterval.one_mem
  · intro v hv
    have hconst := (T2Space.isSeparatedMap F).const_of_comp hF.isLocallyInjective
      (L v).continuous (fun s t ↦ by simp only [hproj, G, ContinuousMap.coe_mk, hv, smul_zero]) 1 0
    simpa only [D, ContinuousMap.coe_mk, uB] using congrArg Subtype.val (hconst.trans (hL0 v))
  · intro hne v heq
    have hz := eq_zero_of_radial_lift_endpoint hF (hseg v)
      (fun t ↦ by simpa only [F, G, f, Set.domRestrict_apply, ContinuousMap.coe_mk] using hproj v t)
      (by simpa only [D, ContinuousMap.coe_mk] using heq)
    rw [hL0] at hz
    exact hne hz

omit [I.Boundaryless] in
private theorem radial_iterate_bounds {p : M} {R : ℝ} {u : TangentSpace I p}
    {d : TangentSpace I p → TangentSpace I p}
    (hcont : ContinuousOn d {v | ‖u‖ + ‖v‖ < R})
    (hproj : EqOn (riemannianExp I M p ∘ d) (riemannianExp I M p) {v | ‖u‖ + ‖v‖ < R})
    (hbound : ∀ v, ‖u‖ + ‖v‖ < R → ‖d v‖ ≤ ‖u‖ + ‖v‖) (n : ℕ) :
    let U := ball (0 : TangentSpace I p) (R - (n : ℝ) * ‖u‖)
    ContinuousOn (d^[n]) U ∧ EqOn (riemannianExp I M p ∘ d^[n]) (riemannianExp I M p) U ∧
    ∀ v ∈ U, ‖d^[n] v‖ ≤ (n : ℝ) * ‖u‖ + ‖v‖ := by
  dsimp only
  let U (n : ℕ) := ball (0 : TangentSpace I p) (R - (n : ℝ) * ‖u‖)
  induction n with
  | zero => simp [continuousOn_id, eqOn_refl]
  | succ n ih =>
    have hsub : U (n + 1) ⊆ U n := by
      apply ball_subset_ball
      push_cast
      linarith [norm_nonneg u]
    have hmaps : MapsTo (d^[n]) (U (n + 1)) {v | ‖u‖ + ‖v‖ < R} := by
      intro v hv
      have hv' := mem_ball_zero_iff.mp hv
      push_cast at hv'
      exact Set.mem_ofPred.mpr (by linarith [ih.2.2 v (hsub hv)])
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Function.iterate_succ'] using hcont.comp (ih.1.mono hsub) hmaps
    · intro v hv
      rw [Function.comp_apply, iterate_succ_apply']
      exact (hproj (hmaps hv)).trans (ih.2.1 (hsub hv))
    · intro v hv
      rw [iterate_succ_apply']
      push_cast
      exact (hbound _ (hmaps hv)).trans (by linarith [ih.2.2 v (hsub hv)])

private theorem mapsTo_ball_zero_of_norm_le_add {V : Type*} [SeminormedAddCommGroup V]
    {f : V → V} {r c : ℝ} (h : ∀ v ∈ ball 0 (r - c), ‖f v‖ ≤ c + ‖v‖) :
    MapsTo f (ball 0 (r - c)) (ball 0 r) := by
  intro v hv
  exact mem_ball_zero_iff.mpr ((h v hv).trans_lt (by linarith [mem_ball_zero_iff.mp hv]))

/-- The radial motion from a center preimage `u` can be iterated on smaller tangent balls.
Each iterate preserves the exponential, and each step costs at most `‖u‖` of radial margin.
Any iterate returning zero to itself fixes its entire ball of definition. -/
theorem exists_radial_lift_iterates_riemannianExp {p : M} {R : ℝ} {u : TangentSpace I p}
    (hu : riemannianExp I M p u = p) (huR : ‖u‖ < R)
    (hinj : ∀ v ∈ ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v)) :
    ∃ d : TangentSpace I p → TangentSpace I p, d 0 = u ∧
      (u ≠ 0 → ∀ v ∈ ball 0 (R - ‖u‖), d v ≠ v) ∧
      ∀ n : ℕ,
        let U := ball (0 : TangentSpace I p) (R - (n : ℝ) * ‖u‖)
        ContinuousOn (d^[n]) U ∧ EqOn (riemannianExp I M p ∘ d^[n]) (riemannianExp I M p) U ∧
        (∀ v ∈ U, ‖d^[n] v‖ ≤ (n : ℝ) * ‖u‖ + ‖v‖) ∧
        (0 ∈ U → d^[n] 0 = 0 → EqOn (d^[n]) id U) := by
  classical
  obtain ⟨D, hDproj, hDbound, hDzero, hDfree⟩ :=
    exists_continuous_radial_lift_riemannianExp hu huR hinj
  let d (v : TangentSpace I p) : TangentSpace I p :=
    if h : ‖u‖ + ‖v‖ < R then D ⟨v, h⟩ else 0
  have hd (v : TangentSpace I p) (hv : ‖u‖ + ‖v‖ < R) : d v = D ⟨v, hv⟩ := dite_eq_left hv
  have hcont : ContinuousOn d {v | ‖u‖ + ‖v‖ < R} := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp D.continuous).congr fun v ↦ (hd v v.property).symm
  let U (n : ℕ) := ball (0 : TangentSpace I p) (R - (n : ℝ) * ‖u‖)
  have hproj : EqOn (riemannianExp I M p ∘ d) (riemannianExp I M p) {v | ‖u‖ + ‖v‖ < R} :=
    fun v hv ↦ (congrArg (riemannianExp I M p) (hd v hv)).trans (hDproj ⟨v, hv⟩)
  have hbound (v : TangentSpace I p) (hv : ‖u‖ + ‖v‖ < R) : ‖d v‖ ≤ ‖u‖ + ‖v‖ :=
    (congrArg norm (hd v hv)).le.trans (hDbound ⟨v, hv⟩)
  have hcontrol := radial_iterate_bounds hcont hproj hbound
  refine ⟨d, ?_, ?_, fun n ↦ ⟨(hcontrol n).1, (hcontrol n).2.1, (hcontrol n).2.2, ?_⟩⟩
  · have hz : ‖u‖ + ‖(0 : TangentSpace I p)‖ < R := by simpa using huR
    rw [hd _ hz]
    exact hDzero _ rfl
  · intro hne v hv
    have hv' : ‖u‖ + ‖v‖ < R := by linarith [mem_ball_zero_iff.mp hv]
    rw [hd v hv']
    exact hDfree hne _
  · intro hzero hreturn
    let B := ball (0 : TangentSpace I p) R
    have hs : U n ⊆ B := ball_subset_ball (sub_le_self _ (by positivity))
    have hdB : MapsTo (d^[n]) (U n) B := mapsTo_ball_zero_of_norm_le_add (hcontrol n).2.2
    exact eqOn_of_riemannianExp_comp_eqOn hinj (hcontrol n).1 continuousOn_id hdB
      (fun _ hv ↦ hs hv) (hcontrol n).2.1 hzero hreturn

private theorem iterate_sub_eq_self_of_pred {α : Type*} {d : α → α} {x : α} {N : ℕ}
    (hpred : ∀ i j : ℕ, i ≤ j → j + 1 ≤ N →
      d^[i + 1] x = d^[j + 1] x → d^[i] x = d^[j] x)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N) (heq : d^[i] x = d^[j] x) :
    d^[j - i] x = x := by
  induction i generalizing j with
  | zero => simpa using heq.symm
  | succ i ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simpa only [Nat.succ_sub_succ_eq_sub] using
      ih (by omega) (by omega) (hpred i j (by omega) hj heq)

/-- A short nonzero exponential return gives either a finite local deck period or `N + 1`
distinct preimages of the center. The `i`th preimage has norm at most `i * ‖u‖`. In the
periodic case, the period holds on the ball on which the first `N` iterates stay in range. -/
theorem exists_radial_lift_riemannianExp_period_or_fiber {p : M} {R : ℝ} {u : TangentSpace I p}
    (hu : riemannianExp I M p u = p) (hu₀ : u ≠ 0) {N : ℕ}
    (hN : (N : ℝ) * ‖u‖ < R)
    (hinj : ∀ v ∈ ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v)) :
    (∃ d : TangentSpace I p → TangentSpace I p, d 0 = u ∧
      (∀ v ∈ ball 0 (R - ‖u‖), d v ≠ v) ∧
      (∀ i ≤ N, ContinuousOn (d^[i]) (ball 0 (R - (N : ℝ) * ‖u‖)) ∧
        EqOn (riemannianExp I M p ∘ d^[i]) (riemannianExp I M p)
          (ball 0 (R - (N : ℝ) * ‖u‖)) ∧
        ∀ v ∈ ball 0 (R - (N : ℝ) * ‖u‖), ‖d^[i] v‖ ≤ (i : ℝ) * ‖u‖ + ‖v‖) ∧
      ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ EqOn (d^[k]) id (ball 0 (R - (N : ℝ) * ‖u‖))) ∨
    ∃ y : Fin (N + 1) → TangentSpace I p, Injective y ∧
      ∀ i, riemannianExp I M p (y i) = p ∧ ‖y i‖ ≤ (i.val : ℝ) * ‖u‖ := by
  obtain rfl | hpos := Nat.eq_zero_or_pos N
  · refine Or.inr ⟨fun _ ↦ 0, ?_, fun i ↦ ⟨riemannianExp_zero _, ?_⟩⟩
    · intro i j _
      exact Fin.ext (by omega)
    · exact norm_zero.trans_le (mul_nonneg (Nat.cast_nonneg i.val) (norm_nonneg u))
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hpos
  have huR : ‖u‖ < R := by
    have h := mul_le_mul_of_nonneg_right hN₁ (norm_nonneg u)
    rw [one_mul] at h
    exact h.trans_lt hN
  obtain ⟨d, hd₀, hdfree, hcontrol⟩ := exists_radial_lift_iterates_riemannianExp hu huR hinj
  let U (n : ℕ) := ball (0 : TangentSpace I p) (R - (n : ℝ) * ‖u‖)
  have hsub (i j : ℕ) (hij : i ≤ j) : U j ⊆ U i :=
    ball_subset_ball (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (norm_nonneg u)) R)
  have hmaps (i j : ℕ) (hij : i ≤ j) : MapsTo (d^[i]) (U j) (ball 0 R) :=
    (mapsTo_ball_zero_of_norm_le_add (hcontrol i).2.2.1).mono_left (hsub i j hij)
  have hzero : (0 : TangentSpace I p) ∈ U N := mem_ball_zero_iff.mpr (by simpa using hN)
  have hpred (i j : ℕ) (hij : i ≤ j) (hj : j + 1 ≤ N)
      (heq : d^[i + 1] 0 = d^[j + 1] 0) : d^[i] 0 = d^[j] 0 := by
    have hmem : u ∈ U j := by
      have hb := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (↑(j + 1) : ℝ) ≤ N)
        (norm_nonneg u)
      push_cast at hb
      exact mem_ball_zero_iff.mpr (by linarith)
    have he : d^[i] u = d^[j] u := by simpa only [iterate_succ_apply, hd₀] using heq
    exact eqOn_of_riemannianExp_comp_eqOn hinj ((hcontrol i).1.mono (hsub i j hij))
      (hcontrol j).1 (hmaps i j hij) (hmaps j j le_rfl)
      (((hcontrol i).2.1.mono (hsub i j hij)).trans (hcontrol j).2.1.symm)
      hmem he (hsub j N (by omega) hzero)
  let y : Fin (N + 1) → TangentSpace I p := fun i ↦ d^[i.val] 0
  by_cases hy : Injective y
  · refine Or.inr ⟨y, hy, fun i ↦ ?_⟩
    have hi := hsub i.val N (by omega) hzero
    exact ⟨(hcontrol i.val).2.1 hi |>.trans (riemannianExp_zero _),
      by simpa only [norm_zero, add_zero] using (hcontrol i.val).2.2.1 0 hi⟩
  · rw [Injective] at hy
    push Not at hy
    obtain ⟨i, j, heq, hne⟩ := hy
    wlog hij : i < j generalizing i j
    · exact this j i heq.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hij) hne.symm)
    have hk : j.val - i.val ≤ N := by omega
    have hret := iterate_sub_eq_self_of_pred hpred hij (by omega) heq
    exact Or.inl ⟨d, hd₀, hdfree hu₀, fun l hl ↦ ⟨(hcontrol l).1.mono (hsub l N hl),
      (hcontrol l).2.1.mono (hsub l N hl), fun v hv ↦ (hcontrol l).2.2.1 v (hsub l N hl hv)⟩,
      j.val - i.val, Nat.sub_pos_of_lt hij, hk,
      ((hcontrol (j.val - i.val)).2.2.2 (hsub _ N hk hzero) hret).mono (hsub _ N hk)⟩

end TauCeti.Manifold
