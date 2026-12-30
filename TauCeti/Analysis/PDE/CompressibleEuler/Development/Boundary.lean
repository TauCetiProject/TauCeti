/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Development.Basic
import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Boundary
import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Monotone
import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Openness

/-!
# The boundary of an Euler development

At a regular boundary point after the initial time, the outward conormal is future causal
for the limiting sound cone. Thus the boundary is spacelike or null, with the development
on its past side. This one-sided inequality requires neither maximality nor an extension of
the fluid solution.

If moreover the solution extends periodically to a classical solution near the boundary point,
and no development adding only points of the translates of that neighbourhood contains it, as
for a maximal development, then the boundary is null there for the extension. A strictly
spacelike boundary would let us add the translates of a small moving cone below the point.

## Main results

* `TauCeti.CompressibleEuler.EquationOfState.boundary_futureCausal`: the outward conormal of a
  development is future causal at a boundary point.
* `TauCeti.CompressibleEuler.EquationOfState.boundary_null`: the regular boundary of a maximal
  development is null for the acoustical form of an extension of the solution.

## References

* D. Christodoulou, *The Shock Development Problem*, arXiv:1705.00828v1, introduction.
* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*,
  arXiv:1212.2867v2, Chapter 1.
-/

public section

open Set Filter Topology Metric

namespace TauCeti.CompressibleEuler.EquationOfState

/-- **The boundary of a development is future causal.** Suppose the development is locally
given by `φ < 0` at a boundary point `q` after the initial time, and the sound speed and velocity
have limits `c > 0` and `v` from inside. If `φ` is differentiable at `q`, then
`∂ₜφ + v · ∇φ ≥ c ‖∇φ‖` there. For a regular defining function this says that the outward
conormal is future causal. If `φ` is not differentiable at `q`, then `fderiv ℝ φ q` is zero
and the formal inequality reduces to `0 ≤ 0`. -/
theorem boundary_futureCausal {n : ℕ} (e : EquationOfState) {t₀ : ℝ}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsDevelopment t₀ Λ S Ubar D U) {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ frontier D) (hqt : t₀ < q.1) {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hD : ∀ᶠ p in 𝓝 q, p ∈ D ↔ φ p < 0) {c : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hc : 0 < c) (hκ : Tendsto (e.acousticalCone U) (𝓝[D] q) (𝓝 (c, v))) :
    c * ‖(fderiv ℝ φ q).comp (.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤ fderiv ℝ φ q (1, v) := by
  by_cases hd : DifferentiableAt ℝ φ q
  swap
  · simp [fderiv_zero_of_not_differentiableAt hd]
  have hqD : q ∉ D := fun hmem ↦
    hq.2 (mem_interior_iff_mem_nhds.2 (h.isHalfSpaceDomain.mem_nhds hmem hqt))
  have hle : φ q ≤ 0 := by
    apply le_of_tendsto_of_frequently hd.continuousAt.tendsto
    exact ((mem_closure_iff_frequently.1 hq.1).and_eventually hD).mono
      fun _ hp ↦ (hp.2.mp hp.1).le
  refine mul_norm_comp_inr_le_of_futureDomainOfDependence_eq h.futureDomainOfDependence_eq
    hqD (fun p hp ↦ (mem_singleton_iff.1 hp.1).trans_le hqt.le) hc hκ ?_
    hd.hasFDerivAt.hasFDerivWithinAt
  filter_upwards [self_mem_nhdsWithin, hD.filter_mono nhdsWithin_le_nhds] with p hp hpD
  exact hle.trans (not_lt.1 fun hneg ↦ hp (hpD.2 hneg))

/-! ### Nullity -/

section Null

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {κ : ℝ × E → ℝ × E} {D D' : Set (ℝ × E)} {t₀ M R ε : ℝ} {q p : ℝ × E} {w : E} {J : Set ℝ}
  {x : ℝ → E}

/-- Past causal curves from a small moving cone reach the rest of the domain. Let `D'` be a
half-space domain on which `κ = (c, v)` is continuous with `c > 0`, and let the part
`O = {z ∈ ball q R | ‖z.2 - q.2 - (z.1 - q.1) w‖ + M (z.1 - q.1) < ε}` of a moving cone lie in `D'`
after the time `t₀`, with `‖v - w‖ + c ≤ M` there. If the points of `D'` outside `D` near `q` lie
in `O ∩ closedBall q (R / 4)` and all others are outside `closedBall q R`, then every
past-inextendible causal curve in `D'` ending in `O ∩ closedBall q (R / 4)` meets `D`. -/
private theorem exists_mem_of_isPastInextendible_of_moving_cone (hD' : IsHalfSpaceDomain t₀ D')
    (hκ : ContinuousOn κ D') (hc : ∀ z ∈ D', 0 < (κ z).1) (hR : 0 < R)
    (hO : ∀ z ∈ ball q R, ‖z.2 - q.2 - (z.1 - q.1) • w‖ + M * (z.1 - q.1) < ε → z ∈ D')
    (hOt : ∀ z ∈ ball q R, t₀ < z.1)
    (hκM : ∀ z ∈ ball q R, z ∈ D' → ‖(κ z).2 - w‖ + (κ z).1 ≤ M)
    (hsep : ∀ z ∈ D', z ∉ D → (z ∈ closedBall q (R / 4) ∧
      ‖z.2 - q.2 - (z.1 - q.1) • w‖ + M * (z.1 - q.1) < ε) ∨ z ∉ closedBall q R)
    (hpq : p ∈ closedBall q (R / 4))
    (hx : IsPastCausalCurve κ D' p J x) (hinext : IsPastInextendible κ D' p J x) :
    ∃ τ ∈ J, (τ, x τ) ∈ D := by
  set g : ℝ × E → ℝ := fun z ↦ ‖z.2 - q.2 - (z.1 - q.1) • w‖ + M * (z.1 - q.1)
  by_contra! hnot
  -- The curve is connected, so it stays in the cone near `q` and never reaches the far points.
  have hΓ : IsPreconnected ((fun t ↦ (t, x t)) '' J) :=
    hx.ordConnected.isPreconnected.image _
      (continuousOn_id.prodMk hx.locallyLipschitzOn.continuousOn)
  have hdisj : Disjoint (ball q (R / 2)) (closedBall q R)ᶜ :=
    disjoint_compl_right_iff_subset.2
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  have hsmall : closedBall q (R / 4) ⊆ ball q (R / 2) :=
    closedBall_subset_ball (by linarith)
  have hpΓ : p ∈ (fun t ↦ (t, x t)) '' J := ⟨p.1, hx.isGreatest.1, by simp [hx.apply_fst]⟩
  have hball := hΓ.subset_left_of_subset_union isOpen_ball isClosed_closedBall.isOpen_compl
    hdisj (by
      rintro _ ⟨t, ht, rfl⟩
      exact (hsep _ (hx.mem t ht) (hnot t ht)).imp (fun h ↦ hsmall h.1) id)
    ⟨p, hpΓ, hsmall hpq⟩
  have hlens (t : ℝ) (ht : t ∈ J) : (t, x t) ∈ closedBall q (R / 4) ∧ g (t, x t) < ε :=
    (hsep _ (hx.mem t ht) (hnot t ht)).resolve_right fun h ↦
      h (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
        (hball ⟨t, ht, rfl⟩))
  have hR4 : closedBall q (R / 4) ⊆ ball q R := closedBall_subset_ball (by linarith)
  have hM (t : ℝ) (ht : t ∈ J) : ‖(κ (t, x t)).2 - w‖ + (κ (t, x t)).1 ≤ M :=
    hκM _ (hR4 (hlens t ht).1) (hx.mem t ht)
  -- Along the curve, the distance to the axis of the cone grows into the past at speed `≤ M`.
  have hg (t : ℝ) (ht : t ∈ J) : g (t, x t) ≤ g p := by
    have h := hx.norm_sub_sub_smul_le_add hM ht q.2 q.1
    simp only [g]
    linarith
  -- So the curve stays in a closed subset of the cone, where it must reach the time `t₀`.
  set C := closedBall q (R / 4) ∩ {z | g z ≤ g p}
  have hC : IsComplete C :=
    (isClosed_closedBall.inter (isClosed_le (by fun_prop) continuous_const)).isComplete
  have hgp : g p < ε := by simpa only [hx.apply_fst] using (hlens p.1 hx.isGreatest.1).2
  have hCD : C ⊆ D' := fun z hz ↦ hO z (hR4 hz.1) (hz.2.trans_lt hgp)
  have ht₀ := hinext.left_mem_of_isComplete hD' hκ hc hx hC hCD
    (fun t ht ↦ ⟨(hlens t ht).1, hg t ht⟩) (M := M + ‖w‖) fun t ht ↦ by
      have := norm_le_norm_sub_add (κ (t, x t)).2 w
      linarith [hM t ht]
  exact (hOt _ (hR4 (hlens t₀ ht₀).1)).false

end Null

variable {n : ℕ} {e : EquationOfState} {t₀ : ℝ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {D O : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U V : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-- The spatial translates of an open set by a group of periods form an open set. -/
private theorem isOpen_setOf_exists_mem_translate (hO : IsOpen O) :
    IsOpen {z : ℝ × EuclideanSpace ℝ (Fin n) | ∃ l ∈ Λ, (z.1, z.2 - l) ∈ O} :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨l, hl, hz⟩ ↦
    ⟨(fun y : ℝ × EuclideanSpace ℝ (Fin n) ↦ (y.1, y.2 - l)) ⁻¹' O, fun _ hy ↦ ⟨l, hl, hy⟩,
      hO.preimage (by fun_prop), hz⟩

/-- Adding to a development the translates of an open set after the initial time gives a
half-space domain. -/
private theorem IsDevelopment.isHalfSpaceDomain_union_translate
    (h : e.IsDevelopment t₀ Λ S Ubar D U) (hO : IsOpen O) (hOt : ∀ z ∈ O, t₀ < z.1) :
    IsHalfSpaceDomain t₀ (D ∪ {z | ∃ l ∈ Λ, (z.1, z.2 - l) ∈ O}) := by
  refine h.isHalfSpaceDomain.union ?_
  convert (isOpen_setOf_exists_mem_translate (Λ := Λ) hO).isHalfSpaceDomain_inter t₀ using 1
  refine (inter_eq_left.2 fun z hz ↦ ?_).symm
  obtain ⟨l, -, hz⟩ := hz
  exact ⟨(hOt (z.1, z.2 - l) hz).le, mem_univ _⟩

/-- A development contains only points which depend on the data in a larger set, for every field
agreeing with its solution on its domain. -/
private theorem IsDevelopment.subset_futureDomainOfDependence
    {D' : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsDevelopment t₀ Λ S Ubar D U) (hU' : EqOn U' U D) (hDD' : D ⊆ D') :
    D ⊆ futureDomainOfDependence (e.acousticalCone U') D' ({t₀} ×ˢ S) := by
  have := futureDomainOfDependence_mono (κ := e.acousticalCone U') h.isHalfSpaceDomain hDD'
    (subset_refl ({t₀} ×ˢ S))
  rwa [(h.congr hU').futureDomainOfDependence_eq] at this

open Classical in
/-- The field equal to the solution `U` of a development on its domain `D` and to a classical
solution `V` on the translates `W` of an open set elsewhere is a classical solution on `D ∪ W`,
provided `V = U` on `D ∩ W`. -/
private theorem IsDevelopment.isSolution_piecewise_union_translate
    (h : e.IsDevelopment t₀ Λ S Ubar D U) (hO : IsOpen O) (hOt : ∀ z ∈ O, t₀ < z.1)
    (hV : e.IsSolution {z | ∃ l ∈ Λ, (z.1, z.2 - l) ∈ O} V)
    (hVU : ∀ z ∈ D, (∃ l ∈ Λ, (z.1, z.2 - l) ∈ O) → V z = U z) :
    e.IsSolution (D ∪ {z | ∃ l ∈ Λ, (z.1, z.2 - l) ∈ O}) (D.piecewise U V) := by
  have hW := isOpen_setOf_exists_mem_translate (Λ := Λ) hO
  have hD' := h.isHalfSpaceDomain_union_translate hO hOt
  refine isSolution_of_forall_exists_mem_nhdsWithin fun z hz ↦ hz.elim (fun hzD ↦ ?_) fun hzW ↦ ?_
  · exact ⟨D, subset_union_left, nhdsWithin_mono z hD'.subset
      (h.isHalfSpaceDomain.mem_nhdsWithin hzD), h.isSolution.congr (piecewise_eqOn D U V)⟩
  · refine ⟨_, subset_union_right, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hzW),
      hV.congr fun y hy ↦ ?_⟩
    by_cases hyD : y ∈ D
    · rw [piecewise_eq_of_mem _ _ _ hyD, hVU y hyD hy]
    · exact piecewise_eq_of_notMem _ _ _ hyD

open Classical in
/-- **Adding translates of an open set to a development.** Let `V` be a periodic classical solution
on the translates `W` of an open set `O` after the time `t₀`, which agrees with the solution of the
development `(D, U)` on `D ∩ W`. If the points of `O` outside `D` depend on the data in `D ∪ W`,
for the field equal to `U` on `D` and to `V` elsewhere, then this field is a development over
`D ∪ W`. -/
private theorem IsDevelopment.union_translate (h : e.IsDevelopment t₀ Λ S Ubar D U)
    (hO : IsOpen O) (hOt : ∀ z ∈ O, t₀ < z.1)
    (hV : e.IsSolution {z | ∃ l ∈ Λ, (z.1, z.2 - l) ∈ O} V)
    (hVper : ∀ l ∈ Λ, ∀ z ∈ O, V (z.1, z.2 + l) = V z)
    (hVU : ∀ z ∈ D, (∃ l ∈ Λ, (z.1, z.2 - l) ∈ O) → V z = U z)
    (hdep : ∀ z ∈ O, z ∉ D → z ∈ futureDomainOfDependence (e.acousticalCone (D.piecewise U V))
      (D ∪ {z | ∃ l ∈ Λ, (z.1, z.2 - l) ∈ O}) ({t₀} ×ˢ S)) :
    e.IsDevelopment t₀ Λ S Ubar (D ∪ {z | ∃ l ∈ Λ, (z.1, z.2 - l) ∈ O}) (D.piecewise U V) := by
  set W := {z : ℝ × EuclideanSpace ℝ (Fin n) | ∃ l ∈ Λ, (z.1, z.2 - l) ∈ O}
  set U' := D.piecewise U V
  have hWt (z : ℝ × EuclideanSpace ℝ (Fin n)) (hz : z ∈ W) : t₀ < z.1 := by
    obtain ⟨l, -, hz⟩ := hz
    exact hOt (z.1, z.2 - l) hz
  have hWadd (l) (hl : l ∈ Λ) (z) (hz : z ∈ W) : (z.1, z.2 + l) ∈ W := by
    obtain ⟨m, hm, hz⟩ := hz
    exact ⟨m + l, Λ.add_mem hm hl, by simpa [add_sub_add_right_eq_sub] using hz⟩
  have hD'add (l) (hl : l ∈ Λ) (z) (hz : z ∈ D ∪ W) : (z.1, z.2 + l) ∈ D ∪ W :=
    hz.imp (h.add_mem l hl z) (hWadd l hl z)
  -- The extension is periodic on the translates.
  have hVW (l) (hl : l ∈ Λ) (z) (hz : z ∈ W) : V (z.1, z.2 + l) = V z := by
    obtain ⟨m, hm, hzm⟩ := hz
    have h₁ := hVper (m + l) (Λ.add_mem hm hl) _ hzm
    have h₂ := hVper m hm _ hzm
    simp only [show z.2 - m + (m + l) = z.2 + l by abel, sub_add_cancel, Prod.mk.eta] at h₁ h₂
    rw [h₁, h₂]
  have hU'D : EqOn U' U D := piecewise_eqOn D U V
  have hU'add (l) (hl : l ∈ Λ) (z) (hz : z ∈ D ∪ W) : U' (z.1, z.2 + l) = U' z := by
    by_cases hzD : z ∈ D
    · rw [hU'D (h.add_mem l hl z hzD), hU'D hzD, h.apply_add l hl z hzD]
    · have hzW := hz.resolve_left hzD
      have hlD : (z.1, z.2 + l) ∉ D := fun h' ↦
        hzD (by simpa using h.add_mem (-l) (Λ.neg_mem hl) _ h')
      rw [show U' _ = V _ from piecewise_eq_of_notMem _ _ _ hlD,
        show U' z = V z from piecewise_eq_of_notMem _ _ _ hzD, hVW l hl z hzW]
  have hslice : W ∩ {t₀} ×ˢ univ = ∅ :=
    eq_empty_of_forall_notMem fun z hz ↦ (hWt z hz.1).ne' hz.2.1
  refine ⟨h.isHalfSpaceDomain_union_translate hO hOt, hD'add, by
    rw [union_inter_distrib_right, hslice, union_empty, h.inter_initialSlice],
    h.isSolution_piecewise_union_translate hO hOt hV hVU, hU'add, fun y hy ↦ ?_,
    futureDomainOfDependence_subset.antisymm fun z hz ↦ ?_⟩
  · rw [hU'D (h.mem_initial_iff.2 hy), h.apply_initial y hy]
  · -- Points of `D` depend on the data in `D`, hence in the larger set.
    by_cases hzD : z ∈ D
    · exact h.subset_futureDomainOfDependence hU'D subset_union_left hzD
    -- Other points are translates of points of `O`, and the domain of dependence is periodic.
    obtain ⟨l, hl, hzO⟩ := hz.resolve_left hzD
    have hzl : (z.1, z.2 - l) ∉ D := fun h' ↦ hzD (by simpa using h.add_mem l hl _ h')
    have hb : (z.1, z.2 - l) + ((0 : ℝ), l) = z := by ext <;> simp
    rw [← hb, add_mem_futureDomainOfDependence_iff (fun y hy ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)]
    · exact hdep _ hzO hzl
    all_goals have hy' : y + ((0 : ℝ), l) = (y.1, y.2 + l) := by ext <;> simp
    · simp only [hy', acousticalCone_apply, hU'add l hl y hy]
    · rw [hy']
      exact ⟨fun h' ↦ by simpa using hD'add (-l) (Λ.neg_mem hl) _ h', hD'add l hl y⟩
    · rw [hy']
      have hS := h.isInitialData.add_mem
      exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, by simpa using hS (-l) (Λ.neg_mem hl) _ h₂⟩,
        fun ⟨h₁, h₂⟩ ↦ ⟨h₁, hS l hl _ h₂⟩⟩

/-- A discrete group of periods has a positive lower bound on the norms of its nonzero elements. -/
private theorem exists_pos_le_norm_of_ne_zero (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology Λ] : ∃ r > 0, ∀ l ∈ Λ, l ≠ 0 → r ≤ ‖l‖ := by
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_singleton_iff.1 (isOpen_discrete ({0} : Set Λ))
  refine ⟨r, hr, fun l hl hl0 ↦ not_lt.1 fun hlt ↦ hl0 ?_⟩
  simpa using congrArg Subtype.val (hr' ⟨l, hl⟩ (by simpa using hlt))

open Classical in
/-- **Adding the translates of a small moving cone to a development.** Let `V` be a periodic
classical solution on the translates of a ball `ball q R` after the time `t₀`, which agrees with the
solution of the development `(D, U)` where both are defined, and whose cones on the ball move by at
most `M` from the velocity `w`. Suppose that the nonzero periods have norm at least `2 R`, and
that the points of the moving cone
`O = {z ∈ ball q R | ‖z.2 - q.2 - (z.1 - q.1) w‖ + M (z.1 - q.1) < ε}` outside `D` lie in
`closedBall q (R / 4)`. Then adding the translates of `O` to `D`, with the solution `V` there,
gives a development. -/
private theorem IsDevelopment.union_translate_movingCone (h : e.IsDevelopment t₀ Λ S Ubar D U)
    {q : ℝ × EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin n)} {M R ε : ℝ} (hR : 0 < R)
    (hΛ : ∀ l ∈ Λ, l ≠ 0 → 2 * R ≤ ‖l‖)
    (hV : e.IsSolution {z | ∃ l ∈ Λ, (z.1, z.2 - l) ∈ ball q R} V)
    (hVper : ∀ l ∈ Λ, ∀ z ∈ ball q R, V (z.1, z.2 + l) = V z)
    (hVU : ∀ z ∈ D, (∃ l ∈ Λ, (z.1, z.2 - l) ∈ ball q R) → V z = U z)
    (hball : ∀ z ∈ ball q R,
      t₀ < z.1 ∧ ‖(e.acousticalCone V z).2 - w‖ + (e.acousticalCone V z).1 ≤ M)
    (hsmall : ∀ z ∈ ball q R, ‖z.2 - q.2 - (z.1 - q.1) • w‖ + M * (z.1 - q.1) < ε → z ∉ D →
      z ∈ closedBall q (R / 4)) :
    e.IsDevelopment t₀ Λ S Ubar
      (D ∪ {z | ∃ l ∈ Λ, (z.1, z.2 - l) ∈
        ball q R ∩ {y | ‖y.2 - q.2 - (y.1 - q.1) • w‖ + M * (y.1 - q.1) < ε}})
      (D.piecewise U V) := by
  set g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    ‖z.2 - q.2 - (z.1 - q.1) • w‖ + M * (z.1 - q.1)
  set O := ball q R ∩ {z | g z < ε}
  have hO : IsOpen O := isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)
  have hOt (z) (hz : z ∈ O) : t₀ < z.1 := (hball z hz.1).1
  set W := {z : ℝ × EuclideanSpace ℝ (Fin n) | ∃ l ∈ Λ, (z.1, z.2 - l) ∈ O}
  have hWB : W ⊆ {z | ∃ l ∈ Λ, (z.1, z.2 - l) ∈ ball q R} := fun z ⟨l, hl, hz⟩ ↦ ⟨l, hl, hz.1⟩
  have hVW := hV.mono (isOpen_setOf_exists_mem_translate hO).uniqueDiffOn hWB
  have hVUO (z) (hz : z ∈ D) (h' : z ∈ W) : V z = U z := hVU z hz (hWB h')
  have hmemW (z) (hz : z ∈ O) : z ∈ W := ⟨0, Λ.zero_mem, by simpa using hz⟩
  set U' := D.piecewise U V
  have hsol := h.isSolution_piecewise_union_translate hO hOt hVW hVUO
  -- On the ball, the cones of the glued field are those of `V`.
  have hκM (z) (hz : z ∈ ball q R) (_ : z ∈ D ∪ W) :
      ‖(e.acousticalCone U' z).2 - w‖ + (e.acousticalCone U' z).1 ≤ M := by
    have hU'z : U' z = V z := by
      by_cases hzD : z ∈ D
      · rw [show U' z = U z from piecewise_eq_of_mem _ _ _ hzD,
          hVU z hzD ⟨0, Λ.zero_mem, by simpa using hz⟩]
      · exact piecewise_eq_of_notMem _ _ _ hzD
    rw [show e.acousticalCone U' z = e.acousticalCone V z by
      simp only [acousticalCone_apply, hU'z]]
    exact (hball z hz).2
  -- Points outside `D` are in the small ball about `q` or far from `q`, since the periods are.
  have hsep (z) (hz : z ∈ D ∪ W) (hzD : z ∉ D) :
      (z ∈ closedBall q (R / 4) ∧ g z < ε) ∨ z ∉ closedBall q R := by
    obtain ⟨l, hl, hzl⟩ := hz.resolve_left hzD
    have hcl := hsmall _ hzl.1 hzl.2 fun h' ↦ hzD (by simpa using h.add_mem l hl _ h')
    by_cases hl0 : l = 0
    · subst hl0
      simp only [sub_zero, Prod.mk.eta] at hzl hcl
      exact .inl ⟨hcl, hzl.2⟩
    refine .inr fun hzR ↦ ?_
    rw [mem_closedBall, dist_eq_norm] at hzR hcl
    have h₁ := (norm_snd_le _).trans hzR
    have h₂ := (norm_snd_le _).trans hcl
    simp only [Prod.snd_sub] at h₁ h₂
    have h₃ : ‖l‖ ≤ ‖z.2 - q.2‖ + ‖z.2 - l - q.2‖ := by
      simpa using norm_sub_le (z.2 - q.2) (z.2 - l - q.2)
    linarith [hΛ l hl hl0]
  -- So the points of `O` outside `D` depend on the data in `D ∪ W`.
  refine h.union_translate hO hOt hVW (fun l hl z hz ↦ hVper l hl z hz.1) hVUO
    fun z hzO hzD ↦ mem_futureDomainOfDependence_of_forall_exists_mem (.inr (hmemW z hzO))
      fun J x hx hinext ↦ ?_
  obtain ⟨τ, hτ, hτD⟩ := exists_mem_of_isPastInextendible_of_moving_cone
    (h.isHalfSpaceDomain_union_translate hO hOt) hsol.continuousOn_acousticalCone
    (fun _ hy ↦ hsol.acousticalCone_fst_pos hy) hR (fun y hy hg ↦ .inr (hmemW y ⟨hy, hg⟩))
    (fun y hy ↦ (hball y hy).1) hκM hsep (hsmall z hzO.1 hzO.2 hzD) hx hinext
  exact ⟨τ, hτ, h.subset_futureDomainOfDependence (piecewise_eqOn D U V) subset_union_left hτD⟩

open Classical in
/-- **A strictly spacelike boundary can be crossed.** At a boundary point `q` of a development
`(D, U)`, after the initial time, let `D` be `{φ < 0}` near `q`, and let `U` extend periodically to
a classical solution `V` on the translates of a neighbourhood `N` of `q`. If the boundary is
strictly spacelike at `q` for the sound cone of `V`, then a development above `(D, U)` adding only
points of the translates of `N` contains `q`: the union of `D` with the translates of a small
moving cone below `q`. -/
private theorem not_mul_norm_comp_inr_lt [DiscreteTopology Λ]
    (h : e.IsDevelopment t₀ Λ S Ubar D U) {q : ℝ × EuclideanSpace ℝ (Fin n)} (hqt : t₀ < q.1)
    {N : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hN : IsOpen N) (hqN : q ∈ N)
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hφ : DifferentiableAt ℝ φ q) (hφq : φ q = 0)
    (hDN : D ∩ N = {p ∈ N | φ p < 0}) (hV : e.IsSolution {p | ∃ l ∈ Λ, (p.1, p.2 - l) ∈ N} V)
    (hVper : ∀ l ∈ Λ, ∀ p ∈ N, V (p.1, p.2 + l) = V p)
    (hVU : ∀ p ∈ D, (∃ l ∈ Λ, (p.1, p.2 - l) ∈ N) → V p = U p)
    (hmax : ∀ (D' : Set (ℝ × EuclideanSpace ℝ (Fin n)))
      (U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ),
      e.IsDevelopment t₀ Λ S Ubar D' U' → D ⊆ D' → EqOn U' U D →
      D' ⊆ D ∪ {p | ∃ l ∈ Λ, (p.1, p.2 - l) ∈ N} → q ∉ D') :
    ¬(e.acousticalCone V q).1 * ‖(fderiv ℝ φ q).comp (.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ <
      fderiv ℝ φ q (1, (e.acousticalCone V q).2) := by
  intro hlt
  set κ := e.acousticalCone V
  set w := (κ q).2
  set N' := {p : ℝ × EuclideanSpace ℝ (Fin n) | ∃ l ∈ Λ, (p.1, p.2 - l) ∈ N}
  have hNN' : N ⊆ N' := fun z hz ↦ ⟨0, Λ.zero_mem, by simpa using hz⟩
  -- A speed `M` above the sound speed at `q` for which the boundary is still strictly spacelike.
  obtain ⟨M, hMB, hcM⟩ := ((((continuous_id.mul continuous_const).tendsto _).eventually
    (eventually_lt_nhds hlt)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (κ q).1))).exists
  have hM : 0 < M := (hV.acousticalCone_fst_pos (hNN' hqN)).trans hcM
  -- Near `q`, the cones of `V` move by less than `M` from the velocity `w`.
  have hκ : ContinuousAt κ q :=
    hV.continuousOn_acousticalCone.continuousAt
      ((isOpen_setOf_exists_mem_translate hN).mem_nhds (hNN' hqN))
  have hnear : ∀ᶠ z in 𝓝 q, z ∈ N ∧ t₀ < z.1 ∧ ‖(κ z).2 - w‖ + (κ z).1 < M :=
    (hN.eventually_mem hqN).and
      (((isOpen_lt continuous_const continuous_fst).eventually_mem hqt).and
        (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [w] using hcM)))
  obtain ⟨R₁, hR₁, hR₁'⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨R₂, hR₂, hlens⟩ :=
    exists_forall_dist_le_of_mul_norm_comp_inr_lt hφ.hasFDerivAt hφq hM hMB
  obtain ⟨R₃, hR₃, hΛ⟩ := exists_pos_le_norm_of_ne_zero Λ
  -- The translates of a small moving cone below `q`, in a ball about `q` where the above holds.
  set R := min (min R₁ R₂) (R₃ / 2)
  have hR : 0 < R := by positivity
  obtain ⟨ε, hε, hεlens⟩ := hlens (R / 4) (by positivity)
  have hball (z) (hz : z ∈ ball q R) : z ∈ N ∧ t₀ < z.1 ∧ ‖(κ z).2 - w‖ + (κ z).1 < M :=
    hR₁' (lt_of_lt_of_le hz (by simp [R]))
  have hBN' : {z | ∃ l ∈ Λ, (z.1, z.2 - l) ∈ ball q R} ⊆ N' :=
    fun z ⟨l, hl, hz⟩ ↦ ⟨l, hl, (hball _ hz).1⟩
  have hdev := h.union_translate_movingCone hR
    (fun l hl hl0 ↦ by linarith [hΛ l hl hl0, min_le_right (min R₁ R₂) (R₃ / 2)])
    (hV.mono (isOpen_setOf_exists_mem_translate isOpen_ball).uniqueDiffOn hBN')
    (fun l hl z hz ↦ hVper l hl z (hball z hz).1) (fun z hz h' ↦ hVU z hz (hBN' h'))
    (fun z hz ↦ ⟨(hball z hz).2.1, (hball z hz).2.2.le⟩) fun z hz hg hzD ↦
      hεlens z (ball_subset_ball (by simp [R]) hz) (not_lt.1 fun hφz ↦
        hzD (hDN ▸ (⟨(hball z hz).1, hφz⟩ : z ∈ {p ∈ N | φ p < 0}) : z ∈ D ∩ N).1) hg
  exact hmax _ _ hdev subset_union_left (piecewise_eqOn D U V)
    (union_subset_union_right D fun z ⟨l, hl, hz⟩ ↦ hBN' ⟨l, hl, hz.1⟩)
    (.inr ⟨0, Λ.zero_mem, by simp [hR, hε]⟩)

/-- **The regular boundary of a maximal development is null.** Let `(D, U)` be a development and
`q` a boundary point after the initial time near which `D = {φ < 0}` for a function `φ` with
nonzero differential at `q`. Let `U` extend periodically to a classical solution `V` on the
translates of an open neighbourhood `N` of `q`, and suppose that no development above `(D, U)`
which adds only points of these translates contains `q`, as when `(D, U)` is maximal. Then
`∂ₜφ + v · ∇φ = c ‖∇φ‖` at `q`, with `∇φ(q) ≠ 0`, for the sound speed `c` and the velocity `v`
of `V` at `q`: the boundary is a null hypersurface for the acoustical form of `V` at `q`.

The inequality `≥` is `boundary_futureCausal`. A strict inequality would make the boundary
strictly spacelike at `q`; then the union of `D` with the translates of a small moving cone below
`q`, with the solution `V` there, would be such a development containing `q`. -/
theorem boundary_null {n : ℕ} (e : EquationOfState) {t₀ : ℝ}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsDevelopment t₀ Λ S Ubar D U) {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ frontier D) (hqt : t₀ < q.1) {N : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hN : IsOpen N) (hqN : q ∈ N) {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hdφ : fderiv ℝ φ q ≠ 0) (hDN : D ∩ N = {p ∈ N | φ p < 0})
    {V : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hV : e.IsSolution {p | ∃ l ∈ Λ, (p.1, p.2 - l) ∈ N} V)
    (hVper : ∀ l ∈ Λ, ∀ p ∈ N, V (p.1, p.2 + l) = V p)
    (hVU : ∀ p ∈ D, (∃ l ∈ Λ, (p.1, p.2 - l) ∈ N) → V p = U p)
    (hmax : ∀ (D' : Set (ℝ × EuclideanSpace ℝ (Fin n)))
      (U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ),
      e.IsDevelopment t₀ Λ S Ubar D' U' → D ⊆ D' → EqOn U' U D →
      D' ⊆ D ∪ {p | ∃ l ∈ Λ, (p.1, p.2 - l) ∈ N} → q ∉ D') :
    fderiv ℝ φ q (1, (e.acousticalCone V q).2) =
        (e.acousticalCone V q).1 *
          ‖(fderiv ℝ φ q).comp (.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ∧
      (fderiv ℝ φ q).comp (.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0 := by
  have hd : DifferentiableAt ℝ φ q := by
    by_contra hd
    exact hdφ (fderiv_zero_of_not_differentiableAt hd)
  have hNN' : N ⊆ {p | ∃ l ∈ Λ, (p.1, p.2 - l) ∈ N} := fun z hz ↦
    ⟨0, Λ.zero_mem, by simpa using hz⟩
  have hD : ∀ᶠ p in 𝓝 q, p ∈ D ↔ φ p < 0 := by
    filter_upwards [hN.mem_nhds hqN] with p hp
    have := Set.ext_iff.1 hDN p
    simp only [mem_inter_iff, mem_ofPred_eq, hp, and_true, true_and] at this
    exact this
  -- `q` is not in `D`, and `φ` vanishes there.
  have hqD : q ∉ D := fun hmem ↦
    hq.2 (mem_interior_iff_mem_nhds.2 (h.isHalfSpaceDomain.mem_nhds hmem hqt))
  have hφq : φ q = 0 := by
    refine le_antisymm ?_ (not_lt.1 fun hlt ↦ hqD ((hD.self_of_nhds).2 hlt))
    refine le_of_tendsto_of_frequently hd.continuousAt.tendsto
      (((mem_closure_iff_frequently.1 hq.1).and_eventually hD).mono fun _ hp ↦ (hp.2.1 hp.1).le)
  -- The cones of `U` tend to that of `V` at `q`, so the boundary is spacelike or null there.
  have hκ : Tendsto (e.acousticalCone U) (𝓝[D] q) (𝓝 (e.acousticalCone V q)) := by
    refine ((hV.continuousOn_acousticalCone.continuousAt
      ((isOpen_setOf_exists_mem_translate hN).mem_nhds (hNN' hqN))).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hN.mem_nhds hqN)] with p hpD hpN
    simp only [acousticalCone_apply, hVU p hpD (hNN' hpN)]
  have hge := e.boundary_futureCausal h hq hqt hD (hV.acousticalCone_fst_pos (hNN' hqN)) hκ
  -- A strictly spacelike boundary is excluded.
  have hle := not_lt.1 (not_mul_norm_comp_inr_lt h hqt hN hqN hd hφq hDN hV hVper hVU hmax)
  refine ⟨le_antisymm hle hge, fun hB ↦ hdφ ?_⟩
  -- If `∇φ(q) = 0` then `∂ₜφ(q) = 0` too, so `dφ(q) = 0`.
  have hA (y : ℝ × EuclideanSpace ℝ (Fin n)) : fderiv ℝ φ q y = y.1 * fderiv ℝ φ q (1, 0) +
      (fderiv ℝ φ q).comp (.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) y.2 := by
    rw [show y = y.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) + (0, y.2) by ext <;> simp,
      map_add, map_smul, smul_eq_mul]
    simp
  have h₁ : fderiv ℝ φ q (1, 0) = 0 := by
    have := le_antisymm hle hge
    rw [hB, norm_zero, mul_zero, hA] at this
    simpa [hB] using this
  refine ContinuousLinearMap.ext fun y ↦ ?_
  rw [hA y, h₁, hB]
  simp

end TauCeti.CompressibleEuler.EquationOfState
