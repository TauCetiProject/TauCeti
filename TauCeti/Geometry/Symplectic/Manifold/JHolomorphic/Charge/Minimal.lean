/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.PositiveCohomologyAssignment
import TauCeti.Analysis.Complex.UnitDisc.Basic
import TauCeti.Analysis.Complex.UnitDisc.Subdisc
import TauCeti.Geometry.Symplectic.Manifold.DiscFamilyCharge
import TauCeti.Topology.MetricSpace.SphereAvoidance

/-!
# Discs of minimal charge

Let `A` be a positive cohomology assignment (`TauCeti.PositiveCohomologyAssignment`) to a closed set
`Z` in an almost complex manifold `(Y, J)`: it gives an integer, the *charge*, to every disc
`σ : 𝔻 → Y` with `σ⁻¹(Z)` compact, homotopy invariant and additive, and positive on the nonconstant
`J`-holomorphic discs meeting `Z`. Let `D q` be a continuous family of `J`-holomorphic discs meeting
`Z` in finite sets. This file finds in the family a disc `D q₁`, centred on `Z`, such that the
nearby discs centred on `Z` meet `Z` only at their centre within a fixed radius `R`, while all
nearby discs meet `Z`.

**The choice of the disc.** Among the discs of the family centred on `Z`, restricted to any radius
for which they miss `Z` near their boundary, choose one of minimal charge. This is possible since
these charges are positive integers. For `q` near `q₁` the disc `D q` has the same charge as `D q₁`,
by homotopy invariance. Suppose that `D q` is centred on `Z` and has a second point on `Z`. Then a
smaller concentric disc leaves out a positive part of the charge
(`TauCeti.PositiveCohomologyAssignment.charge_comp_subdisc_lt_charge`), against minimality.

**Persistence.** The local charge of `D q₁` at its centre is positive, so `D q` meets `Z` near its
centre for `q` near `q₁`
(`TauCeti.PositiveCohomologyAssignment.eventually_exists_mem_ball_of_localCharge_ne_zero`).

## Main results

* `TauCeti.PositiveCohomologyAssignment.exists_forall_eq_zero_and_eventually_exists_mem`: a disc
  centred on `Z`, near which every disc of the family meets `Z`, and, if its centre lies on `Z`,
  only there within a fixed radius `R`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Complex.UnitDisc
open Filter Function Metric Set Topology
open TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc ContDiff Manifold

namespace TauCeti

namespace PositiveCohomologyAssignment

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : SmoothAlmostComplexStructure I Y} {Z : Set Y} (A : PositiveCohomologyAssignment J Z)

/-- The disc `z ↦ f (R z)`, for `f` continuous on the closed disc of radius `R`. -/
private def scaledDisc (f : ℂ → Y) {R : ℝ} (hR : 0 < R) (hf : ContinuousOn f (closedBall 0 R)) :
    C(𝔻, Y) where
  toFun z := f (R * z)
  continuous_toFun := hf.comp_continuous (by fun_prop) fun z ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le z.norm_lt_one.le

omit [ChartedSpace H Y] in
private theorem scaledDisc_apply (f : ℂ → Y) {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall 0 R)) (z : 𝔻) : scaledDisc f hR hf z = f (R * z) := rfl

private theorem norm_mul_coe {R : ℝ} (hR : 0 < R) (z : ℂ) : ‖(R : ℂ) * z‖ = R * ‖z‖ := by
  rw [norm_mul, Complex.norm_of_nonneg hR.le]

private theorem mul_coe_mem_closedBall {R : ℝ} (hR : 0 < R) (z : 𝔻) :
    (R : ℂ) * z ∈ closedBall (0 : ℂ) R := by
  rw [mem_closedBall_zero_iff, norm_mul_coe hR]
  exact mul_le_of_le_one_right hR.le z.norm_lt_one.le

omit [ChartedSpace H Y] in
private theorem isCompact_preimage_scaledDisc (hZ : IsClosed Z) {f : ℂ → Y} {R ρ : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall 0 R)) (hρ : ρ < R)
    (h : ∀ z ∈ closedBall (0 : ℂ) R, f z ∈ Z → ‖z‖ < ρ) :
    IsCompact (scaledDisc f hR hf ⁻¹' Z) := by
  refine (isCompact_setOf_norm_le ((div_lt_one hR).2 hρ)).of_isClosed_subset
    (hZ.preimage (scaledDisc f hR hf).continuous) fun z hz ↦ ?_
  rw [mem_preimage, scaledDisc_apply] at hz
  rw [mem_ofPred_eq, le_div_iff₀' hR, ← norm_mul_coe hR]
  exact (h _ (mul_coe_mem_closedBall hR z) hz).le

/-- The disc `z ↦ f (R z)` has charge `k`. -/
private def HasCharge (f : ℂ → Y) (R : ℝ) (k : ℤ) : Prop :=
  ∃ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)), (∀ z : 𝔻, σ z = f (R * z)) ∧ A.charge σ h = k

variable {P : Type*} [TopologicalSpace P] {D : P → ℂ → Y} {O : Set P} {ε : ℝ}

omit [ChartedSpace H Y] in
/-- If the disc `D q₁` misses `Z` on the closed annulus `ρ ≤ ‖z‖ ≤ R`, so do the nearby discs. -/
private theorem eventually_forall_norm_lt (hZ : IsClosed Z) (hO : IsOpen O)
    (hD : ContinuousOn (uncurry D) (O ×ˢ ball 0 ε)) {q₁ : P} (hq₁ : q₁ ∈ O) {R ρ : ℝ} (hRε : R < ε)
    (h : ∀ z ∈ closedBall (0 : ℂ) R, D q₁ z ∈ Z → ‖z‖ < ρ) :
    ∀ᶠ q in 𝓝 q₁, ∀ z ∈ closedBall (0 : ℂ) R, D q z ∈ Z → ‖z‖ < ρ := by
  have hK : IsCompact (closedBall (0 : ℂ) R ∩ {z | ρ ≤ ‖z‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hev := hK.eventually_forall_of_forall_eventually (x₀ := q₁) (P := fun q z ↦ D q z ∉ Z)
    fun z hz ↦ (hD.continuousAt (x := (q₁, z)) ((hO.prod isOpen_ball).mem_nhds
      ⟨hq₁, closedBall_subset_ball hRε hz.1⟩)).preimage_mem_nhds
        (hZ.isOpen_compl.mem_nhds fun hzZ ↦ (h z hz.1 hzZ).not_ge hz.2)
  filter_upwards [hev] with q hq z hz hzZ
  by_contra! hρ
  exact hq z ⟨hz, hρ⟩ hzZ

/-- The continuous family of discs `z ↦ D q (R z)`, for `q ∈ O`. -/
private def discFamily (hD : ContinuousOn (uncurry D) (O ×ˢ ball 0 ε)) {R : ℝ} (hR : 0 < R)
    (hRε : R < ε) : C(O × 𝔻, Y) where
  toFun p := D p.1 (R * p.2)
  continuous_toFun := hD.comp_continuous (f := fun p : O × 𝔻 ↦ ((p.1 : P), (R : ℂ) * p.2))
    (by fun_prop) fun p ↦
      ⟨p.1.property, closedBall_subset_ball hRε (mul_coe_mem_closedBall hR p.2)⟩

omit [ChartedSpace H Y] in
private theorem discFamily_apply (hD : ContinuousOn (uncurry D) (O ×ˢ ball 0 ε)) {R : ℝ}
    (hR : 0 < R) (hRε : R < ε) (q : O) (z : 𝔻) : discFamily hD hR hRε (q, z) = D q (R * z) := rfl

omit [ChartedSpace H Y] in
/-- If `D q₁` misses `Z` on the closed annulus `ρ ≤ ‖z‖ ≤ R`, the rescaled discs near it meet `Z`
in a fixed compact set. -/
private theorem eventually_discFamily_mem (hZ : IsClosed Z) (hO : IsOpen O)
    (hD : ContinuousOn (uncurry D) (O ×ˢ ball 0 ε)) {q₁ : P} (hq₁ : q₁ ∈ O) {R ρ : ℝ} (hR : 0 < R)
    (hRε : R < ε) (h : ∀ z ∈ closedBall (0 : ℂ) R, D q₁ z ∈ Z → ‖z‖ < ρ) :
    ∀ᶠ q : O in 𝓝 ⟨q₁, hq₁⟩, ∀ z, discFamily hD hR hRε (q, z) ∈ Z →
      z ∈ {z : 𝔻 | ‖(z : ℂ)‖ ≤ ρ / R} := by
  filter_upwards [(continuous_subtypeVal.tendsto _).eventually
    (eventually_forall_norm_lt hZ hO hD hq₁ hRε h)] with q hq z hz
  rw [discFamily_apply] at hz
  rw [le_div_iff₀' hR, ← norm_mul_coe hR]
  exact (hq _ (mul_coe_mem_closedBall hR z) hz).le

/-- **The charge is locally constant along a family of discs**, as long as the discs miss `Z` near
the boundary. -/
private theorem eventually_hasCharge [LocallyPathConnectedSpace P] (hZ : IsClosed Z) (hO : IsOpen O)
    (hD : ContinuousOn (uncurry D) (O ×ˢ ball 0 ε)) {q₁ : P} (hq₁ : q₁ ∈ O) {R ρ : ℝ} (hR : 0 < R)
    (hRε : R < ε) (hρ : ρ < R) (h : ∀ z ∈ closedBall (0 : ℂ) R, D q₁ z ∈ Z → ‖z‖ < ρ) {k : ℤ}
    (hk : A.HasCharge (D q₁) R k) : ∀ᶠ q in 𝓝 q₁, A.HasCharge (D q) R k := by
  have := hO.locallyPathConnectedSpace
  obtain ⟨σ, hσ, hσD, rfl⟩ := hk
  obtain rfl : σ = (discFamily hD hR hRε).curry ⟨q₁, hq₁⟩ := ContinuousMap.ext fun z ↦ by
    rw [hσD, ContinuousMap.curry_apply, discFamily_apply]
  rw [← map_nhds_subtypeVal_eq_nhds hq₁ (hO.mem_nhds hq₁), eventually_map]
  filter_upwards [A.eventually_charge_eq _ hZ (isCompact_setOf_norm_le ((div_lt_one hR).2 hρ))
    (eventually_discFamily_mem hZ hO hD hq₁ hR hRε h) hσ] with q ⟨hq, hqk⟩
  exact ⟨_, hq, fun z ↦ by rw [ContinuousMap.curry_apply, discFamily_apply], hqk⟩

include A in
/-- **Nearby discs keep meeting the support.** If the `J`-holomorphic disc `D q₁` meets `Z` on the
disc of radius `R` only at its centre, then the discs `D q` with `q` near `q₁` meet `Z` at points
arbitrarily close to their centres. -/
private theorem eventually_exists_mem_ball [LocallyPathConnectedSpace P] (hZ : IsClosed Z)
    (hO : IsOpen O) (hD : ContinuousOn (uncurry D) (O ×ˢ ball 0 ε))
    (hhol : ∀ q ∈ O, IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      (D q) (ball 0 ε)) {q₁ : P} (hq₁ : q₁ ∈ O) (h₁ : D q₁ 0 ∈ Z) {R ρ : ℝ} (hR : 0 < R)
    (hRε : R < ε) (hρ : ρ < R) (h : ∀ z ∈ closedBall (0 : ℂ) R, D q₁ z ∈ Z → ‖z‖ < ρ)
    (hfin : ∀ σ : C(𝔻, Y), (∀ z : 𝔻, σ z = D q₁ (R * z)) → IsCompact (σ ⁻¹' Z) →
      (σ ⁻¹' Z).Finite)
    (hiso : ∀ z ∈ ball (0 : ℂ) R, D q₁ z ∈ Z → z = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ q in 𝓝 q₁, ∃ z ∈ ball (0 : ℂ) r, D q z ∈ Z := by
  have := hO.locallyPathConnectedSpace
  have hKZ := eventually_discFamily_mem hZ hO hD hq₁ hR hRε h
  have hK := isCompact_setOf_norm_le ((div_lt_one hR).2 hρ)
  set u := discFamily hD hR hRε
  have hu (z : 𝔻) : u.curry ⟨q₁, hq₁⟩ z = D q₁ (R * z) := by
    rw [ContinuousMap.curry_apply, discFamily_apply]
  have hfin' := hfin _ hu (hK.of_isClosed_subset (hZ.preimage (u.curry _).continuous)
    fun z hz ↦ hKZ.self_of_nhds z (by rwa [mem_preimage, ContinuousMap.curry_apply] at hz))
  have hpos : 0 < A.localCharge (u.curry ⟨q₁, hq₁⟩) 0 :=
    A.localCharge_pos_of_finite hfin'.toFinset (fun z ↦ by simp) _
      (fun z ↦ by rw [zero_add, hu])
      (((hhol q₁ hq₁).mono (ball_subset_ball hRε.le)).comp_add_mul hR subset_rfl)
      (by simpa [hu] using h₁)
  have hiso' (z : 𝔻) (hz : u (⟨q₁, hq₁⟩, z) ∈ Z) : z = 0 := by
    have h0 := hiso (R * z) (by
      rw [mem_ball_zero_iff, norm_mul_coe hR]
      exact mul_lt_of_lt_one_right hR z.norm_lt_one) (by rwa [discFamily_apply] at hz)
    simpa [hR.ne'] using h0
  obtain ⟨s, hs, hsr⟩ := exists_between (lt_min (div_pos hr hR) one_pos)
  have hs1 := hsr.trans_le (min_le_right _ _)
  rw [← map_nhds_subtypeVal_eq_nhds hq₁ (hO.mem_nhds hq₁), eventually_map]
  filter_upwards [A.eventually_exists_mem_ball_of_localCharge_ne_zero u hZ hK hKZ (z₀ := 0) (r := s)
    (by simpa using hs1.le) hs hs1 (fun z hz _ ↦ hiso' z hz) hpos.ne'] with q ⟨z, hzZ, hz⟩
  rw [Complex.UnitDisc.coe_zero, mem_ball_zero_iff] at hz
  refine ⟨R * z, ?_, by rwa [discFamily_apply] at hzZ⟩
  rw [mem_ball_zero_iff, norm_mul_coe hR, ← lt_div_iff₀' hR]
  exact hz.trans (hsr.trans_le (min_le_left _ _))

/-- **A second point of the support lowers the charge on a smaller disc.** If a `J`-holomorphic disc
of radius `R` meets `Z` in a finite set containing its centre and a further point, then on some
smaller concentric disc, which meets `Z` only at its centre, its charge is smaller. -/
private theorem exists_hasCharge_lt {f : ℂ → Y} {R : ℝ} (hR : 0 < R)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J f
      (ball 0 R)) {k : ℤ} (hk : A.HasCharge f R k)
    (hfin : ∀ σ : C(𝔻, Y), (∀ z : 𝔻, σ z = f (R * z)) → IsCompact (σ ⁻¹' Z) → (σ ⁻¹' Z).Finite)
    {z : ℂ} (hz0 : 0 < ‖z‖) (hzR : ‖z‖ < R) (hz : f z ∈ Z) :
    ∃ R' > 0, R' < R ∧ (∀ w ∈ closedBall (0 : ℂ) R', f w ∈ Z → w = 0) ∧
      ∃ k' < k, A.HasCharge f R' k' := by
  obtain ⟨σ, hσ, hσf, rfl⟩ := hk
  have hfs := hfin σ hσf hσ
  have hhol' : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      (fun w ↦ f (0 + R * w)) (ball 0 1) := hhol.comp_add_mul hR subset_rfl
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  let b : 𝔻 := .mk (z / R) (by
    rw [norm_div, Complex.norm_of_nonneg hR.le]
    exact (div_lt_one hR).2 hzR)
  have hb : ‖(b : ℂ)‖ = ‖z‖ / R := by simp [b, abs_of_pos hR]
  obtain ⟨s, hs, hiso⟩ := (0 : 𝔻).exists_pos_forall_mem_ball_eq hfs.toFinset
  obtain ⟨r, hr, hrs⟩ := exists_between (lt_min hs (show 0 < ‖z‖ / R by positivity))
  have hrb : r < ‖(b : ℂ)‖ := hb ▸ hrs.trans_le (min_le_right _ _)
  have hr1 : r < 1 := hrb.trans b.norm_lt_one
  have hc : ‖(0 : ℂ)‖ + r ≤ 1 := by simpa using hr1.le
  have hzero (w : 𝔻) (hw : σ w ∈ Z) (hwr : ‖(w : ℂ)‖ < s) : w = 0 :=
    hiso w (by simpa using hw) (by simpa using hwr)
  have hτ : IsCompact ((σ.comp (subdisc 0 r hc hr)) ⁻¹' Z) :=
    isCompact_subdisc_preimage hσ fun w hw hwr ↦ by
      rw [sub_zero] at hwr
      have := hzero w hw (hwr ▸ hrs.trans_le (min_le_left _ _))
      simp [this, hr.ne] at hwr
  refine ⟨R * r, by positivity, mul_lt_of_lt_one_right hR hr1, fun w hw hwZ ↦ ?_, _,
    A.charge_comp_subdisc_lt_charge hfs _ (fun w ↦ by rw [zero_add, hσf]) hhol' hc hr hτ (z := b)
      ?_ (by simpa using hrb.le), _, hτ, fun w ↦ ?_, rfl⟩
  · rw [mem_closedBall_zero_iff, ← div_le_iff₀' hR] at hw
    have hw' : ‖w / R‖ < s := by
      rw [norm_div, Complex.norm_of_nonneg hR.le]
      exact hw.trans_lt (hrs.trans_le (min_le_left _ _))
    have h := hzero (.mk (w / R) (by
      rw [norm_div, Complex.norm_of_nonneg hR.le]
      exact hw.trans_lt hr1)) (by simpa [hσf, mul_div_cancel₀ _ hR0] using hwZ) (by simpa using hw')
    simpa [← Complex.UnitDisc.coe_inj, hR0] using h
  · simpa [hσf, b, mul_div_cancel₀ _ hR0] using hz
  · simp [hσf, mul_assoc]

variable {A} in
/-- The charge of a `J`-holomorphic disc centred on `Z` is positive. -/
private theorem HasCharge.pos {f : ℂ → Y} {R : ℝ} (hR : 0 < R)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J f
      (ball 0 R)) {k : ℤ} (hf : f 0 ∈ Z) (hk : A.HasCharge f R k) : 0 < k := by
  obtain ⟨σ, hσ, hσf, rfl⟩ := hk
  exact A.charge_pos_of_mem hσ _ (fun z ↦ by rw [zero_add, hσf])
    (hhol.comp_add_mul hR subset_rfl) (z := 0) (by simpa [hσf] using hf)

/-- A disc which misses `Z` near its boundary has a charge. -/
private theorem exists_hasCharge (hZ : IsClosed Z) {f : ℂ → Y} {R ρ : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall 0 R)) (hρ : ρ < R)
    (h : ∀ z ∈ closedBall (0 : ℂ) R, f z ∈ Z → ‖z‖ < ρ) : ∃ k, A.HasCharge f R k :=
  ⟨_, _, isCompact_preimage_scaledDisc hZ hR hf hρ h, scaledDisc_apply f hR hf, rfl⟩

include A

/-- **Discs of minimal charge.** Let `D q`, for parameters `q` in an open set `O` of a locally path
connected space, be a jointly continuous family of `J`-holomorphic discs of radius `ε`, whose
concentric subdiscs meet the closed set `Z` in a finite set whenever they meet it in a compact set.
Suppose that `D q₀` maps its centre into `Z`, and misses `Z` on the circle of some radius `R₀ < ε`.
If `Z` carries a positive cohomology assignment, there are a parameter `q₁ ∈ O` with `D q₁ 0 ∈ Z`
and a radius `R > 0` such that

* for `q` near `q₁`, if `D q` maps its centre into `Z`, then it meets `Z` nowhere else on the disc
  of radius `R`;
* for every `ρ > 0`, the discs `D q` with `q` near `q₁` (depending on `ρ`) meet `Z` at a point of
  the disc of radius `ρ`. -/
theorem exists_forall_eq_zero_and_eventually_exists_mem [LocallyPathConnectedSpace P]
    (hZ : IsClosed Z) (hO : IsOpen O)
    (hD : ContinuousOn (uncurry D) (O ×ˢ ball 0 ε))
    (hhol : ∀ q ∈ O, IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      (D q) (ball 0 ε))
    (hfin : ∀ q ∈ O, ∀ R, 0 < R → R < ε → ∀ σ : C(𝔻, Y), (∀ z : 𝔻, σ z = D q (R * z)) →
      IsCompact (σ ⁻¹' Z) → (σ ⁻¹' Z).Finite)
    {q₀ : P} (hq₀ : q₀ ∈ O) (h₀ : D q₀ 0 ∈ Z) {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀ε : R₀ < ε)
    (hR₀Z : ∀ z : ℂ, ‖z‖ = R₀ → D q₀ z ∉ Z) :
    ∃ q₁ ∈ O, D q₁ 0 ∈ Z ∧ ∃ R > 0, R < ε ∧
      (∀ᶠ q in 𝓝 q₁, D q 0 ∈ Z → ∀ z ∈ ball (0 : ℂ) R, D q z ∈ Z → z = 0) ∧
      ∀ ρ > 0, ∀ᶠ q in 𝓝 q₁, ∃ z ∈ ball (0 : ℂ) ρ, D q z ∈ Z := by
  classical
  have hDc {q : P} (hq : q ∈ O) {R : ℝ} (hR : R < ε) : ContinuousOn (D q) (closedBall 0 R) :=
    hD.comp (f := fun z ↦ (q, z)) (by fun_prop) fun z hz ↦ ⟨hq, closedBall_subset_ball hR hz⟩
  have hhol' {q : P} (hq : q ∈ O) {R : ℝ} (hRε : R < ε) :=
    (hhol q hq).mono (ball_subset_ball (x := 0) hRε.le)
  -- Choose a disc centred on `Z` of minimal charge.
  let p : ℕ → Prop := fun k ↦ ∃ q ∈ O, D q 0 ∈ Z ∧ ∃ R > 0, R < ε ∧
    (∃ ρ < R, ∀ z ∈ closedBall (0 : ℂ) R, D q z ∈ Z → ‖z‖ < ρ) ∧ A.HasCharge (D q) R k
  have hp : ∃ k, p k := by
    obtain ⟨ρ, hρ, hρZ⟩ := (hDc hq₀ hR₀ε).exists_lt_forall_dist_lt hZ
      fun z hz ↦ hR₀Z z (by rwa [← dist_zero_right])
    simp only [dist_zero_right] at hρZ
    obtain ⟨k, hk⟩ := A.exists_hasCharge hZ hR₀ (hDc hq₀ hR₀ε) hρ hρZ
    refine ⟨k.toNat, q₀, hq₀, h₀, R₀, hR₀, hR₀ε, ⟨ρ, hρ, hρZ⟩, ?_⟩
    rwa [Int.toNat_of_nonneg (hk.pos hR₀ (hhol' hq₀ hR₀ε) h₀).le]
  obtain ⟨q₁, hq₁, h₁, R, hR, hRε, ⟨ρ, hρ, hρZ⟩, hk⟩ := Nat.find_spec hp
  have hiso : ∀ᶠ q in 𝓝 q₁, D q 0 ∈ Z → ∀ z ∈ ball (0 : ℂ) R, D q z ∈ Z → z = 0 := by
    filter_upwards [hO.mem_nhds hq₁, A.eventually_hasCharge hZ hO hD hq₁ hR hRε hρ hρZ hk]
      with q hq hqk h0 z hz hzZ
    by_contra hz0
    obtain ⟨R', hR', hR'R, hzero, k', hk', hqk'⟩ := A.exists_hasCharge_lt hR
      (hhol' hq hRε) hqk (hfin q hq R hR hRε) (norm_pos_iff.2 hz0)
      (mem_ball_zero_iff.1 hz) hzZ
    have hk'0 := hqk'.pos hR' (hhol' hq (hR'R.trans hRε)) h0
    refine Nat.find_min hp (m := k'.toNat) (by omega) ⟨q, hq, h0, R', hR', hR'R.trans hRε,
      ⟨R' / 2, half_lt_self hR', fun w hw hwZ ↦ ?_⟩, by rwa [Int.toNat_of_nonneg hk'0.le]⟩
    rw [hzero w hw hwZ, norm_zero]
    exact half_pos hR'
  refine ⟨q₁, hq₁, h₁, R, hR, hRε, hiso, fun r hr ↦ ?_⟩
  exact A.eventually_exists_mem_ball hZ hO hD hhol hq₁ h₁ hR hRε hρ hρZ
    (hfin q₁ hq₁ R hR hRε) (hiso.self_of_nhds h₁) hr

end PositiveCohomologyAssignment

end TauCeti
