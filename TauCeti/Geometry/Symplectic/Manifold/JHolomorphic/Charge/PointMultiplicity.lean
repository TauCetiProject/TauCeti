/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.Minimal
import TauCeti.Analysis.Complex.UnitDisc.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.LipschitzGraph
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.DiscFamily
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.LipschitzGraph
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.CenteredDiscFamily
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Disc
import TauCeti.Topology.Semicontinuity.Basic

/-!
# The multiplicity of the support of a positive cohomology assignment at a point

Let `(Y, J)` be an almost complex manifold without boundary, of real dimension at least four, and
let `Z ⊆ Y` be a closed set of locally finite two-dimensional Hausdorff measure carrying a positive
cohomology assignment `A` (`TauCeti.PositiveCohomologyAssignment`): an integer charge for every
disc `σ : 𝔻 → Y` with `σ⁻¹(Z)` compact, homotopy invariant and additive, and positive on the
nonconstant `J`-holomorphic discs meeting `Z`. In Taubes's reconstruction of a pseudoholomorphic
curve from the large-parameter limits of Seiberg–Witten solutions, `Z` is the limit of the zero
sets.

The *multiplicity* of `A` at a point `y` is the smallest charge of a `J`-holomorphic disc of class
`C¹` which is immersed at its centre `y` and meets `Z` at most there, or `0` if there is no such
disc. It is the analogue of the multiplicity of a plane curve at a point, which is the smallest
intersection number at this point with a smooth curve germ.

**Semicontinuity.** A disc `u` of minimal charge through `y` belongs to a family of `J`-holomorphic
discs with arbitrary centres near `y` (`TauCeti.IsPseudoholomorphicOn.exists_isCenteredDiscFamily`).
By homotopy invariance, the discs of the family near `u` have the same charge, so by positivity the
multiplicity at their centres is at most that at `y`.

**Regularity.** Let `y ∈ Z`, and suppose that `dim Y = 4` and that the multiplicity at the points of
`Z` near `y` is at least that at `y`. Then a disc of the family near `u`, centred on `Z`, cannot
meet `Z` anywhere else near its centre, as the other points would take away a positive part of the
charge. The directions of the discs vary in an open set, so `Z` is a Lipschitz graph near `y`
(`TauCeti.PositiveCohomologyAssignment.exists_lipschitzOnWith_of_eventually_le_pointMultiplicity`),
and thus an embedded `J`-holomorphic disc, by
`TauCeti.PositiveCohomologyAssignment.exists_isEmbedding_isPseudoholomorphicOn_of_lipschitzOnWith`.
By semicontinuity, the points where the multiplicity is locally constant along `Z` are dense in `Z`
(`UpperSemicontinuousOn.subset_closure_setOf_eventually_eq`).

## Main definitions

* `TauCeti.IsIsolatingDisc`: the `J`-holomorphic discs immersed at their centre `y` which meet `Z`
  at most there.
* `TauCeti.PositiveCohomologyAssignment.pointMultiplicity`: the multiplicity at a point.

## Main results

* `TauCeti.IsIsolatingDisc.exists_hasCharge`: every isolating disc has a charge.
* `TauCeti.IsIsolatingDisc.exists_isIsolatingDisc_hasCharge_pointMultiplicity`: the multiplicity
  at `y` is the charge of an isolating disc for `y`, if there is such a disc.
* `TauCeti.PositiveCohomologyAssignment.exists_isIsolatingDisc_hasCharge_pointMultiplicity`: in
  real dimension at least four, the multiplicity is the charge of a disc.
* `TauCeti.PositiveCohomologyAssignment.pointMultiplicity_pos_iff`: in real dimension at least
  four, the multiplicity is positive exactly at the points of `Z`.
* `TauCeti.PositiveCohomologyAssignment.eventually_pointMultiplicity_le`: in real dimension at least
  four, the multiplicity is upper semicontinuous.
* `TauCeti.PositiveCohomologyAssignment.exists_lipschitzOnWith_of_eventually_le_pointMultiplicity`:
  in dimension four, near a point where the multiplicity restricted to `Z` has a local minimum, `Z`
  is a Lipschitz graph in the chart at this point.
* `TauCeti.PositiveCohomologyAssignment.exists_isEmbedding_of_eventually_le_pointMultiplicity`:
  **regularity**, in dimension four: near a point where the multiplicity restricted to `Z` has a
  local minimum, `Z` is an embedded `J`-holomorphic disc.
* `TauCeti.PositiveCohomologyAssignment.subset_closure_setOf_eventually_pointMultiplicity_eq`: in
  real dimension at least four, the points near which the multiplicity is constant along `Z` are
  dense in `Z`.
* `TauCeti.PositiveCohomologyAssignment.exists_isOpen_subset_closure_forall_exists_isEmbedding`: in
  dimension four, `Z` is an embedded `J`-holomorphic curve off a closed nowhere dense subset.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Complex.UnitDisc
open Filter Function MeasureTheory Metric Module Set Topology
open scoped Complex.UnitDisc ContDiff Manifold NNReal

namespace TauCeti

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y} {Z : Set Y}
  {y : Y} {u : ℂ → Y} {R : ℝ}

/-- **Discs isolating a point.** The map `u`, on the disc of radius `R`, is a `J`-holomorphic disc
of class `C¹` with centre `u 0 = y`, immersed at its centre, which meets `Z` at most at its
centre. -/
structure IsIsolatingDisc (J : SmoothAlmostComplexStructure I Y) (Z : Set Y) (y : Y) (u : ℂ → Y)
    (R : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < R
  /-- The centre of the disc is `y`. -/
  apply_zero : u 0 = y
  /-- The disc is of class `C¹`. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u (ball 0 R)
  /-- The disc is `J`-holomorphic. -/
  isPseudoholomorphicOn :
    IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u (ball 0 R)
  /-- The disc is immersed at its centre. -/
  mfderiv_ne_zero : mfderiv 𝓘(ℝ, ℂ) I u 0 ≠ 0
  /-- The disc meets `Z` at most at its centre. -/
  eq_zero_of_mem : ∀ z ∈ ball (0 : ℂ) R, u z ∈ Z → z = 0

/-- The radius of an isolating disc can be shrunk. -/
theorem IsIsolatingDisc.mono (h : IsIsolatingDisc J Z y u R) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    IsIsolatingDisc J Z y u r :=
  have hsub := ball_subset_ball (x := (0 : ℂ)) hrR
  ⟨hr, h.apply_zero, h.contMDiffOn.mono hsub, h.isPseudoholomorphicOn.mono hsub, h.mfderiv_ne_zero,
    fun z hz ↦ h.eq_zero_of_mem z (hsub hz)⟩

namespace PositiveCohomologyAssignment

variable (A : PositiveCohomologyAssignment J Z)

/-- **The multiplicity of a positive cohomology assignment at a point** `y`: the smallest charge of
a `J`-holomorphic disc of class `C¹` which is immersed at its centre `y` and meets `Z` at most
there. It is `0` by convention if there is no such disc; in real dimension at least four, for `Z`
closed of locally finite two-dimensional Hausdorff measure, such a disc exists
(`TauCeti.PositiveCohomologyAssignment.exists_isIsolatingDisc_hasCharge_pointMultiplicity`). -/
noncomputable def pointMultiplicity (y : Y) : ℕ :=
  sInf {n : ℕ | ∃ (u : ℂ → Y) (R : ℝ), IsIsolatingDisc J Z y u R ∧ A.HasCharge u R n}

/-- The multiplicity at `y` is the least charge of an isolating disc for `y`, or `0` if there is no
such disc. -/
theorem pointMultiplicity_def (y : Y) :
    A.pointMultiplicity y =
      sInf {n : ℕ | ∃ (u : ℂ → Y) (R : ℝ), IsIsolatingDisc J Z y u R ∧ A.HasCharge u R n} :=
  (rfl)

variable {A}

/-- The charge of an isolating disc is zero if its centre does not lie on `Z`. -/
theorem _root_.TauCeti.IsIsolatingDisc.hasCharge_eq_zero (h : IsIsolatingDisc J Z y u R) {k : ℤ}
    (hk : A.HasCharge u R k) (hy : y ∉ Z) : k = 0 :=
  hk.eq_zero h.pos fun z hz hzZ ↦ hy (by rwa [h.eq_zero_of_mem z hz hzZ, h.apply_zero] at hzZ)

/-- The charge of an isolating disc is positive if its centre lies on `Z`. -/
theorem _root_.TauCeti.IsIsolatingDisc.hasCharge_pos (h : IsIsolatingDisc J Z y u R) {k : ℤ}
    (hk : A.HasCharge u R k) (hy : y ∈ Z) : 0 < k :=
  hk.pos h.isPseudoholomorphicOn (mem_ball_self h.pos) (by rwa [h.apply_zero])

variable (A) in
/-- **Isolating discs have a charge**: an isolating disc meets `Z` in a compact set, since it meets
`Z` at most at its centre. -/
theorem _root_.TauCeti.IsIsolatingDisc.exists_hasCharge (h : IsIsolatingDisc J Z y u R) :
    ∃ k, A.HasCharge u R k := by
  let σ : C(𝔻, Y) := ⟨fun z ↦ u (R * z), h.contMDiffOn.continuousOn.comp_continuous (by fun_prop)
    (ofReal_mul_coe_mem_ball h.pos)⟩
  have hσ : σ ⁻¹' Z ⊆ {0} := fun z hz ↦ by
    simpa [h.pos.ne'] using h.eq_zero_of_mem _ (ofReal_mul_coe_mem_ball h.pos z) hz
  exact ⟨_, hasCharge_iff.2 ⟨σ, ((finite_singleton 0).subset hσ).isCompact, fun _ ↦ rfl, rfl⟩⟩

/-- The multiplicity at the centre of an isolating disc is at most its charge. -/
theorem pointMultiplicity_le (h : IsIsolatingDisc J Z y u R) {k : ℤ} (hk : A.HasCharge u R k) :
    (A.pointMultiplicity y : ℤ) ≤ k := by
  lift k to ℕ using hk.nonneg h.pos h.isPseudoholomorphicOn
  exact_mod_cast Nat.sInf_le (s := {n : ℕ | ∃ (u : ℂ → Y) (R : ℝ),
    IsIsolatingDisc J Z y u R ∧ A.HasCharge u R n}) (mem_ofPred.2 ⟨u, R, h, hk⟩)

variable (A) in
/-- **The multiplicity is attained**, as soon as there is an isolating disc for `y`: it is then the
charge of an isolating disc for `y`. -/
theorem _root_.TauCeti.IsIsolatingDisc.exists_isIsolatingDisc_hasCharge_pointMultiplicity
    (h : IsIsolatingDisc J Z y u R) :
    ∃ (u' : ℂ → Y) (R' : ℝ), IsIsolatingDisc J Z y u' R' ∧
      A.HasCharge u' R' (A.pointMultiplicity y) := by
  obtain ⟨k, hk⟩ := h.exists_hasCharge A
  lift k to ℕ using hk.nonneg h.pos h.isPseudoholomorphicOn
  exact mem_ofPred.1 (Nat.sInf_mem (s := {n : ℕ | ∃ (u : ℂ → Y) (R : ℝ),
    IsIsolatingDisc J Z y u R ∧ A.HasCharge u R n}) ⟨k, mem_ofPred.2 ⟨u, R, h, hk⟩⟩)

variable (A)

/-- The multiplicity vanishes off `Z`. -/
@[simp]
theorem pointMultiplicity_eq_zero_of_notMem (hy : y ∉ Z) : A.pointMultiplicity y = 0 := by
  refine Nat.sInf_eq_zero.2 (or_iff_not_imp_right.2 fun hne ↦ ?_)
  obtain ⟨n, hn⟩ := ne_empty_iff_nonempty.1 hne
  obtain ⟨u, R, h, hk⟩ := mem_ofPred.1 hn
  have hn0 : n = 0 := by exact_mod_cast h.hasCharge_eq_zero hk hy
  exact hn0 ▸ hn

variable [I.Boundaryless]

/-- The discs of a centered disc family in a chart isolate their centres, on the radii on which they
meet `Z` at most at the centre. -/
private theorem isIsolatingDisc_extChartAt_symm_comp {V : E × E → ℂ → E} {O : Set (E × E)} {ε : ℝ}
    (hV : IsCenteredDiscFamily (J.inChart y) V O ε)
    (hVt : ∀ q ∈ O, ∀ z ∈ ball (0 : ℂ) ε, V q z ∈ (extChartAt I y).target) {q : E × E}
    (hq : q ∈ O) {r : ℝ} (hr : 0 < r) (hrε : r ≤ ε)
    (hiso : ∀ z ∈ ball (0 : ℂ) r, (extChartAt I y).symm (V q z) ∈ Z → z = 0) :
    IsIsolatingDisc J Z ((extChartAt I y).symm q.1) (fun z ↦ (extChartAt I y).symm (V q z)) r :=
  have hsub := ball_subset_ball (x := (0 : ℂ)) hrε
  ⟨hr, by rw [hV.apply_zero q hq], (hV.contMDiffOn_extChartAt_symm_comp hq (hVt q hq)).mono hsub,
    (hV.isPseudoholomorphicOn_extChartAt_symm_comp hq (hVt q hq)).mono hsub,
    hV.mfderiv_extChartAt_symm_comp_ne_zero hq
      (hV.apply_zero q hq ▸ hVt q hq 0 (mem_ball_self hV.pos)), hiso⟩

section Hausdorff

variable [MeasurableSpace E] [BorelSpace E] (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z) {U : Set Y}
  (hU : U ∈ 𝓝 y) (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤)

include hE hZc hU hZ

/-- **The multiplicity is attained in dimension at least four.** Let `Y` have real dimension at
least four, and near `y` let the closed set `Z` have finite two-dimensional Hausdorff measure, in
the chart at `y`. Then the multiplicity at `y` is the charge of a `J`-holomorphic disc immersed at
its centre `y` which meets `Z` at most there. -/
theorem exists_isIsolatingDisc_hasCharge_pointMultiplicity :
    ∃ (u : ℂ → Y) (R : ℝ), IsIsolatingDisc J Z y u R ∧
      A.HasCharge u R (A.pointMultiplicity y) := by
  obtain ⟨σ, hσ, hσc, hσ0, -, -, u, hu, huC, hhol, hu1⟩ :=
    exists_isCompact_preimage_and_isPseudoholomorphicOn hE J hZc hU hZ
  have hk : A.HasCharge u 1 (A.charge σ hσ) := hasCharge_iff.2 ⟨σ, hσ, fun z ↦ by simp [hu], rfl⟩
  obtain ⟨r, hr, hr1, hiso, -⟩ := hk.exists_le one_pos hhol fun τ hτ _ ↦ by
    obtain rfl : τ = σ := ContinuousMap.ext fun z ↦ by simp [hτ, hu]
    exact A.finite_preimage_of_countable hσ hσc u hu hhol
  have hsub := ball_subset_ball (x := (0 : ℂ)) hr1.le
  have h : IsIsolatingDisc J Z y u r := ⟨hr, by simpa [hσ0] using hu 0, huC.mono hsub,
    hhol.mono hsub, hu1, fun z hz ↦ hiso z (ball_subset_closedBall hz)⟩
  exact h.exists_isIsolatingDisc_hasCharge_pointMultiplicity A

/-- Let `Y` have real dimension at least four, and near `y` let the closed set `Z` have finite
two-dimensional Hausdorff measure, in the chart at `y`. Then the multiplicity of a positive
cohomology assignment at `y` is positive exactly if `y` lies in its support `Z`. -/
theorem pointMultiplicity_pos_iff : 0 < A.pointMultiplicity y ↔ y ∈ Z := by
  refine ⟨fun h ↦ ?_, fun hy ↦ ?_⟩
  · by_contra hy
    exact h.ne' (A.pointMultiplicity_eq_zero_of_notMem hy)
  · obtain ⟨u, R, h, hk⟩ := A.exists_isIsolatingDisc_hasCharge_pointMultiplicity hE hZc hU hZ
    exact_mod_cast h.hasCharge_pos hk hy

/-- If an isolating disc for `y` has charge `k`, then there is a centered disc family in the chart
at `y`, whose smaller concentric discs have finite preimage of `Z` whenever this preimage is
compact, with a distinguished disc centred at `y` which has charge `k` on the disc of some radius
`r` and misses `Z` for `r / 2 ≤ ‖z‖ ≤ r`. -/
private theorem exists_isCenteredDiscFamily_hasCharge (h : IsIsolatingDisc J Z y u R) {k : ℤ}
    (hk : A.HasCharge u R k) :
    ∃ (V : E × E → ℂ → E) (O : Set (E × E)) (ε : ℝ) (ξ : E),
      IsCenteredDiscFamily (J.inChart y) V O ε ∧ (extChartAt I y y, ξ) ∈ O ∧
      (∀ q ∈ O, ∀ z ∈ ball (0 : ℂ) ε, V q z ∈ (extChartAt I y).target) ∧
      (∀ q ∈ O, ∀ R, 0 < R → R < ε → ∀ σ : C(𝔻, Y),
        (∀ z : 𝔻, σ z = (extChartAt I y).symm (V q (R * z))) → IsCompact (σ ⁻¹' Z) →
          (σ ⁻¹' Z).Finite) ∧
      ∃ r > 0, r < ε ∧
        (∀ z ∈ closedBall (0 : ℂ) r,
          (extChartAt I y).symm (V (extChartAt I y y, ξ) z) ∈ Z → ‖z‖ < r / 2) ∧
        A.HasCharge (fun z ↦ (extChartAt I y).symm (V (extChartAt I y y, ξ) z)) r k := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain rfl := h.apply_zero
  obtain ⟨V, O, ε, ξ, hV, hξ, s, hs, hVu⟩ := h.isPseudoholomorphicOn.exists_isCenteredDiscFamily
    h.pos h.contMDiffOn h.mfderiv_ne_zero
  obtain ⟨O', -, ε', -, hV', hξ', hVt, hfin⟩ :=
    A.exists_subset_isCenteredDiscFamily_forall_finite hE hZc hU hZ
      (extChartAt_target_mem_nhds (I := I) (u 0)) hV hξ
  obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff_ball.1 hVu
  have hR := h.pos
  obtain ⟨r, hr, hrm⟩ := exists_between (show 0 < min ε' (min δ (R / s)) from
    lt_min hV'.pos (lt_min hδ (by positivity)))
  have hrδ : closedBall (0 : ℂ) r ⊆ ball 0 δ :=
    closedBall_subset_ball (hrm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hsr : s * r < R :=
    (lt_div_iff₀' hs).1 (hrm.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨V, O', ε', ξ, hV', hξ', hVt, hfin, r, hr, hrm.trans_le (min_le_left _ _),
    fun z hz hzZ ↦ ?_, ((hasCharge_comp_mul_iff (c := s)).2
      (hk.of_forall_norm_lt (by positivity) hsr fun z hz hzZ ↦ by
        rw [h.eq_zero_of_mem z hz hzZ, norm_zero]
        positivity)).congr hr
      fun z hz ↦ (hδu z (hrδ (ball_subset_closedBall hz))).symm⟩
  rw [hδu z (hrδ hz)] at hzZ
  have hz0 := h.eq_zero_of_mem _ (by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs.le]
    exact (mul_le_mul_of_nonneg_left hz hs.le).trans_lt hsr) hzZ
  obtain rfl : z = 0 := by simpa [hs.ne'] using hz0
  simpa using hr

/-- **The multiplicity is upper semicontinuous.** Let `Y` have real dimension at least four, and
near `y` let the closed set `Z` have finite two-dimensional Hausdorff measure, in the chart at `y`.
Then the multiplicity at the points near `y` is at most that at `y`. -/
theorem eventually_pointMultiplicity_le :
    ∀ᶠ x in 𝓝 y, A.pointMultiplicity x ≤ A.pointMultiplicity y := by
  obtain ⟨u, R, h, hk⟩ := A.exists_isIsolatingDisc_hasCharge_pointMultiplicity hE hZc hU hZ
  obtain ⟨V, O, ε, ξ, hV, hξ, hVt, hfin, r, hr, hrε, hrZ, hkr⟩ :=
    A.exists_isCenteredDiscFamily_hasCharge hE hZc hU hZ h hk
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  -- The discs of the family near the minimal one have the same charge.
  have hev : ∀ᶠ q in 𝓝 (extChartAt I y y, ξ),
      A.pointMultiplicity ((extChartAt I y).symm q.1) ≤ A.pointMultiplicity y := by
    filter_upwards [hV.isOpen.mem_nhds hξ, A.eventually_hasCharge hZc hV.isOpen
      (hV.continuousOn_extChartAt_symm_comp hVt) hξ hr hrε (half_lt_self hr) hrZ hkr] with q hq hqk
    obtain ⟨r', hr', hr'r, hiso, k', hk', hqk'⟩ := hqk.exists_le hr
      ((hV.isPseudoholomorphicOn_extChartAt_symm_comp hq (hVt q hq)).mono (ball_subset_ball hrε.le))
      (hfin q hq r hr hrε)
    exact_mod_cast (pointMultiplicity_le (isIsolatingDisc_extChartAt_symm_comp hV hVt hq hr'
      (hr'r.trans hrε).le fun z hz ↦ hiso z (ball_subset_closedBall hz)) hqk').trans hk'
  have ht : Tendsto (fun x ↦ (extChartAt I y x, ξ)) (𝓝 y) (𝓝 (extChartAt I y y, ξ)) :=
    (continuousAt_extChartAt y).tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually hev, extChartAt_source_mem_nhds (I := I) y] with x hx hxs
  rwa [(extChartAt I y).left_inv hxs] at hx

end Hausdorff

section Regularity

variable [MeasurableSpace E] [BorelSpace E]

/-- **The support is a Lipschitz graph where the multiplicity is locally minimal.** Let `(Y, J)` be
an almost complex four-manifold without boundary, and let the closed set `Z ⊆ Y` carry a positive
cohomology assignment and have finite two-dimensional Hausdorff measure near `y ∈ Z`, in the chart
at `y`. If the multiplicity at the points of `Z` near `y` is at least that at `y`, then near `y` the
set `Z` is the graph `{b = F a}` of a Lipschitz function `F : ℂ → ℂ`, with `F 0 = 0`, in affine
coordinates `(a, b) ↦ x + P (a, b)` of the chart at `y`. Here `x` is the image of `y` in the chart,
and `P` is complex linear for `J` at `y`. -/
theorem exists_lipschitzOnWith_of_eventually_le_pointMultiplicity (hE : finrank ℝ E = 4)
    (hZc : IsClosed Z) {U : Set Y} (hU : U ∈ 𝓝 y)
    (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) (hy : y ∈ Z)
    (hmin : ∀ᶠ x in 𝓝[Z] y, A.pointMultiplicity y ≤ A.pointMultiplicity x) :
    ∃ (P : (ℂ × ℂ) ≃L[ℝ] E) (F : ℂ → ℂ) (t : Set ℂ) (L : ℝ≥0),
      (∀ p, J.inChart y (extChartAt I y y) (P p) = P (Complex.I • p)) ∧ t ∈ 𝓝 0 ∧
      LipschitzOnWith L F t ∧ F 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
        (extChartAt I y).symm (extChartAt I y y + P p) ∈ Z ↔ p.2 = F p.1 := by
  obtain ⟨u, R, h, hk⟩ := A.exists_isIsolatingDisc_hasCharge_pointMultiplicity hE.ge hZc hU hZ
  obtain ⟨V, O, ε, ξ, hV, hξ, hVt, hfin, r, hr, hrε, hrZ, hkr⟩ :=
    A.exists_isCenteredDiscFamily_hasCharge hE.ge hZc hU hZ h hk
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have ht := mem_extChartAt_target (I := I) y
  have hsymm : Tendsto (fun q : E × E ↦ (extChartAt I y).symm q.1) (𝓝 (extChartAt I y y, ξ))
      (𝓝 y) := by
    have h := (continuousAt_extChartAt_symm (I := I) y).tendsto
    rw [extChartAt_to_inv] at h
    exact h.comp (continuous_fst.tendsto _)
  -- The nearby discs centred on `Z` have at least the charge of the minimal one.
  obtain ⟨hiso, hmeet⟩ := A.eventually_eq_zero_and_eventually_exists_mem hZc hV.isOpen
    (hV.continuousOn_extChartAt_symm_comp hVt)
    (fun q hq ↦ hV.isPseudoholomorphicOn_extChartAt_symm_comp hq (hVt q hq)) hξ
    (by rwa [hV.apply_zero _ hξ, extChartAt_to_inv]) hr hrε (half_lt_self hr)
    ((hV.isOpen.eventually_mem hξ).mono fun q hq _ ↦ hfin q hq r hr hrε) hrZ hkr (by
      filter_upwards [hV.isOpen.mem_nhds hξ, hsymm.eventually (eventually_nhdsWithin_iff.1 hmin)]
        with q hq hqmin h0 R' hR' hR'r hzero k' hk'
      rw [hV.apply_zero q hq] at h0
      exact (Int.ofNat_le.2 (hqmin h0)).trans (pointMultiplicity_le
        (isIsolatingDisc_extChartAt_symm_comp hV hVt hq hR' (hR'r.trans hrε).le
          fun z hz ↦ hzero z (ball_subset_closedBall hz)) hk'))
  -- So `Z` is a Lipschitz graph in the chart at `y`.
  exact hV.exists_lipschitzOnWith_eventually_mem_iff hE hξ (J.inChart_inChart y ht)
    (Z := (extChartAt I y).symm ⁻¹' Z) (by rwa [mem_preimage, extChartAt_to_inv]) hr hiso hmeet

/-- **Regularity where the multiplicity is locally minimal.** Let `(Y, J)` be an almost complex
four-manifold without boundary, and let the closed set `Z ⊆ Y` carry a positive cohomology
assignment and have finite two-dimensional Hausdorff measure near `y ∈ Z`, in the chart at `y`. If
the multiplicity at the points of `Z` near `y` is at least that at `y`, then for some neighbourhood
`U` of `y` the set `Z ∩ U` is the image of the unit disc under a smooth embedding `u` with `u 0 = y`
which is immersive and pseudoholomorphic. By
`TauCeti.PositiveCohomologyAssignment.eventually_pointMultiplicity_le`, the hypothesis says that the
multiplicity is constant along `Z` near `y`. -/
theorem exists_isEmbedding_of_eventually_le_pointMultiplicity (hE : finrank ℝ E = 4)
    (hZc : IsClosed Z) {U : Set Y} (hU : U ∈ 𝓝 y)
    (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) (hy : y ∈ Z)
    (hmin : ∀ᶠ x in 𝓝[Z] y, A.pointMultiplicity y ≤ A.pointMultiplicity x) :
    ∃ (u : ℂ → Y) (U : Set Y), IsOpen U ∧ u 0 = y ∧ u '' ball 0 1 = Z ∩ U ∧
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u (ball 0 1) ∧ IsEmbedding (fun z : ball (0 : ℂ) 1 ↦ u z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) I u z) := by
  obtain ⟨P, F, t, L, hP, htF, hF, hF0, hFZ⟩ :=
    A.exists_lipschitzOnWith_of_eventually_le_pointMultiplicity hE hZc hU hZ hy hmin
  exact A.exists_isEmbedding_isPseudoholomorphicOn_of_lipschitzOnWith hP htF hF hF0 hFZ

/-- **The multiplicity is locally constant near a dense set of points.** Let `Y` have real
dimension at least four, and let the closed set `Z`, of locally finite two-dimensional Hausdorff
measure in the charts at its points, carry a positive cohomology assignment. Then the points of `Z`
near which the multiplicity is constant along `Z` are dense in `Z`. -/
theorem subset_closure_setOf_eventually_pointMultiplicity_eq (hE : 4 ≤ finrank ℝ E)
    (hZc : IsClosed Z) (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    Z ⊆ closure {y ∈ Z | ∀ᶠ x in 𝓝[Z] y, A.pointMultiplicity x = A.pointMultiplicity y} :=
  UpperSemicontinuousOn.subset_closure_setOf_eventually_eq fun y hy _ hb ↦ by
    obtain ⟨U, hU, hUZ⟩ := hZ y hy
    exact mem_nhdsWithin_of_mem_nhds
      ((A.eventually_pointMultiplicity_le hE hZc hU hUZ).mono fun _ hx ↦ hx.trans_lt hb)

include A in
/-- **The support is a smooth pseudoholomorphic curve off a closed nowhere dense subset.** Let
`(Y, J)` be an almost complex four-manifold without boundary, and let the closed set `Z ⊆ Y`, of
locally finite two-dimensional Hausdorff measure in the charts at its points, carry a positive
cohomology assignment. Then there is an open set `W` with `Z ∩ W` dense in `Z`, such that every
point `y ∈ Z ∩ W` has a neighbourhood `U` for which `Z ∩ U` is an embedded `J`-holomorphic disc
centred at `y`. -/
theorem exists_isOpen_subset_closure_forall_exists_isEmbedding (hE : finrank ℝ E = 4)
    (hZc : IsClosed Z) (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ W : Set Y, IsOpen W ∧ Z ⊆ closure (Z ∩ W) ∧ ∀ y ∈ Z ∩ W,
      ∃ (u : ℂ → Y) (U : Set Y), IsOpen U ∧ u 0 = y ∧ u '' ball 0 1 = Z ∩ U ∧
        IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
          (ball 0 1) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u (ball 0 1) ∧ IsEmbedding (fun z : ball (0 : ℂ) 1 ↦ u z) ∧
        ∀ z ∈ ball (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) I u z) := by
  refine ⟨{y | ∃ c, ∀ᶠ x in 𝓝 y, x ∈ Z → A.pointMultiplicity x = c}, ?_, ?_, ?_⟩
  · refine isOpen_iff_mem_nhds.2 fun y ⟨c, hc⟩ ↦ ?_
    filter_upwards [eventually_eventually_nhds.2 hc] with x hx using ⟨c, hx⟩
  · refine (A.subset_closure_setOf_eventually_pointMultiplicity_eq hE.ge hZc hZ).trans
      (closure_mono fun y hy ↦ ⟨hy.1, _, eventually_nhdsWithin_iff.1 hy.2⟩)
  · rintro y ⟨hy, c, hc⟩
    obtain ⟨U, hU, hUZ⟩ := hZ y hy
    refine A.exists_isEmbedding_of_eventually_le_pointMultiplicity hE hZc hU hUZ hy ?_
    filter_upwards [eventually_nhdsWithin_iff.2 hc] with x hx
    rw [hx, hc.self_of_nhds hy]

end Regularity

end PositiveCohomologyAssignment

end TauCeti
