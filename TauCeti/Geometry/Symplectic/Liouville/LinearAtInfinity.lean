/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Completion

/-!
# The radial coordinate of a completion and Hamiltonians linear at infinity

Let `M` be a completion of the Liouville domain `W ⊆ M` (`TauCeti.IsLiouvilleCompletion`), with
Liouville field `Z` and Liouville flow `ψ`. Every point `x` of `M` outside `W` is `ψ_t(y)` for a
unique point `y` of the boundary `∂W` and a unique time `t > 0`
(`TauCeti.IsLiouvilleCompletion.existsUnique_flowOf_eq`). In the model `W ∪ (∂W × [1, ∞))` of the
completion, where `Z = r ∂_r` on the cylindrical end, this point is `(y, e^t)`: its **radial
coordinate** is `r = e^t`. A Hamiltonian on the completion is **linear at infinity** with slope
`a` when it equals `a r + b` outside a compact set. Symplectic homology is the direct limit of the
Floer homologies of such Hamiltonians as the slope tends to infinity.

Here the radial coordinate is the function `TauCeti.liouvilleRadialCoordinate Z W`, sending `x`
to `e^τ`, where `τ ≥ 0` is the least time for which the backward Liouville flow carries `x` into
`W`. It is `1` exactly on `W`, and on the cylindrical end it is the coordinate `r` above:

* `r(ψ_t y) = e^t` for `y ∈ ∂W` and `t ≥ 0`
  (`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_flowOf`), and more generally
  `r(ψ_t x) = e^t r(x)` for `x` outside the interior of `W` and `t ≥ 0`, and even for `t < 0`
  as long as `log r(x) + t ≥ 0`
  (`TauCeti.IsLiouvilleCompletion.log_liouvilleRadialCoordinate_flowOf`);
* conversely `ψ_{-log r(x)}(x)` is the boundary point on the trajectory through such an `x`
  (`TauCeti.IsLiouvilleCompletion.flowOf_neg_log_liouvilleRadialCoordinate_mem_frontier`).

Its sublevel sets are images of `W` under the flow: for `T ≥ 0`, `r(x) ≤ e^T` exactly when
`ψ_{-T}(x) ∈ W` (`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_exp_iff`), and for
`T > 0`, `r(x) < e^T` exactly when `ψ_{-T}(x)` lies in the interior of `W`. Hence `r` is
continuous and its sublevel sets `{r ≤ c}` are compact, so that "outside a compact set" and
"where `r` is large" mean the same thing. For `c ≥ 1` these truncations `{r ≤ c}` of the
completion are again Liouville domains, containing `W` in their interior when `c > 1`.
Smoothness of `r` on the cylindrical end is not treated here.

A function `F : M → ℝ` is linear at infinity with slope `a` (`TauCeti.IsLinearAtInfinity`) when
`F = a r + b` outside a compact set; on a completion this holds exactly when `F = a r + b` on some
region `{r ≥ R}` (`TauCeti.IsLiouvilleCompletion.isLinearAtInfinity_iff`), and the slope is then
determined by `F` as soon as `W ≠ M` (`TauCeti.IsLinearAtInfinity.unique`).

## Main definitions

* `TauCeti.liouvilleRadialCoordinate`: the radial coordinate `r` of the cylindrical end, equal to
  `1` on the Liouville domain.
* `TauCeti.IsLinearAtInfinity`: functions equal to `a r + b` outside a compact set.

## Main results

* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_exp_iff`,
  `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_lt_exp_iff`: for `T ≥ 0`, resp.
  `T > 0`, the sublevel set `{r ≤ e^T}`, resp. `{r < e^T}`, is the preimage of `W`, resp. of its
  interior, under the backward Liouville flow `ψ_{-T}`.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_flowOf_of_notMem_interior`:
  `r(ψ_t x) = e^t r(x)` on the cylindrical end, for `t ≥ 0`.
* `TauCeti.IsLiouvilleCompletion.log_liouvilleRadialCoordinate_flowOf`:
  `log r(ψ_t x) = log r(x) + t` on the cylindrical end, also for times `t < 0` that stay on it.

* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_flowOf_of_notMem`: the same identity
  for all `t`, as long as both `x` and `ψ_t x` lie outside the Liouville domain.
* `TauCeti.IsLiouvilleCompletion.flowOf_notMem_of_one_lt_exp_mul`: the Liouville flow `ψ_t`
  keeps a point `x` of the cylindrical end outside the Liouville domain when `e^t r(x) > 1`.
* `TauCeti.IsLiouvilleCompletion.continuous_liouvilleRadialCoordinate`,
  `TauCeti.IsLiouvilleCompletion.isCompact_setOf_liouvilleRadialCoordinate_le`,
  `TauCeti.IsLiouvilleCompletion.tendsto_liouvilleRadialCoordinate`: `r` is continuous with compact
  sublevel sets, and tends to `+∞` at infinity.
* `TauCeti.IsLiouvilleCompletion.sigmaCompactSpace`: a completion of a Liouville domain is
  σ-compact.
* `TauCeti.IsLiouvilleCompletion.isLiouvilleDomain_setOf_liouvilleRadialCoordinate_le`: the
  truncations `{r ≤ c}`, `c ≥ 1`, of a completion are Liouville domains.
* `TauCeti.IsLiouvilleCompletion.isLinearAtInfinity_iff`: linearity at infinity in terms of the
  region where `r` is large.
* `TauCeti.IsLinearAtInfinity.unique`: the slope at infinity is unique.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (completions and Hamiltonians linear at infinity).
* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Section 11.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953.
-/

public section

open Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x} {W : Set M} {F G : M → ℝ} {a a' : ℝ}

/-- The **radial coordinate** of the cylindrical end of a completion of the Liouville domain `W`
with Liouville field `Z`: it sends `x` to `e^τ`, where `τ ≥ 0` is the least time for which the
backward flow of `Z` carries `x` into `W`. It equals `1` on `W`, and `e^t` at the point reached
from the boundary of `W` by flowing for time `t ≥ 0`
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_flowOf`). -/
noncomputable def liouvilleRadialCoordinate (Z : (x : M) → TangentSpace I x) (W : Set M) (x : M) :
    ℝ :=
  Real.exp (sInf {t : ℝ | 0 ≤ t ∧ flowOf Z (-t) x ∈ W})

/-- The radial coordinate is `e^τ` for the least time `τ ≥ 0` at which the backward flow carries
the point into `W`. -/
theorem liouvilleRadialCoordinate_def (Z : (x : M) → TangentSpace I x) (W : Set M) (x : M) :
    liouvilleRadialCoordinate Z W x = Real.exp (sInf {t : ℝ | 0 ≤ t ∧ flowOf Z (-t) x ∈ W}) :=
  (rfl)

/-- The radial coordinate is at least `1`. -/
theorem one_le_liouvilleRadialCoordinate (Z : (x : M) → TangentSpace I x) (W : Set M) (x : M) :
    1 ≤ liouvilleRadialCoordinate Z W x := by
  rw [liouvilleRadialCoordinate, Real.one_le_exp_iff]
  exact Real.sInf_nonneg fun _ ht ↦ ht.1

/-- The radial coordinate is positive. -/
theorem liouvilleRadialCoordinate_pos (Z : (x : M) → TangentSpace I x) (W : Set M) (x : M) :
    0 < liouvilleRadialCoordinate Z W x :=
  Real.exp_pos _

/-- A function `F` on a completion of the Liouville domain `W` with Liouville field `Z` is
**linear at infinity** with slope `a` when `F = a r + b` outside a compact set, for a constant `b`,
where `r` is the radial coordinate `TauCeti.liouvilleRadialCoordinate Z W`. -/
def IsLinearAtInfinity (Z : (x : M) → TangentSpace I x) (W : Set M) (F : M → ℝ) (a : ℝ) : Prop :=
  ∃ K : Set M, IsCompact K ∧ ∃ b : ℝ, ∀ x ∉ K, F x = a * liouvilleRadialCoordinate Z W x + b

/-- The defining property of a function linear at infinity. -/
theorem isLinearAtInfinity_def : IsLinearAtInfinity Z W F a ↔
    ∃ K : Set M, IsCompact K ∧ ∃ b : ℝ, ∀ x ∉ K, F x = a * liouvilleRadialCoordinate Z W x + b :=
  Iff.rfl

/-- Constant functions are linear at infinity with slope `0`. -/
theorem isLinearAtInfinity_const (c : ℝ) : IsLinearAtInfinity Z W (fun _ ↦ c) 0 :=
  ⟨∅, isCompact_empty, c, fun _ _ ↦ by simp⟩

/-- The radial coordinate is linear at infinity with slope `1`. -/
theorem isLinearAtInfinity_liouvilleRadialCoordinate :
    IsLinearAtInfinity Z W (liouvilleRadialCoordinate Z W) 1 :=
  ⟨∅, isCompact_empty, 0, fun _ _ ↦ by simp⟩

/-- The sum of functions linear at infinity is linear at infinity, and the slopes add. -/
theorem IsLinearAtInfinity.add (hF : IsLinearAtInfinity Z W F a)
    (hG : IsLinearAtInfinity Z W G a') : IsLinearAtInfinity Z W (F + G) (a + a') := by
  obtain ⟨K, hK, b, hb⟩ := hF
  obtain ⟨K', hK', b', hb'⟩ := hG
  refine ⟨K ∪ K', hK.union hK', b + b', fun x hx ↦ ?_⟩
  rw [mem_union, not_or] at hx
  simp only [Pi.add_apply, hb x hx.1, hb' x hx.2]
  ring

/-- A multiple of a function linear at infinity is linear at infinity, with the slope multiplied
by the same constant. -/
theorem IsLinearAtInfinity.const_smul (hF : IsLinearAtInfinity Z W F a) (c : ℝ) :
    IsLinearAtInfinity Z W (c • F) (c * a) := by
  obtain ⟨K, hK, b, hb⟩ := hF
  refine ⟨K, hK, c * b, fun x hx ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hb x hx]
  ring

namespace IsLiouvilleCompletion

variable [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {x y : M} {t T : ℝ}

/-- The times `t ≥ 0` for which the backward Liouville flow carries `x` into the Liouville domain
form the closed half-line starting at their infimum. -/
private theorem sInf_le_iff (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (x : M) (hT : 0 ≤ T) :
    sInf {t : ℝ | 0 ≤ t ∧ flowOf Z (-t) x ∈ W} ≤ T ↔ flowOf Z (-T) x ∈ W := by
  set S := {t : ℝ | 0 ≤ t ∧ flowOf Z (-t) x ∈ W}
  have hbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  -- The set is closed upwards, since the backward flow preserves `W`.
  have hup : ∀ ⦃s t⦄, s ∈ S → s ≤ t → t ∈ S := fun _ _ hs hst ↦
    ⟨hs.1.trans hst, h.flowOf_neg_mem_of_le hZ hs.2 hst⟩
  -- It is nonempty: if the flow carries `x` into `W` at a positive time, then `x` already lies
  -- in the interior of `W`.
  have hne : S.Nonempty := by
    obtain ⟨t, ht⟩ := h.exists_flowOf_mem hZ x
    rcases le_or_gt t 0 with ht0 | ht0
    · exact ⟨-t, neg_nonneg.2 ht0, by rwa [neg_neg]⟩
    · refine ⟨0, le_rfl, ?_⟩
      by_contra hn
      refine h.flowOf_notMem hZ (fun hx ↦ hn ?_) ht0
        ((h.isCompleteVectorField hZ).mem_flowDomain _ _) ht
      rw [neg_zero, flowOf_zero Z]
      exact interior_subset hx
  have hclosed : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter (h.isClosed_setOf_flowOf_neg_mem hZ x)
  exact ⟨fun hle ↦ (hup (hclosed.csInf_mem hne hbdd) hle).2, fun hT' ↦ csInf_le hbdd ⟨hT, hT'⟩⟩

/-- **The sublevel sets of the radial coordinate.** For `T ≥ 0`, `r(x) ≤ e^T` exactly when the
backward Liouville flow `ψ_{-T}` carries `x` into the Liouville domain. -/
theorem liouvilleRadialCoordinate_le_exp_iff (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hT : 0 ≤ T) :
    liouvilleRadialCoordinate Z W x ≤ Real.exp T ↔ flowOf Z (-T) x ∈ W := by
  rw [liouvilleRadialCoordinate, Real.exp_le_exp, h.sInf_le_iff hZ x hT]

/-- The radial coordinate equals `1` exactly on the Liouville domain. -/
theorem liouvilleRadialCoordinate_eq_one_iff (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) : liouvilleRadialCoordinate Z W x = 1 ↔ x ∈ W := by
  rw [← (one_le_liouvilleRadialCoordinate Z W x).ge_iff_eq', ← Real.exp_zero,
    h.liouvilleRadialCoordinate_le_exp_iff hZ le_rfl, neg_zero, flowOf_zero Z]

/-- The radial coordinate is greater than `1` exactly outside the Liouville domain. -/
theorem one_lt_liouvilleRadialCoordinate_iff (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) : 1 < liouvilleRadialCoordinate Z W x ↔ x ∉ W := by
  rw [← h.liouvilleRadialCoordinate_eq_one_iff hZ,
    (one_le_liouvilleRadialCoordinate Z W x).lt_iff_ne', ne_eq]

/-- A point of the region `{r > R}`, `R ≥ 1`, lies outside the Liouville domain `W`. -/
theorem notMem_of_lt_liouvilleRadialCoordinate (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ} (hR : 1 ≤ R)
    (hx : R < liouvilleRadialCoordinate Z W x) : x ∉ W :=
  (h.one_lt_liouvilleRadialCoordinate_iff hZ).1 (hR.trans_lt hx)

/-- **The strict sublevel sets of the radial coordinate.** For `T > 0`, `r(x) < e^T` exactly
when the backward Liouville flow `ψ_{-T}` carries `x` into the interior of the Liouville
domain. -/
theorem liouvilleRadialCoordinate_lt_exp_iff (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hT : 0 < T) :
    liouvilleRadialCoordinate Z W x < Real.exp T ↔ flowOf Z (-T) x ∈ interior W := by
  obtain ⟨ψ, hψ⟩ := h.exists_flow_eq hZ
  have h1 := one_le_liouvilleRadialCoordinate Z W x
  have hlog := Real.exp_log (one_pos.trans_le h1)
  constructor
  · -- Flow back to the time `τ = log r(x) < T` at which `x` enters `W`, then further back.
    intro hlt
    have hτT : Real.log (liouvilleRadialCoordinate Z W x) < T := by
      rwa [← hlog, Real.exp_lt_exp] at hlt
    have hmem := (h.liouvilleRadialCoordinate_le_exp_iff hZ (Real.log_nonneg h1)).1 hlog.ge
    have := h.flowOf_neg_mem_interior hZ (h.isCompleteVectorField hZ) hmem (sub_pos.2 hτT)
    rwa [h.flowOf_flowOf hZ, show ∀ τ, -(T - τ) + -τ = -T from fun τ ↦ by ring] at this
  · -- Times slightly smaller than `T` also flow `x` into the interior of `W`.
    intro hint
    by_contra hle
    rw [not_lt] at hle
    have hcont : Continuous fun t ↦ flowOf Z (-t) x := by
      simp only [hψ]
      exact ψ.continuous continuous_neg continuous_const
    have hev : ∀ᶠ t in 𝓝[<] T, 0 ≤ t ∧ flowOf Z (-t) x ∈ interior W :=
      eventually_nhdsWithin_of_eventually_nhds <| ((lt_mem_nhds hT).mono fun _ ↦ le_of_lt).and
        (hcont.continuousAt.eventually_mem (isOpen_interior.mem_nhds hint))
    obtain ⟨t, ⟨ht0, ht⟩, htT⟩ := (hev.and self_mem_nhdsWithin).exists
    have := (h.liouvilleRadialCoordinate_le_exp_iff hZ ht0).2 (interior_subset ht)
    exact absurd (hle.trans this) (not_le.2 (Real.exp_lt_exp.2 htT))

/-- **The radial coordinate on a Liouville trajectory from the boundary.** If `y` lies on the
boundary of the Liouville domain and `t ≥ 0`, then `r(ψ_t y) = e^t`. -/
theorem liouvilleRadialCoordinate_flowOf (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hy : y ∈ frontier W) (ht : 0 ≤ t) :
    liouvilleRadialCoordinate Z W (flowOf Z t y) = Real.exp t := by
  -- For `T ≥ 0`, `r(ψ_t y) ≤ e^T` exactly when `ψ_{t - T} y ∈ W`, that is when `t ≤ T`.
  have key : ∀ T, 0 ≤ T → (liouvilleRadialCoordinate Z W (flowOf Z t y) ≤ Real.exp T ↔ t ≤ T) :=
    fun T hT ↦ by
      rw [h.liouvilleRadialCoordinate_le_exp_iff hZ hT, h.flowOf_flowOf hZ,
        h.flowOf_mem_iff_of_mem_frontier hZ hy, neg_add_nonpos_iff]
  have h1 := one_le_liouvilleRadialCoordinate Z W (flowOf Z t y)
  have hlog := Real.exp_log (one_pos.trans_le h1)
  refine le_antisymm ((key t ht).2 le_rfl) ?_
  calc Real.exp t ≤ Real.exp (Real.log (liouvilleRadialCoordinate Z W (flowOf Z t y))) :=
        Real.exp_le_exp.2 ((key _ (Real.log_nonneg h1)).1 hlog.ge)
    _ = _ := hlog

/-- **The Liouville flow rescales the radial coordinate.** If `x` lies outside the interior of the
Liouville domain and `t ≥ 0`, then `r(ψ_t x) = e^t r(x)`. -/
theorem liouvilleRadialCoordinate_flowOf_of_notMem_interior (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hx : x ∉ interior W) (ht : 0 ≤ t) :
    liouvilleRadialCoordinate Z W (flowOf Z t x) =
      Real.exp t * liouvilleRadialCoordinate Z W x := by
  obtain ⟨y, hy, s, hs, rfl⟩ := h.exists_mem_frontier_flowOf_eq hZ hx
  rw [h.liouvilleRadialCoordinate_flowOf hZ hy hs, h.flowOf_flowOf hZ,
    h.liouvilleRadialCoordinate_flowOf hZ hy (add_nonneg ht hs), Real.exp_add]

/-- **The Liouville flow translates the logarithm of the radial coordinate.** If `x` lies outside
the interior of the Liouville domain and `0 ≤ log r(x) + t`, then `log r(ψ_t x) = log r(x) + t`.
Here `t` may be negative, as long as the trajectory through `x` does not enter the interior of the
domain before time `t`: `log r` is the time coordinate of the cylindrical end. -/
theorem log_liouvilleRadialCoordinate_flowOf (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hx : x ∉ interior W)
    (ht : 0 ≤ Real.log (liouvilleRadialCoordinate Z W x) + t) :
    Real.log (liouvilleRadialCoordinate Z W (flowOf Z t x)) =
      Real.log (liouvilleRadialCoordinate Z W x) + t := by
  obtain ⟨y, hy, s, hs, rfl⟩ := h.exists_mem_frontier_flowOf_eq hZ hx
  rw [h.liouvilleRadialCoordinate_flowOf hZ hy hs, Real.log_exp] at ht ⊢
  rw [h.flowOf_flowOf hZ, h.liouvilleRadialCoordinate_flowOf hZ hy (by linarith), Real.log_exp,
    add_comm]

/-- The Liouville flow multiplies the radial coordinate by `e^t` between two points of the
cylindrical end, also for negative times. -/
theorem liouvilleRadialCoordinate_flowOf_of_notMem (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hx : x ∉ W) (htx : flowOf Z t x ∉ W) :
    liouvilleRadialCoordinate Z W (flowOf Z t x) =
      Real.exp t * liouvilleRadialCoordinate Z W x := by
  rcases le_or_gt 0 t with ht | ht
  · exact h.liouvilleRadialCoordinate_flowOf_of_notMem_interior hZ
      (fun hi ↦ hx (interior_subset hi)) ht
  · have := h.liouvilleRadialCoordinate_flowOf_of_notMem_interior hZ
      (fun hi ↦ htx (interior_subset hi)) (neg_nonneg.2 ht.le)
    rw [h.flowOf_flowOf hZ, neg_add_cancel, flowOf_zero Z] at this
    rw [this, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- The Liouville flow `ψ_t` keeps a point `x` of the cylindrical end outside the Liouville domain
as long as `e^t r(x) > 1`, also for negative times. -/
theorem flowOf_notMem_of_one_lt_exp_mul (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hx : x ∉ W)
    (htx : 1 < Real.exp t * liouvilleRadialCoordinate Z W x) : flowOf Z t x ∉ W := by
  intro hmem
  rcases le_or_gt 0 t with ht | ht
  · -- For `t ≥ 0`, `r(ψ_t x) = e^t r(x) > 1`, while `r = 1` on the Liouville domain.
    have := h.liouvilleRadialCoordinate_flowOf_of_notMem_interior hZ
      (fun hi ↦ hx (interior_subset hi)) ht
    rw [(h.liouvilleRadialCoordinate_eq_one_iff hZ).2 hmem] at this
    linarith
  · -- For `t < 0`, the backward flow `ψ_{-(-t)}` brings `x` into the domain, so `r(x) ≤ e^{-t}`.
    have hle := (h.liouvilleRadialCoordinate_le_exp_iff hZ (neg_nonneg.2 ht.le)).2
      (by rwa [neg_neg])
    have := mul_le_mul_of_nonneg_left hle (Real.exp_pos t).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith

/-- **The boundary point of a Liouville trajectory.** If `x` lies outside the interior of the
Liouville domain, then flowing `x` backwards for time `log r(x)` lands on the boundary. -/
theorem flowOf_neg_log_liouvilleRadialCoordinate_mem_frontier (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hx : x ∉ interior W) :
    flowOf Z (-Real.log (liouvilleRadialCoordinate Z W x)) x ∈ frontier W := by
  obtain ⟨y, hy, s, hs, rfl⟩ := h.exists_mem_frontier_flowOf_eq hZ hx
  rwa [h.liouvilleRadialCoordinate_flowOf hZ hy hs, Real.log_exp, h.flowOf_flowOf hZ,
    neg_add_cancel, flowOf_zero Z]

/-- For `c ≥ 1`, the sublevel set `{r ≤ c}` of the radial coordinate is the preimage of the
Liouville domain under the backward Liouville flow for time `log c`. -/
private theorem setOf_liouvilleRadialCoordinate_le_eq (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {c : ℝ} (hc : 1 ≤ c) :
    {x | liouvilleRadialCoordinate Z W x ≤ c} = (flowOf Z (-Real.log c)) ⁻¹' W := by
  ext x
  rw [mem_preimage, ← h.liouvilleRadialCoordinate_le_exp_iff hZ (Real.log_nonneg hc),
    Real.exp_log (one_pos.trans_le hc)]
  rfl

/-- The radial coordinate of a completion is continuous. -/
theorem continuous_liouvilleRadialCoordinate (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) : Continuous (liouvilleRadialCoordinate Z W) := by
  obtain ⟨ψ, hψ⟩ := h.exists_flow_eq hZ
  have hcont : ∀ T, Continuous (flowOf Z T) := fun T ↦ by
    simp only [funext (hψ T)]
    exact ψ.continuous continuous_const continuous_id
  have h1 := one_le_liouvilleRadialCoordinate Z W
  rw [continuous_iff_lower_upperSemicontinuous, lowerSemicontinuous_iff_isClosed_preimage,
    upperSemicontinuous_iff_isOpen_preimage]
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · -- The sublevel set `{r ≤ c}` is empty for `c < 1`, and a preimage of `W` otherwise.
    rcases lt_or_ge c 1 with hc | hc
    · convert isClosed_empty
      exact eq_empty_of_forall_notMem fun x hx ↦ (hc.trans_le (h1 x)).not_ge hx
    · have := h.isClosed.preimage (hcont (-Real.log c))
      rwa [← h.setOf_liouvilleRadialCoordinate_le_eq hZ hc] at this
  · -- The strict sublevel set `{r < c}` is empty for `c ≤ 1`, and a preimage of the interior of
    -- `W` otherwise.
    rcases le_or_gt c 1 with hc | hc
    · convert isOpen_empty
      exact eq_empty_of_forall_notMem fun x hx ↦ (hc.trans (h1 x)).not_gt hx
    · have : liouvilleRadialCoordinate Z W ⁻¹' Iio c =
          (flowOf Z (-Real.log c)) ⁻¹' interior W := by
        ext x
        rw [mem_preimage, mem_Iio, mem_preimage,
          ← h.liouvilleRadialCoordinate_lt_exp_iff hZ (Real.log_pos hc),
          Real.exp_log (one_pos.trans hc)]
      exact this ▸ isOpen_interior.preimage (hcont _)

/-- **The truncations of a completion are Liouville domains.** For `c ≥ 1`, the sublevel set
`{r ≤ c}` of the radial coordinate of a completion of the Liouville domain `W`, which is the image
of `W` under the Liouville flow for time `log c`, is a Liouville domain for the same form and
primitive. -/
theorem isLiouvilleDomain_setOf_liouvilleRadialCoordinate_le (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {c : ℝ} (hc : 1 ≤ c) :
    IsLiouvilleDomain ω α {x | liouvilleRadialCoordinate Z W x ≤ c} := by
  rw [h.setOf_liouvilleRadialCoordinate_le_eq hZ hc]
  exact h.preimage_flowOf hZ (h.isCompleteVectorField hZ) _

/-- The sublevel sets `{r ≤ c}` of the radial coordinate of a completion are compact. -/
theorem isCompact_setOf_liouvilleRadialCoordinate_le (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (c : ℝ) :
    IsCompact {x | liouvilleRadialCoordinate Z W x ≤ c} := by
  rcases lt_or_ge c 1 with hc | hc
  · have : {x | liouvilleRadialCoordinate Z W x ≤ c} = ∅ := eq_empty_of_forall_notMem
      fun x hx ↦ (hc.trans_le (one_le_liouvilleRadialCoordinate Z W x)).not_ge hx
    exact this ▸ isCompact_empty
  · exact (h.isLiouvilleDomain_setOf_liouvilleRadialCoordinate_le hZ hc).isCompact

omit [FiniteDimensional ℝ E] in
/-- The radial coordinate of a completion tends to `+∞` at infinity. -/
theorem tendsto_liouvilleRadialCoordinate (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    Tendsto (liouvilleRadialCoordinate Z W) (cocompact M) atTop := by
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · simp [cocompact_eq_bot]
  have := h.finiteDimensional x₀
  refine tendsto_atTop.2 fun c ↦ ?_
  filter_upwards [(h.isCompact_setOf_liouvilleRadialCoordinate_le hZ c).compl_mem_cocompact]
    with x hx using (not_le.1 hx).le

/-- A completion of a Liouville domain is σ-compact: it is the union of the compact sublevel sets
`{r ≤ n}` of its radial coordinate. -/
theorem sigmaCompactSpace (h : IsLiouvilleCompletion ω α W) : SigmaCompactSpace M := by
  obtain ⟨Z, hZ, -⟩ := h.exists_isCompleteVectorField
  exact ⟨⟨fun n : ℕ ↦ {x | liouvilleRadialCoordinate Z W x ≤ n},
    fun n ↦ h.isCompact_setOf_liouvilleRadialCoordinate_le hZ n,
    iUnion_eq_univ_iff.2 fun x ↦ exists_nat_ge (liouvilleRadialCoordinate Z W x)⟩⟩

/-- For `c > 1`, a Liouville domain lies in the interior of the truncation `{r ≤ c}` of its
completion. -/
theorem subset_interior_setOf_liouvilleRadialCoordinate_le (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {c : ℝ} (hc : 1 < c) :
    W ⊆ interior {x | liouvilleRadialCoordinate Z W x ≤ c} := fun x hx ↦
  interior_maximal (fun _ hy ↦ le_of_lt hy)
    (isOpen_lt (h.continuous_liouvilleRadialCoordinate hZ) continuous_const)
    (by rw [mem_ofPred_eq, (h.liouvilleRadialCoordinate_eq_one_iff hZ).2 hx]; exact hc)

/-- **Linearity at infinity on a completion.** A function is linear at infinity with slope `a`
exactly when it equals `a r + b` on the region `{r ≥ R}` where the radial coordinate is large. -/
theorem isLinearAtInfinity_iff (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    IsLinearAtInfinity Z W F a ↔ ∃ R b : ℝ, ∀ x, R ≤ liouvilleRadialCoordinate Z W x →
      F x = a * liouvilleRadialCoordinate Z W x + b := by
  constructor
  · rintro ⟨K, hK, b, hb⟩
    obtain ⟨R, hR⟩ := hK.bddAbove_image (h.continuous_liouvilleRadialCoordinate hZ).continuousOn
    refine ⟨R + 1, b, fun x hx ↦ hb x fun hxK ↦ ?_⟩
    linarith [hR (mem_image_of_mem _ hxK)]
  · rintro ⟨R, b, hb⟩
    exact ⟨_, h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R, b,
      fun x hx ↦ hb x (not_le.1 hx).le⟩

end IsLiouvilleCompletion

/-- **The slope at infinity is unique.** On a completion of a Liouville domain `W ≠ M`, a function
linear at infinity has only one slope. -/
theorem IsLinearAtInfinity.unique [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] [T2Space M]
    [I.Boundaryless] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
    (hF : IsLinearAtInfinity Z W F a) (hF' : IsLinearAtInfinity Z W F a')
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hW : W ≠ univ) :
    a = a' := by
  obtain ⟨R, b, hb⟩ := (h.isLinearAtInfinity_iff hZ).1 hF
  obtain ⟨R', b', hb'⟩ := (h.isLinearAtInfinity_iff hZ).1 hF'
  -- The radial coordinate takes all values `e^s`, `s ≥ 0`, along the trajectory of a boundary
  -- point, so `F` is `a e^s + b = a' e^s + b'` for all large `s`.
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem W).1 hW
  obtain ⟨y, hy, -⟩ := h.exists_mem_frontier_flowOf_eq hZ fun hx' ↦ hx (interior_subset hx')
  set T := max 0 (max R R')
  have key : ∀ s, T ≤ s → a * Real.exp s + b = a' * Real.exp s + b' := fun s hs ↦ by
    have hr := h.liouvilleRadialCoordinate_flowOf hZ hy ((le_max_left _ _).trans hs)
    have hRs : max R R' ≤ Real.exp s :=
      (le_max_right _ _).trans (hs.trans (by linarith [Real.add_one_le_exp s]))
    rw [← hr, ← hb _ (hr ▸ (le_max_left _ _).trans hRs),
      ← hb' _ (hr ▸ (le_max_right _ _).trans hRs)]
  have hlt : Real.exp T < Real.exp (T + 1) := Real.exp_lt_exp.2 (lt_add_one T)
  have hmul : (a - a') * (Real.exp (T + 1) - Real.exp T) = 0 := by
    linear_combination key (T + 1) (by linarith) - key T le_rfl
  rcases mul_eq_zero.1 hmul with h0 | h0
  · linarith
  · linarith

end TauCeti
