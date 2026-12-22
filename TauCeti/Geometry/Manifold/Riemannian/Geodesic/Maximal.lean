/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import TauCeti.Topology.Order.OpenInterval

/-!
# Maximal intervals of geodesics

For initial data `(p, v)`, this file defines the set of times covered by open intervals carrying
geodesic witnesses with those initial data and proves that it is an open interval in `ℝ`.
The interval, its rescaling law and the all-time witness at zero velocity need a `C²` manifold
with a `C¹` metric. A `C³` manifold with a `C²` metric has a `C¹` spray, giving local existence
at every interior initial state, hence everywhere in a boundaryless model.
For `a ≠ 0` the interval of `a • v` is the preimage of the interval of `v` under `t ↦ a * t`.
This is the domain statement used by the exponential map.

The interval is defined as a union of geodesic witnesses, so the definition itself does not choose
one geodesic on the union.  Its membership characterization is suitable for downstream arguments
that need an actual witness; a chosen maximal curve and finite-endpoint extension are separate
results.

## Main definitions and results

* `TauCeti.Manifold.geodesicInterval` is the maximal interval of geodesic existence.
* `TauCeti.Manifold.exists_geodesicCurveOnFrom_Ioo_of_isInteriorPoint` gives local existence
  at interior initial states.
* `TauCeti.Manifold.exists_geodesicCurveOnFrom_Ioo` gives local geodesic existence on a
  boundaryless manifold.
* `TauCeti.Manifold.isOpen_geodesicInterval` and
  `TauCeti.Manifold.ordConnected_geodesicInterval` give its interval structure.
* `TauCeti.Manifold.mem_geodesicInterval_iff` extracts a geodesic witness from membership.
* `TauCeti.Manifold.IsGeodesicCurveOn.sub_mem_geodesicInterval`: for a geodesic `γ` on an open
  interval and interior parameters `τ`, `t`, the time `t - τ` lies in the maximal interval with
  initial data `(γ τ, γ'(τ))`.
* `TauCeti.Manifold.exists_Ioo_subset_geodesicInterval_of_isLUB` and its `IsGLB` counterpart
  give subintervals around zero that reach a finite endpoint.
* `TauCeti.Manifold.mem_geodesicInterval_smul_iff` is the precise nonzero scalar domain relation.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §2.
* J. Lee, *Introduction to Riemannian Manifolds*, GTM 176, 2018, Ch. 5.
-/

public section

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section

variable [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- At an interior initial state there is a geodesic with the prescribed data on a
neighbourhood of the initial parameter. -/
theorem exists_geodesicCurveOnFrom_of_isInteriorPoint {p : M} {v : TangentSpace I p}
    (hz : I.tangent.IsInteriorPoint (TotalSpace.mk' E p v)) :
    ∃ s ∈ 𝓝 (0 : ℝ), ∃ γ : ℝ → M, IsGeodesicCurveOnFrom I γ s p v := by
  let z₀ : TangentBundle I M := TotalSpace.mk' E p v
  obtain ⟨γ, hγ₀, hγ⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt (I := I.tangent)
      (x₀ := z₀) (t₀ := 0) contMDiff_one_geodesicSpray.contMDiffAt hz
  obtain ⟨s, hs, hγs⟩ := isMIntegralCurveAt_iff.mp hγ
  obtain ⟨u, hu, huopen, hu0⟩ := mem_nhds_iff.mp hs
  have hγu : IsMIntegralCurveOn γ (geodesicSpray I M) u := hγs.mono hu
  let base : ℝ → M := fun t => (γ t).proj
  refine ⟨u, huopen.mem_nhds hu0, base, ?_⟩
  exact hγu.isGeodesicCurveOnFrom_proj huopen.uniqueDiffOn hu0 hγ₀

/-- In a boundaryless model there is a geodesic with any prescribed initial data on a
neighbourhood of the initial parameter. -/
theorem exists_geodesicCurveOnFrom [I.Boundaryless]
    (p : M) (v : TangentSpace I p) :
    ∃ s ∈ 𝓝 (0 : ℝ), ∃ γ : ℝ → M, IsGeodesicCurveOnFrom I γ s p v :=
  exists_geodesicCurveOnFrom_of_isInteriorPoint BoundarylessManifold.isInteriorPoint

/-- At an interior initial state, a neighbourhood of zero contains an interval of geodesic
existence. -/
theorem exists_geodesicCurveOnFrom_Ioo_of_isInteriorPoint {p : M} {v : TangentSpace I p}
    (hz : I.tangent.IsInteriorPoint (TotalSpace.mk' E p v)) :
    ∃ a b : ℝ, a < b ∧ 0 ∈ Ioo a b ∧
      ∃ γ : ℝ → M, IsGeodesicCurveOnFrom I γ (Ioo a b) p v := by
  obtain ⟨s, hs, γ, hγ⟩ := exists_geodesicCurveOnFrom_of_isInteriorPoint hz
  obtain ⟨a, b, h0, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  exact ⟨a, b, h0.1.trans h0.2, h0, γ, hγ.mono (uniqueDiffOn_Ioo _ _) hsub h0⟩

/-- On a boundaryless manifold, a neighbourhood of zero contains an interval of geodesic
existence. -/
theorem exists_geodesicCurveOnFrom_Ioo [I.Boundaryless]
    (p : M) (v : TangentSpace I p) :
    ∃ a b : ℝ, a < b ∧ 0 ∈ Ioo a b ∧
      ∃ γ : ℝ → M, IsGeodesicCurveOnFrom I γ (Ioo a b) p v :=
  exists_geodesicCurveOnFrom_Ioo_of_isInteriorPoint BoundarylessManifold.isInteriorPoint

end

section

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-! ### The maximal interval -/

variable (I M) in
/-- The union of times covered by open-interval geodesic witnesses with initial data `(p, v)`. -/
def geodesicInterval (p : M) (v : TangentSpace I p) : Set ℝ :=
  {t | ∃ γ a b, IsGeodesicCurveOnFrom I γ (Ioo a b) p v ∧ t ∈ Ioo a b}

/-- Membership in `geodesicInterval` is witnessed by a geodesic on an open interval containing the
given time. -/
theorem mem_geodesicInterval_iff {p : M} {v : TangentSpace I p} {t : ℝ} :
    t ∈ geodesicInterval I M p v ↔
      ∃ γ a b, IsGeodesicCurveOnFrom I γ (Ioo a b) p v ∧ t ∈ Ioo a b := by
  rfl

/-- Every geodesic witness with initial data `(p, v)` is defined inside
`geodesicInterval I M p v`. -/
theorem IsGeodesicCurveOnFrom.subset_geodesicInterval
    {p : M} {v : TangentSpace I p} {γ : ℝ → M} {a b : ℝ}
    (h : IsGeodesicCurveOnFrom I γ (Ioo a b) p v) :
    Ioo a b ⊆ geodesicInterval I M p v := by
  intro t ht
  exact ⟨γ, a, b, h, ht⟩

/-- For a geodesic `γ` on an open interval `(a, b)` and `τ, t ∈ (a, b)`, the time `t - τ` lies in
the maximal interval of the geodesic with initial data `(γ τ, γ'(τ))`. -/
theorem IsGeodesicCurveOn.sub_mem_geodesicInterval {γ : ℝ → M} {a b τ t : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Ioo a b)) (hτ : τ ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    t - τ ∈ geodesicInterval I M (γ τ) (curveVelocity I γ τ) :=
  (hγ.isGeodesicCurveOnFrom_comp_add_const hτ).subset_geodesicInterval
    ⟨sub_lt_sub_right ht.1 τ, sub_lt_sub_right ht.2 τ⟩

/-- The maximal geodesic interval is open. -/
theorem isOpen_geodesicInterval {p : M} {v : TangentSpace I p} :
    IsOpen (geodesicInterval I M p v) := by
  rw [isOpen_iff_forall_mem_open]
  rintro t ⟨γ, a, b, hγ, ht⟩
  exact ⟨Ioo a b, hγ.subset_geodesicInterval, isOpen_Ioo, ht⟩

/-- The maximal geodesic interval is order-connected, hence an interval in `ℝ`. -/
theorem ordConnected_geodesicInterval {p : M} {v : TangentSpace I p} :
    (geodesicInterval I M p v).OrdConnected := by
  refine ⟨fun p hp q hq t ht ↦ ?_⟩
  rcases le_or_gt 0 t with h | h
  · obtain ⟨γ, a, b, hγ, hq'⟩ := hq
    exact hγ.subset_geodesicInterval ⟨hγ.zero_mem.1.trans_le h, ht.2.trans_lt hq'.2⟩
  · obtain ⟨γ, a, b, hγ, hp'⟩ := hp
    exact hγ.subset_geodesicInterval ⟨hp'.1.trans_le ht.1, h.trans hγ.zero_mem.2⟩

/-- The maximal geodesic interval is preconnected. -/
theorem isPreconnected_geodesicInterval {p : M} {v : TangentSpace I p} :
    IsPreconnected (geodesicInterval I M p v) :=
  ordConnected_geodesicInterval.isPreconnected

/-- A nonempty maximal geodesic interval contains the initial parameter: any geodesic witness is
defined on an open interval around `0`. This also applies on a manifold with boundary. -/
theorem zero_mem_geodesicInterval_of_mem {p : M} {v : TangentSpace I p} {t : ℝ}
    (h : t ∈ geodesicInterval I M p v) : (0 : ℝ) ∈ geodesicInterval I M p v := by
  obtain ⟨γ, a, b, hγ, -⟩ := mem_geodesicInterval_iff.1 h
  exact hγ.subset_geodesicInterval hγ.zero_mem

/-- The maximal geodesic interval contains an open interval with the same right endpoint and a
negative left endpoint. In particular a finite least upper bound of the interval is positive. -/
theorem exists_Ioo_subset_geodesicInterval_of_isLUB {p : M} {v : TangentSpace I p} {b : ℝ}
    (hb : IsLUB (geodesicInterval I M p v) b) :
    ∃ a < (0 : ℝ), 0 < b ∧ Ioo a b ⊆ geodesicInterval I M p v :=
  ordConnected_geodesicInterval.exists_Ioo_subset_of_isLUB
    (isOpen_geodesicInterval.mem_nhds (zero_mem_geodesicInterval_of_mem hb.nonempty.choose_spec))
    hb

/-- The maximal geodesic interval contains an open interval with the same left endpoint and a
positive right endpoint. In particular a finite greatest lower bound of the interval is
negative. -/
theorem exists_Ioo_subset_geodesicInterval_of_isGLB {p : M} {v : TangentSpace I p} {a : ℝ}
    (ha : IsGLB (geodesicInterval I M p v) a) :
    ∃ b > (0 : ℝ), a < 0 ∧ Ioo a b ⊆ geodesicInterval I M p v :=
  ordConnected_geodesicInterval.exists_Ioo_subset_of_isGLB
    (isOpen_geodesicInterval.mem_nhds (zero_mem_geodesicInterval_of_mem ha.nonempty.choose_spec))
    ha

/-- The zero-velocity geodesic exists for all time. -/
@[simp] theorem geodesicInterval_zero {p : M} :
    geodesicInterval I M p (0 : TangentSpace I p) = univ := by
  apply eq_univ_of_forall
  intro t
  have h : 0 < |t| + 1 := by positivity
  exact ⟨fun _ : ℝ ↦ p, -(|t| + 1), |t| + 1,
    ⟨isGeodesicCurveOn_const (uniqueDiffOn_Ioo _ _) p, ⟨neg_lt_zero.mpr h, h⟩, by simp⟩,
    abs_lt.mp (lt_add_one |t|)⟩

/-- Nonzero rescaling of the initial velocity rescales the maximal interval by the inverse. -/
@[simp] theorem mem_geodesicInterval_smul_iff
    {p : M} {v : TangentSpace I p} {a t : ℝ} (ha : a ≠ 0) :
    t ∈ geodesicInterval I M p (a • v) ↔ a * t ∈ geodesicInterval I M p v := by
  constructor
  · rintro ⟨γ, b, c, hγ, ht⟩
    obtain ⟨d, e, hpre, hδ⟩ := hγ.exists_comp_mul_left_Ioo (inv_ne_zero ha)
    rw [inv_smul_smul₀ ha] at hδ
    apply hδ.subset_geodesicInterval
    rw [← hpre]
    simpa only [mem_preimage, inv_mul_cancel_left₀ ha] using ht
  · rintro ⟨γ, b, c, hγ, ht⟩
    obtain ⟨d, e, hpre, hδ⟩ := hγ.exists_comp_mul_left_Ioo ha
    apply hδ.subset_geodesicInterval
    rwa [← hpre]

end

variable [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- At an interior initial state, the initial parameter belongs to the maximal geodesic interval. -/
theorem zero_mem_geodesicInterval_of_isInteriorPoint {p : M} {v : TangentSpace I p}
    (hz : I.tangent.IsInteriorPoint (TotalSpace.mk' E p v)) :
    (0 : ℝ) ∈ geodesicInterval I M p v := by
  obtain ⟨a, b, _, h0, γ, hγ⟩ :=
    exists_geodesicCurveOnFrom_Ioo_of_isInteriorPoint hz
  exact ⟨γ, a, b, hγ, h0⟩

/-- On a boundaryless manifold, the initial parameter belongs to the maximal geodesic interval. -/
@[simp] theorem zero_mem_geodesicInterval [I.Boundaryless] {p : M} {v : TangentSpace I p} :
    (0 : ℝ) ∈ geodesicInterval I M p v :=
  zero_mem_geodesicInterval_of_isInteriorPoint BoundarylessManifold.isInteriorPoint

end TauCeti.Manifold

end
