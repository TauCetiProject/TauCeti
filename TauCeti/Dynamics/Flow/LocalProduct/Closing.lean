/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ClosedOrbit
public import TauCeti.Dynamics.Flow.LocalProduct
public import TauCeti.Dynamics.Flow.Transitive
import TauCeti.Dynamics.Flow.LocalProduct.Expansive
import TauCeti.Dynamics.Flow.LocalProduct.Shadowing
import TauCeti.Order.SuccPred.IntervalSucc

/-!
# Closing for flows with hyperbolic local product structure

For a flow on a compact metric space with hyperbolic local product structure, an orbit that comes
back near its starting point after a long time `T` is followed by a periodic orbit of period close
to `T` (`TauCeti.HasFlowHyperbolicLocalProductStructure.exists_mem_periods_forall_dist_apply_le`).
Hence the closure of the set of points with a positive period consists of the points all of whose
neighbourhoods return to themselves after arbitrarily long times
(`TauCeti.HasFlowHyperbolicLocalProductStructure.mem_closure_setOf_exists_pos_mem_periods_iff`).
If the flow is topologically transitive in forward time, its periodic orbits are dense
(`TauCeti.HasFlowHyperbolicLocalProductStructure.dense_setOf_exists_pos_mem_periods`).

The returning orbit segment, repeated in both directions of time, is a pseudo-orbit. A point `z`
that shadows it and its translate by the first start time shadow the same pseudo-orbit, with a
time lag that has a small jump at each junction. By expansivity the translate is `z` moved by a
short time, so `z` is periodic.

## References

* A. Katok and B. Hasselblatt, *Introduction to the modern theory of dynamical systems*,
  Cambridge University Press (1995), Section 18.1.
-/

public section

open Filter Order Set
open scoped Topology

namespace TauCeti

/-- A two-sided sequence of times whose steps are bounded below by `c > 0` cuts the line into the
intervals `[s j, s (j + 1))`. -/
private theorem exists_le_lt_of_add_le {s : ℤ → ℝ} {c : ℝ} (hc : 0 < c)
    (hs : ∀ j, s j + c ≤ s (j + 1)) (t : ℝ) : ∃ j, s j ≤ t ∧ t < s (j + 1) := by
  -- `s j - j * c` is monotone, so `s` is at least linear in both directions
  have hlin : Monotone fun j : ℤ ↦ s j - j * c := monotone_int_of_le_succ fun j ↦ by
    push_cast
    linarith [hs j]
  have hmono : Monotone s := monotone_int_of_le_succ fun j ↦ by linarith [hs j]
  have hcover := hmono.iUnion_Ico_map_succ_eq_univ
    (not_bddBelow_iff.2 fun b ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt ((s 0 - b) / c)
      have h₁ := hlin (show -(n : ℤ) ≤ 0 by omega)
      push_cast at h₁
      exact ⟨_, mem_range_self (-(n : ℤ)), by linarith [(div_lt_iff₀ hc).1 hn]⟩)
    (not_bddAbove_iff.2 fun b ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - s 0) / c)
      have h₁ := hlin (show (0 : ℤ) ≤ n by omega)
      push_cast at h₁
      exact ⟨_, mem_range_self (n : ℤ), by linarith [(div_lt_iff₀ hc).1 hn]⟩)
  simpa only [mem_iUnion, mem_Ico, succ_eq_add_one] using hcover.ge (mem_univ t)

namespace HasFlowHyperbolicLocalProductStructure

open Flow

variable {X : Type*} [MetricSpace X] {g : Flow ℝ X}

/-- Two passages of the orbit of `z`, from the times `s j` and `s (j + 1)` on, both follow the
orbit segment `(y, T)` up to `β`; so they stay close to each other up to the time `T + β`, at the
cost of the displacement `η` of the flow over times up to `β`. -/
private theorem dist_apply_apply_le {β η T a b : ℝ} {y z : X}
    (hη : ∀ u : ℝ, |u| ≤ β → ∀ p, dist (g u p) p ≤ η) (hT : 0 ≤ T)
    (ha : ∀ t ∈ Icc 0 T, dist (g (a + t) z) (g t y) ≤ β)
    (hb : ∀ t ∈ Icc 0 T, dist (g (b + t) z) (g t y) ≤ β) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ : ρ ≤ T + β) : dist (g (a + ρ) z) (g (b + ρ) z) ≤ 2 * β + 2 * η := by
  have hβ : 0 ≤ β := dist_nonneg.trans (ha 0 ⟨le_rfl, hT⟩)
  have hη₀ : 0 ≤ η := dist_nonneg.trans (hη 0 (by rwa [abs_zero]) z)
  rcases le_total ρ T with hρT | hρT
  · linarith [ha ρ ⟨hρ₀, hρT⟩, hb ρ ⟨hρ₀, hρT⟩,
      dist_triangle_right (g (a + ρ) z) (g (b + ρ) z) (g ρ y)]
  · have hsmall : |ρ - T| ≤ β := by
      rw [abs_of_nonneg (sub_nonneg.2 hρT)]
      linarith
    have hback (c : ℝ) : g (c + ρ) z = g (ρ - T) (g (c + T) z) := by
      rw [← g.map_add]
      congr 1
      ring
    rw [hback a, hback b]
    linarith [dist_triangle4 (g (ρ - T) (g (a + T) z)) (g (a + T) z) (g (b + T) z)
      (g (ρ - T) (g (b + T) z)), hη _ hsmall (g (a + T) z), hη _ hsmall (g (b + T) z),
      dist_comm (g (b + T) z) (g (ρ - T) (g (b + T) z)), ha T ⟨hT, le_rfl⟩, hb T ⟨hT, le_rfl⟩,
      dist_triangle_right (g (a + T) z) (g (b + T) z) (g T y)]

/-- If the orbit of `z` follows the orbit segment `(y, T)` from each of the times `s j` on, where
the steps `s (j + 1) - s j` are `T` up to a small error `β`, then the translate `g (s 1) z` is `z`
moved by a short time. -/
private theorem exists_apply_eq_of_forall_shadow [CompactSpace X]
    (h : HasFlowHyperbolicLocalProductStructure g) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ > (0 : ℝ), ∀ β ∈ Ioc 0 β₀, ∀ (y z : X) (T : ℝ) (s : ℤ → ℝ), β < T → s 0 = 0 →
      (∀ j, |s (j + 1) - (s j + T)| ≤ β) →
      (∀ j, ∀ t ∈ Icc 0 T, dist (g (s j + t) z) (g t y) ≤ β) →
        ∃ u : ℝ, |u| < ε ∧ g (s 1) z = g u z := by
  obtain ⟨α, hα, hexp⟩ := h.exists_apply_eq_of_forall_dist_lt hε
  obtain ⟨τ, hτ, hdisp⟩ := g.exists_pos_forall_abs_le_dist_apply_le (η := α / 6) (by positivity)
  refine ⟨min τ (α / 6), by positivity, fun β ⟨hβ, hβle⟩ y z T s hT hs₀ hstep hclose ↦ ?_⟩
  obtain ⟨hβτ, hβα⟩ := le_min_iff.1 hβle
  have hinc (j : ℤ) : s j + (T - β) ≤ s (j + 1) := by linarith [(abs_le.1 (hstep j)).1]
  have hmono : StrictMono s := strictMono_int_of_lt_succ fun j ↦ by linarith [hinc j]
  -- the index `J t` of the passage at time `t`
  choose J hJ hJ' using exists_le_lt_of_add_le (sub_pos.2 hT) hinc
  have hJeq {t : ℝ} {j : ℤ} (h₁ : s j ≤ t) (h₂ : t < s (j + 1)) : J t = j := by
    have h₃ := hmono.lt_iff_lt.1 ((hJ t).trans_lt h₂)
    have h₄ := hmono.lt_iff_lt.1 (h₁.trans_lt (hJ' t))
    omega
  refine hexp z (g (s 1) z) (fun t ↦ s (J t + 1) - s (J t) - s 1) ?_ (fun t ↦ ?_) fun t ↦ ?_
  · have : J 0 = 0 := hJeq hs₀.le (by linarith [hinc 0])
    simp [this, hs₀]
  · -- near `t` the index changes by at most one
    have hmem : Ioo (s (J t - 1)) (s (J t + 1)) ∈ 𝓝 t :=
      Ioo_mem_nhds ((hmono (by omega)).trans_le (hJ t)) (hJ' t)
    filter_upwards [hmem] with t' ht'
    have h₁ := hmono.lt_iff_lt.1 (ht'.1.trans (hJ' t'))
    have h₂ := hmono.lt_iff_lt.1 ((hJ t').trans_lt ht'.2)
    obtain h₃ | h₃ : J t' = J t ∨ J t' = J t - 1 := by omega
    · simp [h₃, hα.le]
    · have h₄ := abs_le.1 (hstep (J t - 1))
      have h₅ := abs_le.1 (hstep (J t))
      rw [sub_add_cancel] at h₄
      rw [h₃, sub_add_cancel]
      exact abs_le.2 ⟨by linarith [h₄.1, h₅.2], by linarith [h₄.2, h₅.1]⟩
  · have h₁ := dist_apply_apply_le (fun u hu ↦ hdisp u (hu.trans hβτ)) (hβ.le.trans hT.le)
      (hclose (J t)) (hclose (J t + 1)) (sub_nonneg.2 (hJ t))
      (by linarith [(abs_le.1 (hstep (J t))).2, hJ' t])
    rw [add_sub_cancel] at h₁
    rw [← g.map_add, show t + (s (J t + 1) - s (J t) - s 1) + s 1 = s (J t + 1) + (t - s (J t)) by
      ring]
    linarith

/-- **Closing lemma** for flows. Let `g` be a flow on a compact metric space with hyperbolic local
product structure. For every `ε > 0` there are `η > 0` and `R > 0` such that every `y` with
`dist (g T y) y < η` for some `T ≥ R` has a point `z` with a period `T'` that is `ε`-close to `T`,
whose orbit is `ε`-close to that of `y` at all times in `[0, T]`. -/
theorem exists_mem_periods_forall_dist_apply_le [CompactSpace X]
    (h : HasFlowHyperbolicLocalProductStructure g) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ (y : X) (T : ℝ), R ≤ T → dist (g T y) y < η →
      ∃ (z : X) (T' : ℝ), T' ∈ g.periods z ∧ |T' - T| ≤ ε ∧
        ∀ t ∈ Icc 0 T, dist (g t z) (g t y) ≤ ε := by
  obtain ⟨β₀, hβ₀, hclosed⟩ := h.exists_apply_eq_of_forall_shadow (half_pos hε)
  set β := min β₀ (ε / 2)
  have hβ : 0 < β := by positivity
  have hβε : β ≤ ε / 2 := min_le_right _ _
  obtain ⟨α, hα, R, hR, hshadow⟩ := h.exists_forall_int_dist_apply_le hβ
  refine ⟨α, hα, R + β, add_pos hR hβ, fun y T hT hy ↦ ?_⟩
  obtain ⟨z, s, hs₀, hstep, hclose⟩ := hshadow (fun _ ↦ y) (fun _ ↦ T) (fun _ ↦ by linarith)
    fun _ ↦ hy
  obtain ⟨u, hu, hzu⟩ := hclosed β ⟨hβ, min_le_left _ _⟩ y z T s (by linarith) hs₀ hstep hclose
  refine ⟨z, s 1 - u, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [mem_periods, sub_eq_neg_add, g.map_add, hzu, g.map_neg_apply_map]
  · have h₁ := hstep 0
    rw [hs₀, zero_add, zero_add] at h₁
    calc |s 1 - u - T| = |(s 1 - T) + -u| := by congr 1; ring
      _ ≤ |s 1 - T| + |u| := by simpa using abs_add_le (s 1 - T) (-u)
      _ ≤ ε := by linarith
  · have h₁ := hclose 0 t ht
    rw [hs₀, zero_add] at h₁
    linarith

/-- For a flow on a compact metric space with hyperbolic local product structure, a point is a limit
of points with a positive period exactly when each of its neighbourhoods `U` meets its images
`g T '' U` at arbitrarily large times `T`. -/
theorem mem_closure_setOf_exists_pos_mem_periods_iff [CompactSpace X]
    (h : HasFlowHyperbolicLocalProductStructure g) {x : X} :
    x ∈ closure {z | ∃ T > (0 : ℝ), T ∈ g.periods z} ↔
      ∀ U ∈ 𝓝 x, ∀ R : ℝ, ∃ T ≥ R, (g T '' U ∩ U).Nonempty := by
  refine ⟨fun hx U hU R ↦ ?_, fun hx ↦ Metric.mem_closure_iff.2 fun r hr ↦ ?_⟩
  · -- a periodic point of `U` returns to `U` at all multiples of its period
    obtain ⟨z, hzU, T, hT, hz⟩ := mem_closure_iff_nhds.1 hx U hU
    obtain ⟨n, hn⟩ := Archimedean.arch R hT
    exact ⟨n • T, hn, z, ⟨z, hzU, (mem_periods g).1 (nsmul_mem hz n)⟩, hzU⟩
  · obtain ⟨η, hη, R, -, hclose⟩ :=
      h.exists_mem_periods_forall_dist_apply_le (show 0 < min (r / 3) 1 by positivity)
    -- a point `y` near `x` that returns near `x` after a long time
    obtain ⟨T, hT, _, ⟨y, hy, rfl⟩, hTy⟩ := hx _
      (Metric.ball_mem_nhds x (show 0 < min (r / 3) (η / 2) by positivity)) (max R 2)
    rw [Metric.mem_ball, lt_min_iff] at hy hTy
    rw [ge_iff_le, max_le_iff] at hT
    obtain ⟨z, T', hT', hTT', hz⟩ := hclose y T hT.1
      (by linarith [dist_triangle_right (g T y) y x])
    refine ⟨z, ⟨T', ?_, hT'⟩, ?_⟩
    · linarith [(abs_le.1 (hTT'.trans (min_le_right _ _))).1]
    · have h₀ := (hz 0 ⟨le_rfl, by linarith⟩).trans (min_le_left _ _)
      rw [g.map_zero_apply, g.map_zero_apply] at h₀
      linarith [dist_triangle_right x z y, dist_comm x y]

/-- **Density of periodic orbits.** For a flow on a compact metric space with hyperbolic local
product structure which is topologically transitive in forward time, the points with a positive
period are dense. -/
theorem dense_setOf_exists_pos_mem_periods [CompactSpace X]
    (h : HasFlowHyperbolicLocalProductStructure g)
    (htr : g.restrictNonneg.IsTopologicallyTransitive) :
    Dense {z | ∃ T > (0 : ℝ), T ∈ g.periods z} := fun x ↦
  h.mem_closure_setOf_exists_pos_mem_periods_iff.2 fun U hU R ↦ by
    have hne : (interior U).Nonempty := ⟨x, mem_interior_iff_mem_nhds.2 hU⟩
    obtain ⟨T, hT, hTU⟩ :=
      exists_ge_and_image_inter_nonempty_of_isTopologicallyTransitive_restrictNonneg htr R
        isOpen_interior hne isOpen_interior hne
    exact ⟨T, hT, hTU.mono (inter_subset_inter (image_mono interior_subset) interior_subset)⟩

end HasFlowHyperbolicLocalProductStructure

end TauCeti
