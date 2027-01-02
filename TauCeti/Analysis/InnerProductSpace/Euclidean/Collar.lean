/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Box
import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz

/-!
# Collapsing collars of a Euclidean box

A sequence of uniformly Lipschitz maps into the closed box agrees locally with the identity
eventually at each interior point. Near each point outside the open box, each map takes
values in a single face. Consequently the pullback of a differential form with vanishing
tangential restriction to the faces has support away from the boundary.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.PDE

-- On a side [a,b], interpolate with slope two between each constant part and the identity.
private noncomputable def sideCollar (a b r t : ℝ) : ℝ :=
  max a (min b (min (t + t - (a + r)) (max t (t + t - (b - r)))))

private theorem lipschitzWith_sideCollar (a b r : ℝ) :
    LipschitzWith 2 (sideCollar a b r) := by
  have h (c : ℝ) : LipschitzWith 2 (fun t : ℝ ↦ t + t - c) := by
    simpa [one_add_one_eq_two] using
      (LipschitzWith.id.add LipschitzWith.id).sub (LipschitzWith.const (X := ℝ) c)
  have hi : LipschitzWith 2 (id : ℝ → ℝ) := LipschitzWith.id.weaken (by norm_num)
  unfold sideCollar
  simpa only [max_self, id_eq] using
    (((h (a + r)).min (hi.max (h (b - r)))).const_min b).const_max a

private theorem sideCollar_eq_self {a b r t : ℝ} (hr : 0 ≤ r)
    (ha : a + r ≤ t) (hb : t ≤ b - r) : sideCollar a b r t = t := by
  unfold sideCollar
  rw [max_eq_left (by linarith : t + t - (b - r) ≤ t),
    min_eq_right (by linarith : t ≤ t + t - (a + r)),
    min_eq_right (by linarith), max_eq_right (by linarith)]

private theorem sideCollar_eventuallyEq {a b r t : ℝ} (hr : 0 < r) (hab : a + r ≤ b - r)
    (ht : t ∉ Ioo a b) :
    ∃ c, (c = a ∨ c = b) ∧ sideCollar a b r =ᶠ[𝓝 t] fun _ ↦ c := by
  rcases le_or_gt t a with h | h
  · refine ⟨a, Or.inl rfl, ?_⟩
    filter_upwards [gt_mem_nhds (show t < a + r / 2 by linarith)] with x hx
    exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
  · have hb : b ≤ t := le_of_not_gt fun h' ↦ ht ⟨h, h'⟩
    refine ⟨b, Or.inr rfl, ?_⟩
    filter_upwards [lt_mem_nhds (show b - r / 2 < t by linarith)] with x hx
    unfold sideCollar
    rw [min_eq_left (le_min (by linarith : b ≤ x + x - (a + r))
      (le_max_of_le_right (by linarith))), max_eq_right (by linarith)]

/-- Collapse shrinking collars onto the faces of a box. Each point outside the open box
has a neighbourhood mapped into one face, including points on edges and corners. At each
interior point the maps eventually agree with the identity on a neighbourhood. -/
theorem exists_lipschitzWith_boxDomain_collar {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : a ≤ b) :
    ∃ g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      (∀ n, LipschitzWith 2 (g n)) ∧
      (∀ n x i, g n x i ∈ Icc (a i) (b i)) ∧
      (∀ n x, x ∉ boxDomain a b → ∃ i c, (c = a i ∨ c = b i) ∧
        (fun y ↦ g n y i) =ᶠ[𝓝 x] fun _ ↦ c) ∧
      ∀ x ∈ boxDomain a b, ∀ᶠ n in atTop, g n =ᶠ[𝓝 x] id := by
  let r (n : ℕ) (i : ι) := (b i - a i) / 2 * (1 / ((n : ℝ) + 1))
  have hr (n i) : 0 ≤ r n i := by
    have := sub_nonneg.mpr (hab i)
    unfold r
    positivity
  let f (n : ℕ) (i : ι) := sideCollar (a i) (b i) (r n i)
  refine ⟨fun n ↦ WithLp.map 2 (Pi.map (f n)), fun n ↦ ?_, fun n x i ↦ ?_, fun n x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · exact LipschitzWith.withLpPiMap fun i ↦ lipschitzWith_sideCollar _ _ _
  · exact ⟨le_max_left _ _, max_le (hab i) (min_le_left _ _)⟩
  · rw [mem_boxDomain, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    rcases (hab i).eq_or_lt with h | h
    · refine ⟨i, a i, Or.inl rfl, .of_forall fun _ ↦ ?_⟩
      exact max_eq_left ((min_le_left _ _).trans h.ge)
    have hpos : 0 < r n i := by
      have := sub_pos.mpr h
      unfold r
      positivity
    have hle : r n i ≤ (b i - a i) / 2 :=
      mul_le_of_le_one_right (by linarith) ((div_le_one (by positivity)).mpr (by simp))
    obtain ⟨c, hc, he⟩ := sideCollar_eventuallyEq hpos (by linarith) hi
    exact ⟨i, c, hc, he.comp_tendsto (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).continuousAt⟩
  · have ht (i : ι) : Tendsto (fun n ↦ r n i) atTop (𝓝 0) := by
      simpa [r] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((b i - a i) / 2)
    have he (i : ι) : ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 x,
        sideCollar (a i) (b i) (r n i) (y i) = y i := by
      obtain ⟨ha, hb⟩ := mem_boxDomain.mp hx i
      filter_upwards [(ht i).eventually (gt_mem_nhds (sub_pos.mpr ha)),
        (ht i).eventually (gt_mem_nhds (sub_pos.mpr hb))] with n hn hn'
      have h := (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).tendsto x
      filter_upwards [h.eventually (lt_mem_nhds (show a i + r n i < x i by linarith)),
        h.eventually (gt_mem_nhds (show x i < b i - r n i by linarith))] with y hy hy'
      exact sideCollar_eq_self (hr n i) hy.le hy'.le
    filter_upwards [eventually_all.mpr he] with n hn
    filter_upwards [eventually_all.mpr hn] with y hy
    exact PiLp.ext hy

end TauCeti.PDE
