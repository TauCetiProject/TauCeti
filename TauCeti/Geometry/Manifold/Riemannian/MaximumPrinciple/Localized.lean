/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# Localized quadratic heat inequalities

The product of a quadratic heat subsolution and a spatial cutoff can be bounded at a
maximum using smooth lower supports for the cutoff. The estimate applies to a family of
Riemannian metrics on a compact spatial region and controls the time-weighted product.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorems 3.27–3.29.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

private theorem cutoff_heat_velocity_lt {κ c d L G Θ τ e q ed qd de dq cross normSq : ℝ}
    (hκ : 0 ≤ κ) (hc : 0 < c) (hd : 0 ≤ d) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hτ : 0 < τ) (hτΘ : τ ≤ Θ) (he : 0 < e) (he1 : e ≤ 1) (hq : 0 ≤ q)
    (hheat : qd - κ * dq ≤ -c * q ^ 2 + d) (hcutoff : ed - κ * de ≤ L)
    (hgrad : κ * normSq ≤ G * e) (hbalance : e * cross + q * normSq = 0)
    (hmax : e * dq + 2 * cross + q * de ≤ 0)
    (hlarge : 1 + (1 + Θ * (L + 2 * G) + d * Θ ^ 2) / c < τ * e * q) :
    e * q + τ * (ed * q + e * qd) < 0 := by
  let W := τ * e * q
  have hΘ : 0 ≤ Θ := hτ.le.trans hτΘ
  have hW : 1 < W := (le_add_of_nonneg_right (by positivity)).trans_lt hlarge
  have hW0 : 0 ≤ W := by linarith
  have hlarge' : 1 + Θ * (L + 2 * G) + d * Θ ^ 2 < c * W := by
    rw [mul_comm c W, ← div_lt_iff₀ hc]
    exact (lt_add_of_pos_left _ zero_lt_one).trans hlarge
  have hdΘ : 0 ≤ d * Θ ^ 2 := by positivity
  have hneg : W - c * W ^ 2 + d * Θ ^ 2 + Θ * (L + 2 * G) * W < 0 := by
    nlinarith only [mul_lt_mul_of_pos_right hlarge' (lt_trans zero_lt_one hW),
      mul_le_mul_of_nonneg_left hW.le hdΘ]
  have hheat' := mul_le_mul_of_nonneg_left hheat (sq_nonneg (τ * e))
  have hcutoff' := mul_le_mul_of_nonneg_left hcutoff (by positivity : 0 ≤ τ ^ 2 * e * q)
  have hgrad' := mul_le_mul_of_nonneg_left hgrad (by positivity : 0 ≤ 2 * τ ^ 2 * q)
  have hmax' := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ κ * τ ^ 2 * e) hmax
  have hd' : d * (τ * e) ^ 2 ≤ d * Θ ^ 2 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((mul_le_of_le_one_right hτ.le he1).trans hτΘ) 2) hd
  have hw' : e * W ≤ W := mul_le_of_le_one_left hW0 he1
  have hcutoff'' : τ * (L + 2 * G) * W ≤ Θ * (L + 2 * G) * W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτΘ (by positivity)) hW0
  have hidentity : τ * e * (e * q + τ * (ed * q + e * qd)) = e * W +
      (τ * e) ^ 2 * (qd - κ * dq) + τ ^ 2 * e * q * (ed - κ * de) +
      2 * τ ^ 2 * q * (κ * normSq) + κ * τ ^ 2 * e * (e * dq + 2 * cross + q * de) := by
    dsimp [W]
    linear_combination -2 * κ * τ ^ 2 * hbalance
  have hle : τ * e * (e * q + τ * (ed * q + e * qd)) ≤
      W - c * W ^ 2 + d * Θ ^ 2 + Θ * (L + 2 * G) * W := by
    rw [hidentity]
    dsimp only [W] at *
    linarith only [hheat', hcutoff', hgrad', hmax', hd', hw', hcutoff'']
  exact neg_of_mul_neg_right (hle.trans_lt hneg) (by positivity)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

variable (I) in
/-- A single barrier `e` touches the cutoff `η` from below on the spatial and backward-time
slices through `(t, x)`. With diffusion coefficient `κ` and backward derivative `ed`, it
satisfies `κ ‖∇e‖² ≤ G * η t x` and the one-sided heat bound `ed - κ Δe ≤ L` there. -/
structure HasParabolicLowerBarrierAt
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (η : ℝ → M → ℝ) (κ L G t : ℝ) (x : M) : Prop where
  /-- A barrier touching the cutoff from below on both slices, with the required operator bounds. -/
  exists_barrier :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
    ∃ (e : ℝ → M → ℝ) (ed : ℝ),
      ContMDiffAt I 𝓘(ℝ) 2 (e t) x ∧ e t x = η t x ∧
      (∀ᶠ y in 𝓝 x, e t y ≤ η t y) ∧ (∀ᶠ s in 𝓝[≤] t, e s x ≤ η s x) ∧
      HasDerivWithinAt (fun s ↦ e s x) ed (Iic t) t ∧
      κ * ‖mgradient I (e t) x‖ ^ 2 ≤ G * η t x ∧
      ed - κ * laplaceBeltrami I (e t) x ≤ L

/-- A nonnegative quadratic heat subsolution has a bounded time-weighted cutoff product on a
compact slab. The cutoff needs lower barriers along the spatial and backward-time slices.
The weight `a + t` allows a prescribed nonnegative offset at the initial time. -/
theorem add_time_mul_cutoff_mul_le_of_quadratic_heat [I.Boundaryless]
    {C : Set M} (hC : IsCompact C) {T κ c d L G a B : ℝ}
    (hκ : 0 ≤ κ) (hc : 0 < c) (hd : 0 ≤ d) (hL : 0 ≤ L) (hG : 0 ≤ G) (ha : 0 ≤ a)
    (hB : 1 + (1 + (a + T) * (L + 2 * G) + d * (a + T) ^ 2) / c ≤ B)
    {Q η : ℝ → M → ℝ}
    (hQ : ContinuousOn (Function.uncurry Q) (Icc 0 T ×ˢ C))
    (hη : ContinuousOn (Function.uncurry η) (Icc 0 T ×ˢ C))
    (hQ0 : ∀ t ∈ Icc 0 T, ∀ x ∈ C, 0 ≤ Q t x)
    (hη01 : ∀ t ∈ Icc 0 T, ∀ x ∈ C, η t x ∈ Icc (0 : ℝ) 1)
    (hside : ∀ t ∈ Icc 0 T, ∀ x ∈ C \ interior C, η t x = 0)
    (hinit : ∀ x ∈ C, a * η 0 x * Q 0 x ≤ B)
    (hheat : ∀ t ∈ Ioo 0 T, ∀ x ∈ interior C, 0 < Q t x →
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ContMDiffAt I 𝓘(ℝ) 2 (Q t) x ∧ ∃ qd : ℝ,
        HasDerivWithinAt (fun s ↦ Q s x) qd (Iic t) t ∧
        qd - κ * laplaceBeltrami I (Q t) x ≤ -c * Q t x ^ 2 + d)
    (hcutoff : ∀ t ∈ Ioo 0 T, ∀ x ∈ interior C, 0 < η t x →
      HasParabolicLowerBarrierAt I g η κ L G t x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ C, (a + t) * η t x * Q t x ≤ B := by
  by_cases hT : 0 ≤ T
  swap
  · intro t ht
    exact (hT (ht.1.trans ht.2)).elim
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ 1 +
    (1 + (a + T) * (L + 2 * G) + d * (a + T) ^ 2) / c).trans hB
  let u : ℝ → M → ℝ := fun t x ↦ (a + t) * η t x * Q t x
  have hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ C) :=
    (((continuous_const.add continuous_fst).continuousOn.mul hη).mul hQ)
  apply le_of_hasDerivWithinAt_lower_contact_le_parabolicBoundary hC hu
    (by simpa only [u, add_zero] using hinit)
  · intro t ht x hx
    simpa only [u, hside t ht x hx, mul_zero, zero_mul] using hB0
  intro t ht x hx hmax hlarge
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  have hτ : 0 < a + t := add_pos_of_nonneg_of_pos ha ht.1
  have he01 := hη01 t ht' x (interior_subset hx)
  have heu : 0 < η t x := by
    by_contra! h
    simp only [u, le_antisymm h he01.1, mul_zero, zero_mul, not_lt_of_ge hB0] at hlarge
  have hqu : 0 < Q t x := pos_of_mul_pos_right (hB0.trans_lt hlarge) (by positivity)
  obtain ⟨e, ed, he, heq, hesp, het, hed, hegrad, heheat⟩ :=
    (hcutoff t ht x hx heu).exists_barrier
  obtain ⟨hq, qd, hqd, hqheat⟩ := hheat t ht x hx hqu
  have hsmax : IsLocalMax (e t * Q t) x := by
    filter_upwards [hesp, hmax, isOpen_interior.mem_nhds hx] with y hey hymax hy
    have hηQ : η t y * Q t y ≤ η t x * Q t x :=
      le_of_mul_le_mul_left (by simpa only [u, mul_assoc] using hymax) hτ
    refine (mul_le_mul_of_nonneg_right hey (hQ0 t ht' y (interior_subset hy))).trans ?_
    simpa only [Pi.mul_apply, heq] using hηQ
  have hInt := BoundarylessManifold.isInteriorPoint (I := I) (x := x)
  have hbal := hsmax.mgradient_balance_mul hInt
    (he.mdifferentiableAt (by norm_num)) (hq.mdifferentiableAt (by norm_num))
  have hΔ := laplaceBeltrami_nonpos_of_isLocalMax (he.mul hq) hInt hsmax
  rw [laplaceBeltrami_mul_of_contMDiffAt I he hq, heq] at hΔ
  rw [heq] at hbal
  have hv := cutoff_heat_velocity_lt hκ hc hd hL hG hτ (add_le_add_right ht.2.le a)
    heu he01.2 hqu.le hqheat heheat hegrad hbal hΔ (hB.trans_lt hlarge)
  refine ⟨fun s ↦ (a + s) * e s x * Q s x, _, by simp only [u, heq], ?_, ?_, hv⟩
  · filter_upwards [Icc_mem_nhdsLE ht.1, het] with s hs hes
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hes (add_nonneg ha hs.1))
      (hQ0 s ⟨hs.1, hs.2.trans ht.2.le⟩ x (interior_subset hx))
  · have hw : HasDerivWithinAt (fun s ↦ a + s) 1 (Iic t) t :=
      ((hasDerivAt_id t).const_add a).hasDerivWithinAt
    convert (hw.mul hed).mul hqd using 1
    simp only [Pi.mul_apply, heq]
    ring

end TauCeti.Manifold
