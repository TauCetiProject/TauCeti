/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.CriticalPoints

/-!
# Localized quadratic heat inequalities

The product of a quadratic heat subsolution and a spatial cutoff can be bounded at a
maximum using lower barriers that are `C²` at the spatial contact point. The estimate
applies to a family of Riemannian metrics on a compact spatial region and controls the
time-weighted product.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorems 3.27–3.29.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-- At the contact point, `e` and `q` are the cutoff barrier and subsolution values,
`ed` and `qd` their backward time derivatives, and `de` and `dq` their Laplacians.
`cross` is the inner product of the gradients and `normSq` the squared cutoff gradient.
`κ` is the diffusion coefficient, `c` and `d` are the quadratic heat constants,
`L` and `G` are the cutoff bounds, and `τ` is the time weight bounded by `Θ`.
The product Laplacian is nonpositive at the maximum. A large weighted product
forces its time derivative to be negative. -/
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
  -- Since W exceeds one, the negative quadratic term dominates the bounded source and
  -- cutoff terms once c * W exceeds 1 + Θ * (L + 2 * G) + d * Θ ^ 2.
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
  -- Multiply the time derivative of τ * e * q by τ * e to expose the heat
  -- bounds and the product Laplacian. The discrepancy is -2 * κ * τ ^ 2 times
  -- the vanishing gradient expression.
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
  [ChartedSpace H M] [IsManifold I 2 M] {n : ℕ∞ω}
  {g : ℝ → ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)}

variable (I) in
/-- A single barrier `e` touches the cutoff `η` from below on the spatial and backward-time
slices through `(t, x)`. With diffusion coefficient `κ` and backward derivative `ed`, it
satisfies `κ ‖∇e‖² ≤ G * η t x` and the one-sided heat bound `ed - κ Δe ≤ L` there. -/
structure HasParabolicLowerBarrierAt
    (g : ℝ → ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (hn : 1 ≤ n)
    (η : ℝ → M → ℝ) (κ L G t : ℝ) (x : M) : Prop where
  /-- A barrier touching the cutoff from below on both slices, with the required operator bounds. -/
  exists_barrier :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le hn
    ∃ (e : ℝ → M → ℝ) (ed : ℝ),
      ContMDiffAt I 𝓘(ℝ) 2 (e t) x ∧ e t x = η t x ∧
      (∀ᶠ y in 𝓝 x, e t y ≤ η t y) ∧ (∀ᶠ s in 𝓝[≤] t, e s x ≤ η s x) ∧
      HasDerivWithinAt (fun s ↦ e s x) ed (Iic t) t ∧
      κ * ‖mgradient I (e t) x‖ ^ 2 ≤ G * η t x ∧
      ed - κ * laplaceBeltrami I (e t) x ≤ L

/-- A quadratic heat subsolution has a bounded time-weighted cutoff product on a compact slab.
Only the weighted product needs to be continuous on the slab and bounded on its lateral boundary.
At points in `(0, T) × interior C` where both the cutoff and subsolution are positive, the
heat inequality holds, the spatial point lies in the manifold interior, and the cutoff has
lower barriers along the spatial and backward-time slices.
The weight `a + t` allows a prescribed nonnegative offset at the initial time. -/
theorem add_time_mul_cutoff_mul_le_of_quadratic_heat (hn : 1 ≤ n)
    {C : Set M} (hC : IsCompact C)
    {T κ c d L G a B : ℝ}
    (hκ : 0 ≤ κ) (hc : 0 < c) (hd : 0 ≤ d) (hL : 0 ≤ L) (hG : 0 ≤ G) (ha : 0 ≤ a)
    (hB : 1 + (1 + (a + T) * (L + 2 * G) + d * (a + T) ^ 2) / c ≤ B)
    {Q η : ℝ → M → ℝ}
    (hInterior : ∀ t ∈ Ioo 0 T, ∀ x ∈ interior C, 0 < η t x → 0 < Q t x → I.IsInteriorPoint x)
    (hweighted : ContinuousOn (fun p : ℝ × M ↦ (a + p.1) * η p.1 p.2 * Q p.1 p.2)
      (Icc 0 T ×ˢ C))
    (hη01 : ∀ t ∈ Icc 0 T, ∀ x ∈ C, η t x ∈ Icc (0 : ℝ) 1)
    (hside : ∀ t ∈ Icc 0 T, ∀ x ∈ C \ interior C, (a + t) * η t x * Q t x ≤ B)
    (hinit : ∀ x ∈ C, a * η 0 x * Q 0 x ≤ B)
    (hheat : ∀ t ∈ Ioo 0 T, ∀ x ∈ interior C, 0 < η t x → 0 < Q t x →
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
        IsContMDiffRiemannianBundle.of_le hn
      ContMDiffAt I 𝓘(ℝ) 2 (Q t) x ∧ ∃ qd : ℝ,
        HasDerivWithinAt (fun s ↦ Q s x) qd (Iic t) t ∧
        qd - κ * laplaceBeltrami I (Q t) x ≤ -c * Q t x ^ 2 + d)
    (hcutoff : ∀ t ∈ Ioo 0 T, ∀ x ∈ interior C, 0 < η t x → 0 < Q t x →
      HasParabolicLowerBarrierAt I g hn η κ L G t x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ C, (a + t) * η t x * Q t x ≤ B := by
  intro τ hτ y hy
  have hT : 0 ≤ T := hτ.1.trans hτ.2
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ 1 +
    (1 + (a + T) * (L + 2 * G) + d * (a + T) ^ 2) / c).trans hB
  let u : ℝ → M → ℝ := fun t x ↦ (a + t) * η t x * Q t x
  -- Apply the lower-contact comparison using the initial and lateral bounds.
  refine hC.le_of_hasDerivWithinAt_lower_contact_le_parabolicBoundary (u := u) hweighted
    (by simpa only [u, add_zero] using hinit) hside ?_ τ hτ y hy
  intro t ht x hx hmax hlarge
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  have hτ : 0 < a + t := add_pos_of_nonneg_of_pos ha ht.1
  have he01 := hη01 t ht' x (interior_subset hx)
  have heu : 0 < η t x := by
    by_contra! h
    simp only [u, le_antisymm h he01.1, mul_zero, zero_mul, not_lt_of_ge hB0] at hlarge
  have hqu : 0 < Q t x := pos_of_mul_pos_right (hB0.trans_lt hlarge) (by positivity)
  obtain ⟨e, ed, he, heq, hesp, het, hed, hegrad, heheat⟩ :=
    (hcutoff t ht x hx heu hqu).exists_barrier
  obtain ⟨hq, qd, hqd, hqheat⟩ := hheat t ht x hx heu hqu
  have hQsp : ∀ᶠ y in 𝓝 x, 0 < Q t y := hq.continuousAt.eventually (Ioi_mem_nhds hqu)
  have hQtime : ∀ᶠ s in 𝓝[≤] t, 0 < Q s x :=
    hqd.continuousWithinAt.eventually (Ioi_mem_nhds hqu)
  -- The spatial cutoff barrier inherits the maximum of the weighted product.
  have hsmax : IsLocalMax (e t * Q t) x := by
    filter_upwards [hesp, hmax, hQsp] with y hey hymax hy
    have hηQ : η t y * Q t y ≤ η t x * Q t x :=
      le_of_mul_le_mul_left (by simpa only [u, mul_assoc] using hymax) hτ
    refine (mul_le_mul_of_nonneg_right hey hy.le).trans ?_
    simpa only [Pi.mul_apply, heq] using hηQ
  have hint := hInterior t ht x hx heu hqu
  have hbal : ⟪mgradient I (e t) x, mgradient I (e t * Q t) x⟫ = 0 := by
    rw [hsmax.mgradient_eq_zero hint, inner_zero_right]
  have hΔ := laplaceBeltrami_nonpos_of_isLocalMax (he.mul hq) hint hsmax
  rw [laplaceBeltrami_mul_of_contMDiffAt I he hq] at hΔ
  simp only [mgradient_mul_apply (he.mdifferentiableAt (by norm_num))
    (hq.mdifferentiableAt (by norm_num)), inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hbal
  rw [heq] at hbal hΔ
  have hv := cutoff_heat_velocity_lt hκ hc hd hL hG hτ (add_le_add_right ht.2.le a)
    heu he01.2 hqu.le hqheat heheat hegrad hbal hΔ (hB.trans_lt hlarge)
  -- The time barrier uses the same touching cutoff and the derivative bound above.
  refine ⟨fun s ↦ (a + s) * e s x * Q s x, _, by simp only [u, heq], ?_, ?_, hv.le⟩
  · filter_upwards [Icc_mem_nhdsLE ht.1, het, hQtime] with s hs hes hsQ
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hes (add_nonneg ha hs.1)) hsQ.le
  · have hw : HasDerivWithinAt (fun s ↦ a + s) 1 (Iic t) t :=
      ((hasDerivAt_id t).const_add a).hasDerivWithinAt
    convert (hw.mul hed).mul hqd using 1
    simp only [Pi.mul_apply, heq]
    ring

end TauCeti.Manifold
