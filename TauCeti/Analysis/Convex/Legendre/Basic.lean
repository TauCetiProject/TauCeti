/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Baire.Lemmas
public import TauCeti.Analysis.Convex.Subdifferential.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Convexity, continuity and growth of the real Legendre transform

When the extended-real conjugate is finite everywhere, its real representative is convex.
It is continuous on a Baire real inner product space. On a proper real inner product space,
upper semicontinuity of the original function implies superlinear growth of its finite conjugate.
A bound on the original function over the closed ball of radius `K` bounds its transform below
by `K ‖q‖` up to a constant; this is the growth that keeps the Hopf–Lax formula finite for
`K`-Lipschitz initial data. On a proper real inner product space, every finite real Legendre
transform dominates every linear growth of the norm
(`TauCeti.exists_forall_mul_norm_sub_le_legendreTransformToReal`). The half squared norm is its own
Legendre transform.

Attainment for lower semicontinuous superlinear functions on proper spaces is in
`TauCeti.Analysis.Convex.Superlinear`. Involution for lower semicontinuous convex functions
with everywhere finite conjugate on complete spaces is in `TauCeti.Analysis.Convex.FenchelMoreau`.

See L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.3.1–§3.3.2.
-/

public section

noncomputable section

open Filter Metric Set
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : E → ℝ}

/-- If the conjugate is finite everywhere, the real Legendre transform is convex. -/
theorem convexOn_legendreTransformToReal
    (hfin : ∀ q, fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    ConvexOn ℝ univ (legendreTransformToReal H) := by
  have hdom : {q | fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤} = univ :=
    eq_univ_of_forall hfin
  have hconv := convexOn_toReal (convex_epigraph_fenchelConjugate (innerₗ E)
    (fun p ↦ (H p : EReal))) (fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top (H 0)))
  rw [hdom, ← funext (legendreTransformToReal_apply H)] at hconv
  exact hconv

/-- The real Legendre transform is continuous on a Baire space when its extended-real conjugate
is finite everywhere. -/
theorem continuous_legendreTransformToReal [BaireSpace E]
    (hfin : ∀ q, fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    Continuous (legendreTransformToReal H) := by
  let s (n : ℕ) := {q | legendreTransformToReal H q ≤ n}
  have hs (n : ℕ) : s n = (fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal))) ⁻¹'
      Iic ((n : ℝ) : EReal) := by
    ext q
    simp only [s, mem_ofPred_eq, mem_preimage, mem_Iic, ← coe_legendreTransformToReal (hfin q),
      EReal.coe_le_coe_iff]
  have hclosed (n : ℕ) : IsClosed (s n) :=
    hs n ▸ (lowerSemicontinuous_fenchelConjugate_innerₗ _).isClosed_preimage _
  have hcover : ⋃ n, s n = univ := eq_univ_of_forall fun q ↦
    let ⟨n, hn⟩ := exists_nat_ge (legendreTransformToReal H q)
    mem_iUnion.2 ⟨n, hn⟩
  obtain ⟨n, q, hq⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have hcont := ((convexOn_legendreTransformToReal hfin).continuousOn_tfae
    isOpen_univ univ_nonempty).out 4 2
  exact continuousOn_univ.1 (hcont.mp
    ⟨q, mem_univ _, (n : ℝ), mem_interior_iff_mem_nhds.1 hq⟩)

/-- If `H ≤ M` on the closed ball of radius `K ≥ 0`, the real Legendre transform grows at least
with slope `K` wherever the conjugate is finite: `K ‖q‖ - M ≤ L q`. -/
theorem mul_norm_sub_le_legendreTransformToReal {K M : ℝ} (hK : 0 ≤ K)
    (hH : ∀ p, ‖p‖ ≤ K → H p ≤ M) {q : E}
    (hq : fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    K * ‖q‖ - M ≤ legendreTransformToReal H q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have h0 := inner_le_add_legendreTransformToReal hq 0
    rw [inner_zero_left] at h0
    rw [norm_zero, mul_zero]
    linarith [hH 0 (by rwa [norm_zero])]
  -- Test the conjugate against the point of norm `K` in the direction of `q`.
  have hn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have hp : ‖(K / ‖q‖) • q‖ = K := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hK hn.le), div_mul_cancel₀ _ hn.ne']
  have hinner : ⟪(K / ‖q‖) • q, q⟫_ℝ = K * ‖q‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  linarith [inner_le_add_legendreTransformToReal hq ((K / ‖q‖) • q), hH _ hp.le]

/-- On a proper real inner product space, a finite real Legendre transform grows at least with
every slope `K`: there is `M` such that `K ‖q‖ - M ≤ H* q` for every `q`. -/
theorem exists_forall_mul_norm_sub_le_legendreTransformToReal [ProperSpace E]
    (hfin : ∀ q, fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) (K : ℝ) :
    ∃ M, ∀ q, K * ‖q‖ - M ≤ legendreTransformToReal H q := by
  classical
  -- Cover the unit sphere by finitely many balls of radius `1 / 2`; every direction has inner
  -- product at least `1 / 2` with one of the centers, so scaling them by `2 max K 0` gives a
  -- finite test set witnessing slope `K`.
  let R : ℝ := max K 0
  obtain ⟨s, -, hs⟩ := (isCompact_sphere (0 : E) 1).elim_nhds_subcover
    (fun u ↦ ball u (1 / 2)) (fun u _ ↦ ball_mem_nhds u (by norm_num))
  let t : Finset E := insert 0 (s.image fun u ↦ (2 * R) • u)
  refine ⟨t.sup' (Finset.insert_nonempty _ _) H, fun q ↦ ?_⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · have h0 := inner_le_add_legendreTransformToReal (hfin 0) 0
    have hM : H 0 ≤ t.sup' (Finset.insert_nonempty _ _) H :=
      Finset.le_sup' H (Finset.mem_insert_self 0 _)
    rw [inner_zero_left] at h0
    rw [norm_zero, mul_zero]
    linarith
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  set v : E := ‖q‖⁻¹ • q
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hqn.ne']
  have hvmem : v ∈ sphere (0 : E) 1 := by simpa [mem_sphere_zero_iff_norm] using hv
  obtain ⟨u, hus, huv⟩ := mem_iUnion₂.1 (hs hvmem)
  rw [mem_ball, dist_eq_norm] at huv
  have hinner_uv : (1 : ℝ) / 2 ≤ ⟪u, v⟫_ℝ := by
    have hcs : ⟪v - u, v⟫_ℝ ≤ ‖v - u‖ * ‖v‖ := real_inner_le_norm (v - u) v
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hv] at hcs
    linarith
  set p : E := (2 * R) • u
  have hpM : H p ≤ t.sup' (Finset.insert_nonempty _ _) H :=
    Finset.le_sup' H (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hus))
  have hinner_pq : K * ‖q‖ ≤ ⟪p, q⟫_ℝ := by
    calc K * ‖q‖ ≤ R * ‖q‖ := mul_le_mul_of_nonneg_right (le_max_left K 0) hqn.le
      _ = 2 * R * ‖q‖ * (1 / 2) := by ring
      _ ≤ 2 * R * ‖q‖ * ⟪u, v⟫_ℝ := by gcongr
      _ = ⟪p, q⟫_ℝ := by
          simp only [p, v, real_inner_smul_left, real_inner_smul_right]
          field_simp
  linarith [inner_le_add_legendreTransformToReal (hfin q) p]

/-- On a proper space the finite conjugate of an upper semicontinuous function is superlinear. -/
theorem _root_.UpperSemicontinuous.tendsto_legendreTransformToReal_div_norm_cocompact_atTop
    [ProperSpace E]
    (hH : UpperSemicontinuous H)
    (hfin : ∀ q, fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    Tendsto (fun q ↦ legendreTransformToReal H q / ‖q‖) (cocompact E) atTop := by
  refine tendsto_atTop.2 fun A ↦ ?_
  -- Evaluate the tilted objective at radius `R` on the ray through `q`
  -- to obtain a lower bound with slope greater than `A`.
  let R : ℝ := max A 0 + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hAR : A + 1 ≤ R := add_le_add_left (le_max_left A 0) 1
  obtain ⟨C, hC⟩ := (hH.upperSemicontinuousOn _).bddAbove_of_isCompact
    (isCompact_closedBall (0 : E) R)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (max 1 C)] with q hq
  have hn : 0 < ‖q‖ := zero_lt_one.trans_le ((le_max_left 1 C).trans hq)
  have hFenchel := mul_norm_sub_le_legendreTransformToReal hR
    (fun p hp ↦ hC ⟨p, mem_closedBall_zero_iff.2 hp, rfl⟩) (hfin q)
  apply (le_div_iff₀ hn).2
  have hCq : C ≤ ‖q‖ := (le_max_right 1 C).trans hq
  linarith [mul_le_mul_of_nonneg_right hAR (norm_nonneg q)]

/-- The half squared norm is its own Legendre transform. -/
@[simp↓]
theorem legendreTransformToReal_norm_sq_div_two (q : E) :
    legendreTransformToReal (fun p : E ↦ ‖p‖ ^ 2 / 2) q = ‖q‖ ^ 2 / 2 := by
  have hmax : IsMaxOn (fun p : E ↦ ⟪p, q⟫_ℝ - ‖p‖ ^ 2 / 2) univ q :=
    isMaxOn_univ_iff.2 fun p ↦ by
      have h := sq_nonneg ‖p - q‖
      rw [norm_sub_sq_real] at h
      rw [real_inner_self_eq_norm_sq]
      linarith
  rw [hmax.legendreTransformToReal_eq, real_inner_self_eq_norm_sq]
  ring

end TauCeti
