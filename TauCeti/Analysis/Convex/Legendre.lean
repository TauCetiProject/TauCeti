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
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Convexity, continuity and growth of the real Legendre transform

When the extended-real conjugate is finite everywhere, its real representative is convex.
It is continuous on a Baire real inner product space. On a proper real inner product space,
upper semicontinuity of the original function implies superlinear growth of its finite conjugate.
Superlinear growth of the Lagrangian makes the Hopf–Lax objective coercive at positive times for
Lipschitz initial data. The half squared norm is its own Legendre transform.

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
  let p : E := (R / ‖q‖) • q
  have hp : ‖p‖ = R := by
    simpa only [p, div_eq_mul_inv, RCLike.ofReal_real_eq_id, id_eq] using
      norm_smul_inv_norm' (𝕜 := ℝ) hR (norm_pos_iff.1 hn)
  have hHp : H p ≤ C := hC ⟨p, mem_closedBall_zero_iff.2 hp.le, rfl⟩
  have hinner : ⟪p, q⟫_ℝ = R * ‖q‖ := by
    dsimp only [p]
    rw [real_inner_smul_self_left, ← mul_assoc, div_mul_cancel₀ _ hn.ne']
  have hFenchel := inner_le_add_legendreTransformToReal (hfin q) p
  rw [hinner] at hFenchel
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
