/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.FoxH.Basic
import TauCeti.Analysis.Asymptotics.RpowExp
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.AffineVertical

/-!
# The kernel of the Fox `H`-function on vertical strips and lines

Let `K` be the Mellin–Barnes kernel of a parameter set `P : FoxHParams`, with the constant `Δ`
(`P.delta`) and the exponent `γ(σ)` (`P.verticalExponent`). Stirling's formula for each Gamma
factor shows that `|K(σ + τ i)|` has the size `|τ| ^ γ(σ) exp (-π Δ |τ| / 2)`.

## Main results

* `TauCeti.FoxHParams.exists_norm_foxHKernel_le_rpow`: on a strip `u ≤ Re s ≤ v`, at distance at
  least `η > 0` from every left and right pole,
  `‖K(s)‖ ≤ C (1 + |Im s|) ^ γ(Re s) exp (-π Δ |Im s| / 2)`.
* `TauCeti.FoxHParams.exists_norm_foxHKernel_le`: the same with one exponent for the whole strip.
* `TauCeti.FoxHParams.tendsto_norm_foxHKernel_vertical`: on every line `Re s = σ` the quotient of
  `‖K(σ ± τ i)‖` by `τ ^ γ(σ) exp (-π Δ τ / 2)` tends to a positive constant as `τ → +∞`; the
  constants for the two signs are in general different.
* `TauCeti.FoxHParams.LineAvoidsPoles.exists_le_abs_sub_re`: a line that avoids the poles has a
  positive distance from all of them.
* `TauCeti.FoxHParams.LineAvoidsPoles.exists_le_norm_sub`: so it has a neighborhood
  `|Re s - c| ≤ η` at distance at least `η` from them.
* `TauCeti.FoxHParams.LineAvoidsPoles.exists_norm_foxHKernel_le_rpow`: hence the strip bound holds
  on such a neighborhood.

No separation of the poles and no sign of `Δ` is assumed. The proofs treat each Gamma factor by
`TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.AffineVertical` and multiply.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, §2.4, (2.4.4), p. 64.
* A. P. Prudnikov, Yu. A. Brychkov and O. I. Marichev, *Integrals and Series*, Vol. 3, Gordon and
  Breach, 1990, p. 627.
-/

public section

open Asymptotics Complex Filter Set
open scoped Real Topology

namespace TauCeti

namespace FoxHParams

/-! ### The strip bound -/

/-- The weight `(1 + |Im s|) ^ e exp (c |Im s|)` with exponent `e` and rate `c`. -/
private noncomputable def stripWeight (e c : ℝ) (s : ℂ) : ℝ :=
  (1 + |s.im|) ^ e * Real.exp (c * |s.im|)

/-- Domination by a weight on a set is a norm bound with a positive constant. -/
private theorem isBigO_stripWeight_iff {S : Set ℂ} {f : ℂ → ℂ} {e : ℂ → ℝ} {c : ℝ} :
    (f =O[𝓟 S] fun s => stripWeight (e s) c s) ↔ ∃ C > 0, ∀ s ∈ S,
      ‖f s‖ ≤ C * ((1 + |s.im|) ^ e s * Real.exp (c * |s.im|)) := by
  have h0 (s : ℂ) : 0 ≤ stripWeight (e s) c s := by
    unfold stripWeight
    positivity
  simp only [isBigO_iff', eventually_principal, Real.norm_of_nonneg (h0 _)]
  simp only [stripWeight]

private theorem stripWeight_mul (e e' c c' : ℝ) (s : ℂ) :
    stripWeight e c s * stripWeight e' c' s = stripWeight (e + e') (c + c') s := by
  simp only [stripWeight]
  rw [Real.rpow_mul_exp_mul_rpow_mul_exp (by positivity), ← add_mul]

/-- A product of factors dominated by weights is dominated by the weight whose exponent and rate
are the sums. -/
private theorem isBigO_prod_stripWeight {ι : Type*} {S : Set ℂ} {L : List ι} {f : ι → ℂ → ℂ}
    {e : ι → ℂ → ℝ} {c : ι → ℝ}
    (h : ∀ x ∈ L, f x =O[𝓟 S] fun s => stripWeight (e x s) (c x) s) :
    (fun s => (L.map (f · s)).prod) =O[𝓟 S]
      fun s => stripWeight (L.map (e · s)).sum (L.map c).sum s := by
  simpa only [stripWeight, List.sum_map_mul_right] using
    IsBigO.listProd_rpow_mul_exp (.of_forall fun s => by positivity) h

/-- The bound for one factor `Γ(w + β s)`, on a set in a strip that stays away from its poles. -/
private theorem isBigO_Gamma_stripWeight (w : ℂ) {β u v η : ℝ} (hβ : β ≠ 0) (hη : 0 < η)
    {S : Set ℂ} (hS : ∀ s ∈ S, s.re ∈ Icc u v)
    (hsep : ∀ s ∈ S, ∀ n : ℕ, η ≤ ‖w + β * s + n‖) :
    (fun s => Gamma (w + β * s)) =O[𝓟 S]
      fun s => stripWeight (w.re + β * s.re - 1 / 2) (-(π / 2) * |β|) s := by
  obtain ⟨C, hC, h⟩ := exists_norm_Gamma_add_mul_le w hβ u v hη
  exact isBigO_stripWeight_iff.2 ⟨C, hC, fun s hs => h s (hS s hs) (hsep s hs)⟩

/-- The bound for one factor `Γ(w + β s)⁻¹` on a set in a strip. -/
private theorem isBigO_inv_Gamma_stripWeight (w : ℂ) {β u v : ℝ} (hβ : β ≠ 0)
    {S : Set ℂ} (hS : ∀ s ∈ S, s.re ∈ Icc u v) :
    (fun s => (Gamma (w + β * s))⁻¹) =O[𝓟 S]
      fun s => stripWeight (-(w.re + β * s.re - 1 / 2)) (π / 2 * |β|) s := by
  obtain ⟨C, hC, h⟩ := exists_norm_inv_Gamma_add_mul_le w hβ u v
  exact isBigO_stripWeight_iff.2 ⟨C, hC, fun s hs => h s (hS s hs)⟩

/-- The exponents of the four groups of factors add up to `γ(σ)`. -/
private theorem sum_exponents_eq (P : FoxHParams) (σ : ℝ) :
    (P.bTop.map fun x => x.1.re + x.2 * σ - 1 / 2).sum +
      (P.aTop.map fun x => -(x.1.re + x.2 * σ - 1 / 2)).sum +
      (P.bBot.map fun x => x.1.re + x.2 * σ - 1 / 2).sum +
      (P.aBot.map fun x => -(x.1.re + x.2 * σ - 1 / 2)).sum = P.verticalExponent σ := by
  rw [verticalExponent_eq_sum_sub_sum]
  simp only [List.map_append, List.sum_append, sub_eq_add_neg, neg_add, List.sum_neg, List.map_map,
    Function.comp_def]
  ring

/-- The rates of the four groups of factors add up to `-π Δ / 2`. -/
private theorem sum_rates_eq (P : FoxHParams) :
    (P.bTop.map fun x => -(π / 2) * x.2).sum + (P.aTop.map fun x => -(π / 2) * x.2).sum +
      (P.bBot.map fun x => π / 2 * x.2).sum + (P.aBot.map fun x => π / 2 * x.2).sum =
        -(π / 2) * P.delta := by
  simp only [delta_def, List.sum_map_mul_left]
  ring

/-- Strip bound for a reflected numerator factor. -/
private theorem isBigO_Gamma_one_sub_stripWeight {x : ℂ × ℝ} {u v η : ℝ} (hx : 0 < x.2)
    (hη : 0 < η) {S : Set ℂ} (hS : ∀ s ∈ S, s.re ∈ Icc u v)
    (hsep : ∀ s ∈ S, ∀ n : ℕ, η ≤ ‖1 - x.1 - x.2 * s + n‖) :
    (fun s => Gamma (1 - x.1 - x.2 * s)) =O[𝓟 S]
      fun s => stripWeight (-(x.1.re + x.2 * s.re - 1 / 2)) (-(π / 2) * x.2) s := by
  have he (s : ℂ) : (1 - x.1).re + -x.2 * s.re - 1 / 2 = -(x.1.re + x.2 * s.re - 1 / 2) := by
    rw [sub_re, one_re]
    ring
  simp only [sub_eq_add_neg _ ((x.2 : ℂ) * _), ← neg_mul, ← ofReal_neg] at hsep ⊢
  simpa only [abs_neg, abs_of_pos hx, he] using
    isBigO_Gamma_stripWeight (1 - x.1) (neg_ne_zero.2 hx.ne') hη hS hsep

/-- Strip bound for a reflected reciprocal factor. -/
private theorem isBigO_inv_Gamma_one_sub_stripWeight {x : ℂ × ℝ} {u v : ℝ} (hx : 0 < x.2)
    {S : Set ℂ} (hS : ∀ s ∈ S, s.re ∈ Icc u v) :
    (fun s => (Gamma (1 - x.1 - x.2 * s))⁻¹) =O[𝓟 S]
      fun s => stripWeight (x.1.re + x.2 * s.re - 1 / 2) (π / 2 * x.2) s := by
  have he (s : ℂ) : -((1 - x.1).re + -x.2 * s.re - 1 / 2) = x.1.re + x.2 * s.re - 1 / 2 := by
    rw [sub_re, one_re]
    ring
  simp only [sub_eq_add_neg _ ((x.2 : ℂ) * _), ← neg_mul, ← ofReal_neg]
  simpa only [abs_neg, abs_of_pos hx, he] using
    isBigO_inv_Gamma_stripWeight (1 - x.1) (neg_ne_zero.2 hx.ne') hS

/-- If `s` has distance at least `η` from the zero `-(w + n) / β` of `w + β s + n`, then this affine
function has modulus at least `|β| η` at `s`. For `β = 0` the bound is trivial. -/
private theorem abs_mul_le_norm_add_mul_add (w : ℂ) {β η : ℝ} {s : ℂ} {n : ℕ}
    (hs : η ≤ ‖s - -(w + n) / β‖) : |β| * η ≤ ‖w + β * s + n‖ := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  have h0 : (β : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ
  have h : w + β * s + n = β * (s - -(w + n) / β) := by
    field_simp
    ring
  rw [h, norm_mul, norm_real, Real.norm_eq_abs]
  gcongr

/-- The argument of a factor `Γ(b_j + β_j s)` keeps the distance `β_j η` from the poles of `Γ`
if `s` keeps the distance `η` from the left poles. -/
private theorem mul_le_norm_of_mem_bTop {P : FoxHParams} {x : ℂ × ℝ} (hx : x ∈ P.bTop) {η : ℝ}
    {s : ℂ} (hs : ∀ p ∈ P.leftPoles, η ≤ ‖s - p‖) (n : ℕ) : x.2 * η ≤ ‖x.1 + x.2 * s + n‖ := by
  have hpos := pos_of_mem_bTop hx
  simpa only [abs_of_pos hpos] using
    abs_mul_le_norm_add_mul_add x.1 (hs _ (mem_leftPoles.2 ⟨x, hx, n, rfl⟩))

/-- The argument of a factor `Γ(1 - a_j - α_j s)` keeps the distance `α_j η` from the poles of `Γ`
if `s` keeps the distance `η` from the right poles. -/
private theorem mul_le_norm_of_mem_aTop {P : FoxHParams} {x : ℂ × ℝ} (hx : x ∈ P.aTop) {η : ℝ}
    {s : ℂ} (hs : ∀ p ∈ P.rightPoles, η ≤ ‖s - p‖) (n : ℕ) :
    x.2 * η ≤ ‖1 - x.1 - x.2 * s + n‖ := by
  have hpos := pos_of_mem_aTop hx
  have h := abs_mul_le_norm_add_mul_add (1 - x.1) (β := -x.2) (n := n) (s := s) (η := η) (by
      rw [ofReal_neg, neg_div_neg_eq]
      exact hs _ (mem_rightPoles.2 ⟨x, hx, n, rfl⟩))
  rwa [abs_neg, abs_of_pos hpos, ofReal_neg, neg_mul, ← sub_eq_add_neg] at h

/-- **The kernel on vertical strips, sharp form.** For `η > 0` there is a constant `C` such that
`‖K(s)‖ ≤ C (1 + |Im s|) ^ γ(Re s) exp (-π Δ |Im s| / 2)` for every `s` with `u ≤ Re s ≤ v` at
distance at least `η` from every left and right pole. -/
theorem exists_norm_foxHKernel_le_rpow (P : FoxHParams) (u v : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Icc u v → (∀ p ∈ P.leftPoles ∪ P.rightPoles, η ≤ ‖s - p‖) →
      ‖P.foxHKernel s‖ ≤
        C * (1 + |s.im|) ^ P.verticalExponent s.re * Real.exp (-(π / 2) * P.delta * |s.im|) := by
  let S : Set ℂ := {s | s.re ∈ Icc u v ∧ ∀ p ∈ P.leftPoles ∪ P.rightPoles, η ≤ ‖s - p‖}
  have hS : ∀ s ∈ S, s.re ∈ Icc u v := fun s hs => hs.1
  have hbT := isBigO_prod_stripWeight (S := S) (L := P.bTop)
    (f := fun x s => Gamma (x.1 + x.2 * s)) (e := fun x s => x.1.re + x.2 * s.re - 1 / 2)
    (c := fun x => -(π / 2) * x.2) fun x hx => by
      have hpos := pos_of_mem_bTop hx
      simpa only [abs_of_pos hpos] using isBigO_Gamma_stripWeight x.1 hpos.ne'
        (mul_pos hpos hη) hS fun s hs =>
          mul_le_norm_of_mem_bTop hx fun p hp => hs.2 p (Or.inl hp)
  have haT := isBigO_prod_stripWeight (S := S) (L := P.aTop)
    (f := fun x s => Gamma (1 - x.1 - x.2 * s))
    (e := fun x s => -(x.1.re + x.2 * s.re - 1 / 2)) (c := fun x => -(π / 2) * x.2)
    fun x hx => by
      have hpos := pos_of_mem_aTop hx
      exact isBigO_Gamma_one_sub_stripWeight hpos (mul_pos hpos hη) hS fun s hs =>
        mul_le_norm_of_mem_aTop hx (fun p hp => hs.2 p (Or.inr hp))
  have hbB := isBigO_prod_stripWeight (S := S) (L := P.bBot)
    (f := fun x s => (Gamma (1 - x.1 - x.2 * s))⁻¹)
    (e := fun x s => x.1.re + x.2 * s.re - 1 / 2) (c := fun x => π / 2 * x.2) fun x hx =>
      isBigO_inv_Gamma_one_sub_stripWeight (pos_of_mem_bBot hx) hS
  have haB := isBigO_prod_stripWeight (S := S) (L := P.aBot)
    (f := fun x s => (Gamma (x.1 + x.2 * s))⁻¹)
    (e := fun x s => -(x.1.re + x.2 * s.re - 1 / 2)) (c := fun x => π / 2 * x.2) fun x hx => by
      have hpos := pos_of_mem_aBot hx
      simpa only [abs_of_pos hpos] using isBigO_inv_Gamma_stripWeight x.1 hpos.ne' hS
  have h := ((hbT.mul haT).mul hbB).mul haB
  simp only [stripWeight_mul, sum_exponents_eq, sum_rates_eq, ← foxHKernel_def] at h
  obtain ⟨C, hC, hb⟩ := isBigO_stripWeight_iff.1 h
  refine ⟨C, hC, fun s hs hp => ?_⟩
  rw [mul_assoc]
  exact hb s ⟨hs, hp⟩

/-- **The kernel on vertical strips.** For `η > 0` there are constants `C` and `K` such that
`‖K(s)‖ ≤ C (1 + |Im s|) ^ K exp (-π Δ |Im s| / 2)` for every `s` with `u ≤ Re s ≤ v` at distance
at least `η` from every left and right pole. One may take `K = max (γ u) (γ v)`. -/
theorem exists_norm_foxHKernel_le (P : FoxHParams) {u v η : ℝ} (hη : 0 < η) :
    ∃ C K : ℝ, ∀ s : ℂ, u ≤ s.re → s.re ≤ v →
      (∀ p ∈ P.leftPoles ∪ P.rightPoles, η ≤ ‖s - p‖) →
      ‖P.foxHKernel s‖ ≤ C * (1 + |s.im|) ^ K * Real.exp (-(π / 2) * P.delta * |s.im|) := by
  obtain ⟨C, hC, h⟩ := P.exists_norm_foxHKernel_le_rpow u v hη
  refine ⟨C, max (P.verticalExponent u) (P.verticalExponent v), fun s hu hv hp =>
    (h s ⟨hu, hv⟩ hp).trans ?_⟩
  gcongr
  · linarith [abs_nonneg s.im]
  · exact P.verticalExponent_le_max ⟨hu, hv⟩

/-! ### Lines that avoid the poles -/

/-- If `a + β c` is not a nonpositive integer, then neither is `a + β t` for `t` near `c`. -/
private theorem eventually_add_mul_ne_neg_natCast {a β c : ℝ} (h : ∀ k : ℕ, a + β * c ≠ -k) :
    ∀ᶠ t in 𝓝 c, ∀ k : ℕ, a + β * t ≠ -k := by
  have hcont : Continuous fun t : ℝ => -(a + β * t) := by fun_prop
  have hopen := Nat.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.preimage hcont
  filter_upwards [hopen.mem_nhds (by rintro ⟨k, hk⟩; exact h k (by linarith))] with t ht k hk
  exact ht ⟨k, by linarith⟩

/-- A vertical line that avoids the poles has a positive distance from all of them. The poles may
be infinitely many, but their real parts have no finite accumulation point. -/
theorem LineAvoidsPoles.exists_le_abs_sub_re {P : FoxHParams} {c : ℝ} (h : P.LineAvoidsPoles c) :
    ∃ δ > 0, ∀ p ∈ P.leftPoles ∪ P.rightPoles, δ ≤ |c - p.re| := by
  obtain ⟨hL, hR⟩ := lineAvoidsPoles_iff.1 h
  -- The real parts of the poles of each factor stay away from `c`.
  have hbT : ∀ᶠ t in 𝓝 c, ∀ x ∈ P.bTop, ∀ k : ℕ, x.1.re + x.2 * t ≠ -k := by
    refine (eventually_all_finite P.bTop.finite_toSet).2 fun x hx =>
      eventually_add_mul_ne_neg_natCast fun k hk => ?_
    refine hL _ (mem_leftPoles.2 ⟨x, hx, k, rfl⟩) ?_
    rw [div_ofReal_re, div_eq_iff (pos_of_mem_bTop hx).ne', neg_re, add_re, natCast_re]
    linarith
  have haT : ∀ᶠ t in 𝓝 c, ∀ x ∈ P.aTop, ∀ k : ℕ, 1 - x.1.re + -x.2 * t ≠ -k := by
    refine (eventually_all_finite P.aTop.finite_toSet).2 fun x hx =>
      eventually_add_mul_ne_neg_natCast fun k hk => ?_
    refine hR _ (mem_rightPoles.2 ⟨x, hx, k, rfl⟩) ?_
    rw [div_ofReal_re, div_eq_iff (pos_of_mem_aTop hx).ne', add_re, sub_re, one_re, natCast_re]
    linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hbT.and haT)
  refine ⟨δ, hδ, fun p hp => le_of_not_gt fun hlt => ?_⟩
  obtain ⟨hl, hr⟩ := hball p.re (by rwa [Metric.mem_ball, dist_comm, Real.dist_eq])
  rcases hp with hp | hp
  · obtain ⟨x, hx, k, hk⟩ := mem_leftPoles_iff.1 hp
    exact hl x hx k (by simpa using congrArg re hk)
  · obtain ⟨x, hx, k, hk⟩ := mem_rightPoles_iff.1 hp
    exact hr x hx k (by simpa [sub_eq_add_neg] using congrArg re hk)

/-- A vertical line that avoids the poles has a neighborhood `|Re s - c| ≤ η` whose points all have
distance at least `η` from every pole. -/
theorem LineAvoidsPoles.exists_le_norm_sub {P : FoxHParams} {c : ℝ} (h : P.LineAvoidsPoles c) :
    ∃ η > 0, ∀ s : ℂ, s.re ∈ Icc (c - η) (c + η) →
      ∀ p ∈ P.leftPoles ∪ P.rightPoles, η ≤ ‖s - p‖ := by
  obtain ⟨δ, hδ, hgap⟩ := h.exists_le_abs_sub_re
  refine ⟨δ / 2, half_pos hδ, fun s hs p hp => ?_⟩
  have hsc : |c - s.re| ≤ δ / 2 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hre := abs_re_le_norm (s - p)
  rw [sub_re] at hre
  linarith [hgap p hp, abs_sub_le c s.re p.re]

/-- **The kernel near a vertical line that avoids the poles.** There are `η > 0` and `C > 0` such
that `‖K(s)‖ ≤ C (1 + |Im s|) ^ γ(Re s) exp (-π Δ |Im s| / 2)` for every `s` with
`|Re s - c| ≤ η`. -/
theorem LineAvoidsPoles.exists_norm_foxHKernel_le_rpow {P : FoxHParams} {c : ℝ}
    (h : P.LineAvoidsPoles c) :
    ∃ η > 0, ∃ C > 0, ∀ s : ℂ, s.re ∈ Icc (c - η) (c + η) →
      ‖P.foxHKernel s‖ ≤
        C * (1 + |s.im|) ^ P.verticalExponent s.re * Real.exp (-(π / 2) * P.delta * |s.im|) := by
  obtain ⟨η, hη, hdist⟩ := h.exists_le_norm_sub
  obtain ⟨C, hC, hb⟩ := P.exists_norm_foxHKernel_le_rpow (c - η) (c + η) hη
  exact ⟨η, hη, C, hC, fun s hs => hb s hs (hdist s hs)⟩

/-! ### The size on vertical lines -/

/-- The size of one factor `Γ(w + β s)` along `s = σ + ε τ i`, where `ε = ±1`. -/
private theorem hasRpowExpSize_Gamma (w : ℂ) {β ε : ℝ} (hβ : β ≠ 0) (hε : |ε| = 1) (σ : ℝ) :
    HasRpowExpSize (fun τ => Gamma (w + β * (σ + ε * τ * I))) (w.re + β * σ - 1 / 2)
      (-(π / 2) * |β|) := by
  have harg (τ : ℝ) : w + β * (σ + ε * τ * I) = w + β * σ + (β * ε : ℝ) * τ * I := by
    push_cast
    ring
  have h := hasRpowExpSize_Gamma_add_mul_mul_I (w + β * σ)
    (mul_ne_zero hβ (abs_ne_zero.1 (hε ▸ one_ne_zero)))
  rw [abs_mul, hε, mul_one, add_re, re_ofReal_mul, ofReal_re] at h
  simpa only [harg] using h

/-- The size of a reflected Gamma factor. -/
private theorem hasRpowExpSize_Gamma_one_sub {x : ℂ × ℝ} {ε : ℝ} (hx : 0 < x.2)
    (hε : |ε| = 1) (σ : ℝ) :
    HasRpowExpSize (fun τ => Gamma (1 - x.1 - x.2 * (σ + ε * τ * I)))
      (-(x.1.re + x.2 * σ - 1 / 2)) (-(π / 2) * x.2) := by
  have he : (1 - x.1).re + -x.2 * σ - 1 / 2 = -(x.1.re + x.2 * σ - 1 / 2) := by
    rw [sub_re, one_re]
    ring
  simp only [sub_eq_add_neg _ ((x.2 : ℂ) * _), ← neg_mul, ← ofReal_neg]
  simpa only [abs_neg, abs_of_pos hx, he] using
    hasRpowExpSize_Gamma (1 - x.1) (neg_ne_zero.2 hx.ne') hε σ

/-- The size of the kernel along `s = σ + ε τ i` as `τ → +∞`, where `ε = ±1`. -/
private theorem hasRpowExpSize_foxHKernel (P : FoxHParams) (σ : ℝ) {ε : ℝ} (hε : |ε| = 1) :
    HasRpowExpSize (fun τ => P.foxHKernel (σ + ε * τ * I)) (P.verticalExponent σ)
      (-(π / 2) * P.delta) := by
  have hbT := HasRpowExpSize.listProd (L := P.bTop)
    (f := fun x τ => Gamma (x.1 + x.2 * (σ + ε * τ * I)))
    (e := fun x => x.1.re + x.2 * σ - 1 / 2) (c := fun x => -(π / 2) * x.2) fun x hx => by
      have hpos := pos_of_mem_bTop hx
      simpa only [abs_of_pos hpos] using hasRpowExpSize_Gamma x.1 hpos.ne' hε σ
  have haT := HasRpowExpSize.listProd (L := P.aTop)
    (f := fun x τ => Gamma (1 - x.1 - x.2 * (σ + ε * τ * I)))
    (e := fun x => -(x.1.re + x.2 * σ - 1 / 2)) (c := fun x => -(π / 2) * x.2) fun x hx =>
      hasRpowExpSize_Gamma_one_sub (pos_of_mem_aTop hx) hε σ
  have hbB := HasRpowExpSize.listProd (L := P.bBot)
    (f := fun x τ => (Gamma (1 - x.1 - x.2 * (σ + ε * τ * I)))⁻¹)
    (e := fun x => x.1.re + x.2 * σ - 1 / 2) (c := fun x => π / 2 * x.2) fun x hx => by
      simpa only [neg_mul, neg_neg] using
        (hasRpowExpSize_Gamma_one_sub (pos_of_mem_bBot hx) hε σ).inv
  have haB := HasRpowExpSize.listProd (L := P.aBot)
    (f := fun x τ => (Gamma (x.1 + x.2 * (σ + ε * τ * I)))⁻¹)
    (e := fun x => -(x.1.re + x.2 * σ - 1 / 2)) (c := fun x => π / 2 * x.2) fun x hx => by
      have hpos := pos_of_mem_aBot hx
      simpa only [abs_of_pos hpos, neg_mul, neg_neg] using
        (hasRpowExpSize_Gamma x.1 hpos.ne' hε σ).inv
  have h := ((hbT.mul haT).mul hbB).mul haB
  simpa only [sum_exponents_eq, sum_rates_eq, ← foxHKernel_def] using h

/-- **The exact size of the kernel on a vertical line.** For every real `σ` there are constants
`C₊, C₋ > 0` such that `‖K(σ ± τ i)‖ / (τ ^ γ(σ) exp (-π Δ τ / 2))` tends to `C_±` as
`τ → +∞`. The line may pass through poles of the kernel, which lie in a bounded part of it. -/
theorem tendsto_norm_foxHKernel_vertical (P : FoxHParams) (σ : ℝ) :
    ∃ Cp Cm : ℝ, 0 < Cp ∧ 0 < Cm ∧
      Tendsto (fun τ : ℝ => ‖P.foxHKernel (σ + τ * I)‖ /
        (τ ^ P.verticalExponent σ * Real.exp (-(π / 2) * P.delta * τ))) atTop (𝓝 Cp) ∧
      Tendsto (fun τ : ℝ => ‖P.foxHKernel (σ - τ * I)‖ /
        (τ ^ P.verticalExponent σ * Real.exp (-(π / 2) * P.delta * τ))) atTop (𝓝 Cm) := by
  obtain ⟨Cp, hCp, hp⟩ :=
    hasRpowExpSize_iff.1 (P.hasRpowExpSize_foxHKernel σ (ε := 1) abs_one)
  obtain ⟨Cm, hCm, hm⟩ :=
    hasRpowExpSize_iff.1 (P.hasRpowExpSize_foxHKernel σ (ε := -1) (by rw [abs_neg, abs_one]))
  refine ⟨Cp, Cm, hCp, hCm, ?_, ?_⟩
  · simpa only [ofReal_one, one_mul] using hp
  · simpa only [ofReal_neg, ofReal_one, neg_mul, one_mul, ← sub_eq_add_neg] using hm

end FoxHParams

end TauCeti
