/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Operators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Analysis.Convex.Sequence.LogConvex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Sobolev.PartiallyPeriodic.IntegrationByParts
import TauCeti.Analysis.Sobolev.PartiallyPeriodic.OfWeakDeriv
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Interpolation and lower semicontinuity in partially periodic Sobolev spaces

Let `Λ` be a discrete group of periods of `EuclideanSpace ℝ (Fin n)`. The norms of the mixed Sobolev
spaces satisfy the interpolation inequality

`‖u‖_{Hʲ_Λ} ≤ C ‖u‖_{L²_Λ} ^ (1 - j / k) ‖u‖_{Hᵏ_Λ} ^ (j / k)`, `0 ≤ j ≤ k`,

where `C` depends on `n` and `k` only and not on `Λ`. Moreover a limit in `L²_Λ` of functions of
norm at most `M` in `Hᵏ_Λ` is in `Hᵏ_Λ`, with norm at most `M`. Together these show that a sequence
which is bounded in `Hᵏ_Λ` and converges in `L²_Λ` converges in `Hʲ_Λ` for every `j < k`.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.norm_inclusion_sq_le`: the case of three consecutive orders.
* `TauCeti.PartiallyPeriodicSobolev.exists_norm_inclusion_le_rpow_mul_rpow`: the interpolation
  inequality.
* `TauCeti.PartiallyPeriodicSobolev.exists_inclusion_eq_and_norm_le_of_tendsto_toWeakSpace`,
  `TauCeti.PartiallyPeriodicSobolev.exists_inclusion_eq_and_norm_le_of_tendsto`: lower
  semicontinuity of the norm, for weak and for strong convergence in a space of lower order.
* `TauCeti.PartiallyPeriodicSobolev.tendsto_inclusion_of_eventually_norm_le`: convergence in the
  intermediate orders.

## Proof

Integration by parts over a fundamental domain gives
`‖∂ᵢ u‖² = -∫ u ∂ᵢ ∂ᵢ u ≤ ‖u‖_{L²_Λ} ‖u‖_{H²_Λ}`. The inequality between three consecutive orders
follows by induction on the order, and the general one from the interpolation of log-convex
sequences, `TauCeti.pow_le_mul_pow_mul_pow_of_sq_le_mul`.
Localisation to the whole space is not needed. The lower semicontinuity holds because `Hᵏ_Λ` is a
Hilbert space: its closed balls are weakly compact, so their images under the inclusion are closed.

## References

* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1.
* L. Nirenberg, *On elliptic partial differential equations*, Ann. Scuola Norm. Sup. Pisa 13
  (1959), Lecture II.
-/

public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n k l : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]

/-! ### Interpolation -/

private theorem norm_weakDeriv_sq_le (i : Fin n) (x : sobolevSpace Λ 2) :
    ‖weakDeriv i (inclusion one_le_two x)‖ ^ 2 ≤ ‖inclusion zero_le_two x‖ * ‖x‖ := by
  calc ‖weakDeriv i (inclusion one_le_two x)‖ ^ 2
      = -⟪inclusion zero_le_two x, weakDeriv i (weakDeriv i x)⟫_ℝ :=
        norm_weakDeriv_inclusion_sq i x
    _ ≤ ‖inclusion zero_le_two x‖ * ‖weakDeriv i (weakDeriv i x)‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖inclusion zero_le_two x‖ * ‖x‖ := by
        gcongr
        exact (norm_weakDeriv_le i _).trans (norm_weakDeriv_le i x)

/-- **Interpolation between three consecutive orders**: the squared norm of `Hᵏ⁺¹_Λ` is at most
`1 + n + ⋯ + nᵏ⁺¹` times the product of the norms of `Hᵏ_Λ` and `Hᵏ⁺²_Λ`. -/
theorem norm_inclusion_sq_le (x : sobolevSpace Λ (k + 2)) :
    ‖inclusion (Nat.le_succ (k + 1)) x‖ ^ 2 ≤
      (∑ m ∈ Finset.range (k + 2), (n : ℝ) ^ m) *
        (‖inclusion (Nat.le_add_right k 2) x‖ * ‖x‖) := by
  induction k with
  | zero =>
    refine (norm_sq_le_norm_inclusion_sq_add_sum_norm_weakDeriv_sq _).trans ?_
    rw [inclusion_inclusion]
    calc ‖inclusion zero_le_two x‖ ^ 2 + ∑ i, ‖weakDeriv i (inclusion one_le_two x)‖ ^ 2
        ≤ ‖inclusion zero_le_two x‖ * ‖x‖ + ∑ _i : Fin n, ‖inclusion zero_le_two x‖ * ‖x‖ := by
          rw [sq]
          gcongr with i
          · exact norm_inclusion_le _ x
          · exact norm_weakDeriv_sq_le i x
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, zero_add, pow_one]
          ring
  | succ k ih =>
    refine (norm_sq_le_norm_inclusion_sq_add_sum_norm_weakDeriv_sq _).trans ?_
    rw [inclusion_inclusion]
    set c := ∑ m ∈ Finset.range (k + 2), (n : ℝ) ^ m
    have : 0 ≤ c := Finset.sum_nonneg fun _ _ ↦ by positivity
    calc ‖inclusion (Nat.zero_le (k + 1 + 2)) x‖ ^ 2 +
          ∑ i, ‖weakDeriv i (inclusion (Nat.le_succ (k + 1 + 1)) x)‖ ^ 2
        ≤ ‖inclusion (Nat.le_add_right (k + 1) 2) x‖ * ‖x‖ +
          ∑ _i : Fin n, c * (‖inclusion (Nat.le_add_right (k + 1) 2) x‖ * ‖x‖) := by
          gcongr with i
          · rw [sq]
            gcongr
            · rw [← inclusion_inclusion (Nat.zero_le (k + 1)) (Nat.le_add_right (k + 1) 2)]
              exact norm_inclusion_le _ _
            · exact norm_inclusion_le _ x
          · rw [← inclusion_weakDeriv (Nat.le_succ (k + 1))]
            refine (ih (weakDeriv i x)).trans ?_
            gcongr
            · rw [inclusion_weakDeriv (Nat.le_add_right k 2)]
              exact norm_weakDeriv_le i _
            · exact norm_weakDeriv_le i x
      _ = _ := by
          rw [Finset.sum_range_succ' _ (k + 2)]
          simp only [pow_succ, pow_zero, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring

/-- **The interpolation inequality**: there is a constant that depends on `n` and `k` only, with
`‖u‖_{Hʲ_Λ} ≤ C ‖u‖_{L²_Λ} ^ (1 - j / k) ‖u‖_{Hᵏ_Λ} ^ (j / k)` for all `0 ≤ j ≤ k`, all discrete
groups of periods `Λ` and all `u` in `Hᵏ_Λ`. For `k = 0`, where `0 / 0 = 0`, it is trivial. -/
theorem exists_norm_inclusion_le_rpow_mul_rpow (n k : ℕ) :
    ∃ C : ℝ, ∀ (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] (j : ℕ)
      (hj : j ≤ k) (x : sobolevSpace Λ k), ‖inclusion hj x‖ ≤
        C * (‖inclusion (Nat.zero_le k) x‖ ^ (1 - j / k : ℝ) * ‖x‖ ^ (j / k : ℝ)) := by
  set c := ∑ m ∈ Finset.range (k + 1), (n : ℝ) ^ m
  have hc : 1 ≤ c := by
    simpa using Finset.single_le_sum (f := fun m ↦ (n : ℝ) ^ m) (fun _ _ ↦ by positivity)
      (Finset.mem_range.2 k.succ_pos)
  refine ⟨c ^ (k * k), fun Λ _ j hj x ↦ ?_⟩
  -- The norms of all orders, extended by zero to a sequence.
  let a : ℕ → ℝ := fun m ↦ if h : m ≤ k then ‖inclusion h x‖ else 0
  have ha {m : ℕ} (h : m ≤ k) : a m = ‖inclusion h x‖ := dite_eq_left h
  have hrec (m : ℕ) (hm : 0 < m) (hmk : m < k) : a m ^ 2 ≤ c * a (m - 1) * a (m + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h := norm_inclusion_sq_le (inclusion (show m + 2 ≤ k from hmk) x)
    rw [inclusion_inclusion, inclusion_inclusion] at h
    rw [Nat.add_sub_cancel, ha hmk.le, ha (m := m) (by omega), ha (show m + 2 ≤ k from hmk),
      mul_assoc]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ ↦ by positivity
  -- For `k = 0` the exponents are `1` and `0`.
  rcases eq_or_ne k 0 with rfl | hk
  · obtain rfl : j = 0 := by omega
    simp
  have h := pow_le_mul_pow_mul_pow_of_sq_le_mul (a := a) (zero_le_one.trans hc)
    (by rw [ha (Nat.zero_le k)]; positivity) (by rw [ha le_rfl]; positivity) hrec hj
  rw [ha hj, ha (Nat.zero_le k), ha le_rfl, inclusion_self] at h
  -- Take `k`-th roots.
  refine le_of_pow_le_pow_left₀ hk (by positivity) ?_
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hroot {b : ℝ} (hb : 0 ≤ b) {θ : ℝ} {m : ℕ} (hθ : θ * k = m) : (b ^ θ) ^ k = b ^ m := by
    rw [← Real.rpow_mul_natCast hb, hθ, Real.rpow_natCast]
  have h₀ := hroot (norm_nonneg (inclusion (Nat.zero_le k) x)) (θ := 1 - j / k) (m := k - j) (by
    rw [Nat.cast_sub hj]
    field_simp)
  have h₁ := hroot (norm_nonneg x) (θ := j / k) (m := j) (by field_simp)
  have hexp : j * (k - j) * k / 2 ≤ k * k * k :=
    (Nat.div_le_self _ _).trans (by gcongr; exact Nat.sub_le k j)
  calc ‖inclusion hj x‖ ^ k
      ≤ c ^ (j * (k - j) * k / 2) * ‖inclusion (Nat.zero_le k) x‖ ^ (k - j) * ‖x‖ ^ j := h
    _ ≤ c ^ (k * k * k) * ‖inclusion (Nat.zero_le k) x‖ ^ (k - j) * ‖x‖ ^ j := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, h₀, h₁, pow_mul c, mul_assoc]

/-! ### Lower semicontinuity -/

section Tendsto

variable {ι : Type*} {f : Filter ι} {M : ℝ}

/-- **Lower semicontinuity of the norm of `Hᵏ_Λ`**, for weak convergence in `Hˡ_Λ`, `l ≤ k`: a weak
limit in `Hˡ_Λ` of functions of norm at most `M` in `Hᵏ_Λ` is in `Hᵏ_Λ`, with norm at most `M`. The
bound has to hold only frequently along the filter, for example along a subsequence. -/
theorem exists_inclusion_eq_and_norm_le_of_tendsto_toWeakSpace (h : l ≤ k)
    {y : ι → sobolevSpace Λ k} {x : sobolevSpace Λ l} (hy : ∃ᶠ m in f, ‖y m‖ ≤ M)
    (hx : Tendsto (fun m ↦ toWeakSpace ℝ _ (inclusion h (y m))) f (𝓝 (toWeakSpace ℝ _ x))) :
    ∃ z : sobolevSpace Λ k, inclusion h z = x ∧ ‖z‖ ≤ M := by
  have hcl := (inclusion (Λ := Λ) h).isClosed_image_closedBall
    surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 M
  have hw := ((convex_closedBall (0 : sobolevSpace Λ k) M).is_linear_image
    (inclusion h).isBoundedLinearMap.toIsLinearMap).isClosed_toWeakSpace_image ℝ hcl
  obtain ⟨_, ⟨z, hz, rfl⟩, hzx⟩ := hw.mem_of_frequently_of_tendsto
    (hy.mono fun m hm ↦ mem_image_of_mem _ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hm))) hx
  exact ⟨z, (toWeakSpace ℝ _).injective hzx, mem_closedBall_zero_iff.1 hz⟩

/-- **Lower semicontinuity of the norm of `Hᵏ_Λ`**, for convergence in `Hˡ_Λ`, `l ≤ k`: a limit in
`Hˡ_Λ`, for example in `L²_Λ`, of functions of norm at most `M` in `Hᵏ_Λ` is in `Hᵏ_Λ`, with norm at
most `M`. -/
theorem exists_inclusion_eq_and_norm_le_of_tendsto (h : l ≤ k) {y : ι → sobolevSpace Λ k}
    {x : sobolevSpace Λ l} (hy : ∃ᶠ m in f, ‖y m‖ ≤ M)
    (hx : Tendsto (fun m ↦ inclusion h (y m)) f (𝓝 x)) :
    ∃ z : sobolevSpace Λ k, inclusion h z = x ∧ ‖z‖ ≤ M :=
  exists_inclusion_eq_and_norm_le_of_tendsto_toWeakSpace h hy
    (((toWeakSpaceCLM ℝ (sobolevSpace Λ l)).continuous.tendsto x).comp hx)

/-- **Convergence in the intermediate orders**: if functions bounded in `Hᵏ_Λ` converge in `L²_Λ` to
an element of `Hᵏ_Λ`, then they converge in `Hʲ_Λ` for every `j < k`. By
`exists_inclusion_eq_and_norm_le_of_tendsto` every limit in `L²_Λ` of such functions is in
`Hᵏ_Λ`. -/
theorem tendsto_inclusion_of_eventually_norm_le {y : ι → sobolevSpace Λ k} {z : sobolevSpace Λ k}
    (hy : ∀ᶠ m in f, ‖y m‖ ≤ M)
    (hz : Tendsto (fun m ↦ inclusion (Nat.zero_le k) (y m)) f (𝓝 (inclusion (Nat.zero_le k) z)))
    {j : ℕ} (hj : j < k) :
    Tendsto (fun m ↦ inclusion hj.le (y m)) f (𝓝 (inclusion hj.le z)) := by
  have hk : k ≠ 0 := by omega
  obtain ⟨C, hC⟩ := exists_norm_inclusion_le_rpow_mul_rpow n k
  have hθ : 0 < (1 - j / k : ℝ) := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact_mod_cast hj
  rw [tendsto_iff_norm_sub_tendsto_zero] at hz ⊢
  have hlim : Tendsto (fun m ↦ |C| * (‖inclusion (Nat.zero_le k) (y m) -
      inclusion (Nat.zero_le k) z‖ ^ (1 - j / k : ℝ) * (M + ‖z‖) ^ (j / k : ℝ))) f (𝓝 0) := by
    simpa [Real.zero_rpow hθ.ne'] using
      ((hz.rpow_const (.inr hθ.le)).mul_const ((M + ‖z‖) ^ (j / k : ℝ))).const_mul |C|
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (hy.mono fun m hm ↦ ?_) hlim
  rw [← map_sub, ← map_sub]
  refine (hC Λ j hj.le _).trans ?_
  gcongr
  · exact le_abs_self C
  · exact (norm_sub_le _ _).trans (by gcongr)

end Tendsto

end TauCeti.PartiallyPeriodicSobolev
