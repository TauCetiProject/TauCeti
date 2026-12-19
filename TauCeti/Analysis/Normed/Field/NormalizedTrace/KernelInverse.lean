/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.FieldTheory.Trace
import TauCeti.Analysis.Normed.Group.Ultra

/-!
# Inverse bounds on normalized-trace kernels along a tower

Let `K` be a characteristic-zero normed field, `L/K` an algebraic normed extension with
ultrametric norm, `E₀ ≤ E₁ ≤ ⋯` intermediate fields stable under a `K`-automorphism `σ`.
The normalized trace from `L` to an invariant intermediate field commutes with `σ`. In
particular, writing `x = y + w` with `w` the trace of `x` to `Eₙ` puts `y` in the kernel of
that trace. If a bound for the inverse of `σ - 1` is available on both the trace kernel of
`Eₙ₊₁/Eₙ` and the kernel of the trace from `Eₙ` to `E₀`, it propagates to `Eₙ₊₁` at the
cost of the bound for the normalized trace at that step.

With uniform inverse bound `c` on the successive kernels, the product of the one-step norm
bounds after the first level multiplied by `c` controls the inverse on the whole trace kernel.
A summable sequence of logarithmic trace losses gives a uniform bound as the levels increase.
The cyclic finite
Galois case supplies the step inverse bound by summing the powers of a nonexpanding generator.

## Main results

* `TauCeti.normalizedTrace_map_ringEquiv` and `TauCeti.normalizedTrace_apply_of_map_eq`:
  the equivariance of normalized trace.
* `TauCeti.norm_le_inv_norm_finrank_mul_norm_apply_sub_of_normalizedTrace_eq_zero`:
  the inverse bound in a cyclic finite Galois extension.
* `TauCeti.norm_le_mul_norm_apply_sub_of_trace_kernel_tower` and
  `TauCeti.norm_le_mul_norm_apply_sub_of_trace_kernel_summable_losses`:
  propagation of the inverse bound along a tower.

The tower argument generalizes the kernel estimate in the cyclotomic tower over `ℚ_p` in
`TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Level`.
-/

open Polynomial IntermediateField Algebra

public section

namespace TauCeti

section Normed

variable {K L : Type*} [NormedField K] [NormedField L] [IsUltrametricDist L]
  [NormedAlgebra K L] [CharZero K]

/-- If the sum of the first d powers of a nonexpanding automorphism applied to x vanishes,
then the norm of x is bounded by the inverse norm of d times the norm of its displacement. -/
theorem norm_le_inv_norm_natCast_mul_norm_apply_sub_of_sum_pow_eq_zero
    (σ : L ≃ₐ[K] L) (hσ : ∀ y, ‖σ y‖ ≤ ‖y‖) {d : ℕ} (hd : d ≠ 0) {x : L}
    (hsum : ∑ i ∈ Finset.range d, (σ ^ i) x = 0) :
    ‖x‖ ≤ ‖(d : K)‖⁻¹ * ‖σ x - x‖ := by
  have h : (d : L) * x = -∑ i ∈ Finset.range d, ((σ ^ i) x - x) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hle : ‖(d : L) * x‖ ≤ ‖σ x - x‖ := by
    rw [h, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ ↦ ?_
    rw [AlgEquiv.coe_pow]
    exact IsUltrametricDist.norm_iterate_sub_le σ.toAddEquiv.toAddMonoidHom hσ i x
  rw [norm_mul, ← map_natCast (algebraMap K L), norm_algebraMap'] at hle
  have hd0 : 0 < ‖(d : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hd)
  exact (le_inv_mul_iff₀ hd0).mpr hle

/-- In a finite cyclic Galois extension, the normalized trace kernel has an inverse bound
for the difference of a nonexpanding generator and the identity. -/
theorem norm_le_inv_norm_finrank_mul_norm_apply_sub_of_normalizedTrace_eq_zero
    [FiniteDimensional K L] [IsGalois K L] (σ : L ≃ₐ[K] L)
    (hσ : orderOf σ = Module.finrank K L) (hnorm : ∀ y, ‖σ y‖ ≤ ‖y‖) {x : L}
    (hx : normalizedTrace K L x = 0) :
    ‖x‖ ≤ ‖(Module.finrank K L : K)‖⁻¹ * ‖σ x - x‖ := by
  have hd : Module.finrank K L ≠ 0 := (Module.finrank_pos (R := K) (M := L)).ne'
  apply norm_le_inv_norm_natCast_mul_norm_apply_sub_of_sum_pow_eq_zero σ hnorm hd
  rw [sum_pow_apply_eq_trace_of_orderOf_eq_finrank σ hσ, ← map_zero (algebraMap K L)]
  congr 1
  rw [normalizedTrace_eq_of_finiteDimensional_apply, smul_eq_mul, mul_eq_zero] at hx
  exact hx.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hd))

variable [Algebra.IsAlgebraic K L]

/-- A trace-kernel inverse estimate propagates across one step of an invariant tower. The
step loss multiplies a common bound on the kernels below and above the step. -/
theorem norm_le_mul_norm_apply_sub_of_trace_kernel_step
    (F E M : IntermediateField K L) (hFE : F ≤ E) (hEM : E ≤ M)
    (σ : L ≃ₐ[K] L) (hE : E.map σ.toAlgHom = E) (hM : M.map σ.toAlgHom = M)
    {C c : ℝ} (hC : 1 ≤ C) (hc : 0 ≤ c)
    (htrace : ∀ x ∈ M, ‖normalizedTrace E L x‖ ≤ C * ‖x‖)
    (hbelow : ∀ w ∈ E, normalizedTrace F L w = 0 → ‖w‖ ≤ c * ‖σ w - w‖)
    (habove : ∀ w ∈ M, normalizedTrace E L w = 0 → ‖w‖ ≤ c * ‖σ w - w‖)
    {x : L} (hx : x ∈ M) (h0 : normalizedTrace F L x = 0) :
    ‖x‖ ≤ C * c * ‖σ x - x‖ := by
  let w : L := normalizedTrace E L x
  let y := x - w
  let z := σ x - x
  have hσx : σ x ∈ M := by
    rw [← hM]
    exact (IntermediateField.mem_map (S := M)).mpr ⟨x, hx, rfl⟩
  have hz : z ∈ M := sub_mem hσx hx
  have hRw : normalizedTrace E L w = normalizedTrace E L x :=
    Subtype.ext (TauCeti.Algebra.normalizedTrace_eq_self_of_mem (SetLike.coe_mem _))
  have hy : y ∈ M := sub_mem hx (hEM (SetLike.coe_mem _))
  have hRy : normalizedTrace E L y = 0 := by simp only [y, map_sub, hRw, sub_self]
  have hσw : σ w - w = normalizedTrace E L z := by
    change σ (normalizedTrace E L x : L) - (normalizedTrace E L x : L) =
      (normalizedTrace E L (σ x - x) : L)
    rw [map_sub, AddSubgroupClass.coe_sub, normalizedTrace_apply_of_map_eq E σ hE]
  have hσy : σ y - y = z - normalizedTrace E L z := by
    rw [← hσw]
    change σ (x - w) - (x - w) = (σ x - x) - (σ w - w)
    rw [map_sub]
    ring
  have hy' : ‖y‖ ≤ c * (C * ‖z‖) := by
    refine (habove y hy hRy).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [hσy]
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans
      (max_le (le_mul_of_one_le_left (norm_nonneg _) hC) (htrace z hz))
  have hw' : ‖w‖ ≤ c * (C * ‖z‖) := by
    have hRnw : normalizedTrace F L w = 0 := by
      change normalizedTrace F L (normalizedTrace E L x : L) = 0
      rw [TauCeti.Algebra.normalizedTrace_normalizedTrace_of_le hFE, h0]
    refine (hbelow w (SetLike.coe_mem _) hRnw).trans ?_
    rw [hσw]
    exact mul_le_mul_of_nonneg_left (htrace z hz) hc
  calc ‖x‖ = ‖y + w‖ := by
          change ‖x‖ = ‖x - w + w‖
          rw [sub_add_cancel]
    _ ≤ max ‖y‖ ‖w‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ c * (C * ‖z‖) := max_le hy' hw'
    _ = C * c * ‖z‖ := by ring

/-- A common step inverse bound, multiplied by the partial product of the trace bounds,
controls the inverse on the kernel of the normalized trace to the initial level. The first
step needs no trace norm bound: its kernel already has the assumed inverse bound. -/
theorem norm_le_mul_norm_apply_sub_of_trace_kernel_tower
    (E : ℕ → IntermediateField K L) (hmono : Monotone E)
    (σ : L ≃ₐ[K] L) (hE : ∀ n, (E n).map σ.toAlgHom = E n)
    (C : ℕ → ℝ) (hC : ∀ n, 1 ≤ C n) {c : ℝ} (hc : 0 ≤ c)
    (htrace : ∀ n x, x ∈ E (n + 2) → ‖normalizedTrace (E (n + 1)) L x‖ ≤ C n * ‖x‖)
    (hinv : ∀ n x, x ∈ E (n + 1) → normalizedTrace (E n) L x = 0 →
      ‖x‖ ≤ c * ‖σ x - x‖) :
    ∀ n x, x ∈ E (n + 1) → normalizedTrace (E 0) L x = 0 →
      ‖x‖ ≤ (c * ∏ j ∈ Finset.range n, C j) * ‖σ x - x‖ := by
  intro n
  induction n with
  | zero =>
    intro x hx h0
    simpa using hinv 0 x hx h0
  | succ n ih =>
    intro x hx h0
    let P := ∏ j ∈ Finset.range n, C j
    have hP : 1 ≤ P := Finset.one_le_prod₀ (fun j _ ↦ hC j)
    have hcP : c ≤ c * P := le_mul_of_one_le_right hc hP
    have hstep := norm_le_mul_norm_apply_sub_of_trace_kernel_step (E 0) (E (n + 1)) (E (n + 2))
      (hmono (n + 1).zero_le) (hmono (n + 1).le_succ) σ (hE (n + 1)) (hE (n + 2))
      (hC n) (hc.trans hcP) (htrace n) ih (fun y hy hy0 ↦ (hinv (n + 1) y hy hy0).trans
        (mul_le_mul_of_nonneg_right hcP (norm_nonneg _))) hx h0
    refine hstep.trans_eq ?_
    rw [Finset.prod_range_succ]
    change C n * (c * P) * ‖σ x - x‖ = c * (P * C n) * ‖σ x - x‖
    ring

/-- Bounded partial products of the trace bounds after the first level give a uniform inverse
estimate on the trace kernel of the union of an invariant tower. -/
theorem norm_le_mul_norm_apply_sub_of_trace_kernel_bounded_products
    (E : ℕ → IntermediateField K L) (hmono : Monotone E)
    (σ : L ≃ₐ[K] L) (hE : ∀ n, (E n).map σ.toAlgHom = E n)
    (C : ℕ → ℝ) (hC : ∀ n, 1 ≤ C n) {c : ℝ} (hc : 0 ≤ c) {B : ℝ}
    (hB : ∀ n, (∏ j ∈ Finset.range n, C j) ≤ B)
    (htrace : ∀ n x, x ∈ E (n + 2) → ‖normalizedTrace (E (n + 1)) L x‖ ≤ C n * ‖x‖)
    (hinv : ∀ n x, x ∈ E (n + 1) → normalizedTrace (E n) L x = 0 →
      ‖x‖ ≤ c * ‖σ x - x‖) {x : L} (hx : ∃ n, x ∈ E n)
    (h0 : normalizedTrace (E 0) L x = 0) :
    ‖x‖ ≤ (c * B) * ‖σ x - x‖ := by
  obtain ⟨n, hn⟩ := hx
  exact (norm_le_mul_norm_apply_sub_of_trace_kernel_tower E hmono σ hE C hC hc htrace hinv
    n x (hmono n.le_succ hn) h0).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB n) hc) (norm_nonneg _))

/-- Nonnegative summable losses in the trace norms after the first level give a uniformly
bounded inverse on the trace kernel, provided the step inverse bounds are uniformly bounded. -/
theorem norm_le_mul_norm_apply_sub_of_trace_kernel_summable_losses
    (E : ℕ → IntermediateField K L) (hmono : Monotone E)
    (σ : L ≃ₐ[K] L) (hE : ∀ n, (E n).map σ.toAlgHom = E n)
    {q : ℝ} (hq : 1 ≤ q) {c : ℝ} (hc : 0 ≤ c)
    (δ : ℕ → ℝ) (hδ : Summable δ) (hδ0 : ∀ n, 0 ≤ δ n)
    (htrace : ∀ n x, x ∈ E (n + 2) → ‖normalizedTrace (E (n + 1)) L x‖ ≤ q ^ δ n * ‖x‖)
    (hinv : ∀ n x, x ∈ E (n + 1) → normalizedTrace (E n) L x = 0 →
      ‖x‖ ≤ c * ‖σ x - x‖) {x : L} (hx : ∃ n, x ∈ E n)
    (h0 : normalizedTrace (E 0) L x = 0) :
    ‖x‖ ≤ (c * q ^ (∑' n, δ n)) * ‖σ x - x‖ := by
  refine norm_le_mul_norm_apply_sub_of_trace_kernel_bounded_products E hmono σ hE
    (fun n ↦ q ^ δ n) (fun n ↦ Real.one_le_rpow hq (hδ0 n)) hc (fun n ↦ ?_) htrace hinv hx h0
  rw [← Real.rpow_sum_of_pos (zero_lt_one.trans_le hq)]
  exact Real.rpow_le_rpow_of_exponent_le hq (hδ.sum_le_tsum _ (fun j _ ↦ hδ0 j))

end Normed

end TauCeti
