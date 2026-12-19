/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import TauCeti.Analysis.Normed.Field.Ultra
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.FieldTheory.Trace

/-!
# Inverse bounds on normalized-trace kernels along a tower

Let `K` be a characteristic-zero field, `L/K` an algebraic extension with `L` carrying an
ultrametric norm, `E₀ ≤ E₁ ≤ ⋯` intermediate fields stable under a `K`-automorphism `σ`.
The normalized trace from `L` to an invariant intermediate field commutes with `σ`. In
particular, writing `x = y + w` with `w` the trace of `x` to `Eₙ` puts `y` in the kernel of
that trace. If a bound for the inverse of `σ - 1` is available on both the trace kernel of
`Eₙ₊₁/Eₙ` and the kernel of the trace from `Eₙ` to `E₀`, it propagates to `Eₙ₊₁` at the
cost of the bound for the normalized trace at that step.

With uniform inverse bound `c` on the successive kernels, the product of the one-step norm
bounds after the first level multiplied by `c` controls the inverse on the whole trace kernel.
A summable sequence of logarithmic trace losses gives a uniform bound as the levels increase.
The cyclic finite Galois case supplies the step inverse bound by summing the powers of a
nonexpanding generator. The coefficient uses the norm of the degree in the extension field.

## Main results

* `AlgEquiv.norm_le_inv_norm_finrank_mul_norm_apply_sub_of_normalizedTrace_eq_zero`:
  the inverse bound in a cyclic finite Galois extension.
* `IntermediateField.one_le_of_forall_norm_normalizedTrace_le`: a uniform normalized-trace
  norm bound on an intermediate field is at least one.
* `IntermediateField.norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero`:
  the one-step propagation under forward stability.
* `TauCeti.norm_le_mul_prod_mul_norm_apply_sub_of_normalizedTrace_eq_zero` and
  `TauCeti.norm_le_mul_rpow_mul_norm_apply_sub_of_normalizedTrace_eq_zero_of_summable`:
  propagation of the inverse bound along a tower.

The equivariance of normalized trace is developed in `TauCeti.FieldTheory.Trace`. The tower
propagation follows Tate’s proof of the bounded inverse of `γ - 1`, generalizing the cyclotomic
estimate over `ℚ_p` in `TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Level`.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.
  [DOI](https://doi.org/10.1007/978-3-642-87942-5_12).
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.1,
  Proposition 14.1.7.
  [Notes](https://math.uchicago.edu/~drinfeld/p-adic_periods/Brinon%2BBrian_Conrad.pdf).
-/

open IntermediateField Algebra

public section

namespace AlgEquiv

variable {K L : Type*} [Field K] [NormedField L] [IsUltrametricDist L]
  [Algebra K L] [CharZero K]

/-- In a finite cyclic Galois extension, the normalized trace kernel has an inverse bound
for the difference of a nonexpanding generator and the identity. -/
theorem norm_le_inv_norm_finrank_mul_norm_apply_sub_of_normalizedTrace_eq_zero
    [FiniteDimensional K L] [IsGalois K L] (σ : L ≃ₐ[K] L)
    (hσ : orderOf σ = Module.finrank K L) (hnorm : ∀ y, ‖σ y‖ ≤ ‖y‖) {x : L}
    (hx : normalizedTrace K L x = 0) :
    ‖x‖ ≤ ‖(Module.finrank K L : L)‖⁻¹ * ‖σ x - x‖ := by
  have hd : Module.finrank K L ≠ 0 := (Module.finrank_pos (R := K) (M := L)).ne'
  have hsum : ∑ i ∈ Finset.range (Module.finrank K L), (σ ^ i) x = 0 := by
    rw [← σ.algebraMap_trace_eq_sum_pow_of_orderOf_eq_finrank hσ, ← map_zero (algebraMap K L)]
    congr 1
    rw [normalizedTrace_eq_of_finiteDimensional_apply, smul_eq_mul, mul_eq_zero] at hx
    exact hx.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hd))
  let : CharZero L := Algebra.charZero_of_charZero K L
  refine AddMonoidHom.norm_le_inv_norm_natCast_mul_norm_apply_sub_of_sum_iterate_eq_zero
    σ.toAlgHom.toAddMonoidHom hnorm (Nat.cast_ne_zero.mpr hd) ?_
  have hcoe : (σ.toAlgHom.toAddMonoidHom : L → L) = (σ : L → L) :=
    (AlgHom.coe_toAddMonoidHom σ.toAlgHom).trans (AlgEquiv.coe_toAlgHom σ)
  rw [hcoe]
  simpa only [AlgEquiv.coe_pow] using hsum

end AlgEquiv

section Tower

variable {K L : Type*} [Field K] [NormedField L] [Algebra K L] [CharZero K]
  [Algebra.IsAlgebraic K L] [IsUltrametricDist L]

namespace IntermediateField

omit [IsUltrametricDist L] in
/-- A pointwise norm bound for the normalized trace on an intermediate field is at least one,
as evaluation at `1` shows. -/
theorem one_le_of_forall_norm_normalizedTrace_le (E M : IntermediateField K L) {C : ℝ}
    (htrace : ∀ x ∈ M, ‖normalizedTrace E L x‖ ≤ C * ‖x‖) : 1 ≤ C := by
  simpa only [TauCeti.Algebra.normalizedTrace_one, norm_one, mul_one] using htrace 1 (one_mem M)

/-- A normalized-trace kernel inverse estimate propagates across an invariant tower step.
The step loss multiplies a common bound on the kernels below and above the step. Both fields
need only be mapped into themselves. -/
theorem norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero
    (F E M : IntermediateField K L) (hFE : F ≤ E) (hEM : E ≤ M)
    (σ : L ≃ₐ[K] L) (hE : E.map σ.toAlgHom ≤ E) (hM : M.map σ.toAlgHom ≤ M)
    {C c : ℝ} (hc : 0 ≤ c)
    (htrace : ∀ x ∈ M, ‖normalizedTrace E L x‖ ≤ C * ‖x‖)
    (hbelow : ∀ w ∈ E, normalizedTrace F L w = 0 → ‖w‖ ≤ c * ‖σ w - w‖)
    (habove : ∀ w ∈ M, normalizedTrace E L w = 0 → ‖w‖ ≤ c * ‖σ w - w‖)
    {x : L} (hx : x ∈ M) (h0 : normalizedTrace F L x = 0) :
    ‖x‖ ≤ C * c * ‖σ x - x‖ := by
  have hC : 1 ≤ C := E.one_le_of_forall_norm_normalizedTrace_le M htrace
  let w : L := normalizedTrace E L x
  let y := x - w
  let z := σ x - x
  have hσx : σ x ∈ M := hM ((IntermediateField.map_mem_map M σ.toAlgHom).mpr hx)
  have hz : z ∈ M := sub_mem hσx hx
  have hRw : normalizedTrace E L w = normalizedTrace E L x :=
    Subtype.ext (TauCeti.Algebra.normalizedTrace_eq_self_of_mem (SetLike.coe_mem _))
  have hy : y ∈ M := sub_mem hx (hEM (SetLike.coe_mem _))
  have hRy : normalizedTrace E L y = 0 := by simp only [y, map_sub, hRw, sub_self]
  have hσw : σ w - w = normalizedTrace E L z := by
    simp only [w, z, map_sub, AddSubgroupClass.coe_sub,
      E.normalizedTrace_algEquiv_apply_of_map_le σ hE]
  have hσy : σ y - y = z - normalizedTrace E L z := by
    rw [← hσw]
    simp only [y, z, map_sub]
    ring
  have hy' : ‖y‖ ≤ c * (C * ‖z‖) := by
    refine (habove y hy hRy).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [hσy, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    exact max_le (le_mul_of_one_le_left (norm_nonneg _) hC) (htrace z hz)
  have hw' : ‖w‖ ≤ c * (C * ‖z‖) := by
    have hRnw : normalizedTrace F L w = 0 := by
      simp only [w, TauCeti.Algebra.normalizedTrace_normalizedTrace_of_le hFE, h0]
    refine (hbelow w (SetLike.coe_mem _) hRnw).trans ?_
    rw [hσw]
    exact mul_le_mul_of_nonneg_left (htrace z hz) hc
  calc ‖x‖ = ‖y + w‖ := by simp only [y, sub_add_cancel]
    _ ≤ max ‖y‖ ‖w‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ c * (C * ‖z‖) := max_le hy' hw'
    _ = C * c * ‖z‖ := by ring

end IntermediateField

namespace TauCeti

/-- A common step inverse bound, multiplied by the partial product of the trace bounds,
controls the inverse on the kernel of the normalized trace to the initial level. The first
step needs no trace norm bound: its kernel already has the assumed inverse bound. -/
theorem norm_le_mul_prod_mul_norm_apply_sub_of_normalizedTrace_eq_zero
    (E : ℕ → IntermediateField K L) (hmono : Monotone E)
    (σ : L ≃ₐ[K] L) (hE : ∀ n, (E n).map σ.toAlgHom ≤ E n)
    (C : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (htrace : ∀ n x, x ∈ E (n + 2) → ‖normalizedTrace (E (n + 1)) L x‖ ≤ C n * ‖x‖)
    (hinv : ∀ n x, x ∈ E (n + 1) → normalizedTrace (E n) L x = 0 →
      ‖x‖ ≤ c * ‖σ x - x‖) :
    ∀ n x, x ∈ E (n + 1) → normalizedTrace (E 0) L x = 0 →
      ‖x‖ ≤ (c * ∏ j ∈ Finset.range n, C j) * ‖σ x - x‖ := by
  have hC (n : ℕ) : 1 ≤ C n :=
    (E (n + 1)).one_le_of_forall_norm_normalizedTrace_le (E (n + 2)) (htrace n)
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
    have hstep := (E 0).norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero
      (E (n + 1)) (E (n + 2)) (hmono (n + 1).zero_le) (hmono (n + 1).le_succ)
      σ (hE (n + 1)) (hE (n + 2))
      (hc.trans hcP) (htrace n) ih (fun y hy hy0 ↦ (hinv (n + 1) y hy hy0).trans
        (mul_le_mul_of_nonneg_right hcP (norm_nonneg _))) hx h0
    refine hstep.trans_eq ?_
    rw [Finset.prod_range_succ]
    simp only [P]
    ring

/-- Bounded partial products of the trace bounds after the first level give a uniform inverse
estimate on the trace kernel of the union of an invariant tower. -/
theorem norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero_of_prod_le
    (E : ℕ → IntermediateField K L) (hmono : Monotone E)
    (σ : L ≃ₐ[K] L) (hE : ∀ n, (E n).map σ.toAlgHom ≤ E n)
    (C : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) {B : ℝ}
    (hB : ∀ n, (∏ j ∈ Finset.range n, C j) ≤ B)
    (htrace : ∀ n x, x ∈ E (n + 2) → ‖normalizedTrace (E (n + 1)) L x‖ ≤ C n * ‖x‖)
    (hinv : ∀ n x, x ∈ E (n + 1) → normalizedTrace (E n) L x = 0 →
      ‖x‖ ≤ c * ‖σ x - x‖) {x : L} (hx : ∃ n, x ∈ E n)
    (h0 : normalizedTrace (E 0) L x = 0) :
    ‖x‖ ≤ (c * B) * ‖σ x - x‖ := by
  obtain ⟨n, hn⟩ := hx
  exact (norm_le_mul_prod_mul_norm_apply_sub_of_normalizedTrace_eq_zero E hmono σ hE C hc
    htrace hinv n x (hmono n.le_succ hn) h0).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB n) hc) (norm_nonneg _))

/-- Nonnegative summable losses in the trace norms after the first level give a uniformly
bounded inverse on the trace kernel, provided the step inverse bounds are uniformly bounded. -/
theorem norm_le_mul_rpow_mul_norm_apply_sub_of_normalizedTrace_eq_zero_of_summable
    (E : ℕ → IntermediateField K L) (hmono : Monotone E)
    (σ : L ≃ₐ[K] L) (hE : ∀ n, (E n).map σ.toAlgHom ≤ E n)
    {q : ℝ} (hq : 1 ≤ q) {c : ℝ} (hc : 0 ≤ c)
    (δ : ℕ → ℝ) (hδ : Summable δ) (hδ0 : ∀ n, 0 ≤ δ n)
    (htrace : ∀ n x, x ∈ E (n + 2) → ‖normalizedTrace (E (n + 1)) L x‖ ≤ q ^ δ n * ‖x‖)
    (hinv : ∀ n x, x ∈ E (n + 1) → normalizedTrace (E n) L x = 0 →
      ‖x‖ ≤ c * ‖σ x - x‖) {x : L} (hx : ∃ n, x ∈ E n)
    (h0 : normalizedTrace (E 0) L x = 0) :
    ‖x‖ ≤ (c * q ^ (∑' n, δ n)) * ‖σ x - x‖ := by
  refine norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero_of_prod_le E hmono σ hE
    (fun n ↦ q ^ δ n) hc (fun n ↦ ?_) htrace hinv hx h0
  rw [← Real.rpow_sum_of_pos (zero_lt_one.trans_le hq)]
  exact Real.rpow_le_rpow_of_exponent_le hq (hδ.sum_le_tsum _ (fun j _ ↦ hδ0 j))

end TauCeti

end Tower
