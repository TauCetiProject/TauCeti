/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Analysis.Normed.Group.Int
import TauCeti.Analysis.SpecialFunctions.Pow.Summable
import TauCeti.Topology.DiscreteSubset

/-!
# Gaussian and power sums over lattices converge

Let `E` be a finite-dimensional real normed space and `L` a discrete `ℤ`-submodule of `E`. For
`0 < c` and any `x : E`, the Gaussian `v ↦ exp (-c ‖x + v‖²)` is summable over `L`
(`ZLattice.summable_exp_neg_mul_norm_add_sq`).

The proof compares the Gaussian with the power `‖x + v‖ ^ r` for `r < -rank L`, whose sum over `L`
converges by Mathlib's `ZLattice.summable_norm_sub_rpow`: the Gaussian decays faster than every
power, and `‖x + v‖ → ∞` along the cofinite filter of `L` because `L` is discrete and closed.

This is the majorant behind the convergence of the theta series of a lattice, a sum of
`exp (π i ‖x + v‖² τ)` over `L` whose terms have norm `exp (-π ‖x + v‖² im τ)`.

Mathlib's `ZLattice.summable_norm_rpow` (`∑ ℓ ∈ L, ‖ℓ‖ ^ r` converges for `r < -rank L`) is the
common source of the power bounds below: shifting the base by one keeps the sum convergent
(`ZLattice.summable_one_add_norm_rpow`), and the bounds over the integer vectors are read off the
standard lattice.

For a finite index type `d`, the integer vectors `d → ℤ` are the standard lattice
`ℤ^d ⊆ ℝ^d`, so summability over them is summability over that lattice
(`TauCeti.summable_pi_int_iff_summable_span`, in `TauCeti.Algebra.Module.ZLattice.Basic`). Read
with the sup norm on `d → ℤ`, the power sum `∑ n, ‖n‖ ^ r` converges for `r < -card d`
(`TauCeti.summable_pi_int_norm_rpow`). This is the majorant used to sum Fourier coefficients on
the torus `(ℝ / ℤ)^d`.

## Main statements

* `ZLattice.summable_exp_neg_mul_norm_add_sq`: `∑ v ∈ L, exp (-c ‖x + v‖²)` converges for
  `0 < c`.
* `ZLattice.discreteTopology_of_summable_exp_neg_mul_norm_add_sq`: the converse, a subgroup `L`
  of a normed group over which some function `v ↦ exp (-c ‖x + v‖²)`, `c : ℝ`, is summable is
  discrete.
* `ZLattice.summable_one_add_norm_rpow`: `∑ ℓ ∈ L, (1 + ‖ℓ‖) ^ r` converges for real
  `r < -rank L`; `ZLattice.summable_one_add_norm_pow_inv` specialises it to `r = -k` for a natural
  number `k` exceeding the rank, written `((1 + ‖ℓ‖) ^ k)⁻¹`.
* `ZLattice.summable_one_add_norm_pow_mul_norm_of_decay`: a function decaying faster than every
  power of `1 + ‖x‖` is summable along `L` against every power of `1 + ‖ℓ‖`.
* `ZLattice.exists_tsum_one_add_norm_add_smul_pow_inv_le`: the sums
  `∑ ℓ ∈ L, (1 + ‖v + h ℓ‖) ^ (-k)` over the translates of the scaled lattice `h L` are at most
  `C (min 1 h) ^ (-k)`, uniformly in `h > 0` and `v`; `ZLattice.exists_tsum_add_smul_le` is the
  resulting comparison test.
* `TauCeti.summable_pi_int_norm_rpow`: `∑ n : d → ℤ, ‖n‖ ^ r` converges for `r < -card d`.
* `TauCeti.summable_pi_int_one_add_norm_rpow`: `∑ n : d → ℤ, (1 + ‖n‖) ^ r` converges for real
  `r < -card d`; `TauCeti.summable_pi_int_one_add_norm_pow_inv` specialises it to `r = -k` for a
  natural number `k` exceeding `card d`, written `((1 + ‖n‖) ^ k)⁻¹`.
-/

public section

open Filter Asymptotics Topology

namespace ZLattice

section Discrete

variable {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)

/-- If `v ↦ exp (-c ‖γ + v‖²)` is summable over a subgroup `L` of a normed group for some
`c : ℝ`, then `L` is discrete. The terms are continuous in `v`, positive at `0` and tend to `0`
along the cofinite filter, so `0` is isolated (`Filter.Tendsto.isOpen_singleton_of_cofinite`). -/
theorem discreteTopology_of_summable_exp_neg_mul_norm_add_sq (γ : E) {c : ℝ}
    (h : Summable fun v : L => Real.exp (-c * ‖γ + (v : E)‖ ^ 2)) : DiscreteTopology L :=
  discreteTopology_of_isOpen_singleton_zero <|
    h.tendsto_cofinite_zero.isOpen_singleton_of_cofinite (by fun_prop) (Real.exp_pos _).ne'

end Discrete

/-- If `‖u‖ ≤ ‖u + y‖`, then `1 + ‖u + y‖` is at least half of `1 + ‖y‖`, and a dilation by `h`
decreases `1 + ‖u + y‖` at most by the factor `min 1 h`. -/
private theorem min_mul_one_add_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) {u y : E} (hu : ‖u‖ ≤ ‖u + y‖) :
    min 1 h * (1 + ‖y‖) ≤ 2 * (1 + ‖h • (u + y)‖) := by
  rcases le_or_gt h 0 with hh | hh
  · exact (mul_nonpos_of_nonpos_of_nonneg ((min_le_right 1 h).trans hh) (by positivity)).trans
      (by positivity)
  have hy : ‖y‖ ≤ ‖u + y‖ + ‖u‖ := by simpa using norm_sub_le (u + y) u
  have h₁ : min 1 h * ‖u + y‖ ≤ h * ‖u + y‖ := by gcongr; exact min_le_right _ _
  have h₂ : min 1 h * ‖y‖ ≤ min 1 h * (2 * ‖u + y‖) := by gcongr; linarith
  rw [norm_smul, Real.norm_of_nonneg hh.le]
  linarith [min_le_left 1 h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- For `0 < c`, the Gaussian `v ↦ exp (-c ‖x + v‖²)` is summable over a discrete subgroup `L` of
a finite-dimensional real normed space, for every centre `-x`. -/
theorem summable_exp_neg_mul_norm_add_sq {c : ℝ} (hc : 0 < c) (x : E) :
    Summable fun v : L => Real.exp (-c * ‖x + (v : E)‖ ^ 2) := by
  -- Compare with `‖v - (-x)‖ ^ r` for an exponent `r` below `-rank L`.
  set r : ℝ := -(Module.finrank ℤ L + 1 : ℝ)
  have hr : r < -(Module.finrank ℤ L : ℝ) := by simp [r]
  have hemb : IsClosedEmbedding fun v : L => x + (v : E) :=
    (Homeomorph.addLeft x).isClosedEmbedding.comp
      (L.toAddSubgroup.isClosed_of_discreteTopology.isClosedEmbedding_subtypeVal)
  have htend : Tendsto (fun v : L => ‖x + (v : E)‖) cofinite atTop :=
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding hemb
  refine summable_of_isBigO (summable_norm_sub_rpow L r hr (-x)) ?_
  have key := ((rexp_neg_quadratic_isLittleO_rpow_atTop (neg_lt_zero.mpr hc) 0 r).isBigO
    |>.comp_tendsto htend)
  simpa [Function.comp_def, sub_neg_eq_add, add_comm] using key

/-- On a discrete subgroup of a finite-dimensional real inner product space, the Gaussian
`exp (-c ‖v‖²)` of any scale `0 < c` weighted by the cosine `cos (2π ⟪v, u⟫)` is summable. -/
theorem summable_exp_mul_cos {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (M : Submodule ℤ F) [DiscreteTopology M] {c : ℝ} (hc : 0 < c) (u : F) :
    Summable fun x : M ↦
      Real.exp (-c * ‖(x : F)‖ ^ 2) * Real.cos (2 * Real.pi * inner ℝ (x : F) u) := by
  have hs : Summable fun x : M ↦ Real.exp (-c * ‖(x : F)‖ ^ 2) := by
    simpa only [zero_add] using summable_exp_neg_mul_norm_add_sq M hc 0
  refine hs.of_norm_bounded fun x ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)

/-- On a discrete subgroup `L` of a finite-dimensional real normed space, `(1 + ‖ℓ‖) ^ r` is
summable for every real `r < -rank L`. This shifts the base of Mathlib's
`ZLattice.summable_norm_rpow` by one (`Summable.const_add_rpow`). -/
theorem summable_one_add_norm_rpow (r : ℝ) (hr : r < -Module.finrank ℤ L) :
    Summable fun ℓ : L ↦ (1 + ‖(ℓ : E)‖) ^ r := by
  have h := (summable_norm_rpow L r hr).const_add_rpow
    (hr.le.trans (neg_nonpos.2 (Nat.cast_nonneg _)))
    ((eventually_cofinite_ne 0).mono fun ℓ hℓ ↦ norm_pos_iff.2 hℓ) 1
  simpa only [Submodule.norm_coe] using h

/-- On a discrete subgroup `L` of a finite-dimensional real normed space, `((1 + ‖ℓ‖) ^ r)⁻¹` is
summable as soon as the natural number `r` exceeds the rank of `L`. -/
theorem summable_one_add_norm_pow_inv {r : ℕ} (hr : Module.finrank ℤ L < r) :
    Summable fun ℓ : L ↦ ((1 + ‖(ℓ : E)‖) ^ r)⁻¹ :=
  (summable_one_add_norm_rpow L (-r) (neg_lt_neg (by exact_mod_cast hr))).congr fun ℓ ↦ by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- A function on `E` decaying faster than every power of `1 + ‖x‖` is summable along a discrete
subgroup `L` against every power of `1 + ‖ℓ‖`. -/
theorem summable_one_add_norm_pow_mul_norm_of_decay {F : Type*} [SeminormedAddCommGroup F]
    {f : E → F} (hf : ∀ N : ℕ, ∃ C, ∀ x, (1 + ‖x‖) ^ N * ‖f x‖ ≤ C) (k : ℕ) :
    Summable fun ℓ : L ↦ (1 + ‖(ℓ : E)‖) ^ k * ‖f ℓ‖ := by
  set r := Module.finrank ℤ L + 1
  obtain ⟨C, hC⟩ := hf (k + r)
  have hsum := summable_one_add_norm_pow_inv L (r := r) (by omega)
  refine (hsum.mul_left C).of_nonneg_of_le (fun ℓ ↦ by positivity) fun ℓ ↦ ?_
  have hpos : 0 < (1 + ‖(ℓ : E)‖) ^ r := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_right_comm, ← pow_add]
  exact hC ℓ

/-- For a natural number `k` larger than the rank of a discrete subgroup `L` and for `h > 0`, the
series `∑ ℓ, (1 + ‖v + h ℓ‖) ^ (-k)` converges, and its sum is at most `C (min 1 h) ^ (-k)` with `C`
independent of `h` and `v`. -/
theorem exists_tsum_one_add_norm_add_smul_pow_inv_le {k : ℕ} (hk : Module.finrank ℤ L < k) :
    ∃ C, ∀ h : ℝ, 0 < h → ∀ v : E,
      Summable (fun ℓ : L ↦ ((1 + ‖v + h • (ℓ : E)‖) ^ k)⁻¹) ∧
        min 1 h ^ k * ∑' ℓ : L, ((1 + ‖v + h • (ℓ : E)‖) ^ k)⁻¹ ≤ C := by
  have hsum := summable_one_add_norm_pow_inv L hk
  refine ⟨2 ^ k * ∑' ℓ : L, ((1 + ‖(ℓ : E)‖) ^ k)⁻¹, fun h hh v ↦ ?_⟩
  -- Translate the sum by a vector `x` of `L` closest to `h⁻¹ • v`.
  obtain ⟨x, hxL, hx⟩ := L.toAddSubgroup.isClosed_of_discreteTopology.exists_infDist_eq_dist
    ⟨0, L.zero_mem⟩ (h⁻¹ • v)
  have hmin (y : L) : ‖h⁻¹ • v - x‖ ≤ ‖h⁻¹ • v - x + y‖ := by
    rw [← dist_eq_norm, ← hx, sub_add, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (L.sub_mem hxL y.property)
  have hhk : 0 < min 1 h ^ k := pow_pos (lt_min one_pos hh) k
  let e : L ≃ L := Equiv.addLeft ⟨x, hxL⟩
  have hsum' := e.summable_iff.2 hsum
  have hle (ℓ : L) : ((1 + ‖v + h • (ℓ : E)‖) ^ k)⁻¹ ≤
      (min 1 h ^ k)⁻¹ * 2 ^ k * ((1 + ‖(e ℓ : E)‖) ^ k)⁻¹ := by
    have hv : v + h • (ℓ : E) = h • ((h⁻¹ • v - x) + (e ℓ : E)) := by
      rw [Equiv.coe_addLeft, Submodule.coe_add, ← add_assoc, sub_add_cancel, smul_add,
        smul_inv_smul₀ hh.ne']
    have := pow_le_pow_left₀ (by positivity) (min_mul_one_add_norm_le h (hmin (e ℓ))) k
    rw [← hv, mul_pow, mul_pow] at this
    field_simp
    linarith
  have hsum'' := (hsum'.mul_left ((min 1 h ^ k)⁻¹ * 2 ^ k)).of_nonneg_of_le
    (fun ℓ ↦ by positivity) hle
  refine ⟨hsum'', ?_⟩
  calc _ ≤ min 1 h ^ k * ((min 1 h ^ k)⁻¹ * 2 ^ k * ∑' ℓ : L, ((1 + ‖(e ℓ : E)‖) ^ k)⁻¹) := by
        rw [← tsum_mul_left (a := (min 1 h ^ k)⁻¹ * 2 ^ k)]
        exact mul_le_mul_of_nonneg_left (hsum''.tsum_le_tsum hle (hsum'.mul_left _)) hhk.le
    _ = _ := by
        rw [e.tsum_eq fun ℓ : L ↦ ((1 + ‖(ℓ : E)‖) ^ k)⁻¹]
        field_simp

/-- If `0 ≤ g x ≤ A (min 1 h) ^ k (1 + ‖x‖) ^ (-k)` for some `k` larger than the rank of a discrete
subgroup `L`, then the sum of `g` over `v + h L` is at most `C A`, with `C` independent of `h > 0`,
`v`, `g` and `A`. -/
theorem exists_tsum_add_smul_le {k : ℕ} (hk : Module.finrank ℤ L < k) :
    ∃ C, ∀ h : ℝ, 0 < h → ∀ v : E, ∀ (g : E → ℝ) (A : ℝ), (∀ x, 0 ≤ g x) →
      (∀ x, g x ≤ A * min 1 h ^ k * ((1 + ‖x‖) ^ k)⁻¹) →
        ∑' ℓ : L, g (v + h • (ℓ : E)) ≤ C * A := by
  obtain ⟨C, hC⟩ := exists_tsum_one_add_norm_add_smul_pow_inv_le L hk
  refine ⟨C, fun h hh v g A hg₀ hg ↦ ?_⟩
  have hA : 0 ≤ A := by
    have hmin : 0 < min 1 h ^ k := pow_pos (lt_min one_pos hh) k
    have h₀ := (hg₀ 0).trans (hg 0)
    rw [norm_zero, add_zero, one_pow, inv_one, mul_one] at h₀
    exact nonneg_of_mul_nonneg_left h₀ hmin
  obtain ⟨hs, hle⟩ := hC h hh v
  have hs' := (hs.mul_left (A * min 1 h ^ k)).of_nonneg_of_le (fun _ ↦ hg₀ _) fun _ ↦ hg _
  refine (hs'.tsum_le_tsum (fun _ ↦ hg _) (hs.mul_left _)).trans ?_
  rw [tsum_mul_left, mul_assoc, mul_comm C]
  gcongr

end ZLattice

namespace TauCeti

/-- The sup norms of the integer vectors `n : d → ℤ` satisfy `∑ n, ‖n‖ ^ r < ∞` when
`r < -card d`. Here `‖0‖ ^ r = 0`. -/
theorem summable_pi_int_norm_rpow {d : Type*} [Fintype d] (r : ℝ) (hr : r < -Fintype.card d) :
    Summable fun n : d → ℤ ↦ ‖n‖ ^ r := by
  have hL := ZLattice.summable_norm_rpow (Submodule.span ℤ (Set.range (Pi.basisFun ℝ d))) r
    (by rwa [ZLattice.rank ℝ, Module.finrank_fintype_fun_eq_card])
  simp only [← Submodule.norm_coe] at hL
  simpa only [pi_norm_intCast] using
    (summable_pi_int_iff_summable_span (f := fun x ↦ ‖x‖ ^ r)).2 hL

/-- The series `∑ n, (1 + ‖n‖) ^ r` over the integer vectors `n : d → ℤ`, with the sup norm,
converges for every real `r < -card d`. -/
theorem summable_pi_int_one_add_norm_rpow {d : Type*} [Fintype d] (r : ℝ)
    (hr : r < -Fintype.card d) : Summable fun n : d → ℤ ↦ (1 + ‖n‖) ^ r := by
  have hL := ZLattice.summable_one_add_norm_rpow
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ d))) r
    (by rwa [ZLattice.rank ℝ, Module.finrank_fintype_fun_eq_card])
  simpa only [pi_norm_intCast] using
    (summable_pi_int_iff_summable_span (f := fun x ↦ (1 + ‖x‖) ^ r)).2 hL

/-- The series `∑ n, ((1 + ‖n‖) ^ r)⁻¹` over the integer vectors `n : d → ℤ`, with the sup norm,
converges once the natural number `r` exceeds `card d`. -/
theorem summable_pi_int_one_add_norm_pow_inv {d : Type*} [Fintype d] {r : ℕ}
    (hr : Fintype.card d < r) : Summable fun n : d → ℤ ↦ ((1 + ‖n‖) ^ r)⁻¹ := by
  have hL := ZLattice.summable_one_add_norm_pow_inv
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ d)))
    (by rwa [ZLattice.rank ℝ, Module.finrank_fintype_fun_eq_card])
  simpa only [pi_norm_intCast] using
    (summable_pi_int_iff_summable_span (f := fun x ↦ ((1 + ‖x‖) ^ r)⁻¹)).2 hL

end TauCeti
