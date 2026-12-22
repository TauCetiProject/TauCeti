/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.Fourier.DiscreteHilbert
import TauCeti.NumberTheory.Harmonic.Basic

/-!
# Finite sections of the discrete Hilbert transform and triangular truncation

The `n × n` section of the discrete Hilbert transform is the matrix with entries
`(i - j)⁻¹`, with zero diagonal. As an operator on `EuclideanSpace 𝕜 (Fin n)` it has norm at most
`π`, uniformly in `n`, by Hilbert's inequality `TauCeti.sum_norm_sum_div_intCast_sub_sq_le`.

Its lower triangular part, the entries with `j ≤ i`, has norm at least `H_n - 1`, where `H_n` is
the `n`-th harmonic number. The all-ones vector gives this bound: the entries of the lower
triangle add up to `∑_{i < n} H_i = n H_n - n`. Hence triangular truncation is not uniformly
bounded on the operators on `ℓ²_n`: its norm is at least `(log n - 1) / π`. This logarithmic
growth is the obstruction behind the failure of triangular truncation on the compact and
trace-class operators on `ℓ²`.

## Main results

* `TauCeti.norm_toEuclideanCLM_inv_sub_le`: the finite section has norm at most `π`.
* `TauCeti.harmonic_sub_one_le_norm_toEuclideanCLM_lower_inv_sub`: its lower triangle has norm
  at least `H_n - 1`.
* `TauCeti.exists_norm_le_pi_and_log_sub_one_le_norm_lowerTriangle`: some operator of norm at
  most `π` on `EuclideanSpace 𝕜 (Fin n)` has a lower triangle of norm at least `log n - 1`.

## References

* S. Kwapień and A. Pełczyński, *The main triangle projection in matrix spaces and its
  applications*, Studia Math. **34** (1970), 43–68.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume II*,
  Springer, 2017, §7.5.
-/

public section

open Matrix Finset
open scoped Real InnerProductSpace

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The `n × n` section `(i - j)⁻¹` of the discrete Hilbert transform has operator norm at most
`π` on `EuclideanSpace 𝕜 (Fin n)`. Its diagonal vanishes since `0⁻¹ = 0`. -/
theorem norm_toEuclideanCLM_inv_sub_le (n : ℕ) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (of fun i j : Fin n ↦ (((i : ℕ) : 𝕜) - (j : ℕ))⁻¹)‖ ≤
      π := by
  refine ContinuousLinearMap.opNorm_le_bound _ Real.pi_pos.le fun x ↦ ?_
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  -- Transport the coordinates to the integers and apply Hilbert's inequality there.
  let e : Fin n ↪ ℤ := ⟨fun i ↦ ((i : ℕ) : ℤ), Nat.cast_injective.comp Fin.val_injective⟩
  let v : ℤ → 𝕜 := Function.extend e (fun j ↦ x j) 0
  have hv (j : Fin n) : v (e j) = x j := e.injective.extend_apply _ _ _
  have h := sum_norm_sum_div_intCast_sub_sq_le (univ.map e) (univ.map e) v
  simp only [sum_map, hv] at h
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  convert h using 4 with i _ j _
  simp [e, mulVec, dotProduct, div_eq_inv_mul, Function.Embedding.coeFn_mk, Int.cast_natCast]

/-- Each lower triangular row sum of the kernel `(i - j)⁻¹` is a harmonic number:
`∑_{j ≤ i} (i - j)⁻¹ = H_i`, the term `j = i` being `0⁻¹ = 0`. -/
private theorem sum_range_succ_inv_sub (i : ℕ) :
    ∑ j ∈ range (i + 1), ((i : ℝ) - j)⁻¹ = harmonic i := by
  rw [← sum_range_reflect, cast_harmonic_eq_sum_range, sum_range_succ']
  push_cast
  simp only [Nat.sub_zero, sub_self, _root_.inv_zero, add_zero]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [Nat.cast_sub (by simp at hj; omega)]
  push_cast
  ring_nf

/-- The lower triangular part of the `n × n` section of the discrete Hilbert transform, the
entries `(i - j)⁻¹` with `j ≤ i`, has operator norm at least `H_n - 1`. -/
theorem harmonic_sub_one_le_norm_toEuclideanCLM_lower_inv_sub (n : ℕ) :
    (harmonic n : ℝ) - 1 ≤ ‖toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)
      (of fun i j : Fin n ↦ if j ≤ i then (((i : ℕ) : 𝕜) - (j : ℕ))⁻¹ else 0)‖ := by
  set T := toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)
      (of fun i j : Fin n ↦ if j ≤ i then (((i : ℕ) : 𝕜) - (j : ℕ))⁻¹ else 0)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  -- Test `T` against the all-ones vector `u`, of norm `√n`.
  let u : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 fun _ ↦ 1
  have hu : ‖u‖ ^ 2 = n := by simp [u, EuclideanSpace.norm_sq_eq]
  have hrow (i : Fin n) : ∑ j : Fin n, (if j ≤ i then (((i : ℕ) : 𝕜) - (j : ℕ))⁻¹ else 0) =
      ((harmonic (i : ℕ) : ℝ) : 𝕜) := by
    simp_rw [Fin.le_iff_val_le_val]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j ≤ (i : ℕ) then (((i : ℕ) : 𝕜) - j)⁻¹ else 0) n,
      ← sum_filter]
    have hf : (range n).filter (· ≤ (i : ℕ)) = range ((i : ℕ) + 1) := by
      ext j; simp only [mem_filter, mem_range]; omega
    rw [hf, ← sum_range_succ_inv_sub]
    push_cast
    rfl
  have hinner : ⟪u, T u⟫_𝕜 = ((n * harmonic n - n : ℝ) : 𝕜) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [T, u, ofLp_toEuclideanCLM, dotProduct, mulVec, of_apply, Pi.star_apply, star_one,
      mul_one, hrow]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((harmonic i : ℝ) : 𝕜)) n, ← RCLike.ofReal_sum]
    exact_mod_cast congrArg (fun q : ℚ ↦ ((q : ℝ) : 𝕜)) (sum_range_harmonic n)
  have hle : n * (harmonic n : ℝ) - n ≤ n * ‖T‖ := by
    calc n * (harmonic n : ℝ) - n ≤ ‖⟪u, T u⟫_𝕜‖ := by
          rw [hinner, RCLike.norm_ofReal]; exact le_abs_self _
      _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := (norm_inner_le_norm _ _).trans (by gcongr; exact T.le_opNorm u)
      _ = n * ‖T‖ := by rw [← hu]; ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

/-- **Triangular truncation is unbounded on operator matrices.** On `EuclideanSpace 𝕜 (Fin n)`
there is an operator `B` of norm at most `π` whose lower triangular part `T`, the matrix entries
of `B` with `j ≤ i` and zeros elsewhere, has norm at least `log n - 1`. -/
theorem exists_norm_le_pi_and_log_sub_one_le_norm_lowerTriangle (n : ℕ) :
    ∃ B T : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n),
      ‖B‖ ≤ π ∧ Real.log n - 1 ≤ ‖T‖ ∧
      ∀ i j, T (EuclideanSpace.single j 1) i =
        if j ≤ i then B (EuclideanSpace.single j 1) i else 0 := by
  refine ⟨_, _, norm_toEuclideanCLM_inv_sub_le n,
    le_trans ?_ (harmonic_sub_one_le_norm_toEuclideanCLM_lower_inv_sub n), fun i j ↦ ?_⟩
  · gcongr
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have h : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hn) (by push_cast; linarith)
    exact h.trans (log_add_one_le_harmonic n)
  · simp [ofLp_toEuclideanCLM]

end TauCeti
