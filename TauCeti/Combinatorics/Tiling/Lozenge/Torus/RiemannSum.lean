/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.CharacteristicFunction
public import TauCeti.Combinatorics.Tiling.Lozenge.GoodTorusSizes
public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Fourier
import TauCeti.Analysis.SpecialFunctions.Trigonometric.CosSub
import TauCeti.Combinatorics.Tiling.Lozenge.InverseKernel
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.MeasureTheory.Integral.PartitionRiemannSum
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Convergence of the inverse twisted Kasteleyn matrices along good torus sizes

For liquid type weights `w = (w₁, w₂, w₃)`, the entries of `K_{ab}⁻¹` on the `n₁ × n₂` torus are
the Riemann sums `(n₁ n₂)⁻¹ ∑ z₁^{d₁} z₂^{d₂} / (w₃ + w₂ z₁ + w₁ z₂⁻¹)` over `z₁^{n₁} = (−1)^a`,
`z₂^{n₂} = (−1)^b`, of the integral
`G_w(d) = (4π²)⁻¹ ∫∫ e^{i(d₁θ + d₂φ)} / P_w(θ, φ) dθ dφ` (`TauCeti.lozengeKernel`), sampled at the
grid points `(π(2j₁ + a)/n₁, π(2j₂ + b)/n₂)`. The integrand is unbounded at the two zeros
`±(θ₀, φ₀)` of `P_w`, so the sums converge only if the grid stays away from the zeros. This holds
when `n₁` is a good torus size for `θ₀` (`TauCeti.goodTorusSizes`):

* every grid point has `|P_w| ≥ c n₁^{−3/2}`, with the explicit constant
  `c = 2 w₂ w₃ sin θ₀ / (π (w₁ + w₂ + w₃))`
  (`TauCeti.mul_inv_le_norm_lozengeCharFun_of_mem_goodTorusSizes`). In particular
  `det K_{ab} ≠ 0` for every good `n₁`, every `n₂` and all twists
  (`TauCeti.det_twistedKasteleyn_ne_zero_of_mem_goodTorusSizes`);
* for `n₁ → ∞` in the good sizes with `n₁ / n₂` bounded, the Riemann sums converge to `G_w(d)`
  (`TauCeti.IsLiquidWeights.tendsto_sum_twistedRoot`), and hence so do the entries
  `K_{ab}⁻¹(B(v'), W(v))` with `v' − v = d`
  (`TauCeti.IsLiquidWeights.tendsto_inv_twistedKasteleyn`). The limit does not depend on the
  twists `a`, `b`.

For the convergence, let `p` be the grid point of the cell of a point `x`. As `P_w` is Lipschitz
and the cells have diameter `O(1/n₁)`, `|P_w(x)| ≤ |P_w(p)| + O(1/n₁)`, and by the lower bound
`1/n₁` is at most a multiple of `|P_w(p)|^{2/3}`. So `1/|P_w(p)|` is at most a multiple of
`|P_w(x)|^{−3/2}`. This is integrable over the torus, because the zeros of `P_w` in the plane are
nondegenerate and `3/2 < 2`, and the dominated convergence theorem applies.

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Lemma 4.7 and the argument after it.
* R. Kenyon, A. Okounkov, S. Sheffield, *Dimers and amoebae*, Ann. of Math. 163 (2006),
  Theorem 4.3.
* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Section 6.1.
-/

public section

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology Function

namespace TauCeti

variable {w₁ w₂ w₃ : ℝ}

/-! ### The characteristic function on the grid of a good torus size -/

/-- For a good torus size `n` for `θ₀` and `j ∈ ℤ`, the points `±θ₀ + 2πm`, `m ∈ ℤ`, are farther
than `n^{−3/2}` from `πj/n`. -/
private theorem inv_lt_abs_of_mem_goodTorusSizes {θ₀ : ℝ} {n : ℕ} (hn : n ∈ goodTorusSizes θ₀)
    (j m : ℤ) : ((n : ℝ) * √n)⁻¹ < |Real.pi * j / n - θ₀ - 2 * Real.pi * m| ∧
      ((n : ℝ) * √n)⁻¹ < |Real.pi * j / n + θ₀ - 2 * Real.pi * m| := by
  obtain ⟨hn1, hn⟩ := mem_goodTorusSizes.1 hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn1)
  refine ⟨(hn (j - 2 * m * n)).trans_eq ?_, (hn (2 * m * n - j)).trans_eq ?_⟩
  · rw [abs_sub_comm]
    congr 1
    push_cast
    field_simp
    ring
  · congr 1
    push_cast
    field_simp
    ring

/-- **The grid of a good torus size avoids the zeros of `P_w`.** For a good torus size `n` for the
zero angle `θ₀`, at the angles `θ = πj/n` and for every `φ`, `|P_w(θ, φ)| ≥ c n^{−3/2}` with
`c = 2 |w₂ w₃| sin θ₀ / (π (|w₁| + |w₂| + |w₃|))`, which is positive for liquid weights. -/
theorem mul_inv_le_norm_lozengeCharFun_of_mem_goodTorusSizes {n : ℕ}
    (hn : n ∈ goodTorusSizes (lozengeZeroAngleFst w₁ w₂ w₃)) (j : ℤ) (φ : ℝ) :
    2 * |w₂ * w₃| * Real.sin (lozengeZeroAngleFst w₁ w₂ w₃) / (Real.pi * (|w₁| + |w₂| + |w₃|)) *
        ((n : ℝ) * √n)⁻¹ ≤ ‖lozengeCharFun w₁ w₂ w₃ (Real.pi * j / n) φ‖ := by
  set θ₀ := lozengeZeroAngleFst w₁ w₂ w₃
  have hcos := Real.abs_sin_mul_div_pi_le_abs_cos_sub_cos (x := Real.pi * j / n) (y := θ₀)
    (fun m => (inv_lt_abs_of_mem_goodTorusSizes hn j m).1.le)
    (fun m => (inv_lt_abs_of_mem_goodTorusSizes hn j m).2.le)
  rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc (lozengeZeroAngleFst_mem_Icc w₁ w₂ w₃))] at hcos
  have h := (mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2 * |w₂ * w₃|)).trans
    (mul_abs_cos_sub_cos_le_mul_norm_lozengeCharFun w₁ w₂ w₃ (Real.pi * j / n) φ)
  rcases (by positivity : 0 ≤ |w₁| + |w₂| + |w₃|).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, div_zero, zero_mul]
    exact norm_nonneg _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc 2 * |w₂ * w₃| * Real.sin θ₀ * ((n : ℝ) * √n)⁻¹
      = Real.pi * (2 * |w₂ * w₃| * (Real.sin θ₀ * ((n : ℝ) * √n)⁻¹ / Real.pi)) := by
        field_simp
    _ ≤ Real.pi * ((|w₁| + |w₂| + |w₃|) * ‖lozengeCharFun w₁ w₂ w₃ (Real.pi * j / n) φ‖) :=
        mul_le_mul_of_nonneg_left h Real.pi_pos.le
    _ = _ := by ring

/-- For `w₂, w₃ ≠ 0` and a good torus size `n`, `P_w` does not vanish at the angles
`θ = πj/n`. -/
theorem lozengeCharFun_ne_zero_of_mem_goodTorusSizes (h₂ : w₂ ≠ 0) (h₃ : w₃ ≠ 0) {n : ℕ}
    (hn : n ∈ goodTorusSizes (lozengeZeroAngleFst w₁ w₂ w₃)) (j : ℤ) (φ : ℝ) :
    lozengeCharFun w₁ w₂ w₃ (Real.pi * j / n) φ ≠ 0 := by
  intro h
  -- At a zero `cos θ = cos θ₀`, so `θ = ±θ₀ + 2πm`.
  have hcos := cos_eq_of_lozengeCharFun_eq_zero h₂ h₃ h
  have hcos' : Real.cos (lozengeZeroAngleFst w₁ w₂ w₃) = Real.cos (Real.pi * j / n) := by
    rw [lozengeZeroAngleFst_def, ← hcos,
      Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)]
  have hpos : 0 ≤ ((n : ℝ) * √n)⁻¹ := by positivity
  obtain ⟨m, hm | hm⟩ := Real.cos_eq_cos_iff.1 hcos'
  · refine (hpos.trans_lt (inv_lt_abs_of_mem_goodTorusSizes hn j m).1).ne' ?_
    rw [hm, abs_eq_zero]
    ring
  · refine (hpos.trans_lt (inv_lt_abs_of_mem_goodTorusSizes hn j m).2).ne' ?_
    rw [hm, abs_eq_zero]
    ring

/-- The eigenvalue `w₃ + w₂ z₁ + w₁ z₂⁻¹` of `K_{ab}` at the twisted roots `z₁ = e^{iθ}`,
`z₂ = e^{iφ}` is `P_w(θ, φ)`. -/
theorem lozengeCharFun_twistedRoot (w₁ w₂ w₃ : ℝ) {n₁ n₂ : ℕ} (a b : Fin 2)
    (j : Fin n₁ × Fin n₂) :
    lozengeCharFun w₁ w₂ w₃ (Real.pi * (2 * (j.1 : ℕ) + (a : ℕ)) / n₁)
        (Real.pi * (2 * (j.2 : ℕ) + (b : ℕ)) / n₂) =
      w₃ + w₂ * twistedRoot n₁ a j.1 + w₁ * (twistedRoot n₂ b j.2)⁻¹ := by
  rw [lozengeCharFun_def, twistedRoot_eq_exp, twistedRoot_eq_exp, ← Complex.exp_neg]

/-- For `w₂, w₃ ≠ 0` and a good torus size `n₁`, no eigenvalue of `K_{ab}` vanishes. -/
theorem add_twistedRoot_ne_zero_of_mem_goodTorusSizes (h₂ : w₂ ≠ 0) (h₃ : w₃ ≠ 0) {n₁ n₂ : ℕ}
    (hn : n₁ ∈ goodTorusSizes (lozengeZeroAngleFst w₁ w₂ w₃)) (a b : Fin 2)
    (j : Fin n₁ × Fin n₂) :
    (w₃ : ℂ) + w₂ * twistedRoot n₁ a j.1 + w₁ * (twistedRoot n₂ b j.2)⁻¹ ≠ 0 := by
  rw [← lozengeCharFun_twistedRoot]
  exact_mod_cast lozengeCharFun_ne_zero_of_mem_goodTorusSizes h₂ h₃ hn (2 * (j.1 : ℕ) + (a : ℕ))
    (Real.pi * (2 * (j.2 : ℕ) + (b : ℕ)) / n₂)

/-- **`det K_{ab} ≠ 0` for good torus sizes.** For type weights with `w₂, w₃ ≠ 0`, in particular
for liquid ones, a good torus size `n₁` for the zero angle `θ₀` and any `n₂`, all four twisted
Kasteleyn matrices are invertible. -/
theorem det_twistedKasteleyn_ne_zero_of_mem_goodTorusSizes {w : Fin 3 → ℝ} (h₂ : w 1 ≠ 0)
    (h₃ : w 2 ≠ 0) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn : n₁ ∈ goodTorusSizes (lozengeZeroAngleFst (w 0) (w 1) (w 2))) (a b : Fin 2) :
    (twistedKasteleyn n₁ n₂ (fun e => w e.k) a b).det ≠ 0 := by
  rw [← ofReal_ne_zero, det_twistedKasteleyn_typeWeight]
  exact Finset.prod_ne_zero_iff.2 fun j _ =>
    add_twistedRoot_ne_zero_of_mem_goodTorusSizes h₂ h₃ hn a b j

/-! ### The cells of the grid -/

/-- The `j`-th of the `n` cells of length `2π/n` of `(0, 2π]`. -/
private def gridCell (n : ℕ) (j : Fin n) : Set ℝ :=
  Ioc (2 * Real.pi * (j : ℕ) / n) (2 * Real.pi * ((j : ℕ) + 1 : ℕ) / n)

private theorem monotone_gridCell_endpoint (n : ℕ) :
    Monotone fun i : ℕ => 2 * Real.pi * (i : ℝ) / n := fun i i' h => by
  have : (i : ℝ) ≤ i' := by exact_mod_cast h
  dsimp only
  gcongr

private theorem iUnion_gridCell {n : ℕ} (hn : n ≠ 0) :
    ⋃ j, gridCell n j = Ioc 0 (2 * Real.pi) := by
  have h := (monotone_gridCell_endpoint n).biUnion_Ico_Ioc_map_succ 0 n
  rw [Nat.cast_zero, mul_zero, zero_div, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hn)] at h
  rw [← h]
  ext x
  simp only [mem_iUnion, gridCell, exists_prop, mem_Ico, Nat.zero_le, true_and]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, j.isLt, hj⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩

private theorem gridCell_subset {n : ℕ} (j : Fin n) : gridCell n j ⊆ Ioc 0 (2 * Real.pi) :=
  (subset_iUnion _ j).trans_eq (iUnion_gridCell j.pos.ne')

private theorem measurableSet_gridCell (n : ℕ) (j : Fin n) : MeasurableSet (gridCell n j) :=
  measurableSet_Ioc

private theorem pairwise_disjoint_gridCell (n : ℕ) : Pairwise (Disjoint on gridCell n) :=
  fun _ _ h => (monotone_gridCell_endpoint n).pairwise_disjoint_on_Ioc_succ
    fun e => h (Fin.ext e)

private theorem volume_real_gridCell {n : ℕ} (j : Fin n) :
    volume.real (gridCell n j) = 2 * Real.pi / n := by
  rw [gridCell, Real.volume_real_Ioc_of_le (monotone_gridCell_endpoint n (Nat.le_succ _))]
  push_cast
  ring

/-- The sample point `π(2j + c)/n` lies in the closure of the `j`-th cell. -/
private theorem abs_sub_le_of_mem_gridCell {n : ℕ} {j : Fin n} {x : ℝ} (hx : x ∈ gridCell n j)
    (c : Fin 2) : |Real.pi * (2 * (j : ℕ) + (c : ℕ)) / n - x| ≤ 2 * Real.pi / n := by
  obtain ⟨h1, h2⟩ := hx
  have hc : ((c : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 c.isLt
  have hpos : 0 ≤ Real.pi / n := by positivity
  have hc0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (c : ℕ)) hpos
  have hc1 := mul_le_mul_of_nonneg_right hc hpos
  have e1 : Real.pi * (2 * (j : ℕ) + (c : ℕ)) / n =
      2 * Real.pi * (j : ℕ) / n + (c : ℕ) * (Real.pi / n) := by ring
  have e2 : 2 * Real.pi * ((j : ℕ) + 1 : ℕ) / n =
      2 * Real.pi * (j : ℕ) / n + 2 * (Real.pi / n) := by push_cast; ring
  have e3 : 2 * Real.pi / n = 2 * (Real.pi / n) := by ring
  rw [e1, e3, abs_le]
  constructor <;> linarith

/-- The grid point `(π(2j₁ + a)/n₁, π(2j₂ + b)/n₂)`. -/
private def gridPoint {n₁ n₂ : ℕ} (a b : Fin 2) (j : Fin n₁ × Fin n₂) : ℝ × ℝ :=
  (Real.pi * (2 * (j.1 : ℕ) + (a : ℕ)) / n₁, Real.pi * (2 * (j.2 : ℕ) + (b : ℕ)) / n₂)

/-- If `n₁ ≤ R n₂`, the grid point of a cell is within `2π(1 + |R|)/n₁` of the points of the
cell. -/
private theorem dist_gridPoint_le {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) {R : ℝ} (hR : (n₁ : ℝ) ≤ R * n₂)
    (a b : Fin 2) {j : Fin n₁ × Fin n₂} {x : ℝ × ℝ}
    (hx : x ∈ gridCell n₁ j.1 ×ˢ gridCell n₂ j.2) :
    dist (gridPoint a b j) x ≤ 2 * Real.pi * (1 + |R|) / n₁ := by
  have h1 : (0 : ℝ) < n₁ := by exact_mod_cast Nat.pos_of_ne_zero hn₁
  have h2 : (0 : ℝ) < n₂ := by exact_mod_cast j.2.pos
  have hR' : (n₁ : ℝ) ≤ |R| * n₂ := hR.trans (by gcongr; exact le_abs_self R)
  have hinv : 2 * Real.pi / n₂ ≤ 2 * Real.pi * |R| / n₁ := by
    rw [div_le_div_iff₀ h2 h1, mul_assoc _ |R|]
    gcongr
  have hsplit : 2 * Real.pi * (1 + |R|) / n₁ = 2 * Real.pi / n₁ + 2 * Real.pi * |R| / n₁ := by
    ring
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hsplit]
  refine max_le ((abs_sub_le_of_mem_gridCell hx.1 a).trans (le_add_of_nonneg_right ?_))
    (((abs_sub_le_of_mem_gridCell hx.2 b).trans hinv).trans (le_add_of_nonneg_left ?_)) <;>
    positivity

/-! ### Convergence of the Riemann sums -/

/-- If `y ≥ c s³`, `P ≤ y + K s²` and `y ≤ S`, then `1/y` is at most a multiple of `P^{−3/2}`. -/
private theorem inv_le_sqrt_mul_rpow {c K S s y P : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hP : 0 < P) (h₁ : c * s ^ 3 ≤ y) (h₂ : P ≤ y + K * s ^ 2) (h₃ : y ≤ S) :
    y⁻¹ ≤ √(4 * (S + K ^ 3 / c ^ 2)) * P ^ (-(3 / 2) : ℝ) := by
  have hy0 : 0 ≤ y := le_trans (by positivity) h₁
  have hy : 0 < y := by
    refine hy0.lt_of_ne fun h => hP.not_ge ?_
    rw [← h] at h₁ h₂
    have hs0 : s = 0 := by
      by_contra hne
      have : 0 < s := hs.lt_of_ne' hne
      exact h₁.not_gt (by positivity)
    simpa [hs0] using h₂
  have hs6 : s ^ 6 ≤ y ^ 2 / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc s ^ 6 * c ^ 2 = (c * s ^ 3) ^ 2 := by ring
      _ ≤ y ^ 2 := by gcongr
  have hcube : P ^ 3 ≤ 4 * (S + K ^ 3 / c ^ 2) * y ^ 2 := by
    calc P ^ 3 ≤ (y + K * s ^ 2) ^ 3 := by gcongr
      _ ≤ 2 ^ (3 - 1) * (y ^ 3 + (K * s ^ 2) ^ 3) := add_pow_le hy0 (by positivity) 3
      _ = 4 * (y * y ^ 2 + K ^ 3 * s ^ 6) := by ring
      _ ≤ 4 * (S * y ^ 2 + K ^ 3 * (y ^ 2 / c ^ 2)) := by gcongr
      _ = _ := by ring
  have hrpow : P ^ (-(3 / 2) : ℝ) = (√(P ^ 3))⁻¹ := by
    rw [Real.rpow_neg hP.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hP.le]
    norm_num
  have hsqrt : √(P ^ 3) ≤ √(4 * (S + K ^ 3 / c ^ 2)) * y := by
    refine (Real.sqrt_le_sqrt hcube).trans_eq ?_
    rw [Real.sqrt_mul (by have := hy0.trans h₃; positivity), Real.sqrt_sq hy0]
  rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (by positivity)),
    inv_mul_le_iff₀ hy, mul_comm y]
  exact hsqrt

/-- **The common integrable bound.** For liquid weights and `R`, there is `C` such that for every
good torus size `n₁ ≤ R n₂` the value of `1 / |P_w|` at the grid point of a cell is at most
`C |P_w(x)|^{−3/2}` at the points `x` of the cell with `P_w(x) ≠ 0`. -/
private theorem IsLiquidWeights.exists_inv_norm_gridPoint_le (hw : IsLiquidWeights w₁ w₂ w₃)
    (R : ℝ) (a b : Fin 2) : ∃ C : ℝ, ∀ {n₁ n₂ : ℕ},
      n₁ ∈ goodTorusSizes (lozengeZeroAngleFst w₁ w₂ w₃) → (n₁ : ℝ) ≤ R * n₂ →
      ∀ (j : Fin n₁ × Fin n₂) (x : ℝ × ℝ), x ∈ gridCell n₁ j.1 ×ˢ gridCell n₂ j.2 →
      lozengeCharFun w₁ w₂ w₃ x.1 x.2 ≠ 0 →
      ‖lozengeCharFun w₁ w₂ w₃ (gridPoint a b j).1 (gridPoint a b j).2‖⁻¹ ≤
        C * ‖lozengeCharFun w₁ w₂ w₃ x.1 x.2‖ ^ (-(3 / 2) : ℝ) := by
  have h1 := hw.pos_fst
  have h2 := hw.pos_snd
  have h3 := hw.pos_thd
  have hsin := Real.sin_pos_of_mem_Ioo hw.lozengeZeroAngleFst_mem_Ioo
  refine ⟨_, fun {n₁ n₂} hn hR j x hx hx0 => inv_le_sqrt_mul_rpow
    (c := 2 * |w₂ * w₃| * Real.sin (lozengeZeroAngleFst w₁ w₂ w₃) /
      (Real.pi * (|w₁| + |w₂| + |w₃|)))
    (K := (w₁ + w₂) * (2 * Real.pi * (1 + |R|))) (S := w₁ + w₂ + w₃) (s := (√n₁)⁻¹)
    (by positivity) (by positivity) (by positivity) (norm_pos_iff.2 hx0) ?_ ?_ ?_⟩
  · have hj := mul_inv_le_norm_lozengeCharFun_of_mem_goodTorusSizes hn
      (2 * (j.1 : ℕ) + (a : ℕ)) (gridPoint a b j).2
    have hs : ((√n₁)⁻¹) ^ 3 = ((n₁ : ℝ) * √n₁)⁻¹ := by
      rw [inv_pow, pow_succ, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hs]
    simpa [gridPoint] using hj
  · have hn₁ : n₁ ≠ 0 := Nat.one_le_iff_ne_zero.1 (mem_goodTorusSizes.1 hn).1
    have hd := dist_gridPoint_le hn₁ hR a b hx
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hd
    have hL := norm_lozengeCharFun_sub_le w₁ w₂ w₃ x.1 x.2 (gridPoint a b j).1 (gridPoint a b j).2
    rw [abs_of_pos h1, abs_of_pos h2, abs_sub_comm x.1, abs_sub_comm x.2] at hL
    have hsq : ((√n₁)⁻¹) ^ 2 = (n₁ : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hd.1 h2.le)
      (mul_le_mul_of_nonneg_left hd.2 h1.le)
    rw [hsq]
    refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl (hL.trans (hsum.trans_eq ?_)))
    ring
  · simpa only [abs_of_pos h1, abs_of_pos h2, abs_of_pos h3] using
      norm_lozengeCharFun_le w₁ w₂ w₃ (gridPoint a b j).1 (gridPoint a b j).2

/-- The Riemann sums of the kernel integrand over the grid cells converge to its integral. -/
private theorem IsLiquidWeights.tendsto_sum_gridCell (hw : IsLiquidWeights w₁ w₂ w₃) {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {n₁ n₂ : ι → ℕ} (hn₁ : Tendsto n₁ l atTop)
    (hgood : ∀ᶠ k in l, n₁ k ∈ goodTorusSizes (lozengeZeroAngleFst w₁ w₂ w₃)) {R : ℝ}
    (hR : ∀ᶠ k in l, (n₁ k : ℝ) ≤ R * n₂ k) (a b : Fin 2) (d : ℤ × ℤ) :
    Tendsto (fun k => ∑ j : Fin (n₁ k) × Fin (n₂ k),
        (volume.restrict (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi))).real
          (gridCell (n₁ k) j.1 ×ˢ gridCell (n₂ k) j.2) •
        (exp ((d.1 * (gridPoint a b j).1 + d.2 * (gridPoint a b j).2 : ℝ) * I) /
          lozengeCharFun w₁ w₂ w₃ (gridPoint a b j).1 (gridPoint a b j).2)) l
      (𝓝 (∫ p in Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi),
        exp ((d.1 * p.1 + d.2 * p.2 : ℝ) * I) / lozengeCharFun w₁ w₂ w₃ p.1 p.2)) := by
  set T : Set (ℝ × ℝ) := Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)
  obtain ⟨C, hC⟩ := hw.exists_inv_norm_gridPoint_le R a b
  have hT : MeasurableSet T := measurableSet_Ioc.prod measurableSet_Ioc
  have hne : ∀ᵐ x ∂volume.restrict T, lozengeCharFun w₁ w₂ w₃ x.1 x.2 ≠ 0 :=
    ae_restrict_of_ae (ae_lozengeCharFun_ne_zero_of_ne_zero hw.pos_snd.ne' hw.pos_thd.ne')
  have hn0 : ∀ᶠ k in l, n₁ k ≠ 0 := hn₁.eventually_ne_atTop 0
  have hint : IntegrableOn (fun x : ℝ × ℝ => C * ‖lozengeCharFun w₁ w₂ w₃ x.1 x.2‖ ^
      (-(3 / 2) : ℝ)) T := by
    refine Integrable.const_mul ?_ C
    refine ((hw.locallyIntegrable_norm_lozengeCharFun_rpow_neg
      (by norm_num)).integrableOn_isCompact ((isCompact_Icc (a := 0) (b := 2 * Real.pi)).prod
        (isCompact_Icc (a := 0) (b := 2 * Real.pi)))).mono_set ?_
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  refine tendsto_sum_measureReal_smul_of_dominated
    (A := fun k (j : Fin (n₁ k) × Fin (n₂ k)) => gridCell (n₁ k) j.1 ×ˢ gridCell (n₂ k) j.2)
    (f := fun p : ℝ × ℝ => exp ((d.1 * p.1 + d.2 * p.2 : ℝ) * I) / lozengeCharFun w₁ w₂ w₃ p.1 p.2)
    (fun k j => ((measurableSet_gridCell _ _).prod (measurableSet_gridCell _ _)).nullMeasurableSet)
    (fun k j j' h => ?_)
    ?_ hint ?_ ?_
  · rcases ne_or_eq j.1 j'.1 with h' | h'
    · exact disjoint_prod.2 (Or.inl (pairwise_disjoint_gridCell _ h'))
    · exact disjoint_prod.2 (Or.inr (pairwise_disjoint_gridCell _ fun e => h (Prod.ext h' e)))
  · filter_upwards [ae_restrict_mem hT] with x hx
    filter_upwards [hn0, hR] with k hk hRk
    have hk2 : n₂ k ≠ 0 := fun h => by simp [h, hk] at hRk
    obtain ⟨i, hi⟩ := mem_iUnion.1 ((iUnion_gridCell hk).symm ▸ hx.1)
    obtain ⟨i', hi'⟩ := mem_iUnion.1 ((iUnion_gridCell hk2).symm ▸ hx.2)
    exact ⟨(i, i'), hi, hi'⟩
  · filter_upwards [hgood, hR] with k hk hRk
    filter_upwards [hne] with x hx j hj
    rw [norm_div, norm_exp_ofReal_mul_I, one_div]
    exact hC hk hRk j x hj hx
  · filter_upwards [hne] with x hx U hU
    have hcont : ContinuousAt (fun p : ℝ × ℝ =>
        exp ((d.1 * p.1 + d.2 * p.2 : ℝ) * I) / lozengeCharFun w₁ w₂ w₃ p.1 p.2) x :=
      ContinuousAt.div (by fun_prop) (continuous_lozengeCharFun w₁ w₂ w₃).continuousAt hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hcont hU)
    have hmesh : Tendsto (fun k => 2 * Real.pi * (1 + |R|) / (n₁ k : ℝ)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn₁)
    filter_upwards [hmesh.eventually (gt_mem_nhds hε), hn0, hR] with k hk hk0 hRk j hj
    exact hball ((dist_gridPoint_le hk0 hRk a b hj).trans_lt hk)

/-- The term of a cell in the Riemann sum of the kernel integrand, in terms of twisted roots. -/
private theorem smul_measureReal_gridCell_smul_eq {n₁ n₂ : ℕ} (a b : Fin 2)
    (d : ℤ × ℤ) (j : Fin n₁ × Fin n₂) :
    ((4 * Real.pi ^ 2)⁻¹ : ℝ) •
      (volume.restrict (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi))).real
        (gridCell n₁ j.1 ×ˢ gridCell n₂ j.2) •
      (exp ((d.1 * (gridPoint a b j).1 + d.2 * (gridPoint a b j).2 : ℝ) * I) /
        lozengeCharFun w₁ w₂ w₃ (gridPoint a b j).1 (gridPoint a b j).2) =
    ((n₁ : ℂ) * n₂)⁻¹ * (twistedRoot n₁ a j.1 ^ d.1 * twistedRoot n₂ b j.2 ^ d.2 /
      (w₃ + w₂ * twistedRoot n₁ a j.1 + w₁ * (twistedRoot n₂ b j.2)⁻¹)) := by
  have hexp : exp ((d.1 * (gridPoint a b j).1 + d.2 * (gridPoint a b j).2 : ℝ) * I) =
      twistedRoot n₁ a j.1 ^ d.1 * twistedRoot n₂ b j.2 ^ d.2 := by
    rw [twistedRoot_eq_exp, twistedRoot_eq_exp, ← exp_intCast_mul, ← exp_intCast_mul, ← exp_add]
    congr 1
    simp only [gridPoint]
    push_cast
    ring
  have hcell : (volume.restrict (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi))).real
      (gridCell n₁ j.1 ×ˢ gridCell n₂ j.2) = 2 * Real.pi / n₁ * (2 * Real.pi / n₂) := by
    rw [measureReal_restrict_apply
        ((measurableSet_gridCell _ _).prod (measurableSet_gridCell _ _)),
      inter_eq_left.2 (prod_mono (gridCell_subset _) (gridCell_subset _)),
      Measure.volume_eq_prod, measureReal_prod_prod, volume_real_gridCell, volume_real_gridCell]
  have hn₁ : (n₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 j.1.pos.ne'
  have hn₂ : (n₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 j.2.pos.ne'
  rw [hcell, hexp, gridPoint, lozengeCharFun_twistedRoot]
  simp only [Complex.real_smul]
  push_cast
  field_simp
  ring

/-- `TauCeti.IsLiquidWeights.tendsto_sum_twistedRoot` along a countably generated filter, as
needed for dominated convergence. -/
private theorem IsLiquidWeights.tendsto_sum_twistedRoot_aux (hw : IsLiquidWeights w₁ w₂ w₃)
    {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {n₁ n₂ : ι → ℕ} (hn₁ : Tendsto n₁ l atTop)
    (hgood : ∀ᶠ k in l, n₁ k ∈ goodTorusSizes (lozengeZeroAngleFst w₁ w₂ w₃)) {R : ℝ}
    (hR : ∀ᶠ k in l, (n₁ k : ℝ) ≤ R * n₂ k) (a b : Fin 2) (d : ℤ × ℤ) :
    Tendsto (fun k => ((n₁ k : ℂ) * n₂ k)⁻¹ * ∑ j : Fin (n₁ k) × Fin (n₂ k),
        twistedRoot (n₁ k) a j.1 ^ d.1 * twistedRoot (n₂ k) b j.2 ^ d.2 /
          (w₃ + w₂ * twistedRoot (n₁ k) a j.1 + w₁ * (twistedRoot (n₂ k) b j.2)⁻¹)) l
      (𝓝 (lozengeKernel w₁ w₂ w₃ d)) := by
  have hlim := (hw.tendsto_sum_gridCell hn₁ hgood hR a b d).const_smul ((4 * Real.pi ^ 2)⁻¹ : ℝ)
  rw [← lozengeKernel_def] at hlim
  refine hlim.congr fun k => ?_
  rw [Finset.smul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_measureReal_gridCell_smul_eq a b d j

/-- **Riemann sums of the inverse Kasteleyn kernel.** Let `w` be liquid with zero angle `θ₀`, let
`n₁(k) → ∞` in the good torus sizes for `θ₀`, and let `n₁(k) / n₂(k)` be bounded. For each
`(a, b)` and `d ∈ ℤ²`, the twisted Riemann sums
`(n₁ n₂)⁻¹ ∑ z₁^{d₁} z₂^{d₂} / (w₃ + w₂ z₁ + w₁ z₂⁻¹)` over `z₁^{n₁} = (−1)^a`, `z₂^{n₂} = (−1)^b`
converge to `G_w(d)`. -/
theorem IsLiquidWeights.tendsto_sum_twistedRoot (hw : IsLiquidWeights w₁ w₂ w₃) {ι : Type*}
    {l : Filter ι} {n₁ n₂ : ι → ℕ} (hn₁ : Tendsto n₁ l atTop)
    (hgood : ∀ᶠ k in l, n₁ k ∈ goodTorusSizes (lozengeZeroAngleFst w₁ w₂ w₃)) {R : ℝ}
    (hR : ∀ᶠ k in l, (n₁ k : ℝ) ≤ R * n₂ k) (a b : Fin 2) (d : ℤ × ℤ) :
    Tendsto (fun k => ((n₁ k : ℂ) * n₂ k)⁻¹ * ∑ j : Fin (n₁ k) × Fin (n₂ k),
        twistedRoot (n₁ k) a j.1 ^ d.1 * twistedRoot (n₂ k) b j.2 ^ d.2 /
          (w₃ + w₂ * twistedRoot (n₁ k) a j.1 + w₁ * (twistedRoot (n₂ k) b j.2)⁻¹)) l
      (𝓝 (lozengeKernel w₁ w₂ w₃ d)) := by
  -- The filter `L` of all good pairs of sizes is countably generated, and `(n₁, n₂)` tends to it.
  let L : Filter (ℕ × ℕ) := comap Prod.fst atTop ⊓
    𝓟 {n | n.1 ∈ goodTorusSizes (lozengeZeroAngleFst w₁ w₂ w₃) ∧ (n.1 : ℝ) ≤ R * n.2}
  have hmem : ∀ᶠ n in L,
      n.1 ∈ goodTorusSizes (lozengeZeroAngleFst w₁ w₂ w₃) ∧ (n.1 : ℝ) ≤ R * n.2 :=
    mem_inf_of_right (mem_principal_self _)
  have hL : Tendsto (fun k => (n₁ k, n₂ k)) l L :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 hn₁, tendsto_principal.2 (hgood.and hR)⟩
  have hcomp (F : ℕ → ℕ → ℂ) {c : ℂ} (h : Tendsto (fun n : ℕ × ℕ => F n.1 n.2) L (𝓝 c)) :
      Tendsto (fun k => F (n₁ k) (n₂ k)) l (𝓝 c) := h.comp hL
  exact hcomp (fun m₁ m₂ => ((m₁ : ℂ) * m₂)⁻¹ * ∑ j : Fin m₁ × Fin m₂,
      twistedRoot m₁ a j.1 ^ d.1 * twistedRoot m₂ b j.2 ^ d.2 /
        (w₃ + w₂ * twistedRoot m₁ a j.1 + w₁ * (twistedRoot m₂ b j.2)⁻¹))
    (hw.tendsto_sum_twistedRoot_aux (tendsto_comap.mono_left inf_le_left)
      (hmem.mono fun _ h => h.1) (hmem.mono fun _ h => h.2) a b d)

/-- **The inverse twisted Kasteleyn matrices converge to the kernel `G_w`.** Let `w` be liquid
type weights with zero angle `θ₀`, let `n₁(k) → ∞` in the good torus sizes for `θ₀`, and let
`n₁(k) / n₂(k)` be bounded. For each `(a, b)` and `d ∈ ℤ²`, the entries
`K_{ab}⁻¹(B(v'), W(v))` on the `n₁(k) × n₂(k)` torus at faces with `v' − v = d` converge to
`G_w(d)`. -/
theorem IsLiquidWeights.tendsto_inv_twistedKasteleyn {w : Fin 3 → ℝ}
    (hw : IsLiquidWeights (w 0) (w 1) (w 2)) {ι : Type*} {l : Filter ι} {n₁ n₂ : ι → ℕ}
    [∀ k, NeZero (n₁ k)] [∀ k, NeZero (n₂ k)] (hn₁ : Tendsto n₁ l atTop)
    (hgood : ∀ᶠ k in l, n₁ k ∈ goodTorusSizes (lozengeZeroAngleFst (w 0) (w 1) (w 2))) {R : ℝ}
    (hR : ∀ᶠ k in l, (n₁ k : ℝ) ≤ R * n₂ k) (a b : Fin 2) (d : ℤ × ℤ)
    {v' v : ∀ k, Fin (n₁ k) × Fin (n₂ k)}
    (hd : ∀ᶠ k in l, torusPoint (v' k) - torusPoint (v k) = d) :
    Tendsto (fun k => (((twistedKasteleyn (n₁ k) (n₂ k) (fun e => w e.k) a b)⁻¹ (v' k) (v k) : ℝ) :
      ℂ)) l (𝓝 (lozengeKernel (w 0) (w 1) (w 2) d)) := by
  refine (hw.tendsto_sum_twistedRoot hn₁ hgood hR a b d).congr' ?_
  filter_upwards [hgood, hd] with k hk hdk
  have hmap := congrFun (congrFun (Matrix.map_nonsing_inv ofRealHom
    (twistedKasteleyn (n₁ k) (n₂ k) (fun e => w e.k) a b)) (v' k)) (v k)
  rw [Matrix.map_apply, ofRealHom_eq_coe] at hmap
  rw [hmap]
  refine Eq.trans ?_ (inv_twistedKasteleyn_typeWeight_apply w a b
    (add_twistedRoot_ne_zero_of_mem_goodTorusSizes hw.pos_snd.ne' hw.pos_thd.ne' hk a b)
    (v' k) (v k)).symm
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← hdk, twistedTorusCharacter_def, twistedTorusCharacter_def, torusPoint_def, torusPoint_def,
    Prod.fst_sub, Prod.snd_sub, zpow_sub₀ (twistedRoot_ne_zero _ _ _),
    zpow_sub₀ (twistedRoot_ne_zero _ _ _)]
  simp only [zpow_natCast]
  field_simp

end TauCeti
