/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.TimeDifference
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Time
import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Restriction.Coefficients

/-!
# Compactness of Friedrichs' scheme

Let `h_l ∈ (0, 1]` be a sequence of meshes, `μ > 0` a mesh ratio and `k_l = μ h_l`, and let
`u^m = friedrichsIter h_l k_l a_l b_l g_l u⁰_l m` be the iterates of Friedrichs' scheme for
coefficients and data which satisfy, uniformly in `l`, the hypotheses of the uniform bounds
(`higherGridNorm_friedrichsIter_le_of_le`) of order `r = n + 3`, and whose initial values and
sources vanish outside the box `|jᵢ| ≤ J_l` with `h_l J_l ≤ R`. Let `U_l(t, x)` be the
space-time interpolant (`timeInterp`) of the iterates, and `W_{l,i}` that of their forward
difference quotients `D₊ᵢ u^m`.

By the pointwise bounds of order `n + 3` (`dotProduct_self_fwdQuotPow_friedrichsIter_le_of_le`)
and the pointwise time differences of order `n + 1`
(`dotProduct_self_fwdQuotPow_friedrichsIter_succ_sub_le`), up to the time `T + 1 + μ`, the
functions `U_l` and `W_{l,i}` are bounded and Lipschitz in `(t, x)` on `[0, T + 1] × ℝⁿ`
uniformly in `l`. By the numerical domain of dependence
(`abs_le_of_mem_support_friedrichsIter`) they vanish outside the box
`|xᵢ| ≤ R₁ = R + 3 + (T + 1)/μ`. Arzelà–Ascoli
(`exists_strictMono_tendstoUniformlyOn_timeInterp`), applied once to the pairs
`(u^m, (D₊ᵢ u^m)ᵢ)`, gives a subsequence along which `U_l` and all `W_{l,i}` converge
uniformly on `[0, T + 1] × ℝⁿ` (`exists_strictMono_tendstoUniformlyOn_friedrichsIter`).

## References

* F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (b).
* TauCetiRoadmap, SymmetricHyperbolicSystems, §6.1.
-/

public section

open Filter Function Matrix Set

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-- A vector whose Euclidean length is at most `B` has sup norm at most `B`. -/
private theorem norm_le_of_dotProduct_self_le_sq {w : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw : w ⬝ᵥ w ≤ B ^ 2) : ‖w‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun a ↦ ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq hB]
  refine Real.abs_le_sqrt (le_trans ?_ hw)
  rw [dotProduct, sq]
  exact Finset.single_le_sum (f := fun b ↦ w b * w b) (fun b _ ↦ mul_self_nonneg (w b))
    (Finset.mem_univ a)

/-- A forward difference is bounded by the mesh times any bound on the difference quotient. -/
private theorem norm_sub_le_of_norm_fwdQuot_le {h B : ℝ} (hh : 0 < h) (d : Fin n → ℤ)
    {v : State n N} {j : Fin n → ℤ} (hv : ‖fwdQuot h d v j‖ ≤ B) :
    ‖v (j + d) - v j‖ ≤ B * h := by
  have : v (j + d) - v j = h • fwdQuot h d v j := by
    rw [congrFun (coe_fwdQuot h d v) j, fwdQuotFun_apply, smul_smul, mul_inv_cancel₀ hh.ne',
      one_smul]
  rw [this, norm_smul, Real.norm_of_nonneg hh.le, mul_comm]
  exact mul_le_mul_of_nonneg_right hv hh.le

/-- Bounds on the difference quotients of order at most `3` of `v` bound the pair
`(v, (D₊ᵢ v)ᵢ)` and, after multiplication by the mesh, its forward differences. -/
private theorem norm_pair_le {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K) {v : State n N}
    (hv : ∀ β : Fin n → ℕ, ∑ i, β i ≤ 3 → ∀ j, ‖fwdQuotPow h β v j‖ ≤ K) :
    (∀ j, ‖((v j, fun i ↦ fwdQuot h (Pi.single i 1) v j) :
      (Fin N → ℝ) × (Fin n → Fin N → ℝ))‖ ≤ K) ∧
    ∀ i j, ‖((v (j + Pi.single i 1), fun i' ↦ fwdQuot h (Pi.single i' 1) v (j + Pi.single i 1)) -
      (v j, fun i' ↦ fwdQuot h (Pi.single i' 1) v j) :
        (Fin N → ℝ) × (Fin n → Fin N → ℝ))‖ ≤ K * h := by
  have h1 (i : Fin n) (j : Fin n → ℤ) : ‖fwdQuot h (Pi.single i 1) v j‖ ≤ K := by
    simpa [fwdQuotPow_single_apply] using hv (Pi.single i 1) (by simp) j
  refine ⟨fun j ↦ norm_prod_le_iff.2 ⟨by simpa using hv 0 (by simp) j,
    (pi_norm_le_iff_of_nonneg hK).2 fun i ↦ h1 i j⟩, fun i j ↦ norm_prod_le_iff.2
      ⟨norm_sub_le_of_norm_fwdQuot_le hh _ (h1 i j),
        (pi_norm_le_iff_of_nonneg (mul_nonneg hK hh.le)).2 fun i' ↦
          norm_sub_le_of_norm_fwdQuot_le hh _ ?_⟩⟩
  have := hv (Pi.single i 1 + Pi.single i' 1) (by simp [Finset.sum_add_distrib]) j
  rwa [fwdQuotPow_add_apply, fwdQuotPow_single_apply, fwdQuotPow_single_apply] at this

/-- Bounds on the difference quotients of order at most `1` of the increment `w − v` bound the
increment of the pair `(v, (D₊ᵢ v)ᵢ)`. -/
private theorem norm_pair_sub_le {h M : ℝ} (hM : 0 ≤ M) {v w : State n N}
    (hvw : ∀ β : Fin n → ℕ, ∑ i, β i ≤ 1 → ∀ j, ‖fwdQuotPow h β (w - v) j‖ ≤ M)
    (j : Fin n → ℤ) :
    ‖((w j, fun i ↦ fwdQuot h (Pi.single i 1) w j) -
      (v j, fun i ↦ fwdQuot h (Pi.single i 1) v j) :
        (Fin N → ℝ) × (Fin n → Fin N → ℝ))‖ ≤ M := by
  have hsub (β : Fin n → ℕ) :
      fwdQuotPow h β (w - v) j = fwdQuotPow h β w j - fwdQuotPow h β v j := by
    rw [map_sub, Finsupp.sub_apply]
  refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg hM).2 fun i ↦ ?_⟩
  · have := hvw 0 (by simp) j
    rwa [hsub, fwdQuotPow_zero_apply, fwdQuotPow_zero_apply] at this
  · have := hvw (Pi.single i 1) (by simp) j
    rwa [hsub, fwdQuotPow_single_apply, fwdQuotPow_single_apply] at this

section Bounds

variable {μ L Λ U G T δ K M : ℝ} {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
  {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} {g : ℕ → State n N} {u₀ : State n N}

/-- The bounds of §5.2 in the sup norm up to the time `T + 1 + μ`, for one mesh `δ ∈ (0, 1]`:
the difference quotients of order at most `3` of the iterates are bounded by `K`, and one step
moves the iterates and their first difference quotients by at most `M k`. The constants `K` and
`M` depend on the mesh only through the hypotheses. -/
private theorem norm_fwdQuotPow_friedrichsIter_le (hn : n ≠ 0) (hμ : 0 < μ) (hδ : δ ∈ Ioc 0 1)
    (hsymm : ∀ m i j, (a m i j).IsSymm)
    (hcfl : ∀ m i j (ξ : Fin N → ℝ), n * μ * |ξ ⬝ᵥ (a m i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ m (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a m i (j + Pi.single i 1) - a m i (j - Pi.single i 1)) *ᵥ ξ) ≤
        2 * δ * L * (ξ ⬝ᵥ ξ)) (hΛ : 0 ≤ Λ)
    (hA : ∀ m (γ : Fin n → ℕ), ∑ i, γ i ≤ n + 3 → ∀ i j (ξ : Fin N → ℝ),
      (fwdQuotFunPow δ γ (a m i) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow δ γ (a m i) j *ᵥ ξ) ≤
        Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (hB : ∀ m (γ : Fin n → ℕ), ∑ i, γ i ≤ n + 3 → ∀ j (ξ : Fin N → ℝ),
      (fwdQuotFunPow δ γ (b m) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow δ γ (b m) j *ᵥ ξ) ≤
        Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (hu₀ : higherGridNorm δ (n + 3) u₀ ≤ U) (hG : 0 ≤ G)
    (hg : ∀ m, higherGridNorm δ (n + 3) (g m) ≤ G) (hT : 0 ≤ T + 1)
    (hK : Real.exp ((n * L / 2 + friedrichsOrderConst n (n + 3) Λ) * (T + 1 + μ)) *
      (U + (T + 1 + μ) * G) ≤ K)
    (hM : ((multiIndicesLE (Fin n) (n + 1)).card * (1 / (2 * μ) + n * Λ) +
      friedrichsOrderConst n (n + 1) Λ) * K + G ≤ M)
    {m : ℕ} (hm : m * (μ * δ) ≤ T + 1 + μ) :
    (∀ β : Fin n → ℕ, ∑ i, β i ≤ 3 → ∀ j,
      ‖fwdQuotPow δ β (friedrichsIter δ (μ * δ) a b g u₀ m) j‖ ≤ K) ∧
    (∀ β : Fin n → ℕ, ∑ i, β i ≤ 1 → ∀ j,
      ‖fwdQuotPow δ β (friedrichsIter δ (μ * δ) a b g u₀ (m + 1) -
        friedrichsIter δ (μ * δ) a b g u₀ m) j‖ ≤ M * (μ * δ)) := by
  have hk : 0 ≤ μ * δ := mul_nonneg hμ.le hδ.1.le
  have hcfl' (m i j) (ξ : Fin N → ℝ) : n * (μ * δ / δ) * |ξ ⬝ᵥ (a m i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ := by
    rw [mul_div_cancel_right₀ _ hδ.1.ne']
    exact hcfl m i j ξ
  have hE : 0 ≤ Real.exp ((n * L / 2 + friedrichsOrderConst n (n + 3) Λ) * (T + 1 + μ)) *
      (U + (T + 1 + μ) * G) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg ((higherGridNorm_nonneg _ _ _).trans hu₀)
      (mul_nonneg (by linarith) hG))
  refine ⟨fun β hβ j ↦ ?_, fun β hβ j ↦ ?_⟩
  · exact (norm_le_of_dotProduct_self_le_sq hE (dotProduct_self_fwdQuotPow_friedrichsIter_le_of_le
      hδ.1 hk hn hsymm hcfl' hL0 hL hΛ hA hB hu₀ hG (fun l _ ↦ hg l) hm (by omega) j)).trans hK
  have hC := friedrichsOrderConst_nonneg n (n + 1) hΛ
  have hc : 0 ≤ (multiIndicesLE (Fin n) (n + 1)).card * (δ ^ 2 / 2 + μ * δ * (n * Λ)) +
      μ * δ * friedrichsOrderConst n (n + 1) Λ := by
    have := mul_nonneg hk (mul_nonneg (Nat.cast_nonneg n) hΛ)
    have := mul_nonneg hk hC
    positivity
  refine (norm_le_of_dotProduct_self_le_sq (add_nonneg (mul_nonneg hc hE) (mul_nonneg hk hG))
    (dotProduct_self_fwdQuotPow_friedrichsIter_succ_sub_le (s := n + 1) hδ.1 hk hn hsymm hcfl'
      hL0 hL hΛ hA hB hu₀ (fun l _ ↦ hg l) hm (by omega) j)).trans ?_
  have h2 : δ ^ 2 / 2 ≤ μ * δ * (1 / (2 * μ)) := by
    rw [show μ * δ * (1 / (2 * μ)) = δ / 2 by field_simp]
    nlinarith [hδ.1, hδ.2]
  have hstep : (multiIndicesLE (Fin n) (n + 1)).card * (δ ^ 2 / 2 + μ * δ * (n * Λ)) +
      μ * δ * friedrichsOrderConst n (n + 1) Λ ≤
      (multiIndicesLE (Fin n) (n + 1)).card * (μ * δ * (1 / (2 * μ)) + μ * δ * (n * Λ)) +
      μ * δ * friedrichsOrderConst n (n + 1) Λ := by
    gcongr
  calc _ ≤ ((multiIndicesLE (Fin n) (n + 1)).card * (μ * δ * (1 / (2 * μ)) + μ * δ * (n * Λ)) +
        μ * δ * friedrichsOrderConst n (n + 1) Λ) * K + μ * δ * G :=
        add_le_add_left (mul_le_mul hstep hK hE (hc.trans hstep)) _
    _ = (((multiIndicesLE (Fin n) (n + 1)).card * (1 / (2 * μ) + n * Λ) +
        friedrichsOrderConst n (n + 1) Λ) * K + G) * (μ * δ) := by ring
    _ ≤ M * (μ * δ) := mul_le_mul_of_nonneg_right hM hk

/-- `norm_fwdQuotPow_friedrichsIter_le` without the Lipschitz hypothesis on the coefficients and
without sign conditions: the Lipschitz bound holds with `L = |Λ|` by
`dotProduct_sub_mulVec_le_of_fwdQuotFun`, `Λ` may be replaced by `|Λ|`, and `0 ≤ G` follows
from the bound on the sources. -/
private theorem norm_fwdQuotPow_friedrichsIter_le' (hn : n ≠ 0) (hμ : 0 < μ) (hδ : δ ∈ Ioc 0 1)
    (hsymm : ∀ m i j, (a m i j).IsSymm)
    (hcfl : ∀ m i j (ξ : Fin N → ℝ), n * μ * |ξ ⬝ᵥ (a m i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hA : ∀ m (γ : Fin n → ℕ), ∑ i, γ i ≤ n + 3 → ∀ i j (ξ : Fin N → ℝ),
      (fwdQuotFunPow δ γ (a m i) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow δ γ (a m i) j *ᵥ ξ) ≤
        Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (hB : ∀ m (γ : Fin n → ℕ), ∑ i, γ i ≤ n + 3 → ∀ j (ξ : Fin N → ℝ),
      (fwdQuotFunPow δ γ (b m) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow δ γ (b m) j *ᵥ ξ) ≤
        Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (hu₀ : higherGridNorm δ (n + 3) u₀ ≤ U) (hg : ∀ m, higherGridNorm δ (n + 3) (g m) ≤ G)
    (hT : 0 ≤ T + 1)
    (hK : Real.exp ((n * |Λ| / 2 + friedrichsOrderConst n (n + 3) |Λ|) * (T + 1 + μ)) *
      (U + (T + 1 + μ) * G) ≤ K)
    (hM : ((multiIndicesLE (Fin n) (n + 1)).card * (1 / (2 * μ) + n * |Λ|) +
      friedrichsOrderConst n (n + 1) |Λ|) * K + G ≤ M)
    {m : ℕ} (hm : m * (μ * δ) ≤ T + 1 + μ) :
    (∀ β : Fin n → ℕ, ∑ i, β i ≤ 3 → ∀ j,
      ‖fwdQuotPow δ β (friedrichsIter δ (μ * δ) a b g u₀ m) j‖ ≤ K) ∧
    (∀ β : Fin n → ℕ, ∑ i, β i ≤ 1 → ∀ j,
      ‖fwdQuotPow δ β (friedrichsIter δ (μ * δ) a b g u₀ (m + 1) -
        friedrichsIter δ (μ * δ) a b g u₀ m) j‖ ≤ M * (μ * δ)) :=
  norm_fwdQuotPow_friedrichsIter_le hn hμ hδ hsymm hcfl (abs_nonneg Λ)
    (fun m i ↦ dotProduct_sub_mulVec_le_of_fwdQuotFun hδ.1 (abs_nonneg Λ) fun j ξ ↦ by
      simpa [sq_abs] using hA m (Pi.single i 1) (by simp) i j ξ)
    (abs_nonneg Λ) (fun m γ hγ i j ξ ↦ by simpa only [sq_abs] using hA m γ hγ i j ξ)
    (fun m γ hγ j ξ ↦ by simpa only [sq_abs] using hB m γ hγ j ξ) hu₀
    ((higherGridNorm_nonneg _ _ _).trans (hg 0)) hg hT hK hM hm

end Bounds

/-- **Support of the iterates and their difference quotients**: if the initial value and the
sources vanish outside the box `|jᵢ| ≤ J` with `δ J ≤ R`, then up to the time `T + 1 + k` every
lattice cell meeting the support of `u^m` or of some `D₊ᵢ' u^m` lies in the box
`|xᵢ| ≤ R + 3 + (T + 1)/μ`. -/
private theorem mul_abs_add_one_le_of_friedrichsIter_ne_zero {μ R T δ : ℝ} (hμ : 0 < μ)
    (hδ : δ ∈ Ioc 0 1) {J : ℤ} (hJ : δ * J ≤ R)
    {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} {g : ℕ → State n N} {u₀ : State n N}
    (hu₀ : ∀ j ∈ u₀.support, ∀ i, |j i| ≤ J) (hg : ∀ l, ∀ j ∈ (g l).support, ∀ i, |j i| ≤ J)
    {m : ℕ} (hm : m * (μ * δ) ≤ T + 1 + μ * δ) {j : Fin n → ℤ}
    (hj : friedrichsIter δ (μ * δ) a b g u₀ m j ≠ 0 ∨
      ∃ i', fwdQuot δ (Pi.single i' 1) (friedrichsIter δ (μ * δ) a b g u₀ m) j ≠ 0) (i : Fin n) :
    δ * (|j i| + 1) ≤ R + 3 + (T + 1) / μ := by
  have hsupp := abs_le_of_mem_support_friedrichsIter (h := δ) (k := μ * δ) (a := a) (b := b)
    hu₀ hg m
  have hji : |j i| ≤ J + m + 1 := by
    rcases hj with hj | ⟨i', hj⟩
    · have := hsupp j (Finsupp.mem_support_iff.2 hj) i
      omega
    · have := abs_le_of_mem_support_fwdQuot hsupp δ (Pi.single i' 1) j
        (Finsupp.mem_support_iff.2 hj) i
      have h1 : |(Pi.single i' 1 : Fin n → ℤ) i| ≤ 1 := by
        rcases eq_or_ne i i' with rfl | hii <;> simp [*]
      omega
  have hmδ : m * δ ≤ (T + 1) / μ + δ := by
    rw [div_add' _ _ _ hμ.ne', le_div_iff₀ hμ]
    nlinarith
  have hji' : ((|j i| : ℤ) : ℝ) ≤ J + m + 1 := by exact_mod_cast hji
  linarith [mul_le_mul_of_nonneg_left hji' hδ.1.le, hδ.2]

/-- `⌈T / k⌉` steps of length `k > 0` reach the time `T`. -/
private theorem le_ceil_div_mul {T k : ℝ} (hk : 0 < k) : T ≤ ⌈T / k⌉₊ * k := by
  have := mul_le_mul_of_nonneg_right (Nat.le_ceil (T / k)) hk.le
  rwa [div_mul_cancel₀ _ hk.ne'] at this

/-- For `T ≥ 0`, at most `⌈T / k⌉` steps of length `k > 0` reach at most the time `T + k`. -/
private theorem natCast_mul_le_add_of_le_ceil_div {T k : ℝ} (hT : 0 ≤ T) (hk : 0 < k) {m : ℕ}
    (hm : m ≤ ⌈T / k⌉₊) : m * k ≤ T + k := by
  have h1 : (m : ℝ) ≤ T / k + 1 :=
    (Nat.cast_le.2 hm).trans (Nat.ceil_lt_add_one (div_nonneg hT hk.le)).le
  have h2 := mul_le_mul_of_nonneg_right h1 hk.le
  rwa [add_mul, div_mul_cancel₀ _ hk.ne', one_mul] at h2

section Compactness

variable {μ Λ U G R T : ℝ} {h : ℕ → ℝ} {J : ℕ → ℤ}
  {a : ℕ → ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
  {b : ℕ → ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} {g : ℕ → ℕ → State n N}
  {u₀ : ℕ → State n N}

/-- **Compactness of Friedrichs' scheme** (§6.1). Let `h_l ∈ (0, 1]` be meshes, `μ > 0` a mesh
ratio satisfying the CFL condition, and let the coefficients `a_l`, `b_l`, the sources `g_l` and
the initial values `u⁰_l` satisfy, uniformly in `l`, the hypotheses of the uniform bounds
(`higherGridNorm_friedrichsIter_le_of_le`) of order `n + 3`. Let the initial values and the
sources, but not the coefficients, vanish outside the box `|jᵢ| ≤ J_l` with `h_l J_l ≤ R`; the
coefficients need not decay, so constant-coefficient transport is allowed. For the time step
`k_l = μ h_l`, let `U_l` be the space-time interpolant (`timeInterp`) of the iterates `u^m`,
`m ≤ ⌈(T + 1)/k_l⌉`, of Friedrichs' scheme, and `W_{l,i}` that of their difference quotients
`D₊ᵢ u^m`. Then along a subsequence `U_l` and every `W_{l,i}` converge uniformly on
`[0, T + 1] × ℝⁿ` to functions `u` and `wᵢ` which are continuous there and vanish outside the box
`|xᵢ| ≤ R + 3 + (T + 1)/μ`. -/
theorem exists_strictMono_tendstoUniformlyOn_friedrichsIter (hn : n ≠ 0) (hμ : 0 < μ)
    (hh : ∀ l, h l ∈ Ioc 0 1) (hsymm : ∀ l m i j, (a l m i j).IsSymm)
    (hcfl : ∀ l m i j (ξ : Fin N → ℝ), n * μ * |ξ ⬝ᵥ (a l m i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hA : ∀ l m (γ : Fin n → ℕ), ∑ i, γ i ≤ n + 3 → ∀ i j (ξ : Fin N → ℝ),
      (fwdQuotFunPow (h l) γ (a l m i) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow (h l) γ (a l m i) j *ᵥ ξ) ≤
        Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (hB : ∀ l m (γ : Fin n → ℕ), ∑ i, γ i ≤ n + 3 → ∀ j (ξ : Fin N → ℝ),
      (fwdQuotFunPow (h l) γ (b l m) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow (h l) γ (b l m) j *ᵥ ξ) ≤
        Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (hu₀ : ∀ l, higherGridNorm (h l) (n + 3) (u₀ l) ≤ U)
    (hg : ∀ l m, higherGridNorm (h l) (n + 3) (g l m) ≤ G) (hJ : ∀ l, h l * J l ≤ R)
    (hu₀s : ∀ l, ∀ j ∈ (u₀ l).support, ∀ i, |j i| ≤ J l)
    (hgs : ∀ l m, ∀ j ∈ (g l m).support, ∀ i, |j i| ≤ J l) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
        (w : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ),
      ContinuousOn (uncurry u) (Icc 0 (T + 1) ×ˢ univ) ∧
      (∀ i, ContinuousOn (uncurry (w i)) (Icc 0 (T + 1) ×ˢ univ)) ∧
      (∀ t x i, R + 3 + (T + 1) / μ < |x i| → u t x = 0 ∧ ∀ i', w i' t x = 0) ∧
      TendstoUniformlyOn (fun l p ↦ timeInterp (h (φ l)) (μ * h (φ l))
          ⌈(T + 1) / (μ * h (φ l))⌉₊ (fun m ↦ ⇑(friedrichsIter (h (φ l)) (μ * h (φ l)) (a (φ l))
            (b (φ l)) (g (φ l)) (u₀ (φ l)) m)) p.1 p.2) (uncurry u) atTop (Icc 0 (T + 1) ×ˢ univ) ∧
      ∀ i, TendstoUniformlyOn (fun l p ↦ timeInterp (h (φ l)) (μ * h (φ l))
          ⌈(T + 1) / (μ * h (φ l))⌉₊ (fun m ↦ ⇑(fwdQuot (h (φ l)) (Pi.single i 1)
            (friedrichsIter (h (φ l)) (μ * h (φ l)) (a (φ l)) (b (φ l)) (g (φ l)) (u₀ (φ l)) m)))
          p.1 p.2)
        (uncurry (w i)) atTop (Icc 0 (T + 1) ×ˢ univ) := by
  rcases lt_or_ge (T + 1) 0 with hT | hT
  · refine ⟨id, strictMono_id, 0, 0, ?_⟩
    simp [Icc_eq_empty_of_lt hT, tendstoUniformlyOn_empty]
  set K := Real.exp ((n * |Λ| / 2 + friedrichsOrderConst n (n + 3) |Λ|) * (T + 1 + μ)) *
    (U + (T + 1 + μ) * G)
  have hG : 0 ≤ G := (higherGridNorm_nonneg _ _ _).trans (hg 0 0)
  have hK0 : 0 ≤ K := mul_nonneg (Real.exp_pos _).le (add_nonneg
    ((higherGridNorm_nonneg _ _ _).trans (hu₀ 0)) (mul_nonneg (by linarith) hG))
  set M := ((multiIndicesLE (Fin n) (n + 1)).card * (1 / (2 * μ) + n * |Λ|) +
    friedrichsOrderConst n (n + 1) |Λ|) * K + G
  have hM0 (l : ℕ) : 0 ≤ M * (μ * h l) := by
    have := friedrichsOrderConst_nonneg n (n + 1) (abs_nonneg Λ)
    have := mul_nonneg (Nat.cast_nonneg n) (abs_nonneg Λ)
    have := (hh l).1
    positivity
  set u : ℕ → ℕ → State n N := fun l ↦ friedrichsIter (h l) (μ * h l) (a l) (b l) (g l) (u₀ l)
  have hk (l : ℕ) : 0 < μ * h l := mul_pos hμ (hh l).1
  have hN (l : ℕ) {m : ℕ} (hm : m ≤ ⌈(T + 1) / (μ * h l)⌉₊) :=
    natCast_mul_le_add_of_le_ceil_div hT (hk l) hm
  have hb (l : ℕ) {m : ℕ} (hm : m ≤ ⌈(T + 1) / (μ * h l)⌉₊) :=
    norm_fwdQuotPow_friedrichsIter_le' hn hμ (hh l) (hsymm l) (hcfl l) (hA l) (hB l)
      (hu₀ l) (hg l) hT le_rfl le_rfl
      ((hN l hm).trans (by nlinarith [(hh l).2]) : m * (μ * h l) ≤ T + 1 + μ)
  obtain ⟨φ, hφ, w, hwc, hw0, hconv⟩ := exists_strictMono_tendstoUniformlyOn_timeInterp
    (T := T + 1) (h := h) (k := fun l ↦ μ * h l) (N := fun l ↦ ⌈(T + 1) / (μ * h l)⌉₊)
    (R := R + 3 + (T + 1) / μ)
    (v := fun l m j ↦ (u l m j, fun i ↦ fwdQuot (h l) (Pi.single i 1) (u l m) j))
    (fun l ↦ (hh l).1) hk
    (fun l ↦ le_ceil_div_mul (hk l))
    (fun l m hm ↦ (norm_pair_le (hh l).1 hK0 (hb l hm).1).1)
    (fun l m hm ↦ (norm_pair_le (hh l).1 hK0 (hb l hm).1).2)
    (fun l m hm ↦ norm_pair_sub_le (hM0 l) (hb l hm.le).2)
    (fun l m hm j hj i ↦ mul_abs_add_one_le_of_friedrichsIter_ne_zero hμ (hh l) (hJ l)
      (hu₀s l) (hgs l) (hN l hm) (by
        by_contra! H
        exact hj (Prod.ext H.1 (funext H.2))) i)
  refine ⟨φ, hφ, fun t x ↦ (w t x).1, fun i t x ↦ (w t x).2 i,
    continuous_fst.comp_continuousOn hwc,
    fun i ↦ ((continuous_apply i).comp continuous_snd).comp_continuousOn hwc,
    fun t x i hx ↦ by simp [hw0 t x i hx],
    (uniformContinuous_fst.comp_tendstoUniformlyOn hconv).congr
      (Eventually.of_forall fun l p _ ↦ by
        simp only [Function.comp_apply]
        exact map_timeInterp (LinearMap.fst ℝ (Fin N → ℝ) (Fin n → Fin N → ℝ)) _ _ _ _ _ _),
    fun i ↦ (((Pi.uniformContinuous_proj _ i).comp uniformContinuous_snd).comp_tendstoUniformlyOn
      hconv).congr (Eventually.of_forall fun l p _ ↦ by
        simp only [Function.comp_apply]
        exact map_timeInterp ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin N → ℝ) i).comp
          (LinearMap.snd ℝ (Fin N → ℝ) (Fin n → Fin N → ℝ))) _ _ _ _ _ _)⟩

end Compactness

end TauCeti.SymmetricHyperbolic.LatticeGrid
