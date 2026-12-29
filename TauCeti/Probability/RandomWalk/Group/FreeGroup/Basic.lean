/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.FreeGroup
public import TauCeti.Probability.RandomWalk.Group.Basic
import TauCeti.Algebra.MonoidAlgebra.Order
import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.Probability.RandomWalk.Group.OperatorNorm
import TauCeti.Topology.Algebra.InfiniteSum.FreeGroup

/-!
# The simple random walk on a free group

For a finite type `α`, the simple random walk on the free group `FreeGroup α` moves at each step
to a uniformly chosen neighbour in the Cayley tree, the `d`-regular tree with `d = 2 |α|`: its
step law `TauCeti.freeGroupStep α` puts mass `1 / d` on each free generator `of a` and on its
inverse. It is an element of the group algebra `ℝ[FreeGroup α]`, equal to `A₁ / d` for the sphere
sum `A₁ = FreeGroup.sphereSum ℝ 1` of radius one, so its convolution powers are the ring powers
`A₁ⁿ / dⁿ` (`MonoidAlgebra.convPow_coeff`). Hence its return probability `p_n` is `c_n / dⁿ`,
where `c_n`, the coefficient of `A₁ⁿ` at `1`, counts the closed walks of length `n` from `1` in
the tree (`TauCeti.returnProb_freeGroupStep`). The sphere recursion and the generating series of
the sphere sums (`FreeGroup.sphereSum_one_mul_sphereSum_add_two`,
`FreeGroup.mul_powerSeriesMk_sphereSum_eq_one_sub_X_sq`) relate these coefficients to those of the
sphere sums, whose coefficient at `1` vanishes off radius zero.

**The spectral radius.** For `k = |α| ≥ 1` put `b = 2k - 1` and `r = 1/√b`. The function
`x ↦ r^|x|` on the tree is an eigenfunction of the adjacency operator `A₁` away from `1`: a word of
length `n ≥ 1` has one neighbour of length `n - 1` and `b` of length `n + 1`, and
`r^(n-1) + b r^(n+1) = 2√b rⁿ`. Its truncation `W = ∑_{m < N + 2} rᵐ A_m` to a ball satisfies, by
the sphere recursion alone,

```text
A₁ W = 2√b W - (2√b - 2k r) - r^N A_(N+1) + r^(N+1) A_(N+2).
```

Pairing this identity with `W` gives the Rayleigh quotient `⟨A₁ W, W⟩ = 2√b (‖W‖₂² - 1)`, and
`‖W‖₂² = 1 + (N + 1) 2k/b` grows without bound, using `|S_(m+1)| = 2k bᵐ`
(`FreeGroup.card_sphere_succ`); since Rayleigh quotients are at most the spectral radius, this
gives `√b/k ≤ ρ`. Pairing the identity with the walk's laws `μ^{*j}`, which are nonnegative and
supported in the ball of radius `j`, gives `⟨μ^{*(j+1)}, W⟩ ≤ (√b/k) ⟨μ^{*j}, W⟩` for `j ≤ N`, so
taking `N = n` the return probabilities satisfy `p_n ≤ (√b/k)ⁿ`, and `ρ ≤ √b/k`. Hence
`ρ = √(2k - 1)/k`, the value `2√(d - 1)/d` of the spectral radius of the `d`-regular tree.
Pushing the walk forward along a homomorphism `φ` out of the free group can only increase its
return probabilities, so the image walk has spectral radius at least `√(2k - 1)/k`.

## Main definitions

* `TauCeti.freeGroupStep α`: the step law of the simple random walk on `FreeGroup α`.

## Main results

* `TauCeti.freeGroupStep_eq_smul_sphereSum_one`: `freeGroupStep α = d⁻¹ A₁`.
* `TauCeti.coeff_freeGroupStep`: the step law is `1 / d` on the elements of word length one.
* `TauCeti.coeff_freeGroupStep_pow_succ`: the law of the walk after `n + 1` steps at `g` is the
  average of its law after `n` steps over the neighbours of `g`.
* `TauCeti.isSymmetricStep_freeGroupStep`: for nonempty `α` it is a symmetric step measure.
* `TauCeti.returnProb_freeGroupStep`: `p_n = (A₁ⁿ)(1) / dⁿ`.
* `TauCeti.returnProb_freeGroupStep_le`: `p_n ≤ (√(2k - 1)/k)ⁿ`.
* `TauCeti.walkSpectralRadius_freeGroupStep`: the spectral radius of the simple random walk on the
  free group of rank `k` is `√(2k - 1)/k`.
* `TauCeti.sqrt_two_mul_card_sub_one_lt_card`: `√(2k - 1) < k` for `k ≥ 2`, so the spectral
  radius of the simple random walk on the free group itself is less than `1`.
* `MonoidHom.walkSpectralRadius_freeGroupStep_le_map`: the image of the simple random walk under
  any homomorphism has spectral radius at least `√(2k - 1)/k`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.3, pp. 188–189 (simple random walk on the regular tree, and its spectral radius
  `2√(d - 1)/d`).
* H. Kesten, *Symmetric random walks on groups*, Trans. Amer. Math. Soc. 92 (1959), 336–354.
-/

public section

open Finset FreeGroup MonoidAlgebra DiscreteConvolution

namespace TauCeti

variable (α : Type*) [Fintype α]

/-- The step law of the simple random walk on the free group `FreeGroup α` on a finite type:
mass `1 / (2 |α|)` on each free generator `of a` and on its inverse. For `α = Fin k` this is the
simple random walk on the free group of rank `k`. Over an empty `α` it is `0`. -/
noncomputable def freeGroupStep : MonoidAlgebra ℝ (FreeGroup α) :=
  ∑ a : α, (single (of a) (2 * Fintype.card α : ℝ)⁻¹ + single (of a)⁻¹ (2 * Fintype.card α : ℝ)⁻¹)

variable {α} [DecidableEq α]

/-- The step law of the simple random walk is the sphere sum of radius one divided by the degree
`2 |α|` of the Cayley tree. -/
theorem freeGroupStep_eq_smul_sphereSum_one :
    freeGroupStep α = (2 * Fintype.card α : ℝ)⁻¹ • sphereSum ℝ 1 := by
  simp [freeGroupStep, sphereSum_one_eq_sum_of, Finset.smul_sum]

/-- The step law of the simple random walk is `1 / (2 |α|)` on the elements of word length one,
the free generators and their inverses, and `0` elsewhere. -/
@[simp]
theorem coeff_freeGroupStep (g : FreeGroup α) :
    (freeGroupStep α).coeff g = if norm g = 1 then (2 * Fintype.card α : ℝ)⁻¹ else 0 := by
  rw [freeGroupStep_eq_smul_sphereSum_one, coeff_smul_apply, coeff_sphereSum]
  split_ifs <;> simp

omit [DecidableEq α] in
/-- The step law of the simple random walk is nonnegative. -/
theorem _root_.FreeGroup.coeff_freeGroupStep_nonneg (g : FreeGroup α) :
    0 ≤ (freeGroupStep α).coeff g := by
  classical
  rw [coeff_freeGroupStep]
  split_ifs <;> positivity

omit [DecidableEq α] in
/-- **One step of the simple random walk.** The law `μ^{*(n+1)}` at `g` is the average of the law
`μ^{*n}` over the `2 |α|` neighbours `mk [x] * g` of `g` in the Cayley tree. -/
theorem coeff_freeGroupStep_pow_succ (n : ℕ) (g : FreeGroup α) :
    (freeGroupStep α ^ (n + 1)).coeff g =
      (2 * Fintype.card α : ℝ)⁻¹ *
        ∑ x : α × Bool, (freeGroupStep α ^ n).coeff (mk [x] * g) := by
  classical
  rw [pow_succ', freeGroupStep_eq_smul_sphereSum_one, smul_mul_assoc, coeff_smul_apply,
    coeff_sphereSum_one_mul, smul_eq_mul]

omit [DecidableEq α] in
/-- **The simple random walk is symmetric.** For nonempty `α`, the coefficient function of
`freeGroupStep α` is a symmetric step measure: nonnegative, of total mass one, and invariant
under `g ↦ g⁻¹`. -/
theorem isSymmetricStep_freeGroupStep [Nonempty α] :
    IsSymmetricStep ⇑(freeGroupStep α).coeff := by
  classical
  refine ⟨coeff_freeGroupStep_nonneg, ?_, fun g ↦ by simp⟩
  · have hd : (2 * Fintype.card α : ℝ) ≠ 0 := by
      have := Fintype.card_pos (α := α)
      positivity
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (f := ⇑(freeGroupStep α).coeff)
      (s := sphere 1)
      fun g hg ↦ by simp [mt mem_sphere.2 hg]
    have hc : ∀ g ∈ sphere 1, (freeGroupStep α).coeff g = (2 * Fintype.card α : ℝ)⁻¹ :=
      fun g hg ↦ by simp [mem_sphere.1 hg]
    rwa [sum_congr rfl hc, sum_const, card_sphere_one, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat, mul_inv_cancel₀ hd] at h

/-- **Return probabilities of the simple random walk.** `p_n = (A₁ⁿ)(1) / (2 |α|)ⁿ`, where the
coefficient of `A₁ⁿ` at `1` counts the closed walks of length `n` from `1` in the Cayley tree. -/
theorem returnProb_freeGroupStep (n : ℕ) :
    returnProb ⇑(freeGroupStep α).coeff n =
      (sphereSum (α := α) ℝ 1 ^ n).coeff 1 / (2 * Fintype.card α : ℝ) ^ n := by
  rw [MonoidAlgebra.returnProb_coeff, freeGroupStep_eq_smul_sphereSum_one, smul_pow,
    coeff_smul_apply, smul_eq_mul, inv_pow, inv_mul_eq_div]

/-! ### The spectral radius -/

/-- The radial function `x ↦ r^|x|` truncated to the ball of radius `N - 1`:
`∑_{m < N} rᵐ A_m`. -/
private noncomputable def radial (r : ℝ) (N : ℕ) : MonoidAlgebra ℝ (FreeGroup α) :=
  ∑ m ∈ range N, r ^ m • sphereSum ℝ m

private theorem coeff_radial (r : ℝ) (N : ℕ) (g : FreeGroup α) :
    (radial r N).coeff g = if norm g < N then r ^ norm g else 0 := by
  simp [radial, coeff_sum]

/-- The truncated radial function with `(2k - 1) r² = 1` is an eigenfunction of `A₁` with
eigenvalue `2/r = 2√(2k - 1)` up to corrections at radii `0`, `N + 1` and `N + 2`. -/
private theorem sphereSum_one_mul_radial [Nonempty α] {r : ℝ}
    (hr : (2 * Fintype.card α - 1 : ℝ) * r ^ 2 = 1) (N : ℕ) :
    sphereSum ℝ 1 * radial (α := α) r (N + 2) =
      (2 / r) • radial r (N + 2) - (2 / r - 2 * Fintype.card α * r) • 1 -
        r ^ N • sphereSum ℝ (N + 1) + r ^ (N + 1) • sphereSum ℝ (N + 2) := by
  have hk : 1 ≤ 2 * Fintype.card α := by
    have := Fintype.card_pos (α := α)
    omega
  have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ (by rintro rfl; simp at hr)
  induction N with
  | zero =>
    simp only [radial, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, one_smul,
      pow_one, sphereSum_zero, mul_add, mul_one, mul_smul_comm, sphereSum_one_mul_sphereSum_one]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    rw [div_eq_mul_inv]
    linear_combination (norm := module) (-2 : ℝ) • hrr • sphereSum (α := α) ℝ 1
  | succ N ih =>
    rw [radial, sum_range_succ, ← radial, mul_add, ih, mul_smul_comm,
      sphereSum_one_mul_sphereSum_add_two, ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast [Nat.cast_sub hk]
    rw [div_eq_mul_inv]
    linear_combination (norm := module) (r ^ N) • hr • sphereSum (α := α) ℝ (N + 1) -
      (2 * r ^ (N + 1)) • hrr • sphereSum (α := α) ℝ (N + 2)

/-- The coefficients of `μ ⋆ W` for the step law `μ = A₁ / (2k)` and the truncated radial function
`W`, read off from `sphereSum_one_mul_radial`. -/
private theorem coeff_freeGroupStep_mul_radial [Nonempty α] {r : ℝ}
    (hr : (2 * Fintype.card α - 1 : ℝ) * r ^ 2 = 1) (N : ℕ) (g : FreeGroup α) :
    (freeGroupStep α * radial r (N + 2)).coeff g =
      (2 * Fintype.card α : ℝ)⁻¹ * ((2 / r) * (if norm g < N + 2 then r ^ norm g else 0) -
        (2 / r - 2 * Fintype.card α * r) * (if norm g = 0 then 1 else 0) -
        r ^ N * (if norm g = N + 1 then 1 else 0) +
        r ^ (N + 1) * (if norm g = N + 2 then 1 else 0)) := by
  rw [freeGroupStep_eq_smul_sphereSum_one, smul_mul_assoc, sphereSum_one_mul_radial hr,
    coeff_smul_apply, ← sphereSum_zero (R := ℝ)]
  simp only [coeff_add, coeff_sub, coeff_smul, add_apply, sub_apply, _root_.smul_apply,
    coeff_radial, coeff_sphereSum, smul_eq_mul]

section Pairing

variable [Nonempty α] {r : ℝ}

/-- Each sphere of positive radius carries total weight `2k r²` for the squared radial function,
when `(2k - 1) r² = 1`. -/
private theorem card_sphere_succ_mul_sq (hr : (2 * Fintype.card α - 1 : ℝ) * r ^ 2 = 1) (m : ℕ) :
    (#(sphere (α := α) (m + 1)) : ℝ) * (r ^ (m + 1)) ^ 2 = 2 * Fintype.card α * r ^ 2 := by
  have hk : 1 ≤ 2 * Fintype.card α := by
    have := Fintype.card_pos (α := α)
    omega
  rw [card_sphere_succ]
  push_cast [Nat.cast_sub hk]
  calc 2 * (Fintype.card α : ℝ) * (2 * Fintype.card α - 1) ^ m * (r ^ (m + 1)) ^ 2
      = 2 * Fintype.card α * r ^ 2 * ((2 * Fintype.card α - 1) ^ m * (r ^ 2) ^ m) := by ring
    _ = 2 * Fintype.card α * r ^ 2 * ((2 * Fintype.card α - 1) * r ^ 2) ^ m := by rw [mul_pow]
    _ = 2 * Fintype.card α * r ^ 2 := by rw [hr, one_pow, mul_one]

/-- The squared `ℓ²` norm of the truncated radial function: `‖W‖₂² = 1 + (N + 1) 2k r²`. -/
private theorem tsum_coeff_radial_sq (hr : (2 * Fintype.card α - 1 : ℝ) * r ^ 2 = 1) (N : ℕ) :
    ∑' x, (radial (α := α) r (N + 2)).coeff x ^ 2 =
      1 + (N + 1) * (2 * Fintype.card α * r ^ 2) := by
  simp_rw [coeff_radial]
  rw [tsum_apply_norm (fun n ↦ (if n < N + 2 then r ^ n else 0) ^ 2) (N := N + 2)
    fun m hm ↦ by simp [not_lt.2 hm]]
  rw [sum_congr rfl (g := fun m ↦ #(sphere (α := α) m) • (r ^ m) ^ 2)
    fun m hm ↦ by simp only [mem_range.1 hm, ↓reduceIte], sum_range_succ']
  simp only [nsmul_eq_mul, card_sphere_succ_mul_sq hr, sum_const, card_range, sphere_zero,
    card_singleton]
  push_cast
  ring

/-- The Rayleigh numerator of the truncated radial function: `⟨μ ⋆ W, W⟩ = 2 (N + 1) r`. -/
private theorem tsum_coeff_freeGroupStep_mul_radial_mul
    (hr : (2 * Fintype.card α - 1 : ℝ) * r ^ 2 = 1) (hr0 : 0 < r) (N : ℕ) :
    ∑' x, (freeGroupStep α * radial r (N + 2)).coeff x * (radial r (N + 2)).coeff x =
      2 * (N + 1) * r := by
  set k : ℝ := (Fintype.card α : ℝ) with hk_def
  have hk : 0 < k := Nat.cast_pos.2 Fintype.card_pos
  simp_rw [coeff_freeGroupStep_mul_radial hr, coeff_radial]
  rw [tsum_apply_norm (fun n ↦ (2 * k)⁻¹ * ((2 / r) * (if n < N + 2 then r ^ n else 0) -
    (2 / r - 2 * k * r) * (if n = 0 then 1 else 0) - r ^ N * (if n = N + 1 then 1 else 0) +
    r ^ (N + 1) * (if n = N + 2 then 1 else 0)) * (if n < N + 2 then r ^ n else 0))
    (N := N + 2) fun m hm ↦ by simp [not_lt.2 hm]]
  -- the radii `0` and `N + 1` carry the corrections; each radius in between contributes `2r`
  rw [sum_range_succ, sum_range_succ']
  have hmid : ∀ m ∈ range N, #(sphere (α := α) (m + 1)) • ((2 * k)⁻¹ *
      ((2 / r) * (if m + 1 < N + 2 then r ^ (m + 1) else 0) -
      (2 / r - 2 * k * r) * (if m + 1 = 0 then 1 else 0) -
      r ^ N * (if m + 1 = N + 1 then 1 else 0) +
      r ^ (N + 1) * (if m + 1 = N + 2 then 1 else 0)) *
      (if m + 1 < N + 2 then r ^ (m + 1) else 0)) = (2 * k)⁻¹ * (2 / r) * (2 * k * r ^ 2) := by
    intro m hm
    have hm := mem_range.1 hm
    have hS := card_sphere_succ_mul_sq hr m
    rw [← hk_def] at hS
    simp only [nsmul_eq_mul, show m + 1 < N + 2 by omega, show m + 1 ≠ 0 by omega,
      show m + 1 ≠ N + 1 by omega, show m + 1 ≠ N + 2 by omega, ↓reduceIte]
    linear_combination (2 * k)⁻¹ * (2 / r) * hS
  rw [sum_congr rfl hmid]
  have h1 : (#(sphere (α := α) (N + 1)) : ℝ) * (r ^ N) ^ 2 = 2 * k := by
    have := card_sphere_succ_mul_sq hr N
    rw [show (r ^ (N + 1)) ^ 2 = (r ^ N) ^ 2 * r ^ 2 by ring, ← mul_assoc] at this
    exact mul_right_cancel₀ (by positivity) this
  simp only [sum_const, card_range, nsmul_eq_mul, sphere_zero, card_singleton,
    show 0 < N + 2 by omega, show N + 1 < N + 2 by omega, show N + 1 ≠ 0 by omega,
    show 0 ≠ N + 1 by omega, show 0 ≠ N + 2 by omega, show N + 1 ≠ N + 2 by omega,
    ↓reduceIte, pow_succ]
  field_simp
  push_cast
  linear_combination r ^ 2 * h1

omit [Nonempty α] in
/-- The law of the simple random walk at time `j` is supported in the ball of radius `j`. -/
private theorem coeff_freeGroupStep_pow_of_lt_norm {j : ℕ} {g : FreeGroup α} (hg : j < norm g) :
    (freeGroupStep α ^ j).coeff g = 0 := by
  induction j generalizing g with
  | zero =>
    have : g ≠ 1 := by rintro rfl; simp at hg
    simp [one_def, Ne.symm this]
  | succ j ih =>
    rw [pow_succ', freeGroupStep_eq_smul_sphereSum_one, smul_mul_assoc, coeff_smul_apply,
      coeff_sphereSum_one_mul, sum_eq_zero fun y _ ↦ ?_, smul_zero]
    rw [← freeGroupStep_eq_smul_sphereSum_one]
    refine ih ?_
    rw [norm_mk_singleton_mul]
    split_ifs <;> omega

/-- One step of the walk multiplies the pairing of its law with the truncated radial function by
at most `(2/r)/(2k)`, as long as the law stays inside the ball where the identity of
`sphereSum_one_mul_radial` has no boundary corrections. -/
private theorem tsum_coeff_freeGroupStep_pow_succ_mul_radial_le
    (hr : (2 * Fintype.card α - 1 : ℝ) * r ^ 2 = 1) (hr0 : 0 < r) {j N : ℕ} (hj : j ≤ N) :
    ∑' g, (freeGroupStep α ^ (j + 1)).coeff g * (radial r (N + 2)).coeff g ≤
      (2 / r) / (2 * Fintype.card α) *
        ∑' g, (freeGroupStep α ^ j).coeff g * (radial r (N + 2)).coeff g := by
  set k : ℝ := (Fintype.card α : ℝ) with hk_def
  have hk : 1 ≤ k := Nat.one_le_cast.2 Fintype.card_pos
  -- the correction at `1` has a sign: `2/r - 2k r = (2k - 2) r ≥ 0`
  have hc0 : 0 ≤ 2 / r - 2 * k * r := by
    have : 2 / r = 2 * (2 * k - 1) * r := by
      rw [div_eq_iff hr0.ne']
      linear_combination -2 * hr
    rw [this]
    nlinarith
  have hμ := isSymmetricStep_freeGroupStep (α := α)
  rw [pow_succ', ← ringConvolution_coeff,
    tsum_ringConvolution_mul_eq_tsum_mul_ringConvolution hμ.summable hμ.apply_inv
      (freeGroupStep α ^ j).coeff.summable_sq (radial r (N + 2)).coeff.summable_sq,
    ringConvolution_coeff, ← tsum_mul_left]
  refine (summable_mul_of_summable_sq (Finsupp.summable_sq _) (Finsupp.summable_sq _)).tsum_le_tsum
    (fun g ↦ ?_)
    ((summable_mul_of_summable_sq (Finsupp.summable_sq _) (Finsupp.summable_sq _)).mul_left _)
  rw [coeff_freeGroupStep_mul_radial hr, coeff_radial, ← hk_def]
  by_cases hg : N + 1 ≤ norm g
  · rw [coeff_freeGroupStep_pow_of_lt_norm (by omega)]
    simp
  · simp only [show norm g ≠ N + 1 by omega, show norm g ≠ N + 2 by omega, ↓reduceIte, mul_zero,
      sub_zero, add_zero]
    have hP : 0 ≤ (freeGroupStep α ^ j).coeff g := coeff_pow_nonneg hμ.nonneg j g
    have h3 : 0 ≤ (freeGroupStep α ^ j).coeff g * (2 / r - 2 * k * r) *
        (if norm g = 0 then 1 else 0) := by
      have : (0 : ℝ) ≤ if norm g = 0 then 1 else 0 := by split_ifs <;> norm_num
      positivity
    have h4 := mul_nonneg (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * k)) h3
    linear_combination h4

end Pairing

omit [DecidableEq α] in
/-- **Kesten's lower bound for the free group.** For nonempty `α`, the spectral radius of the
simple random walk on the free group of rank `k` is at least `√(2k - 1)/k`. -/
private theorem le_walkSpectralRadius_freeGroupStep [Nonempty α] :
    √(2 * Fintype.card α - 1) / Fintype.card α ≤
      walkSpectralRadius ⇑(freeGroupStep α).coeff := by
  classical
  -- the Rayleigh quotients of the truncated radial functions
  -- `∑_{m < N + 2} (2k - 1)^(-m/2) A_m` tend to `√(2k - 1)/k`
  set k : ℝ := (Fintype.card α : ℝ)
  have hk : 1 ≤ k := Nat.one_le_cast.2 Fintype.card_pos
  set t := √(2 * k - 1)
  have ht : 0 < t := Real.sqrt_pos.2 (by linarith)
  have hr : (2 * k - 1) * t⁻¹ ^ 2 = 1 := by
    rw [← Real.sq_sqrt (by linarith : 0 ≤ 2 * k - 1), inv_pow, mul_inv_cancel₀ (by positivity)]
  have hμ := isSymmetricStep_freeGroupStep (α := α)
  set ρ := walkSpectralRadius ⇑(freeGroupStep α).coeff
  -- Rayleigh quotients are at most `ρ`: `2 (N + 1) r ≤ ρ ‖W‖₂²`
  have key (N : ℕ) : 2 * (N + 1) * t⁻¹ ≤ ρ * (1 + (N + 1) * (2 * k * t⁻¹ ^ 2)) := by
    have hR := abs_tsum_ringConvolution_mul_le_walkSpectralRadius_mul hμ.nonneg hμ.summable
      hμ.apply_inv (radial (α := α) t⁻¹ (N + 2)).coeff.summable_sq
    rw [ringConvolution_coeff, sq_l2Norm, tsum_coeff_freeGroupStep_mul_radial_mul hr
      (inv_pos.2 ht), tsum_coeff_radial_sq hr] at hR
    exact (le_abs_self _).trans hR
  -- and they tend to `2 r / (2k r²) = t / k` as `N → ∞`
  have htk : t / k = 2 * t⁻¹ / (2 * k * t⁻¹ ^ 2) := by
    field_simp
  by_contra hlt
  rw [not_le, htk] at hlt
  have hc : 0 < 2 * k * t⁻¹ ^ 2 := by positivity
  have hd : 0 < 2 * t⁻¹ - ρ * (2 * k * t⁻¹ ^ 2) := by
    rw [lt_div_iff₀ hc] at hlt
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (ρ / (2 * t⁻¹ - ρ * (2 * k * t⁻¹ ^ 2)))
  rw [div_lt_iff₀ hd] at hN
  nlinarith [key N]

omit [DecidableEq α] in
/-- **Decay of the return probabilities on the free group.** The return probabilities of the
simple random walk on the free group of rank `k` satisfy `p_n ≤ (√(2k - 1)/k)ⁿ`. -/
theorem returnProb_freeGroupStep_le (n : ℕ) :
    returnProb ⇑(freeGroupStep α).coeff n ≤
      (√(2 * Fintype.card α - 1) / Fintype.card α) ^ n := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · have h : freeGroupStep α = 0 := by simp [freeGroupStep]
    rw [h, returnProb_coeff]
    rcases n with _ | n <;> simp
  set k : ℝ := (Fintype.card α : ℝ)
  have hk : 1 ≤ k := Nat.one_le_cast.2 Fintype.card_pos
  set t := √(2 * k - 1)
  have ht : 0 < t := Real.sqrt_pos.2 (by linarith)
  have hr : (2 * k - 1) * t⁻¹ ^ 2 = 1 := by
    rw [← Real.sq_sqrt (by linarith : 0 ≤ 2 * k - 1), inv_pow, mul_inv_cancel₀ (by positivity)]
  have hq : 2 / t⁻¹ / (2 * k) = t / k := by
    field_simp
  -- the pairing `L j = ⟨μ^{*j}, W⟩` with `W = radial t⁻¹ (n + 2)` is at most `(t / k)ʲ`
  set W := radial (α := α) t⁻¹ (n + 2)
  set L : ℕ → ℝ := fun j ↦ ∑' g, (freeGroupStep α ^ j).coeff g * W.coeff g
  have hL (j : ℕ) (hj : j ≤ n) : L j ≤ (t / k) ^ j := by
    induction j with
    | zero =>
      simp only [L, pow_zero]
      rw [tsum_eq_single 1 fun g hg ↦ by simp [one_def, hg]]
      simp [W, coeff_radial]
    | succ j ih =>
      calc L (j + 1) ≤ t / k * L j := by
            rw [← hq]
            exact tsum_coeff_freeGroupStep_pow_succ_mul_radial_le hr (inv_pos.2 ht) (by omega)
        _ ≤ t / k * (t / k) ^ j := by gcongr; exact ih (by omega)
        _ = (t / k) ^ (j + 1) := by ring
  -- the return probability is one term of the pairing, all of whose terms are nonnegative
  have hμ := isSymmetricStep_freeGroupStep (α := α)
  rw [MonoidAlgebra.returnProb_coeff]
  calc (freeGroupStep α ^ n).coeff 1 = (freeGroupStep α ^ n).coeff 1 * W.coeff 1 := by
        simp [W, coeff_radial]
    _ ≤ L n := (summable_mul_of_summable_sq (Finsupp.summable_sq _)
        (Finsupp.summable_sq _)).le_tsum 1 fun g _ ↦ mul_nonneg
        (coeff_pow_nonneg hμ.nonneg n g)
        (by rw [coeff_radial]; split_ifs <;> positivity)
    _ ≤ (t / k) ^ n := hL n le_rfl

omit [DecidableEq α] in
/-- **Kesten's spectral radius of the free group** (Lyons–Peres, §6.3). The spectral
radius of the simple random walk on the free group of rank `k = |α|` is `√(2k - 1)/k`, the value
`2√(d - 1)/d` for the `d`-regular tree with `d = 2k`. For `k = 0` both sides are `0`. -/
theorem walkSpectralRadius_freeGroupStep :
    walkSpectralRadius ⇑(freeGroupStep α).coeff =
      √(2 * Fintype.card α - 1) / Fintype.card α := by
  classical
  have h0 := coeff_freeGroupStep_nonneg (α := α)
  refine le_antisymm (walkSpectralRadius_le_of_returnProb_le_mul_pow (K := 1) h0 (by positivity)
    (.of_forall fun n ↦ by rw [one_mul]; exact returnProb_freeGroupStep_le n)) ?_
  rcases isEmpty_or_nonempty α with hα | hα
  · simpa using walkSpectralRadius_nonneg h0
  · exact le_walkSpectralRadius_freeGroupStep

omit [DecidableEq α] in
/-- **Images of the simple random walk** (Lyons–Peres, proof of Theorem 6.10, p. 190). For every
homomorphism `φ` from the free group of rank `k = |α|` to a group, or any monoid, `Γ`, the image
of the simple random walk under `φ` has spectral radius at least `√(2k - 1)/k`, the spectral radius
of the walk on the free group itself. -/
theorem _root_.MonoidHom.walkSpectralRadius_freeGroupStep_le_map {Γ : Type*} [Monoid Γ]
    (φ : FreeGroup α →* Γ) :
    √(2 * Fintype.card α - 1) / Fintype.card α ≤
      walkSpectralRadius ⇑(MonoidAlgebra.mapDomain φ (freeGroupStep α)).coeff := by
  classical
  rw [← walkSpectralRadius_freeGroupStep]
  exact MonoidAlgebra.walkSpectralRadius_coeff_le_walkSpectralRadius_coeff_mapDomain
    coeff_freeGroupStep_nonneg φ

omit [DecidableEq α] in
/-- For `k = |α| ≥ 2`, `√(2k - 1) < k`, since `k² - (2k - 1) = (k - 1)² > 0`. That is, Kesten's
spectral radius `√(2k - 1)/k` of the free group of rank `k` is less than `1`. -/
theorem sqrt_two_mul_card_sub_one_lt_card [Nontrivial α] :
    √(2 * Fintype.card α - 1) < Fintype.card α := by
  have hk : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.one_lt_card
  rw [Real.sqrt_lt' (by linarith)]
  nlinarith

end TauCeti
