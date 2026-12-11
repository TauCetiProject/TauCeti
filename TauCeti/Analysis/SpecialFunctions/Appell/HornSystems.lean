/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Horn
import TauCeti.Analysis.Complex.DoublePowerSeries

/-!
# The differential systems of Horn's `G₂` and `G₃`

With the Euler operators `ϑₓ = x ∂ₓ` and `ϑᵧ = y ∂ᵧ`, Horn's series satisfy the second-order
systems

```text
ϑₓ (β + ϑᵧ − ϑₓ) G₂ = x (α + ϑₓ)(β′ + ϑₓ − ϑᵧ) G₂,
ϑᵧ (β′ + ϑₓ − ϑᵧ) G₂ = y (α′ + ϑᵧ)(β + ϑᵧ − ϑₓ) G₂,
ϑₓ (α + 2ϑᵧ − ϑₓ) G₃ = x (α′ + 2ϑₓ − ϑᵧ)(α′ + 2ϑₓ − ϑᵧ + 1) G₃,
ϑᵧ (α′ + 2ϑₓ − ϑᵧ) G₃ = y (α + 2ϑᵧ − ϑₓ)(α + 2ϑᵧ − ϑₓ + 1) G₃,
```

for `G₂(α, α′; β, β′; x, y)` on the bidisc `max(‖x‖, ‖y‖) < 1` when neither `β` nor `β′` is a
positive integer, and for `G₃(α, α′; x, y)` on `‖x‖ + ‖y‖ < 1/4` when neither `α` nor `α′` is a
positive integer. DLMF §16.14(ii) records that Horn's series satisfy pairs of second-order
equations; the systems are equivalent to the coefficient recurrences
`(m + 1)(β + n − m − 1) c_{m+1,n} = (α + m)(β′ + m − n) c_{m,n}` of `G₂` and
`(m + 1)(α + 2n − m − 1) c_{m+1,n} = (α′ + 2m − n)(α′ + 2m − n + 1) c_{m,n}` of `G₃` (and their
mirror images in `n`), which follow from `Γ(z + 1) = z Γ(z)`. At a positive integer parameter
the recurrences fail, and so do the systems in general: for instance at `β = 1` the coefficient
of `x` is `0` on the left of the first equation and `α β′` on the right (for `β′` not a
nonpositive integer). At a nonpositive integer parameter the function is identically `0`, by
Mathlib's convention `Γ = 0` at the poles, and the systems hold trivially.

The proofs apply the termwise Euler operators of
`TauCeti.Analysis.Complex.DoublePowerSeries` to the coefficient recurrences, which are adapted
from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/GeneralizedHypergeometric/Appell/HornDifferentialEquations.lean`.

## Main results

* `Complex.hornG2_pde_fst`, `Complex.hornG2_pde_snd`: the system of `G₂`.
* `Complex.hornG3_pde_fst`, `Complex.hornG3_pde_snd`: the system of `G₃`.

## References

* NIST *Digital Library of Mathematical Functions*, §16.14 (16.14.5–16.14.6 and §16.14(ii)).
* K. Aomoto and M. Kita, *Theory of Hypergeometric Functions*, Springer, 2011, §3.1.9.
-/

public section

noncomputable section

open scoped Nat

namespace Complex

/-! ### Coefficients -/

/-- The coefficient of `xᵐ yⁿ` in `G₂(α, α′; β, β′; x, y)`. -/
private def hornG2Coeff (a a' b b' : ℂ) (p : ℕ × ℕ) : ℂ :=
  (ascPochhammer ℂ p.1).eval a * (ascPochhammer ℂ p.2).eval a' * pochZ b ((p.2 : ℤ) - p.1) *
    pochZ b' ((p.1 : ℤ) - p.2) / (p.1 ! * p.2 ! : ℂ)

private theorem hornG2_eq_tsum (a a' b b' x y : ℂ) :
    hornG2 a a' b b' x y = ∑' p : ℕ × ℕ, hornG2Coeff a a' b b' p * x ^ p.1 * y ^ p.2 :=
  (hornG2_def a a' b b' x y).trans (tsum_congr fun p => by rw [hornG2Coeff]; ring)

private theorem summable_hornG2Coeff (a a' b b' : ℂ) :
    ∀ q ∈ appellBidisc,
      Summable fun p : ℕ × ℕ => ‖hornG2Coeff a a' b b' p * q.1 ^ p.1 * q.2 ^ p.2‖ :=
  fun _ hq => (summable_hornG2 hq).congr fun p => by rw [hornG2Coeff]; ring_nf

private theorem hornG2Coeff_swap (a a' b b' : ℂ) (m n : ℕ) :
    hornG2Coeff a a' b b' (m, n) = hornG2Coeff a' a b' b (n, m) := by
  simp only [hornG2Coeff]
  ring

/-- The first-index recurrence of the coefficients of `G₂`. -/
private theorem hornG2Coeff_succ_fst (a a' : ℂ) {b b' : ℂ} (hb : ∀ n : ℕ, b ≠ n + 1)
    (hb' : ∀ n : ℕ, b' ≠ n + 1) (m n : ℕ) :
    (m + 1 : ℂ) * (b + n - m - 1) * hornG2Coeff a a' b b' (m + 1, n) =
      (a + m) * (b' + m - n) * hornG2Coeff a a' b b' (m, n) := by
  have h₁ := pochZ_add_one_of_forall_ne hb ((n : ℤ) - (m + 1))
  have h₂ := pochZ_add_one_of_forall_ne hb' ((m : ℤ) - n)
  rw [show (n : ℤ) - (m + 1) + 1 = n - m by ring] at h₁
  rw [show (m : ℤ) - n + 1 = (m + 1 : ℕ) - n by push_cast; ring] at h₂
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  simp only [hornG2Coeff, h₁, h₂, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The coefficient of `xᵐ yⁿ` in `G₃(α, α′; x, y)`. -/
private def hornG3Coeff (a a' : ℂ) (p : ℕ × ℕ) : ℂ :=
  pochZ a (2 * (p.2 : ℤ) - p.1) * pochZ a' (2 * (p.1 : ℤ) - p.2) / (p.1 ! * p.2 ! : ℂ)

private theorem hornG3_eq_tsum (a a' x y : ℂ) :
    hornG3 a a' x y = ∑' p : ℕ × ℕ, hornG3Coeff a a' p * x ^ p.1 * y ^ p.2 :=
  (hornG3_def a a' x y).trans (tsum_congr fun p => by rw [hornG3Coeff]; ring)

private theorem summable_hornG3Coeff (a a' : ℂ) :
    ∀ q ∈ hornG3Domain, Summable fun p : ℕ × ℕ => ‖hornG3Coeff a a' p * q.1 ^ p.1 * q.2 ^ p.2‖ :=
  fun _ hq => (summable_hornG3 hq).congr fun p => by rw [hornG3Coeff]; ring_nf

private theorem hornG3Coeff_swap (a a' : ℂ) (m n : ℕ) :
    hornG3Coeff a a' (m, n) = hornG3Coeff a' a (n, m) := by
  simp only [hornG3Coeff]
  ring

/-- The first-index recurrence of the coefficients of `G₃`. -/
private theorem hornG3Coeff_succ_fst {a a' : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1)
    (ha' : ∀ n : ℕ, a' ≠ n + 1) (m n : ℕ) :
    (m + 1 : ℂ) * (a + 2 * n - m - 1) * hornG3Coeff a a' (m + 1, n) =
      (a' + 2 * m - n) * (a' + 2 * m - n + 1) * hornG3Coeff a a' (m, n) := by
  have h₁ := pochZ_add_one_of_forall_ne ha (2 * (n : ℤ) - (m + 1))
  have h₂ := pochZ_add_one_of_forall_ne ha' (2 * (m : ℤ) - n)
  have h₃ := pochZ_add_one_of_forall_ne ha' (2 * (m : ℤ) - n + 1)
  rw [show 2 * (n : ℤ) - (m + 1) + 1 = 2 * n - m by ring] at h₁
  rw [show 2 * (m : ℤ) - n + 1 + 1 = 2 * (m + 1 : ℕ) - n by push_cast; ring, h₂] at h₃
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  simp only [hornG3Coeff, h₁, h₃, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-! ### The system of `G₂` -/

/-- Both equations of the system of `G₂`, proved together since they share their setup. -/
private theorem hornG2_pde {a a' b b' x y : ℂ} (hb : ∀ n : ℕ, b ≠ n + 1)
    (hb' : ∀ n : ℕ, b' ≠ n + 1) (h : (x, y) ∈ appellBidisc) :
    let G := hornG2 a a' b b'
    let θx : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => s * deriv (fun s' => f s' t) s
    let θy : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => t * deriv (fun t' => f s t') t
    let L₁ : ℂ → ℂ → ℂ := fun s t => b * G s t + θy G s t - θx G s t
    let L₂ : ℂ → ℂ → ℂ := fun s t => b' * G s t + θx G s t - θy G s t
    θx L₁ x y = x * (a * L₂ x y + θx L₂ x y) ∧ θy L₂ x y = y * (a' * L₁ x y + θy L₁ x y) := by
  intro G θx θy L₁ L₂
  have hD := isOpen_appellBidisc
  have hc := summable_hornG2Coeff a a' b b'
  have hG : ∀ q ∈ appellBidisc, G q.1 q.2 = _ := fun q _ => hornG2_eq_tsum a a' b b' q.1 q.2
  have h₁ : ∀ q ∈ appellBidisc, L₁ q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [L₁, θx, θy]; ring) (eq_tsum_of_eq_affine_mul hD hc hG
      (α := b) (β := -1) (γ := 1) (fun _ => rfl) hq))
  have h₂ : ∀ q ∈ appellBidisc, L₂ q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [L₂, θx, θy]; ring) (eq_tsum_of_eq_affine_mul hD hc hG
      (α := b') (β := 1) (γ := -1) (fun _ => rfl) hq))
  have hc₁ := summable_norm_of_eq_affine_mul hD hc (α := b) (β := -1) (γ := 1) (fun _ => rfl)
  have hc₂ := summable_norm_of_eq_affine_mul hD hc (α := b') (β := 1) (γ := -1) (fun _ => rfl)
  constructor
  · refine (mul_deriv_fst_eq_mul_of_succ_fst hD hc₁ hc₂ h₁ h₂ (α := a) (β := 1) (γ := 0)
      (fun m n => ?_) h).trans (by simp only [θx]; ring)
    push_cast
    linear_combination hornG2Coeff_succ_fst a a' hb hb' m n
  · refine (mul_deriv_snd_eq_mul_of_succ_snd hD hc₂ hc₁ h₂ h₁ (α := a') (β := 0) (γ := 1)
      (fun m n => ?_) h).trans (by simp only [θy]; ring)
    rw [hornG2Coeff_swap a a' b b' m (n + 1), hornG2Coeff_swap a a' b b' m n]
    push_cast
    linear_combination hornG2Coeff_succ_fst a' a hb' hb n m

/-- The first equation of the system of Horn's `G₂`,
`ϑₓ(β + ϑᵧ − ϑₓ) G₂ = x (α + ϑₓ)(β′ + ϑₓ − ϑᵧ) G₂`, on the bidisc `max(‖x‖, ‖y‖) < 1`, for `β`
and `β′` not positive integers. -/
theorem hornG2_pde_fst {a a' b b' x y : ℂ} (hb : ∀ n : ℕ, b ≠ n + 1) (hb' : ∀ n : ℕ, b' ≠ n + 1)
    (h : (x, y) ∈ appellBidisc) :
    let G := hornG2 a a' b b'
    let θx : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => s * deriv (fun s' => f s' t) s
    let θy : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => t * deriv (fun t' => f s t') t
    let L₁ : ℂ → ℂ → ℂ := fun s t => b * G s t + θy G s t - θx G s t
    let L₂ : ℂ → ℂ → ℂ := fun s t => b' * G s t + θx G s t - θy G s t
    θx L₁ x y = x * (a * L₂ x y + θx L₂ x y) :=
  (hornG2_pde hb hb' h).1

/-- The second equation of the system of Horn's `G₂`,
`ϑᵧ(β′ + ϑₓ − ϑᵧ) G₂ = y (α′ + ϑᵧ)(β + ϑᵧ − ϑₓ) G₂`, on the bidisc `max(‖x‖, ‖y‖) < 1`, for `β`
and `β′` not positive integers. -/
theorem hornG2_pde_snd {a a' b b' x y : ℂ} (hb : ∀ n : ℕ, b ≠ n + 1) (hb' : ∀ n : ℕ, b' ≠ n + 1)
    (h : (x, y) ∈ appellBidisc) :
    let G := hornG2 a a' b b'
    let θx : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => s * deriv (fun s' => f s' t) s
    let θy : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => t * deriv (fun t' => f s t') t
    let L₁ : ℂ → ℂ → ℂ := fun s t => b * G s t + θy G s t - θx G s t
    let L₂ : ℂ → ℂ → ℂ := fun s t => b' * G s t + θx G s t - θy G s t
    θy L₂ x y = y * (a' * L₁ x y + θy L₁ x y) :=
  (hornG2_pde hb hb' h).2

/-! ### The system of `G₃` -/

/-- Both equations of the system of `G₃`, proved together since they share their setup. -/
private theorem hornG3_pde {a a' x y : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1)
    (ha' : ∀ n : ℕ, a' ≠ n + 1) (h : (x, y) ∈ hornG3Domain) :
    let G := hornG3 a a'
    let θx : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => s * deriv (fun s' => f s' t) s
    let θy : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => t * deriv (fun t' => f s t') t
    let L₁ : ℂ → ℂ → ℂ := fun s t => a * G s t + 2 * θy G s t - θx G s t
    let L₂ : ℂ → ℂ → ℂ := fun s t => (a' + 1) * G s t + 2 * θx G s t - θy G s t
    let M₁ : ℂ → ℂ → ℂ := fun s t => a' * G s t + 2 * θx G s t - θy G s t
    let M₂ : ℂ → ℂ → ℂ := fun s t => (a + 1) * G s t + 2 * θy G s t - θx G s t
    θx L₁ x y = x * (a' * L₂ x y + 2 * θx L₂ x y - θy L₂ x y) ∧
      θy M₁ x y = y * (a * M₂ x y + 2 * θy M₂ x y - θx M₂ x y) := by
  intro G θx θy L₁ L₂ M₁ M₂
  have hD := isOpen_hornG3Domain
  have hc := summable_hornG3Coeff a a'
  have hG : ∀ q ∈ hornG3Domain, G q.1 q.2 = _ := fun q _ => hornG3_eq_tsum a a' q.1 q.2
  have hL₁ : ∀ q ∈ hornG3Domain, L₁ q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [L₁, θx, θy]; ring) (eq_tsum_of_eq_affine_mul hD hc hG
      (α := a) (β := -1) (γ := 2) (fun _ => rfl) hq))
  have hL₂ : ∀ q ∈ hornG3Domain, L₂ q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [L₂, θx, θy]; ring) (eq_tsum_of_eq_affine_mul hD hc hG
      (α := a' + 1) (β := 2) (γ := -1) (fun _ => rfl) hq))
  have hM₁ : ∀ q ∈ hornG3Domain, M₁ q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [M₁, θx, θy]; ring) (eq_tsum_of_eq_affine_mul hD hc hG
      (α := a') (β := 2) (γ := -1) (fun _ => rfl) hq))
  have hM₂ : ∀ q ∈ hornG3Domain, M₂ q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [M₂, θx, θy]; ring) (eq_tsum_of_eq_affine_mul hD hc hG
      (α := a + 1) (β := -1) (γ := 2) (fun _ => rfl) hq))
  constructor
  · refine (mul_deriv_fst_eq_mul_of_succ_fst hD
      (summable_norm_of_eq_affine_mul hD hc (fun _ => rfl))
      (summable_norm_of_eq_affine_mul hD hc (fun _ => rfl)) hL₁ hL₂ (α := a') (β := 2) (γ := -1)
      (fun m n => ?_) h).trans (by simp only [θx, θy]; ring)
    push_cast
    linear_combination hornG3Coeff_succ_fst ha ha' m n
  · refine (mul_deriv_snd_eq_mul_of_succ_snd hD
      (summable_norm_of_eq_affine_mul hD hc (fun _ => rfl))
      (summable_norm_of_eq_affine_mul hD hc (fun _ => rfl)) hM₁ hM₂ (α := a) (β := -1) (γ := 2)
      (fun m n => ?_) h).trans (by simp only [θx, θy]; ring)
    rw [hornG3Coeff_swap a a' m (n + 1), hornG3Coeff_swap a a' m n]
    push_cast
    linear_combination hornG3Coeff_succ_fst ha' ha n m

/-- The first equation of the system of Horn's `G₃`,
`ϑₓ(α + 2ϑᵧ − ϑₓ) G₃ = x (α′ + 2ϑₓ − ϑᵧ)(α′ + 2ϑₓ − ϑᵧ + 1) G₃`, on `‖x‖ + ‖y‖ < 1/4`, for `α`
and `α′` not positive integers. -/
theorem hornG3_pde_fst {a a' x y : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1) (ha' : ∀ n : ℕ, a' ≠ n + 1)
    (h : (x, y) ∈ hornG3Domain) :
    let G := hornG3 a a'
    let θx : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => s * deriv (fun s' => f s' t) s
    let θy : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => t * deriv (fun t' => f s t') t
    let L₁ : ℂ → ℂ → ℂ := fun s t => a * G s t + 2 * θy G s t - θx G s t
    let L₂ : ℂ → ℂ → ℂ := fun s t => (a' + 1) * G s t + 2 * θx G s t - θy G s t
    θx L₁ x y = x * (a' * L₂ x y + 2 * θx L₂ x y - θy L₂ x y) :=
  (hornG3_pde ha ha' h).1

/-- The second equation of the system of Horn's `G₃`,
`ϑᵧ(α′ + 2ϑₓ − ϑᵧ) G₃ = y (α + 2ϑᵧ − ϑₓ)(α + 2ϑᵧ − ϑₓ + 1) G₃`, on `‖x‖ + ‖y‖ < 1/4`, for `α`
and `α′` not positive integers. -/
theorem hornG3_pde_snd {a a' x y : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1) (ha' : ∀ n : ℕ, a' ≠ n + 1)
    (h : (x, y) ∈ hornG3Domain) :
    let G := hornG3 a a'
    let θx : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => s * deriv (fun s' => f s' t) s
    let θy : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => t * deriv (fun t' => f s t') t
    let M₁ : ℂ → ℂ → ℂ := fun s t => a' * G s t + 2 * θx G s t - θy G s t
    let M₂ : ℂ → ℂ → ℂ := fun s t => (a + 1) * G s t + 2 * θy G s t - θx G s t
    θy M₁ x y = y * (a * M₂ x y + 2 * θy M₂ x y - θx M₂ x y) :=
  (hornG3_pde ha ha' h).2

end Complex
