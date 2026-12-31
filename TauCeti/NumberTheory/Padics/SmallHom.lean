/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Homomorphisms to a normed `ℚ_ℓ`-algebra with values close to `1`

Let `A` be a normed algebra over `ℚ_ℓ`, for example a matrix algebra over a normed field
extension of `ℚ_ℓ`, and let `f` be a homomorphism from a group `G` to the multiplicative monoid of
`A`. Suppose that `‖f g - 1‖ ≤ 1 / (4 ℓ)` for each `g : G`. Then `f (g ^ ℓ ^ n)` tends to `1`,
uniformly in `g`, since `x ^ ℓ - 1 = ℓ (x - 1) + ∑_{i < ℓ} (x ^ i - 1) (x - 1)`. It follows that

* `f` is trivial at the elements with an `ℓ ^ n`-th root for each `n`
  (`MonoidHom.apply_eq_one_of_forall_exists_pow`);
* if `f` is continuous, then it is trivial at the elements `x` such that `x ^ p ^ n` tends to `1`,
  for `p` prime to `ℓ` (`MonoidHom.apply_eq_one_of_tendsto_pow_pow`), and so on pro-`p` subgroups.

These are the properties of the small congruence subgroups of `GL_n` that Grothendieck's `ℓ`-adic
monodromy theorem uses. The residue field of the coefficients may be infinite, and `A` need not be
complete.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in
  *Modular functions of one variable II*, Lecture Notes in Math. 349 (1973), §8.
-/

public section

open Filter Topology

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[ℓ] A]

namespace TauCeti

/-- If the powers of `x` are close to `1`, then `x ^ ℓ` is closer to `1` than `x`. -/
private theorem norm_pow_sub_one_le {x : A} {ε : ℝ} (hε : ε ≤ 1 / (4 * ℓ))
    (hx : ∀ i : ℕ, ‖x ^ i - 1‖ ≤ ε) : ‖x ^ ℓ - 1‖ ≤ 3 / 4 * ‖x - 1‖ := by
  have hℓ : (2 : ℝ) ≤ ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).two_le
  have hsum : x ^ ℓ - 1 = (ℓ : ℚ_[ℓ]) • (x - 1) +
      (∑ i ∈ Finset.range ℓ, (x ^ i - 1)) * (x - 1) := by
    rw [Finset.sum_sub_distrib, sub_mul, geom_sum_mul]
    simp [Algebra.smul_def, Finset.sum_const]
  have h1 : ‖(ℓ : ℚ_[ℓ]) • (x - 1)‖ ≤ 1 / 2 * ‖x - 1‖ := by
    rw [norm_smul, Padic.norm_p, one_div]
    gcongr
  have h2 : ‖∑ i ∈ Finset.range ℓ, (x ^ i - 1)‖ ≤ 1 / 4 := by
    refine (norm_sum_le_of_le _ fun i _ ↦ hx i).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (ℓ : ℝ) * ε ≤ ℓ * (1 / (4 * ℓ)) := by gcongr
      _ = 1 / 4 := by field_simp
  calc ‖x ^ ℓ - 1‖ ≤ 1 / 2 * ‖x - 1‖ + 1 / 4 * ‖x - 1‖ := by
        rw [hsum]
        exact (norm_add_le _ _).trans <| add_le_add h1 <| (norm_mul_le _ _).trans <| by gcongr
    _ = 3 / 4 * ‖x - 1‖ := by ring

/-- If all powers of `x` are within `ε ≤ 1 / (4 ℓ)` of `1`, then `x ^ ℓ ^ n` tends to `1`, at a rate
which depends only on `ε`. -/
theorem norm_pow_pow_sub_one_le_of_forall_norm_pow_sub_one_le {x : A} {ε : ℝ}
    (hε : ε ≤ 1 / (4 * ℓ)) (hx : ∀ i : ℕ, ‖x ^ i - 1‖ ≤ ε) (n : ℕ) :
    ‖x ^ ℓ ^ n - 1‖ ≤ (3 / 4) ^ n * ε := by
  induction n with
  | zero => simpa using hx 1
  | succ n ih =>
    rw [pow_succ, pow_mul]
    refine (norm_pow_sub_one_le hε fun i ↦ by simpa [← pow_mul] using hx _).trans ?_
    calc 3 / 4 * ‖x ^ ℓ ^ n - 1‖ ≤ 3 / 4 * ((3 / 4) ^ n * ε) := by gcongr
      _ = (3 / 4) ^ (n + 1) * ε := by ring

end TauCeti

namespace MonoidHom

variable {ε : ℝ}

section Monoid

variable {G : Type*} [Monoid G] {f : G →* A}

/-- Let `f` be a homomorphism to the multiplicative monoid of `A` whose values are within
`ε ≤ 1 / (4 ℓ)` of `1`. Then `f (g n ^ ℓ ^ n)` tends to `1` for each sequence `g`. -/
theorem tendsto_apply_pow_pow (hε : ε ≤ 1 / (4 * ℓ)) (hf : ∀ g, ‖f g - 1‖ ≤ ε) (g : ℕ → G) :
    Tendsto (fun n ↦ f (g n ^ ℓ ^ n)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ (3 / 4) ^ n * ε) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [map_pow]
    refine TauCeti.norm_pow_pow_sub_one_le_of_forall_norm_pow_sub_one_le hε (fun i ↦ ?_) n
    rw [← map_pow]
    exact hf _
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num)
    (by norm_num)).mul_const ε

/-- **No infinitely `ℓ`-divisible elements.** Let `f` be a homomorphism whose values are within
`ε ≤ 1 / (4 ℓ)` of `1`. If `f x` is for each `n` the value of `f` at an `ℓ ^ n`-th power, then
`f x = 1`. -/
theorem apply_eq_one_of_forall_exists_pow (hε : ε ≤ 1 / (4 * ℓ)) (hf : ∀ g, ‖f g - 1‖ ≤ ε) {x : G}
    (hx : ∀ n : ℕ, ∃ y : G, f (y ^ ℓ ^ n) = f x) : f x = 1 := by
  choose y hy using hx
  exact tendsto_nhds_unique (l := atTop) (tendsto_const_nhds.congr fun n ↦ (hy n).symm)
    (tendsto_apply_pow_pow hε hf y)

end Monoid

/-- **Pro-`p` elements act trivially for `p ≠ ℓ`.** Let `f` be a continuous homomorphism whose
values are within `ε ≤ 1 / (4 ℓ)` of `1`. If `x ^ p ^ n` tends to `1` and `p` is prime to `ℓ`, then
`f x = 1`. -/
theorem apply_eq_one_of_tendsto_pow_pow {G : Type*} [Group G] [TopologicalSpace G] {f : G →* A}
    (hfc : Continuous f) (hε : ε ≤ 1 / (4 * ℓ)) (hf : ∀ g, ‖f g - 1‖ ≤ ε) {p : ℕ}
    (hp : p.Coprime ℓ) {x : G} (hx : Tendsto (fun n ↦ x ^ p ^ n) atTop (𝓝 1)) : f x = 1 := by
  have hdvd (n : ℕ) : (ℓ ^ n : ℤ) ∣ 1 - (p : ℤ) ^ (n * (ℓ ^ n).totient) := by
    have := (Nat.ModEq.pow_totient (hp.pow_right n)).pow n
    rw [← pow_mul, one_pow, mul_comm] at this
    exact_mod_cast Nat.modEq_iff_dvd.1 this
  choose c hc using hdvd
  have hmain (n : ℕ) : f x = f ((x ^ c n) ^ ℓ ^ n) * f (x ^ p ^ (n * (ℓ ^ n).totient)) := by
    rw [← map_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    push_cast
    rw [mul_comm (c n), ← hc n, sub_add_cancel, zpow_one]
  have hk : Tendsto (fun n ↦ n * (ℓ ^ n).totient) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n
      (Nat.totient_pos.2 (pow_pos (Fact.out : ℓ.Prime).pos n))) tendsto_id
  refine tendsto_nhds_unique (l := atTop) (tendsto_const_nhds.congr hmain) ?_
  simpa using (tendsto_apply_pow_pow hε hf fun n ↦ x ^ c n).mul
    ((hfc.tendsto 1).comp (hx.comp hk))

end MonoidHom
