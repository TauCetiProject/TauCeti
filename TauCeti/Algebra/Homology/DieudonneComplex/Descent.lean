/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Abel

/-!
# Descent of divisibility along a divided Frobenius

Let `M` be an abelian group with a differential `d`, and let `p` be a natural number. Let
`Φ : M → M` be an operator with `d Φ = p Φ d`. This is the structure of a Dieudonné complex in the
sense of Bhatt, Lurie and Mathew, without its grading. Suppose that `Φ` satisfies the Cartier
isomorphism condition: it induces a bijection from `M / p` onto the cohomology of `M / p`. This file
proves two statements that descend divisibility by `p`, up to exact elements, along `Φ`.

A Dieudonné complex of Cartier type satisfies this condition and is moreover `p`-torsion-free. Here
torsion-freeness is weakened: multiplication by `p` need not be injective on `M`. It suffices that
`p y ∈ p ^ (j + 1) M` implies `y ∈ p ^ j M`, which also holds for the differential forms on certain
completed rings.

## Main results

* `TauCeti.DieudonneComplex.exists_eq_add_pow_nsmul_of_frobenius`: if `Φ y ∈ dM + p ^ (k + 1) M`,
  then `y ∈ dM + p ^ (k + 1) M`.
* `TauCeti.DieudonneComplex.exists_eq_nsmul_of_frobenius_sub`: if `Φ ω - ω ∈ dM + p M` and
  `p ^ k ω ∈ dM + p ^ (k + 1) M`, then `ω ∈ p M`.

## References

* B. Bhatt, J. Lurie and A. Mathew, *Revisiting the de Rham–Witt complex*, Astérisque **424**
  (2021), §2.4.
-/

public section

namespace TauCeti.DieudonneComplex

/- The hypothesis `htf` says that `p y ∈ p ^ (j + 1) M` implies `y ∈ p ^ j M`. The hypotheses
`hsurj` and `hinj` say that `Φ` induces a bijection from `M / p` onto the cohomology of `M / p`. -/
variable {M : Type*} [AddCommGroup M] {p : ℕ} {D P : Type*}
  [FunLike D M M] [AddMonoidHomClass D M M] [FunLike P M M] {d : D} {Φ : P}

/-- If `p w = d η + p ^ (j + 1) θ`, then `w ∈ Φ (dζ) + dM + p ^ j M` for some `ζ`. -/
private theorem exists_sub_sub_eq_pow_nsmul (hdd : ∀ x, d (d x) = 0)
    (hdΦ : ∀ x, d (Φ x) = p • Φ (d x))
    (htf : ∀ (j : ℕ) (y : M), (∃ z, p • y = p ^ (j + 1) • z) → ∃ z, y = p ^ j • z)
    (hsurj : ∀ η, (∃ z, d η = p • z) → ∃ ζ ξ η', η = Φ ζ + d ξ + p • η') {j : ℕ} {w η θ : M}
    (h : p • w = d η + p ^ (j + 1) • θ) : ∃ ζ ξ z, w - Φ (d ζ) - d ξ = p ^ j • z := by
  -- `dη` is divisible by `p`, so `η = Φ ζ + d ξ + p η'` and `dη = p (Φ (dζ) + dη')`.
  obtain ⟨ζ, ξ, η', rfl⟩ := hsurj η ⟨w - p ^ j • θ, by
    rw [smul_sub, h, smul_smul, ← pow_succ', add_sub_cancel_right]⟩
  obtain ⟨z, hz⟩ := htf j (w - Φ (d ζ) - d η') ⟨θ, by
    simp only [smul_sub, h, map_add, hdΦ, hdd, map_nsmul]; abel⟩
  exact ⟨ζ, η', z, hz⟩

variable [AddMonoidHomClass P M M]

/-- **Descent along the divided Frobenius.** Let `Φ` be an operator with `d Φ = p Φ d` that induces
a bijection from `M / p` onto the cohomology of `M / p`. Suppose that `p y ∈ p ^ (j + 1) M` implies
`y ∈ p ^ j M` for all `j` and `y`. If `Φ y` lies in `dM + p ^ (k + 1) M`, then so does `y`. -/
theorem exists_eq_add_pow_nsmul_of_frobenius (hdd : ∀ x, d (d x) = 0)
    (hdΦ : ∀ x, d (Φ x) = p • Φ (d x))
    (htf : ∀ (j : ℕ) (y : M), (∃ z, p • y = p ^ (j + 1) • z) → ∃ z, y = p ^ j • z)
    (hsurj : ∀ η, (∃ z, d η = p • z) → ∃ ζ ξ η', η = Φ ζ + d ξ + p • η')
    (hinj : ∀ y, (∃ a b, Φ y = d a + p • b) → ∃ z, y = p • z) (k : ℕ) (y : M)
    (h : ∃ a b, Φ y = d a + p ^ (k + 1) • b) : ∃ a b, y = d a + p ^ (k + 1) • b := by
  induction k generalizing y with
  | zero =>
    obtain ⟨a, b, h⟩ := h
    obtain ⟨z, rfl⟩ := hinj y ⟨a, b, by simpa using h⟩
    exact ⟨0, z, by simp⟩
  | succ k ih =>
    obtain ⟨α, β, h⟩ := h
    obtain ⟨y', rfl⟩ := hinj y ⟨α, p ^ (k + 1) • β, by rw [h, smul_smul, ← pow_succ']⟩
    obtain ⟨ζ, ξ, z, hz⟩ :=
      exists_sub_sub_eq_pow_nsmul hdd hdΦ htf hsurj ((map_nsmul Φ p y').symm.trans h)
    obtain ⟨a, b, hab⟩ := ih (y' - d ζ) ⟨ξ, z, by rw [map_sub, ← hz]; abel⟩
    refine ⟨p • (ζ + a), b, ?_⟩
    rw [map_nsmul, map_add, sub_eq_iff_eq_add'.mp hab, pow_succ' p (k + 1), mul_smul]
    simp only [smul_add]; abel

/-- **Forms fixed by the divided Frobenius.** Let `Φ` be an operator with `d Φ = p Φ d` that induces
a bijection from `M / p` onto the cohomology of `M / p`. Suppose that `p y ∈ p ^ (j + 1) M` implies
`y ∈ p ^ j M` for all `j` and `y`. If `Φ ω - ω ∈ dM + p M` and `p ^ k ω ∈ dM + p ^ (k + 1) M` for
some `k`, then `ω ∈ p M`. -/
theorem exists_eq_nsmul_of_frobenius_sub (hdd : ∀ x, d (d x) = 0)
    (hdΦ : ∀ x, d (Φ x) = p • Φ (d x))
    (htf : ∀ (j : ℕ) (y : M), (∃ z, p • y = p ^ (j + 1) • z) → ∃ z, y = p ^ j • z)
    (hsurj : ∀ η, (∃ z, d η = p • z) → ∃ ζ ξ η', η = Φ ζ + d ξ + p • η')
    (hinj : ∀ y, (∃ a b, Φ y = d a + p • b) → ∃ z, y = p • z) {ω : M}
    (hω : ∃ a b, Φ ω - ω = d a + p • b) (k : ℕ)
    (h : ∃ a b, p ^ k • ω = d a + p ^ (k + 1) • b) : ∃ z, ω = p • z := by
  induction k with
  | zero =>
    obtain ⟨a, b, h⟩ := h
    obtain ⟨a', b', h'⟩ := hω
    refine hinj ω ⟨a + a', b + b', ?_⟩
    rw [pow_zero, one_smul, zero_add, pow_one] at h
    rw [sub_eq_iff_eq_add.mp h', h, map_add, smul_add]; abel
  | succ k ih =>
    refine ih ?_
    obtain ⟨η, θ, h⟩ := h
    obtain ⟨μ, ν, hμ⟩ := hω
    obtain ⟨ζ, ξ, z, hz⟩ := exists_sub_sub_eq_pow_nsmul hdd hdΦ htf hsurj (j := k + 1)
      (w := p ^ k • ω) (by rw [smul_smul, ← pow_succ', h])
    -- `Φ (p ^ k ω - dζ)` lies in `dM + p ^ (k + 1) M`, since `Φ ω = ω + dμ + p ν`.
    obtain ⟨a, b, hab⟩ := exists_eq_add_pow_nsmul_of_frobenius hdd hdΦ htf hsurj hinj k
      (p ^ k • ω - d ζ) ⟨ξ + p ^ k • μ, z + ν, by
        have hΦ : p ^ k • Φ ω = d (p ^ k • μ) + p ^ (k + 1) • ν + p ^ k • ω := by
          rw [sub_eq_iff_eq_add.mp hμ, map_nsmul, pow_succ, mul_smul]
          simp only [smul_add]
        rw [map_sub, map_nsmul, hΦ, map_add, smul_add, ← hz]
        abel⟩
    exact ⟨ζ + a, b, by rw [map_add, add_assoc, ← hab]; abel⟩

end TauCeti.DieudonneComplex
