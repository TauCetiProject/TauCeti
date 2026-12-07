/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.RepresentationTheory.OfGL.Involution

import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.LinearAlgebra.Eigenspace.Separation

/-!
# The archimedean adjoint dimensions of a Galois representation

Let `ρ` be an `n`-dimensional representation of the absolute Galois group of a number field `F`
of signature `(r₁, r₂)`, over a field `K` of characteristic not `2`. At a complex place the
decomposition group is trivial and `h⁰(G_v, ad⁰ ρ) = n ^ 2 - 1`. At a real place it is generated
by a complex conjugation `c_v`, and if the `±1`-eigenspaces of `ρ(c_v)` have dimensions `a` and
`b`, then `h⁰(G_v, ad⁰ ρ) = a ^ 2 + b ^ 2 - 1`. The representation is *balanced* at `v` when
`|a - b| ≤ 1`; then `a ^ 2 + b ^ 2 - 1 = n (n - 1) / 2 + ⌊(n - 1) / 2⌋`, the least value of
`a ^ 2 + b ^ 2 - 1` with `a + b = n`. Summing over the infinite places gives

`∑_{v ∣ ∞} h⁰(G_v, ad⁰ ρ) = [F : ℚ] n (n - 1) / 2 + l₀`, with `l₀ = r₁ ⌊(n - 1) / 2⌋ + r₂ (n - 1)`,

when `ρ` is balanced at every real place. This is the archimedean term of the Greenberg–Wiles
formula in the numerical coincidence of Calegari and Geraghty: the localized cohomology of the
arithmetic quotients of `Res_{F/ℚ} PGL_n` is expected to be concentrated in the range of degrees
`[q₀, q₀ + l₀]`, and the Taylor–Wiles method needs `l₀ = 0`.

The representation is modelled by a homomorphism `ρ : G →* GL_n(K)` from any group `G` with
elements `c v` indexed by the real places of `F`, acting by involutions. The trace of `ρ(c_v)` is
`a - b`, but in positive characteristic its value in `K` does not detect balance, so balance is
stated through the dimensions of the eigenspaces.

## Main results

* `TauCeti.sq_add_sq_sub_one_of_abs_sub_le_one`: for `a + b = n` with `|a - b| ≤ 1`,
  `a ^ 2 + b ^ 2 - 1 = n (n - 1) / 2 + (n - 1) / 2`.
* `TauCeti.sq_sub_one_eq_two_mul_add`: the complex count `n ^ 2 - 1 = 2 · n (n - 1) / 2 + (n - 1)`.
* `TauCeti.sum_sq_add_sq_sub_one_add_nrComplexPlaces_mul`: the archimedean sum of the local
  counts of balanced eigenspace dimensions.
* `TauCeti.sum_finrank_invariants_adRepresentation_add_nrComplexPlaces_mul`: **the archimedean
  adjoint dimensions** `∑_{v ∣ ∞} h⁰(G_v, ad⁰ ρ) = [F : ℚ] n (n - 1) / 2 + l₀` for a
  representation balanced at every real place.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), §8.4.
-/

public section

open Matrix Module NumberField NumberField.InfinitePlace Representation

namespace TauCeti

/-- **The local count at a balanced real place.** If `a + b = n` and `|a - b| ≤ 1`, then
`a ^ 2 + b ^ 2 - 1 = n (n - 1) / 2 + ⌊(n - 1) / 2⌋`. For `n = 0` both sides vanish. -/
theorem sq_add_sq_sub_one_of_abs_sub_le_one {a b n : ℕ} (hab : a + b = n)
    (h : |(a : ℤ) - b| ≤ 1) : a ^ 2 + b ^ 2 - 1 = n * (n - 1) / 2 + (n - 1) / 2 := by
  rw [abs_le] at h
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n <;> subst hm
  · -- `n = 2 m` forces `a = b = m`
    obtain ⟨ha, hb⟩ : a = m ∧ b = m := by omega
    rw [ha, hb]
    rcases m with _ | m
    · simp
    · have : 2 * (m + 1) * (2 * (m + 1) - 1) / 2 = (m + 1) * (2 * m + 1) := by
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.mul_assoc,
          Nat.mul_div_cancel_left _ two_pos]
      rw [this]
      ring_nf
      omega
  · -- `n = 2 m + 1` forces `{a, b} = {m, m + 1}`
    have : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
      rw [show 2 * m + 1 - 1 = 2 * m by omega, Nat.mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
    rw [this, show (2 * m + 1 - 1) / 2 = m by omega]
    obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ : (a = m + 1 ∧ b = m) ∨ (a = m ∧ b = m + 1) := by omega
    all_goals
      rw [ha, hb]
      ring_nf
      omega

/-- **The local count at a complex place**: `n ^ 2 - 1 = 2 · n (n - 1) / 2 + (n - 1)`. -/
theorem sq_sub_one_eq_two_mul_add (n : ℕ) : n ^ 2 - 1 = 2 * (n * (n - 1) / 2) + (n - 1) := by
  rw [Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel]
    ring_nf
    omega

variable (F : Type*) [Field F] [NumberField F]

/-- **The archimedean sum of balanced local counts.** If `a v + b v = n` and `|a v - b v| ≤ 1` at
every real place `v` of a number field `F` of signature `(r₁, r₂)`, then
`∑_v (a v ^ 2 + b v ^ 2 - 1) + r₂ (n ^ 2 - 1) = [F : ℚ] n (n - 1) / 2 + l₀`, with
`l₀ = r₁ ⌊(n - 1) / 2⌋ + r₂ (n - 1)`. -/
theorem sum_sq_add_sq_sub_one_add_nrComplexPlaces_mul
    [Fintype {w : InfinitePlace F // w.IsReal}] {n : ℕ}
    (a b : {w : InfinitePlace F // w.IsReal} → ℕ) (hab : ∀ v, a v + b v = n)
    (h : ∀ v, |(a v : ℤ) - b v| ≤ 1) :
    ∑ v, (a v ^ 2 + b v ^ 2 - 1) + nrComplexPlaces F * (n ^ 2 - 1) =
      finrank ℚ F * (n * (n - 1) / 2) + (nrRealPlaces F * ((n - 1) / 2) +
        nrComplexPlaces F * (n - 1)) := by
  simp_rw [fun v ↦ sq_add_sq_sub_one_of_abs_sub_le_one (hab v) (h v)]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, sq_sub_one_eq_two_mul_add,
    ← card_add_two_mul_card_eq_rank]
  -- `nrRealPlaces F` counts with Mathlib's classical `Fintype` instance rather than the one in
  -- context; both counts equal `Nat.card`, which needs no instance.
  have : Fintype.card {w : InfinitePlace F // w.IsReal} = nrRealPlaces F := by
    simp only [nrRealPlaces, Fintype.card_eq_nat_card]
  rw [this]
  ring

variable {F} {K G n : Type*} [Field K] [Invertible (2 : K)] [Group G] [Fintype n] [DecidableEq n]

/-- **The archimedean adjoint dimensions.** Let `F` be a number field of signature `(r₁, r₂)` and
`ρ : G →* GL_n(K)` a representation over a field of characteristic not `2`, with an element
`c v ∈ G` for each real place `v` acting by an involution with `±1`-eigenspaces of dimensions
differing by at most one. Then the archimedean terms `h⁰(⟨c v⟩, ad⁰ ρ)` at the real places and
`h⁰(1, ad⁰ ρ) = dim ad⁰ ρ` at the `r₂` complex places add up to
`[F : ℚ] n (n - 1) / 2 + l₀`, with `l₀ = r₁ ⌊(n - 1) / 2⌋ + r₂ (n - 1)`. -/
theorem sum_finrank_invariants_adRepresentation_add_nrComplexPlaces_mul
    [Fintype {w : InfinitePlace F // w.IsReal}] (ρ : G →* GL n K)
    (c : {w : InfinitePlace F // w.IsReal} → G) (hc : ∀ v, ρ (c v) * ρ (c v) = 1)
    (h : ∀ v, |(finrank K (Module.End.eigenspace (ofGL ρ (c v)) 1) : ℤ) -
      finrank K (Module.End.eigenspace (ofGL ρ (c v)) (-1))| ≤ 1) :
    ∑ v, finrank K ↥(invariants ((adRepresentation ρ).comp (Subgroup.zpowers (c v)).subtype) ⊓
        LinearMap.ker (traceLinearMap n K K)) +
      nrComplexPlaces F * finrank K ↥(LinearMap.ker (traceLinearMap n K K)) =
      finrank ℚ F * (Fintype.card n * (Fintype.card n - 1) / 2) +
        (nrRealPlaces F * ((Fintype.card n - 1) / 2) +
          nrComplexPlaces F * (Fintype.card n - 1)) := by
  simp_rw [fun v ↦ finrank_invariants_adRepresentation_zpowers_inf_ker_trace ρ (hc v)]
  have hsl : finrank K ↥(LinearMap.ker (traceLinearMap n K K)) = Fintype.card n ^ 2 - 1 :=
    finrank_sl K n
  rw [hsl]
  refine sum_sq_add_sq_sub_one_add_nrComplexPlaces_mul F _ _ (fun v ↦ ?_) h
  rw [Submodule.finrank_add_eq_of_isCompl (isCompl_eigenspace_one_neg_one
    (isUnit_of_invertible 2) (involutive_ofGL (hc v))), finrank_fintype_fun_eq_card]

end TauCeti
