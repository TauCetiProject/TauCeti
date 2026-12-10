/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.NumberTheory.IntegralLattice.Binary.Character
public import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct
import TauCeti.NumberTheory.LSeries.Quadratic.Character

/-!
# The ordered Euler product of a binary lattice at `s = 1`

Let `L` be a nondegenerate integral lattice of rank two whose primitive discriminant `Δ` is not a
square, as for every definite and every anisotropic indefinite binary lattice. Its quadratic
character `χ_L` (`TauCeti.IntegralLattice.binaryChar`) is then nontrivial, and at every prime
`p ∤ 2 det L` the normalized local density `α_p(L) / 2` is the inverse Euler factor
`1 - χ_L(p) / p` of `L(s, χ_L)` at `s = 1`
(`TauCeti.IntegralLattice.inv_half_localDensity_gramMatrix_eq_inv_one_sub_binaryChar`).

At `s = 1` the Euler product of `χ_L` converges only conditionally, so the product of the local
densities over all primes has a value only as a limit of ordered partial products. This file
computes that limit. For a finite set `S` of primes, the products of `(1 - χ_L(p) / p)⁻¹` over the
primes `p < N` outside `S` converge, as `N → ∞`, to

```text
L(1, χ_L) · ∏_{p ∈ S} (1 - χ_L(p) / p),
```

a positive real number. The convergence is the ordered Euler product of a nontrivial Dirichlet
character at `s = 1` (`DirichletCharacter.tendsto_prod_primesLE_filter_notMem_inv_LFunction_one`);
the positivity holds because `L(1, χ_L) > 0` for a nontrivial quadratic character
(`DirichletCharacter.LFunction_apply_one_pos`) and every deleted factor is a positive real number.
Consequently, for a ℤ-basis `b` of `L` with Gram matrix `B` and any finite set `S` of primes
containing those dividing `2 det B`, the ordered partial products of the normalized local densities
converge:

```text
∏_{p < N} (α_p(B) / 2)⁻¹  ⟶  ∏_{p ∈ S} (α_p(B) / 2)⁻¹ (1 - χ_L(p) / p) · L(1, χ_L).
```

This is the analytic side of the mass of a positive definite binary genus: Conway and Sloane's
mass formula in rank two reads `mass(L) = (2 / π) (det B)^{3/2} ∏_p (α_p(B) / 2)⁻¹`, with the
product taken in increasing order of the primes. The product does not converge unconditionally,
and nothing here asserts an unordered product.

## Main results

* `TauCeti.IntegralLattice.tendsto_prod_primesBelow_filter_notMem_inv_one_sub_binaryChar`: the
  ordered Euler products of `χ_L` with the factors at a finite set `S` deleted converge to
  `L(1, χ_L) ∏_{p ∈ S} (1 - χ_L(p) / p)`.
* `TauCeti.IntegralLattice.LFunction_binaryChar_one_mul_prod_one_sub_pos`: that limit is a positive
  real number.
* `TauCeti.IntegralLattice.tendsto_prod_inv_half_localDensity_gramMatrix`: the ordered partial
  products of the normalized local densities of `L` converge to
  `∏_{p ∈ S} (α_p / 2)⁻¹ (1 - χ_L(p) / p) · L(1, χ_L)`.

## References

* J. H. Conway and N. J. A. Sloane, *Low-dimensional lattices. IV. The mass formula*,
  Proc. Roy. Soc. London A 419 (1988), equation (2) and section 12.
-/

public section

open Filter Finset Module
open scoped Topology ComplexOrder

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V)

/-- For a nonsquare primitive discriminant, the complex character of the lattice is nontrivial. -/
private theorem binaryChar_ne_one {hV : finrank ℚ V = 2} [L.IsNondegenerate]
    (hΔ : ¬ IsSquare (L.binaryDiscriminant hV)) : L.binaryChar ℂ hV ≠ 1 := by
  rwa [Ne, binaryChar_eq_one_iff]

/-- The complex character is the real one followed by `ℝ → ℂ`. -/
private theorem binaryChar_complex_natCast (hV : finrank ℚ V = 2) (n : ℕ) :
    L.binaryChar ℂ hV n = (L.binaryChar ℝ hV n : ℂ) := by
  have hC := L.binaryChar_intCast ℂ hV n
  have hR := L.binaryChar_intCast ℝ hV n
  push_cast at hC hR
  rw [hC, hR, Complex.ofReal_intCast]

/-- At `n > 1` the inverse Euler factor `1 - χ_L(n) / n` is a positive real number, since
`χ_L(n) ∈ {0, 1, -1}`. -/
private theorem one_sub_binaryChar_div_pos (hV : finrank ℚ V = 2) {n : ℕ} (hn : 1 < n) :
    0 < 1 - L.binaryChar ℂ hV n / n := by
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hc : |L.binaryChar ℝ hV n| ≤ 1 := by
    rcases L.binaryChar_isQuadratic ℝ hV n with h | h | h <;> simp [h]
  rw [L.binaryChar_complex_natCast hV,
    show (1 : ℂ) - (L.binaryChar ℝ hV n : ℂ) / n = ((1 - L.binaryChar ℝ hV n / n : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.zero_lt_real, sub_pos, div_lt_one (by linarith)]
  linarith [le_abs_self (L.binaryChar ℝ hV n)]

/-- **The ordered Euler product of a binary lattice at `s = 1`.** Let `L` be a nondegenerate
binary lattice whose primitive discriminant `Δ` is not a square, and `S` a finite set of primes.
The products of `(1 - χ_L(p) / p)⁻¹` over the primes `p < N` outside `S` converge to
`L(1, χ_L) ∏_{p ∈ S} (1 - χ_L(p) / p)` as `N → ∞`.

This is a limit of ordered cutoffs: the Euler product of `χ_L` at `s = 1` does not converge
unconditionally. -/
theorem tendsto_prod_primesBelow_filter_notMem_inv_one_sub_binaryChar (hV : finrank ℚ V = 2)
    [L.IsNondegenerate] (hΔ : ¬ IsSquare (L.binaryDiscriminant hV)) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ Nat.primesBelow N with p ∉ S, (1 - L.binaryChar ℂ hV p / p)⁻¹)
      atTop (𝓝 (DirichletCharacter.LFunction (L.binaryChar ℂ hV) 1 *
        ∏ p ∈ S, (1 - L.binaryChar ℂ hV p / p))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [Nat.primesLE] using
    (L.binaryChar ℂ hV).tendsto_prod_primesLE_filter_notMem_inv_LFunction_one
      (L.binaryChar_ne_one hΔ) hS

/-- **The limit of the ordered Euler product is positive.** For a nondegenerate binary lattice
whose primitive discriminant is not a square and a finite set `S` of primes,
`L(1, χ_L) ∏_{p ∈ S} (1 - χ_L(p) / p)` is a positive real number. -/
theorem LFunction_binaryChar_one_mul_prod_one_sub_pos (hV : finrank ℚ V = 2) [L.IsNondegenerate]
    (hΔ : ¬ IsSquare (L.binaryDiscriminant hV)) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < DirichletCharacter.LFunction (L.binaryChar ℂ hV) 1 *
      ∏ p ∈ S, (1 - L.binaryChar ℂ hV p / p) :=
  mul_pos (DirichletCharacter.LFunction_apply_one_pos (L.binaryChar_isQuadratic ℂ hV)
    (L.binaryChar_ne_one hΔ)) (prod_pos fun p hp ↦ L.one_sub_binaryChar_div_pos hV (hS p hp).one_lt)

/-- The ordered Euler products of the real character, with the factors at the primes of a finite
set `S` deleted, converge to `Re L(1, χ_L) ∏_{p ∈ S prime} (1 - χ_L(p) / p)`. -/
private theorem tendsto_prod_primesBelow_filter_notMem_inv_one_sub_binaryChar_real
    (hV : finrank ℚ V = 2) [L.IsNondegenerate] (hΔ : ¬ IsSquare (L.binaryDiscriminant hV))
    (S : Finset ℕ) :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ Nat.primesBelow N with p ∉ S, (1 - L.binaryChar ℝ hV p / p)⁻¹)
      atTop (𝓝 ((DirichletCharacter.LFunction (L.binaryChar ℂ hV) 1).re *
        ∏ p ∈ S.subtype Nat.Prime, (1 - L.binaryChar ℝ hV (p : ℕ) / (p : ℕ)))) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (L.tendsto_prod_primesBelow_filter_notMem_inv_one_sub_binaryChar hV hΔ
      (S := S.filter Nat.Prime) fun _ hp ↦ (mem_filter.mp hp).2)
  -- deleting the factors at `S` or at its primes gives the same products
  have hfilter (N : ℕ) : {p ∈ Nat.primesBelow N | p ∉ S.filter Nat.Prime} =
      {p ∈ Nat.primesBelow N | p ∉ S} := by
    ext p
    simp +contextual [Nat.mem_primesBelow]
  simp only [Function.comp_def, hfilter, L.binaryChar_complex_natCast hV] at h
  rw [prod_subtype_eq_prod_filter (f := fun p : ℕ ↦ 1 - L.binaryChar ℝ hV p / p)]
  convert h using 2 with N
  · norm_cast
  · norm_cast
    rw [Complex.re_mul_ofReal]

/-- **The ordered product of the normalized local densities of a binary lattice.** Let `L` be a
nondegenerate binary lattice whose primitive discriminant `Δ` is not a square, `b` a ℤ-basis of
`L`, `α_p` the local density of its Gram matrix at `p`, and `S` a finite set containing every
prime dividing `2 det L`. The products of `(α_p / 2)⁻¹` over the primes `p < N` converge to
`∏_{p ∈ S prime} (α_p / 2)⁻¹ (1 - χ_L(p) / p) · L(1, χ_L)` as `N → ∞`.

This is a limit of ordered cutoffs, as in the rank-two mass formula; at the primes outside `S` the
factors are the Euler factors of `L(s, χ_L)` at `s = 1`, whose product converges only
conditionally. For a positive definite lattice the hypothesis on `Δ` holds because `Δ < 0`
(`TauCeti.IntegralLattice.binaryDiscriminant_neg_of_isPosDef`). -/
theorem tendsto_prod_inv_half_localDensity_gramMatrix (hV : finrank ℚ V = 2)
    [L.IsNondegenerate] (hΔ : ¬ IsSquare (L.binaryDiscriminant hV)) (b : Basis (Fin 2) ℤ L)
    (S : Finset ℕ) (hS : ∀ p : ℕ, p.Prime → p ∣ (2 * L.determinant).natAbs → p ∈ S) :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ (range N).subtype Nat.Prime,
        ((((L.gramMatrix b).map (Int.castRingHom ℤ_[p])).localDensity : ℝ) / 2)⁻¹) atTop
      (𝓝 ((∏ p ∈ S.subtype Nat.Prime,
          ((((L.gramMatrix b).map (Int.castRingHom ℤ_[p])).localDensity : ℝ) / 2)⁻¹ *
            (1 - L.binaryChar ℝ hV (p : ℕ) / (p : ℕ))) *
        (DirichletCharacter.LFunction (L.binaryChar ℂ hV) 1).re)) := by
  set α : {p : ℕ // p.Prime} → ℝ := fun p ↦
    ((L.gramMatrix b).map (Int.castRingHom ℤ_[p])).localDensity
  -- beyond the largest element of `S`, the product splits into the factors at the primes of `S`
  -- and the Euler product of `χ_L` with those factors deleted
  have hsplit : ∀ᶠ N in atTop, (∏ p ∈ S.subtype Nat.Prime, (α p / 2)⁻¹) *
      ∏ p ∈ Nat.primesBelow N with p ∉ S, (1 - L.binaryChar ℝ hV p / p)⁻¹ =
        ∏ p ∈ (range N).subtype Nat.Prime, (α p / 2)⁻¹ := by
    filter_upwards [eventually_gt_atTop (S.sup id)] with N hN
    rw [← prod_filter_mul_prod_filter_not ((range N).subtype Nat.Prime) (fun p ↦ (p : ℕ) ∈ S)]
    congr 1
    · congr 1
      ext p
      simpa using fun hp ↦ (le_sup (f := id) hp).trans_lt hN
    -- at the primes below `N` outside `S`, the factors are the Euler factors of `χ_L`
    have hmap : (((range N).subtype Nat.Prime).filter fun p : {p : ℕ // p.Prime} ↦ ↑p ∉ S).map
        (Function.Embedding.subtype _) = {p ∈ Nat.primesBelow N | p ∉ S} := by
      ext q
      simp only [Nat.mem_primesBelow, Finset.mem_map, mem_filter, mem_subtype, mem_range,
        Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
      tauto
    rw [← hmap, prod_map]
    refine prod_congr rfl fun p hp ↦ ?_
    rw [Function.Embedding.subtype_apply, div_eq_mul_inv]
    exact (L.inv_half_localDensity_gramMatrix_eq_inv_one_sub_binaryChar hV b p
      fun h ↦ (mem_filter.mp hp).2 (hS p p.property h)).symm
  convert ((L.tendsto_prod_primesBelow_filter_notMem_inv_one_sub_binaryChar_real hV hΔ
    S).const_mul (∏ p ∈ S.subtype Nat.Prime, (α p / 2)⁻¹)).congr' hsplit using 2
  rw [prod_mul_distrib]
  ring

end TauCeti.IntegralLattice
