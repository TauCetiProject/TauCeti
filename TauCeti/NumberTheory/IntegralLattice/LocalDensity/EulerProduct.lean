/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.EulerProduct
public import TauCeti.NumberTheory.IntegralLattice.LocalDensity.Basic
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# The product of the local densities over the good primes

Let `A` be the Gram matrix of a nondegenerate integral lattice `L` of rank `n`, and let `S` be the
set of primes dividing `2 det A`. At a prime `p ∉ S` the local density `α_p(L)`, the limit of the
normalized counts `p^{-r n (n - 1) / 2} · #{X ∈ Mₙ(ℤ/pʳ) : Xᵀ A X ≡ A (mod pʳ)}`, tends to `2` as
`p → ∞`, so the raw product `∏_p α_p(L)⁻¹` diverges to `0`. The factor that enters a mass formula
is the *normalized* density `α_p(L) / 2`. This file evaluates the product of its inverses over
the good primes: writing `ζ^{(S)}(s) = ∏_{q ∈ S} (1 - q⁻ˢ) · ζ(s)` for the zeta function with the
Euler factors at `S` removed,

```text
n = 2m + 1:  ∏_{p ∉ S} (α_p(L) / 2)⁻¹ = ∏_{i=1}^{m} ζ^{(S)}(2i),
n = 2m + 2:  ∏_{p ∉ S} (α_p(L) / 2)⁻¹ = ∏_{i=1}^{m} ζ^{(S)}(2i) · L(m + 1, χ_L),
```

where `χ_L` is the quadratic character `p ↦ ((-1)^{m+1} det A | p)` of the signed determinant,
realized as the Kronecker character of the discriminant `4 (-1)^{m+1} det A`. That character
already vanishes at every prime of `S`, so `L(s, χ_L)` is its own `S`-truncation. The products
converge unconditionally (as `HasProd`), and to nonzero values, in rank `1` and in every rank at
least `3`: in odd rank `2m + 1` every factor is a `ζ(2i)` with `2i ≥ 2`, while in even rank
`2m + 2 ≥ 4` the `L`-value is at `m + 1 ≥ 2`. In rank `1` the product is empty and equals `1`.

In rank `2` the inverse normalized density at a good prime `p` is `(1 - χ_L(p) p⁻¹)⁻¹`, the Euler
factor at `s = 1` of the Kronecker character `χ_L` of `-4 det A`, whose value at `p` is the
Legendre symbol `(-det A | p)`. At `s = 1` the Euler product of `χ_L` converges at best
conditionally, so the rank-two statements here concern the local factors and not their product.
The factors fall into two regimes: every factor is `(1 - p⁻¹)⁻¹`, the Euler factor of `ζ` at its
pole, exactly when `-det A` is a square, as for the hyperbolic plane; otherwise `χ_L` is a
nontrivial character (`TauCeti.kroneckerChar_eq_one_iff_isSquare`).

In the normalization of Conway and Sloane, whose standard factor `std_p(f)` is `α_p(L)⁻¹`, the
factor `(α_p(L) / 2)⁻¹` is their `2 · std_p(f)` at a good prime.

The statements take the local densities as a family `α` together with the hypothesis that `α p` is
the limit of the normalized counts at every good prime `p`. The limit exists there
(`Matrix.tendsto_localDensityCount_div_of_isUnit_det`), so the hypothesis only names it, and
determines `α p` for every good prime.

## Main results

* `Matrix.hasProd_inv_half_localDensity_of_card_eq_two_mul_add_one`: the odd-rank product.
* `Matrix.hasProd_inv_half_localDensity_of_card_eq_one`: in rank `1` the product is `1`.
* `Matrix.hasProd_inv_half_localDensity_of_card_eq_two_mul_add_two`: the even-rank product, in
  rank at least `4`.
* `Matrix.tprod_inv_half_localDensity_ne_zero_of_card_eq_two_mul_add_one`,
  `Matrix.tprod_inv_half_localDensity_ne_zero_of_card_eq_two_mul_add_two`: the products are
  nonzero.
* `Matrix.inv_half_localDensity_eq_inv_one_sub_kroneckerChar_of_card_eq_two`,
  `Matrix.inv_half_localDensity_eq_inv_one_sub_legendreSym_of_card_eq_two`: in rank `2`, the
  inverse normalized density at a good prime `p` is the Euler factor at `s = 1` of `χ_L`, with
  `χ_L(p) = (-det A | p)`.
* `Matrix.forall_inv_half_localDensity_eq_iff_isSquare_neg_det_of_card_eq_two`: in rank `2`,
  every good local factor is `(1 - p⁻¹)⁻¹` exactly when `-det A` is a square.

## References

* C. L. Siegel, *Über die analytische Theorie der quadratischen Formen*, Ann. of Math. 36
  (1935).
* J. H. Conway, N. J. A. Sloane, *Low-dimensional lattices. IV. The mass formula*, Proc. Roy.
  Soc. London Ser. A 419 (1988), equation (6) and section 12.
-/

public section

open Filter Topology
open scoped LSeries.notation

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A prime `p ∤ 2 det A` is odd, and the determinant of `A` is a unit in `ℤ_p`. -/
private theorem ne_two_and_isUnit_det_map {A : Matrix n n ℤ} {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ (2 * A.det).natAbs) :
    p ≠ 2 ∧ IsUnit (A.map (Int.castRingHom ℤ_[p])).det := by
  rw [← Int.natCast_dvd] at hp
  refine ⟨?_, isUnit_det_map_padicInt_iff.mpr fun h => hp (h.mul_left 2)⟩
  rintro rfl
  exact hp (dvd_mul_right _ _)

/-- At an odd prime the Kronecker symbol of `4 (-1)^m det A` is the quadratic character of the
signed determinant of the reduction of `A`, the sign in the even-rank local density. -/
private theorem kroneckerSym_eq_quadraticChar {A : Matrix n n ℤ} {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (m : ℕ) :
    TauCeti.kroneckerSym (4 * ((-1) ^ m * A.det)) p = quadraticChar (ZMod p)
      ((-1) ^ m * ((A.map (Int.castRingHom ℤ_[p])).map PadicInt.toZMod).det) := by
  have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_ofNat, ne_eq, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  have hmap : (A.map (Int.castRingHom ℤ_[p])).map PadicInt.toZMod =
      A.map (Int.castRingHom (ZMod p)) := by
    rw [Matrix.map_map]
    exact congrArg A.map (funext fun k => map_intCast PadicInt.toZMod k)
  rw [TauCeti.kroneckerSym_eq_legendreSym _ p hp, legendreSym.mul,
    show (4 : ℤ) = 2 ^ 2 by norm_num, legendreSym.sq_one' p h2, one_mul, hmap,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simp [legendreSym]

variable {A : Matrix n n ℤ}

/-- The good-prime Euler product of `∏_{i=1}^{m} ζ^{(S)}(2i)`, where `S` is the set of primes
dividing `2 det A`. -/
private theorem hasProd_prod_even_zeta (hdet : A.det ≠ 0) (m : ℕ) :
    HasProd (fun p : {p : Nat.Primes // ¬ (p : ℕ) ∣ (2 * A.det).natAbs} =>
        ∏ i ∈ Finset.range m, (1 - ((p : ℕ) : ℂ) ^ (-((2 * (i + 1) : ℕ) : ℂ)))⁻¹)
      (∏ i ∈ Finset.range m, (∏ q ∈ (2 * A.det).natAbs.primeFactors,
        (1 - (q : ℂ) ^ (-((2 * (i + 1) : ℕ) : ℂ)))) * riemannZeta ((2 * (i + 1) : ℕ) : ℂ)) := by
  have hgood (p : Nat.Primes) : ¬ (p : ℕ) ∣ (2 * A.det).natAbs ↔
      (p : ℕ) ∉ (2 * A.det).natAbs.primeFactors := by
    simp [Nat.mem_primeFactors, p.prop, Int.natAbs_ne_zero.mpr (mul_ne_zero two_ne_zero hdet)]
  exact hasProd_prod fun i _ =>
    TauCeti.riemannZeta_eulerProduct_hasProd_subtype (fun _ => Nat.prime_of_mem_primeFactors)
      hgood (by simp; norm_cast; omega)

/-- The product `∏_{i=1}^{m} ζ^{(S)}(2i)` of truncated zeta values at the positive even integers
is nonzero. -/
private theorem prod_even_zeta_ne_zero (m : ℕ) :
    (∏ i ∈ Finset.range m, (∏ q ∈ (2 * A.det).natAbs.primeFactors,
      (1 - (q : ℂ) ^ (-((2 * (i + 1) : ℕ) : ℂ)))) *
      riemannZeta ((2 * (i + 1) : ℕ) : ℂ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ =>
    TauCeti.prod_one_sub_cpow_mul_riemannZeta_ne_zero (by simp [Nat.not_prime_one])
      (by simp; norm_cast; omega)

/-- **The product of the normalized local densities over the good primes, in odd rank.** Let `A`
be a symmetric `(2m + 1) × (2m + 1)` integer matrix with nonzero determinant, and let `α p` be
its local density at every prime `p ∤ 2 det A`. Then the product of `(α p / 2)⁻¹` over those
primes converges to `∏_{i=1}^{m} ζ^{(S)}(2i)`, where `ζ^{(S)}(s) = ∏_{q ∈ S} (1 - q⁻ˢ) · ζ(s)` and
`S` is the set of primes dividing `2 det A`. -/
theorem hasProd_inv_half_localDensity_of_card_eq_two_mul_add_one (hA : Aᵀ = A)
    (hdet : A.det ≠ 0) {m : ℕ} (hn : Fintype.card n = 2 * m + 1) {α : ℕ → ℚ}
    (hα : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ (2 * A.det).natAbs →
      Tendsto (fun r => ((A.map (Int.castRingHom ℤ_[p])).localDensityCount r : ℚ) /
        (p : ℚ) ^ (r * (Fintype.card n).choose 2)) atTop (𝓝 (α p))) :
    HasProd (fun p : {p : Nat.Primes // ¬ (p : ℕ) ∣ (2 * A.det).natAbs} => ((α p : ℂ) / 2)⁻¹)
      (∏ i ∈ Finset.range m, (∏ q ∈ (2 * A.det).natAbs.primeFactors,
        (1 - (q : ℂ) ^ (-((2 * (i + 1) : ℕ) : ℂ)))) * riemannZeta ((2 * (i + 1) : ℕ) : ℂ)) := by
  refine (hasProd_prod_even_zeta hdet m).congr_fun fun p => ?_
  have : Fact (p : ℕ).Prime := ⟨p.val.prop⟩
  obtain ⟨hp2, hu⟩ := ne_two_and_isUnit_det_map p.prop
  rw [tendsto_nhds_unique (hα p p.prop)
    (tendsto_localDensityCount_div_of_card_eq_two_mul_add_one hp2
      (by rw [← transpose_map, hA]) hu hn)]
  simp only [Complex.cpow_neg, Complex.cpow_natCast, Finset.prod_inv_distrib]
  push_cast
  ring

/-- **The product of the normalized local densities over the good primes is nonzero, in odd
rank.** -/
theorem tprod_inv_half_localDensity_ne_zero_of_card_eq_two_mul_add_one (hA : Aᵀ = A)
    (hdet : A.det ≠ 0) {m : ℕ} (hn : Fintype.card n = 2 * m + 1) {α : ℕ → ℚ}
    (hα : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ (2 * A.det).natAbs →
      Tendsto (fun r => ((A.map (Int.castRingHom ℤ_[p])).localDensityCount r : ℚ) /
        (p : ℚ) ^ (r * (Fintype.card n).choose 2)) atTop (𝓝 (α p))) :
    ∏' p : {p : Nat.Primes // ¬ (p : ℕ) ∣ (2 * A.det).natAbs}, ((α p : ℂ) / 2)⁻¹ ≠ 0 := by
  rw [(hasProd_inv_half_localDensity_of_card_eq_two_mul_add_one hA hdet hn hα).tprod_eq]
  exact prod_even_zeta_ne_zero m

/-- **The product of the normalized local densities over the good primes, in rank `1`**: every
normalized density `α p / 2` is `1`, and the product is `1`. -/
theorem hasProd_inv_half_localDensity_of_card_eq_one (hdet : A.det ≠ 0)
    (hn : Fintype.card n = 1) {α : ℕ → ℚ}
    (hα : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ (2 * A.det).natAbs →
      Tendsto (fun r => ((A.map (Int.castRingHom ℤ_[p])).localDensityCount r : ℚ) /
        (p : ℚ) ^ (r * (Fintype.card n).choose 2)) atTop (𝓝 (α p))) :
    HasProd (fun p : {p : Nat.Primes // ¬ (p : ℕ) ∣ (2 * A.det).natAbs} => ((α p : ℂ) / 2)⁻¹)
      1 := by
  have : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hn.le
  have hA : Aᵀ = A := by
    ext i j
    rw [transpose_apply, Subsingleton.elim j i]
  simpa using hasProd_inv_half_localDensity_of_card_eq_two_mul_add_one hA hdet (m := 0) hn hα

/-- **The product of the normalized local densities over the good primes, in even rank at
least `4`.** Let `A` be a symmetric `(2m + 2) × (2m + 2)` integer matrix with `m ≥ 1` and nonzero
determinant, and let `α p` be its local density at every prime `p ∤ 2 det A`. Then the product of
`(α p / 2)⁻¹` over those primes converges to `∏_{i=1}^{m} ζ^{(S)}(2i) · L(m + 1, χ_L)`, where
`ζ^{(S)}(s) = ∏_{q ∈ S} (1 - q⁻ˢ) · ζ(s)` for `S` the set of primes dividing `2 det A`, and `χ_L` is
the Kronecker character of `4 (-1)^{m+1} det A`: it vanishes on `S`, and its value at a prime
`p ∉ S` is the Legendre symbol `((-1)^{m+1} det A | p)`. -/
theorem hasProd_inv_half_localDensity_of_card_eq_two_mul_add_two (hA : Aᵀ = A)
    (hdet : A.det ≠ 0) {m : ℕ} (hm : m ≠ 0) (hn : Fintype.card n = 2 * m + 2) {α : ℕ → ℚ}
    (hα : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ (2 * A.det).natAbs →
      Tendsto (fun r => ((A.map (Int.castRingHom ℤ_[p])).localDensityCount r : ℚ) /
        (p : ℚ) ^ (r * (Fintype.card n).choose 2)) atTop (𝓝 (α p))) :
    HasProd (fun p : {p : Nat.Primes // ¬ (p : ℕ) ∣ (2 * A.det).natAbs} => ((α p : ℂ) / 2)⁻¹)
      ((∏ i ∈ Finset.range m, (∏ q ∈ (2 * A.det).natAbs.primeFactors,
        (1 - (q : ℂ) ^ (-((2 * (i + 1) : ℕ) : ℂ)))) * riemannZeta ((2 * (i + 1) : ℕ) : ℂ)) *
        L ↗(TauCeti.kroneckerChar ℂ (4 * ((-1) ^ (m + 1) * A.det))
          (Or.inl (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right 4 _)))
          (mul_ne_zero four_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
            hdet))) ((m + 1 : ℕ) : ℂ)) := by
  refine ((hasProd_prod_even_zeta hdet m).mul
    (DirichletCharacter.LSeries_eulerProduct_hasProd_subtype _
      (by rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < m + 1)) fun p hp => ?_)).congr_fun
    fun p => ?_
  · -- The character vanishes at every prime dividing `2 det A`, as such a prime divides
    -- `4 (-1)^{m+1} det A`.
    rw [TauCeti.kroneckerChar_natCast, Int.cast_eq_zero, TauCeti.kroneckerSym_eq_zero_iff]
    intro h
    have hdvd : ((p : ℕ) : ℤ) ∣ 4 * ((-1) ^ (m + 1) * A.det) :=
      (Int.natCast_dvd.mpr (not_not.mp hp)).trans ⟨2 * (-1) ^ (m + 1), by ring⟩
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast,
      Nat.gcd_eq_right (Int.natCast_dvd.mp hdvd)] at h
    exact p.prop.ne_one h
  have : Fact (p : ℕ).Prime := ⟨p.val.prop⟩
  obtain ⟨hp2, hu⟩ := ne_two_and_isUnit_det_map p.prop
  rw [tendsto_nhds_unique (hα p p.prop)
    (tendsto_localDensityCount_div_of_card_eq_two_mul_add_two hp2
      (by rw [← transpose_map, hA]) hu hn), TauCeti.kroneckerChar_natCast,
    kroneckerSym_eq_quadraticChar hp2]
  simp only [Complex.cpow_neg, Complex.cpow_natCast, Finset.prod_inv_distrib]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **The product of the normalized local densities over the good primes is nonzero, in even rank
at least `4`.** -/
theorem tprod_inv_half_localDensity_ne_zero_of_card_eq_two_mul_add_two (hA : Aᵀ = A)
    (hdet : A.det ≠ 0) {m : ℕ} (hm : m ≠ 0) (hn : Fintype.card n = 2 * m + 2) {α : ℕ → ℚ}
    (hα : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ (2 * A.det).natAbs →
      Tendsto (fun r => ((A.map (Int.castRingHom ℤ_[p])).localDensityCount r : ℚ) /
        (p : ℚ) ^ (r * (Fintype.card n).choose 2)) atTop (𝓝 (α p))) :
    ∏' p : {p : Nat.Primes // ¬ (p : ℕ) ∣ (2 * A.det).natAbs}, ((α p : ℂ) / 2)⁻¹ ≠ 0 := by
  rw [(hasProd_inv_half_localDensity_of_card_eq_two_mul_add_two hA hdet hm hn hα).tprod_eq]
  exact mul_ne_zero (prod_even_zeta_ne_zero m)
    (DirichletCharacter.LSeries_ne_zero_of_one_lt_re _
      (by rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < m + 1)))

/-! ### Rank two

In rank `2` the inverse normalized density at a good prime is the Euler factor at `s = 1` of the
quadratic character of `-det A`. There the Euler product of this character converges at best
conditionally, so the statements below concern the local factors only. -/

/-- **The local factor at a good prime, in rank `2`.** Let `A` be a symmetric `2 × 2` integer
matrix with nonzero determinant, and let `α_p` be its local density at a prime `p ∤ 2 det A`.
Then the inverse normalized density `(α_p / 2)⁻¹` is the Euler factor `(1 - χ_L(p) p⁻¹)⁻¹` at
`s = 1` of the Kronecker character `χ_L` of `-4 det A`, whose value at `p` is the Legendre symbol
`(-det A | p)`. -/
theorem inv_half_localDensity_eq_inv_one_sub_kroneckerChar_of_card_eq_two {K : Type*} [Field K]
    [CharZero K] (hA : Aᵀ = A) (hdet : A.det ≠ 0) (hn : Fintype.card n = 2)
    (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ (2 * A.det).natAbs) :
    (((A.map (Int.castRingHom ℤ_[p])).localDensity : K) / 2)⁻¹ =
      (1 - TauCeti.kroneckerChar K (4 * -A.det)
        (Or.inl (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right 4 _)))
        (mul_ne_zero four_ne_zero (neg_ne_zero.mpr hdet)) p * (p : K)⁻¹)⁻¹ := by
  obtain ⟨hp2, hu⟩ := ne_two_and_isUnit_det_map hp
  have hAp : (A.map (Int.castRingHom ℤ_[p]))ᵀ = A.map (Int.castRingHom ℤ_[p]) := by
    rw [← transpose_map, hA]
  -- the closed form at `m = 0` has character argument `(-1) ^ (0 + 1) * det`, so the
  -- discriminant `4 * -det A` is first put in the shape `kroneckerSym_eq_quadraticChar` matches
  rw [tendsto_nhds_unique (tendsto_localDensityCount_div_of_det_ne_zero hAp hu.ne_zero)
    (tendsto_localDensityCount_div_of_card_eq_two_mul_add_two (m := 0) hp2 hAp hu hn),
    TauCeti.kroneckerChar_natCast, show 4 * -A.det = 4 * ((-1) ^ (0 + 1) * A.det) by ring,
    kroneckerSym_eq_quadraticChar hp2]
  push_cast
  ring

/-- **The local factor at a good prime, in rank `2`, as a Legendre symbol.** Let `A` be a symmetric
`2 × 2` integer matrix, and let `α_p` be its local density at a prime `p ∤ 2 det A` (so that
`det A ≠ 0`). Then `(α_p / 2)⁻¹ = (1 - (-det A | p) p⁻¹)⁻¹`. -/
theorem inv_half_localDensity_eq_inv_one_sub_legendreSym_of_card_eq_two {K : Type*} [Field K]
    [CharZero K] (hA : Aᵀ = A) (hn : Fintype.card n = 2)
    (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ (2 * A.det).natAbs) :
    (((A.map (Int.castRingHom ℤ_[p])).localDensity : K) / 2)⁻¹ =
      (1 - (legendreSym p (-A.det) : K) * (p : K)⁻¹)⁻¹ := by
  have hdet : A.det ≠ 0 := fun h ↦ hp (by simp [h])
  have hp2 := (ne_two_and_isUnit_det_map hp).1
  -- write `4 * -det A` as `-det A * 2 ^ 2` so that `kroneckerSym_mul_sq` removes the square
  rw [inv_half_localDensity_eq_inv_one_sub_kroneckerChar_of_card_eq_two hA hdet hn p hp,
    TauCeti.kroneckerChar_natCast, show 4 * -A.det = -A.det * 2 ^ 2 by ring,
    TauCeti.kroneckerSym_mul_sq two_ne_zero ?_, TauCeti.kroneckerSym_eq_legendreSym _ p hp2]
  rw [← Nat.cast_ofNat, Int.gcd_natCast_natCast]
  exact Nat.coprime_two_left.mpr ((Fact.out : p.Prime).odd_of_ne_two hp2)

/-- **The split regime in rank `2`.** Let `A` be a symmetric `2 × 2` integer matrix, and let `α_p`
be its local density at each prime `p`. Then every good local factor
`(α_p / 2)⁻¹`, at a prime `p ∤ 2 det A`, is the Euler factor `(1 - p⁻¹)⁻¹` of `ζ` at `s = 1`
exactly when `-det A` is a square. Otherwise some good prime has factor `(1 + p⁻¹)⁻¹`, and the
character of the local factors is nontrivial (`TauCeti.kroneckerChar_eq_one_iff_isSquare`). The
hyperbolic plane, with `-det = 1`, is split. -/
theorem forall_inv_half_localDensity_eq_iff_isSquare_neg_det_of_card_eq_two {K : Type*}
    [Field K] [CharZero K] (hA : Aᵀ = A) (hn : Fintype.card n = 2) :
    (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ (2 * A.det).natAbs →
      (((A.map (Int.castRingHom ℤ_[p])).localDensity : K) / 2)⁻¹ = (1 - (p : K)⁻¹)⁻¹) ↔
      IsSquare (-A.det) := by
  -- a prime `p` is good exactly when it is odd and `-det A` is nonzero modulo `p`
  have hgood (p : ℕ) [Fact p.Prime] :
      ¬ p ∣ (2 * A.det).natAbs ↔ p ≠ 2 ∧ ((-A.det : ℤ) : ZMod p) ≠ 0 := by
    simp only [ne_eq, Int.cast_neg, neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [← Int.natCast_dvd, (Nat.prime_iff_prime_int.mp Fact.out).dvd_mul, not_or,
      Int.natCast_dvd_ofNat, Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two]
  -- at a good prime the factor is `(1 - (-det A | p) p⁻¹)⁻¹`
  have hfactor (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ (2 * A.det).natAbs) :=
    inv_half_localDensity_eq_inv_one_sub_legendreSym_of_card_eq_two (K := K) hA hn p hp
  constructor
  · -- a nonresidue `p` of the nonsquare `-det A` is good, with factor `(1 + p⁻¹)⁻¹`
    intro h
    by_contra hsq
    obtain ⟨p, hp, hp2, hJ⟩ := TauCeti.exists_prime_jacobiSym_eq_neg_one hsq
    have : Fact p.Prime := ⟨hp⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hJ
    have hp' : ¬ p ∣ (2 * A.det).natAbs := (hgood p).mpr ⟨hp2, fun h0 => by
      rw [(legendreSym.eq_zero_iff p _).mpr h0] at hJ
      exact absurd hJ (by decide)⟩
    have heq := (h p hp').symm.trans (hfactor p hp')
    rw [hJ, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add, _root_.inv_inj] at heq
    have hp0 : (p : K)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact hp0 (by linear_combination -heq / 2)
  · rintro ⟨s, hs⟩ p _ hp
    rw [hfactor p hp, (legendreSym.eq_one_iff p ((hgood p).mp hp).2).mpr
      ⟨(s : ZMod p), by rw [hs, Int.cast_mul]⟩, Int.cast_one, one_mul]

/-! The hyperbolic plane `U = !![0, 1; 1, 0]` has `-det U = 1`, a square, so every good local
factor is `(1 - p⁻¹)⁻¹`. The sum of two squares `!![1, 0; 0, 1]` has `-det = -1`, which is not a
square, so its local factors are not all of this form. -/

example {A : Matrix (Fin 2) (Fin 2) ℤ} (hU : A = !![0, 1; 1, 0]) :
    ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ (2 * A.det).natAbs →
      (((A.map (Int.castRingHom ℤ_[p])).localDensity : ℂ) / 2)⁻¹ = (1 - (p : ℂ)⁻¹)⁻¹ := by
  subst hU
  exact (forall_inv_half_localDensity_eq_iff_isSquare_neg_det_of_card_eq_two
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) (Fintype.card_fin 2)).mpr
    ⟨1, by simp [det_fin_two]⟩

example {A : Matrix (Fin 2) (Fin 2) ℤ} (hI : A = 1) :
    ¬ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ (2 * A.det).natAbs →
      (((A.map (Int.castRingHom ℤ_[p])).localDensity : ℂ) / 2)⁻¹ = (1 - (p : ℂ)⁻¹)⁻¹ := by
  subst hI
  rw [forall_inv_half_localDensity_eq_iff_isSquare_neg_det_of_card_eq_two (by simp)
    (Fintype.card_fin 2), det_one]
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

end Matrix
