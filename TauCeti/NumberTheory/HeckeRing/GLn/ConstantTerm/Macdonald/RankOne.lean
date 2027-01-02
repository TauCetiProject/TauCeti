/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection.Opposite
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Pi.Swap
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.DiscreteValuationRing.Sphere

/-!
# The rank one step in the evaluation of spherical averages

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `ϖ` and a residue field
with `q` elements. Let `Ψ` be a function on `GL_m(K)`, with values in a field, which is left
invariant under the upper unitriangular matrices and right invariant under `GL_m(R)`. Fix
consecutive indices `i < j`, and let `s` be the permutation matrix of their transposition, `u(x)`
the transvection with entry `x` at `(i, j)` and `v(x)` the one with entry `x` at `(j, i)`. Suppose
that `Ψ` satisfies the *rank one relation*

`∑_{k < d} q ^ (-k) (Ψ (ϖ ^ (μ + (k + 1) α)) - Ψ (ϖ ^ (μ + k α))) = 0`, where `α = e_j - e_i`,

whenever `μ_i - μ_j = d ≥ 0`. Then for every `y` in `GL_m(K)` the sums

`∑_e Ψ (s u(e) y)` and `∑_e Ψ (v(ϖ e) y)`, over representatives `e` of `R ⧸ ϖ ^ M`,

agree if `M` is large (`HeckeRing.GLn.exists_forall_finsum_apply_swap_mul_eq`). If `q` is not zero
in the field of values, then it follows that the averages of `Ψ` over the pro-`p` Iwahori subgroup
do not change when `Ψ` is translated by `s`.

By the Iwasawa decomposition one can take `y = u(c) ϖ ^ μ` or `y = v(ϖ c) ϖ ^ μ`. For `c ≠ 0` of
valuation `k < μ_i - μ_j`, the factorization `s u(c) = u(c⁻¹) diag(-c⁻¹, c) v(c⁻¹)` gives
`Ψ (s u(c) ϖ ^ μ) = Ψ (ϖ ^ (μ + k α))`. The number of residue classes `e` modulo `ϖ ^ M` for which
`e + c` is divisible by `ϖ ^ k`, where `k ≤ M`, is `q ^ (M - k)`
(`TauCeti.card_filter_pow_dvd_out_add`). So both sums are weighted sums of values `Ψ (ϖ ^ ν)`, and
by the rank one relation both are `q ^ M` times the value of `Ψ` at one and the same matrix
`ϖ ^ μ'`.

## Main results

* `HeckeRing.GLn.exists_forall_finsum_apply_swap_mul_eq`: the equality of the two sums.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups I. The spherical function*,
  Compositio Math. 40 (1980), 387–406, §3.
-/

public section

open Matrix TauCeti IsLocalRing Finset

namespace HeckeRing.GLn

section Count

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}

/-- If `∑_{k < d} q ^ (-k) g k = 0`, then the sum of `g k` over the classes `e` modulo `ϖ ^ M` and
the `k < d` such that `ϖ ^ (k + 1)` divides `ϖ ^ ε (e + c)` vanishes, for `ε = 0` and `ε = 1`. -/
private theorem sum_sum_ite_pow_dvd_eq_zero (hϖ : Irreducible ϖ)
    {L : Type*} [Field L] {M d ε : ℕ} (hd : d < M) (hε : ε ≤ 1)
    [Fintype (R ⧸ maximalIdeal R ^ M)] [DecidableRel (α := R) (· ∣ ·)] (c : R) {g : ℕ → L}
    (hg : ∑ k ∈ range d, (Nat.card (ResidueField R) : L)⁻¹ ^ k * g k = 0) :
    ∑ e : R ⧸ maximalIdeal R ^ M, ∑ k ∈ range d,
      (if ϖ ^ (k + 1) ∣ ϖ ^ ε * (e.out + c) then g k else 0) = 0 := by
  rw [sum_comm]
  have h (k : ℕ) (hk : k ∈ range d) : ∑ e : R ⧸ maximalIdeal R ^ M,
      (if ϖ ^ (k + 1) ∣ ϖ ^ ε * (e.out + c) then g k else 0) =
        (Nat.card (ResidueField R) : L) ^ M * (Nat.card (ResidueField R) : L)⁻¹ ^ (1 - ε) *
          ((Nat.card (ResidueField R) : L)⁻¹ ^ k * g k) := by
    have hkd := mem_range.1 hk
    have hiff (e : R ⧸ maximalIdeal R ^ M) :
        ϖ ^ (k + 1) ∣ ϖ ^ ε * (e.out + c) ↔ ϖ ^ (k + 1 - ε) ∣ e.out + c := by
      conv_lhs => rw [show k + 1 = ε + (k + 1 - ε) by omega, pow_add]
      exact mul_dvd_mul_iff_left (pow_ne_zero _ hϖ.ne_zero)
    simp only [hiff]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [card_filter_pow_dvd_out_add hϖ (by omega), Nat.cast_pow]
    obtain hq | hq := eq_or_ne (Nat.card (ResidueField R) : L) 0
    · rw [hq, zero_pow (by omega), zero_pow (by omega)]
      simp
    · rw [pow_sub₀ _ hq (by omega), show k + 1 - ε = (1 - ε) + k by omega, pow_add, mul_inv,
        ← inv_pow, ← inv_pow]
      ring
  rw [sum_congr rfl h, ← mul_sum, hg, mul_zero]

end Count

section Matrix

variable {R K V m : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [Fintype m] [LinearOrder m] {ϖ : R} {π : Kˣ} {i j : m}

/-- The diagonal matrix with entries `π ^ μ l`. -/
local notation "𝐃(" μ ")" => GeneralLinearGroup.diagonal fun l ↦ π ^ (μ : m → ℤ) l

/-- The permutation matrix of the transposition of `i` and `j`. -/
local notation "𝐬" => permutationGL (k := K) (Equiv.swap i j)

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- Moving a transvection past a diagonal matrix, when the result is integral. -/
private theorem transvectionUnit_mul_diagonal (hπ : algebraMap R K ϖ = π) {i j : m}
    (hij : i ≠ j) (μ : m → ℤ) {k : ℤ} {d : ℕ} (h : k + μ j = μ i + d) (c : R) :
    transvectionUnit hij (((π ^ k : Kˣ) : K) * algebraMap R K c) * 𝐃(μ) =
      𝐃(μ) * transvectionUnit hij (algebraMap R K (ϖ ^ d * c)) := by
  rw [transvectionUnit_zpow_mul_diagGL_zpow, show k + μ j - μ i = d by omega]
  simp [hπ]

/-- Moving the permutation matrix past a diagonal matrix. -/
private theorem swap_mul_diagonal (μ : m → ℤ) :
    𝐬 * 𝐃(μ) = 𝐃(μ ∘ Equiv.swap i j) * 𝐬 := by
  rw [permutationGL_mul_diagGL]
  simp

/-- The permutation matrix of a transposition is its own inverse. -/
private theorem swap_mul_swap_mul (g : GL m K) : 𝐬 * (𝐬 * g) = g := by
  rw [← mul_assoc, permutationGL_swap_mul_self, one_mul]

variable {Ψ : GL m K → V}

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The value at `s u(c) ϖ ^ μ` if `ϖ ^ (μ_i - μ_j)` divides `c`. -/
private theorem apply_swap_mul_transvectionUnit_of_dvd (hπ : algebraMap R K ϖ = π)
    (hK : ∀ g, ∀ κ ∈ integralGL R K m, Ψ (g * κ) = Ψ g) (hij : i ≠ j) {μ : m → ℤ} {d : ℕ}
    (hd : μ i ≤ μ j + d) {c : R} (hc : ϖ ^ d ∣ c) :
    Ψ (𝐬 * transvectionUnit hij (algebraMap R K c) * 𝐃(μ)) = Ψ (𝐃(μ ∘ Equiv.swap i j)) := by
  obtain ⟨c, rfl⟩ := hc
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hd)
  have h := transvectionUnit_mul_diagonal hπ hij μ (k := d) (d := e) (by omega) c
  rw [zpow_natCast, Units.val_pow_eq_pow_val, ← hπ, ← map_pow, ← map_mul] at h
  rw [mul_assoc, h, ← mul_assoc, hK _ _ (transvectionUnit_algebraMap_mem_integralGL hij _),
    swap_mul_diagonal, hK _ _ (permutationGL_mem_integralGL _)]

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The value at `s u(c) ϖ ^ μ` if `c` has valuation `k ≤ μ_i - μ_j`. -/
private theorem apply_swap_mul_transvectionUnit_of_eq (hπ : algebraMap R K ϖ = π)
    (hN : ∀ u ∈ upperUnitriangularGroup m K, ∀ g, Ψ (u * g) = Ψ g)
    (hK : ∀ g, ∀ κ ∈ integralGL R K m, Ψ (g * κ) = Ψ g) (hij : i < j) {μ : m → ℤ} {k : ℕ}
    (hk : μ j + k ≤ μ i) (v : Rˣ) :
    Ψ (𝐬 * transvectionUnit hij.ne (algebraMap R K (ϖ ^ k * v)) * 𝐃(μ)) =
      Ψ (𝐃(μ + (k : ℤ) • (Pi.single j 1 - Pi.single i 1))) := by
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
  let v' : Kˣ := Units.map (algebraMap R K : R →* K) v
  have hx : algebraMap R K (ϖ ^ k * v) = (π ^ k * v' : Kˣ) := by simp [hπ, v']
  have hinv : (((π ^ k * v')⁻¹ : Kˣ) : K) =
      ((π ^ (-k : ℤ) : Kˣ) : K) * algebraMap R K (v⁻¹ : Rˣ) := by
    simp [v', mul_comm]
  have hdiag : GeneralLinearGroup.diagonal (Pi.mulSingle i (-(π ^ k * v')⁻¹) *
        Pi.mulSingle j (π ^ k * v')) * 𝐃(μ) =
      𝐃(μ + (k : ℤ) • (Pi.single j 1 - Pi.single i 1)) *
      GeneralLinearGroup.diagonal (fun l ↦ Units.map (algebraMap R K : R →* K)
        ((Pi.mulSingle i (-v⁻¹) * Pi.mulSingle j v : m → Rˣ) l)) := by
    rw [← map_mul, ← map_mul]
    congr 1
    ext l : 1
    rcases eq_or_ne l i with rfl | hli
    · simp [hij.ne, v', _root_.zpow_add, _root_.zpow_neg, mul_comm, mul_left_comm, mul_assoc]
    rcases eq_or_ne l j with rfl | hlj
    · simp [hij.ne', v', _root_.zpow_add, mul_comm, mul_left_comm, mul_assoc]
    · simp [hli, hlj]
  rw [hx, permutationGL_swap_mul_transvectionUnit, hinv, mul_assoc, mul_assoc,
    hN _ (transvectionUnit_mem_upperUnitriangularGroup hij _),
    transvectionUnit_mul_diagonal hπ hij.ne' μ (d := e) (by omega), ← mul_assoc,
    hK _ _ (transvectionUnit_algebraMap_mem_integralGL _ _), hdiag,
    hK _ _ (diagonal_unitsMap_mem_integralGL _)]

/-- The value at `s u(c) ϖ ^ μ` as a telescoping sum, for all `c`. -/
private theorem apply_swap_mul_transvectionUnit_eq_add_sum [AddCommGroup V]
    [DecidableRel (α := R) (· ∣ ·)] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hN : ∀ u ∈ upperUnitriangularGroup m K, ∀ g, Ψ (u * g) = Ψ g)
    (hK : ∀ g, ∀ κ ∈ integralGL R K m, Ψ (g * κ) = Ψ g) (hij : i < j) {μ : m → ℤ} {d : ℕ}
    (hd : μ i = μ j + d) (c : R) :
    Ψ (𝐬 * transvectionUnit hij.ne (algebraMap R K c) * 𝐃(μ)) =
      Ψ (𝐃(μ)) + ∑ k ∈ range d, if ϖ ^ (k + 1) ∣ c then
        Ψ (𝐃(μ + ((k : ℤ) + 1) • (Pi.single j 1 - Pi.single i 1))) -
          Ψ (𝐃(μ + (k : ℤ) • (Pi.single j 1 - Pi.single i 1))) else 0 := by
  let G (k : ℕ) : V := Ψ (𝐃(μ + (k : ℤ) • (Pi.single j 1 - Pi.single i 1)))
  have hG0 : Ψ (𝐃(μ)) = G 0 := by simp [G]
  -- the partial sums telescope
  have hsum (r : ℕ) (hr : ∀ k < d, ϖ ^ (k + 1) ∣ c ↔ k < r) (hrd : r ≤ d) :
      Ψ (𝐃(μ)) + ∑ k ∈ range d, (if ϖ ^ (k + 1) ∣ c then
        Ψ (𝐃(μ + ((k : ℤ) + 1) • (Pi.single j 1 - Pi.single i 1))) -
          Ψ (𝐃(μ + (k : ℤ) • (Pi.single j 1 - Pi.single i 1))) else 0) = G r := by
    have h (k : ℕ) (hk : k ∈ range d) : (if ϖ ^ (k + 1) ∣ c then
        Ψ (𝐃(μ + ((k : ℤ) + 1) • (Pi.single j 1 - Pi.single i 1))) -
          Ψ (𝐃(μ + (k : ℤ) • (Pi.single j 1 - Pi.single i 1))) else 0) =
        if k < r then G (k + 1) - G k else 0 := by
      simp [hr k (mem_range.1 hk), G]
    rw [sum_congr rfl h, ← sum_filter, show {k ∈ range d | k < r} = range r by grind,
      sum_range_sub, hG0, add_sub_cancel]
  by_cases hc : ϖ ^ d ∣ c
  · rw [apply_swap_mul_transvectionUnit_of_dvd hπ hK hij.ne hd.le hc,
      hsum d (fun k hk ↦ iff_of_true ((pow_dvd_pow ϖ hk).trans hc) hk) le_rfl]
    have hs : μ ∘ Equiv.swap i j = μ + (d : ℤ) • (Pi.single j 1 - Pi.single i 1) := by
      have hs := sub_comp_swap μ i j
      rw [hd, add_sub_cancel_left] at hs
      rw [← sub_sub_cancel μ (μ ∘ Equiv.swap i j), hs]
      module
    simp only [G, ← hs, Function.comp_def]
  · have hc0 : c ≠ 0 := fun h ↦ hc (h ▸ dvd_zero _)
    obtain ⟨r, v, rfl⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hϖ
    have hdvd (k : ℕ) : ϖ ^ k ∣ v * ϖ ^ r ↔ k ≤ r := by
      rw [Units.dvd_mul_left, pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit]
    rw [hdvd, not_le] at hc
    rw [hsum r (fun k _ ↦ hdvd (k + 1)) hc.le, mul_comm,
      apply_swap_mul_transvectionUnit_of_eq hπ hN hK hij (by omega)]

/-- The value at `s u(c) ϖ ^ μ` does not change when `c` is multiplied by a unit. -/
private theorem apply_swap_mul_transvectionUnit_units_mul [AddCommGroup V] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hN : ∀ u ∈ upperUnitriangularGroup m K, ∀ g, Ψ (u * g) = Ψ g)
    (hK : ∀ g, ∀ κ ∈ integralGL R K m, Ψ (g * κ) = Ψ g) (hij : i < j) (μ : m → ℤ)
    (v : Rˣ) (c : R) :
    Ψ (𝐬 * transvectionUnit hij.ne (algebraMap R K (v * c)) * 𝐃(μ)) =
      Ψ (𝐬 * transvectionUnit hij.ne (algebraMap R K c) * 𝐃(μ)) := by
  classical
  rcases le_total (μ i) (μ j) with h | h
  · rw [apply_swap_mul_transvectionUnit_of_dvd (d := 0) hπ hK hij.ne (by simpa using h) (by simp),
      apply_swap_mul_transvectionUnit_of_dvd (d := 0) hπ hK hij.ne (by simpa using h) (by simp)]
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    rw [apply_swap_mul_transvectionUnit_eq_add_sum (d := d) hϖ hπ hN hK hij (by omega),
      apply_swap_mul_transvectionUnit_eq_add_sum (d := d) hϖ hπ hN hK hij (by omega)]
    simp only [Units.dvd_mul_left]

/-- The sum of the values at `s u(ϖ ^ ε (e + c)) ϖ ^ μ` over the classes `e` modulo `ϖ ^ M` is a
multiple of the value at a single diagonal matrix, which does not depend on `c` and `ε`. -/
private theorem sum_apply_swap_mul_transvectionUnit [Field V]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hN : ∀ u ∈ upperUnitriangularGroup m K, ∀ g, Ψ (u * g) = Ψ g)
    (hK : ∀ g, ∀ κ ∈ integralGL R K m, Ψ (g * κ) = Ψ g) (hij : i < j)
    (hrel : ∀ (μ : m → ℤ) (d : ℕ), μ i = μ j + d →
      ∑ k ∈ range d, (Nat.card (ResidueField R) : V)⁻¹ ^ k *
        (Ψ (𝐃(μ + ((k : ℤ) + 1) • (Pi.single j 1 - Pi.single i 1))) -
          Ψ (𝐃(μ + (k : ℤ) • (Pi.single j 1 - Pi.single i 1)))) = 0)
    (μ : m → ℤ) {M ε : ℕ} (hM : (μ i - μ j).natAbs < M) (hε : ε ≤ 1)
    [Fintype (R ⧸ maximalIdeal R ^ M)] (c : R) :
    ∑ e : R ⧸ maximalIdeal R ^ M,
        Ψ (𝐬 * transvectionUnit hij.ne (algebraMap R K (ϖ ^ ε * (e.out + c))) * 𝐃(μ)) =
      Fintype.card (R ⧸ maximalIdeal R ^ M) •
        Ψ (𝐃(if μ i ≤ μ j then μ ∘ Equiv.swap i j else μ)) := by
  classical
  split_ifs with h
  · rw [← card_univ]
    exact sum_eq_card_nsmul fun e _ ↦ apply_swap_mul_transvectionUnit_of_dvd (d := 0) hπ hK
      hij.ne (by simpa using h) (by simp)
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (not_le.1 h).le)
    simp only [apply_swap_mul_transvectionUnit_eq_add_sum (d := d) hϖ hπ hN hK hij
      (μ := μ) (by omega)]
    rw [sum_add_distrib, sum_sum_ite_pow_dvd_eq_zero hϖ (by omega) hε c (hrel μ d (by omega)),
      add_zero, sum_const, card_univ]

section Adjacent

variable (hij : i ⋖ j)
include hij

omit [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] in
/-- An upper unitriangular matrix with vanishing entry at `(i, j)` can be dropped after `s u(x)`. -/
private theorem apply_swap_mul_transvectionUnit_mul_mul
    (hN : ∀ u ∈ upperUnitriangularGroup m K, ∀ g, Ψ (u * g) = Ψ g) {n : GL m K}
    (hn : n ∈ upperUnitriangularGroup m K) (hn0 : (n : Matrix m m K) i j = 0) (x : K) (g : GL m K) :
    Ψ (𝐬 * transvectionUnit hij.1.ne x * (n * g)) = Ψ (𝐬 * transvectionUnit hij.1.ne x * g) := by
  have hx := transvectionUnit_mem_upperUnitriangularGroup hij.1 x
  have hx' := inv_mem hx
  have h := UpperUnitriangularGroup.conj_swap_mem_of_apply_eq_zero hij
    (mul_mem (mul_mem hx hn) hx') (by
      rw [UpperUnitriangularGroup.mul_apply_of_covBy_of_mem (mul_mem hx hn) hx' hij,
        UpperUnitriangularGroup.mul_apply_of_covBy_of_mem hx hn hij,
        UpperUnitriangularGroup.inv_apply_of_covBy_of_mem hx hij, hn0]
      ring)
  rw [← hN _ h (𝐬 * transvectionUnit hij.1.ne x * g)]
  congr 1
  simp only [mul_assoc, swap_mul_swap_mul, inv_mul_cancel_left]

omit [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] in
/-- An upper unitriangular matrix with vanishing entry at `(i, j)` can be dropped after `v(x)`. -/
private theorem apply_transvectionUnit_symm_mul_mul
    (hN : ∀ u ∈ upperUnitriangularGroup m K, ∀ g, Ψ (u * g) = Ψ g) {n : GL m K}
    (hn : n ∈ upperUnitriangularGroup m K) (hn0 : (n : Matrix m m K) i j = 0) (x : K) (g : GL m K) :
    Ψ (transvectionUnit hij.1.ne' x * (n * g)) = Ψ (transvectionUnit hij.1.ne' x * g) := by
  have h := UpperUnitriangularGroup.conj_swap_mem_of_apply_eq_zero hij hn hn0
  have h0 : ((𝐬 * n * 𝐬 : GL m K) : Matrix m m K) i j = 0 := by
    have := coe_permutationGL_inv_mul_mul_permutationGL_apply (Equiv.swap i j) n i j
    rw [permutationGL_swap_inv] at this
    rw [this, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact (UpperUnitriangularGroup.mem_iff.1 hn).isUpperTriangular hij.1
  have key := apply_swap_mul_transvectionUnit_mul_mul hij hN h h0 x (𝐬 * g)
  rw [← permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap hij.1.ne]
  simpa only [mul_assoc, swap_mul_swap_mul] using key

end Adjacent

/-- The factorization `s u(x) = u(x⁻¹) diag(-x⁻¹, x) v(x⁻¹)`, solved for an upper transvection with
invertible parameter. -/
private theorem transvectionUnit_eq_mul_diagonal_mul_mul_swap (hij : i ≠ j)
    (w : Kˣ) :
    transvectionUnit hij (w : K) = transvectionUnit hij.symm ((w⁻¹ : Kˣ) : K) *
      (GeneralLinearGroup.diagonal (Pi.mulSingle i w⁻¹ * Pi.mulSingle j (-w)))⁻¹ *
        transvectionUnit hij ((w⁻¹ : Kˣ) : K) * 𝐬 := by
  have h := congrArg (·⁻¹) (permutationGL_swap_mul_transvectionUnit (A := K) hij (-w))
  simp only [_root_.mul_inv_rev, transvectionUnit_inv, permutationGL_swap_inv, inv_neg, neg_neg,
    Units.val_neg] at h
  rw [← mul_assoc] at h
  rw [← h, mul_assoc, permutationGL_swap_mul_self, mul_one]

/-- If `x` has valuation `k < 0` and `k + μ_j < μ_i`, then `u(x) ϖ ^ μ` is a product
`v(ϖ c) ϖ ^ ν κ` with `c ∈ R` and `κ` in `GL_m(R)`. -/
private theorem exists_transvectionUnit_mul_diagonal_eq [IsFractionRing R K] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hij : i ≠ j) {μ : m → ℤ} {k : ℤ} (hk : k < 0)
    (hkμ : k + μ j < μ i) (v : Rˣ) :
    ∃ ν : m → ℤ, ∃ κ ∈ integralGL R K m, ∃ c : R,
      transvectionUnit hij (((π ^ k : Kˣ) : K) * algebraMap R K v) * 𝐃(μ) =
        transvectionUnit hij.symm (algebraMap R K (ϖ * c)) * 𝐃(ν) * κ := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ μ i - k - μ j by omega)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k - 1 by omega)
  let w : Kˣ := π ^ k * Units.map (algebraMap R K : R →* K) v
  have hw : ((w⁻¹ : Kˣ) : K) = ((π ^ (-k) : Kˣ) : K) * algebraMap R K (v⁻¹ : Rˣ) := by
    simp [w, mul_comm]
  have hw' : ((w⁻¹ : Kˣ) : K) = algebraMap R K (ϖ * (ϖ ^ r * (v⁻¹ : Rˣ))) := by
    rw [hw, show -k = ((r + 1 : ℕ) : ℤ) by push_cast; omega, zpow_natCast, pow_succ']
    simp [hπ, mul_assoc]
  have hmove := transvectionUnit_mul_diagonal hπ hij (μ ∘ Equiv.swap i j) (d := d) (k := -k)
    (by simp; omega) (v⁻¹ : Rˣ)
  obtain ⟨ν, κ, hκ, hν⟩ := exists_diagonal_eq_diagonal_zpow_mul hϖ hπ
    ((Pi.mulSingle i w⁻¹ * Pi.mulSingle j (-w))⁻¹ * fun l ↦ π ^ (μ ∘ Equiv.swap i j) l)
  rw [map_mul, map_inv] at hν
  refine ⟨ν, κ * (transvectionUnit hij (algebraMap R K (ϖ ^ d * (v⁻¹ : Rˣ))) * 𝐬),
    mul_mem hκ (mul_mem (transvectionUnit_algebraMap_mem_integralGL _ _)
      (permutationGL_mem_integralGL _)), ϖ ^ r * (v⁻¹ : Rˣ), ?_⟩
  set T := GeneralLinearGroup.diagonal (Pi.mulSingle i w⁻¹ * Pi.mulSingle j (-w))
  calc transvectionUnit hij (((π ^ k : Kˣ) : K) * algebraMap R K v) * 𝐃(μ)
      = transvectionUnit hij.symm ((w⁻¹ : Kˣ) : K) * T⁻¹ * transvectionUnit hij ((w⁻¹ : Kˣ) : K) *
          𝐬 * 𝐃(μ) := by
        rw [← transvectionUnit_eq_mul_diagonal_mul_mul_swap hij w]
        simp [w]
    _ = transvectionUnit hij.symm ((w⁻¹ : Kˣ) : K) * T⁻¹ *
          (transvectionUnit hij ((w⁻¹ : Kˣ) : K) * 𝐃(μ ∘ Equiv.swap i j)) * 𝐬 := by
        simp only [mul_assoc, swap_mul_diagonal]
    _ = transvectionUnit hij.symm ((w⁻¹ : Kˣ) : K) * (T⁻¹ * 𝐃(μ ∘ Equiv.swap i j)) *
          transvectionUnit hij (algebraMap R K (ϖ ^ d * (v⁻¹ : Rˣ))) * 𝐬 := by
        rw [hw, hmove]
        simp only [mul_assoc]
    _ = _ := by
        rw [hν, hw']
        simp only [mul_assoc]

/-- **The Iwasawa decomposition relative to `i < j`.** Every matrix is a product `n * y * κ`, where
`n` is upper unitriangular with vanishing entry at `(i, j)`, `κ` lies in `GL_m(R)`, and `y` is
`u(c) ϖ ^ μ` or `v(ϖ c) ϖ ^ μ` with `c ∈ R`. -/
private theorem exists_eq_mul_transvectionUnit_mul_diagonal_mul [IsFractionRing R K]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (hij : i < j) (y : GL m K) :
    ∃ n ∈ upperUnitriangularGroup m K, (n : Matrix m m K) i j = 0 ∧ ∃ μ : m → ℤ,
      ∃ κ ∈ integralGL R K m, ∃ c : R,
        y = n * (transvectionUnit hij.ne (algebraMap R K c) * 𝐃(μ)) * κ ∨
          y = n * (transvectionUnit hij.ne' (algebraMap R K (ϖ * c)) * 𝐃(μ)) * κ := by
  obtain ⟨u, hu, μ, κ, hκ, rfl⟩ := exists_eq_mul_diagonal_zpow_mul hϖ hπ y
  obtain ⟨n, hn, hn0, hun⟩ := UpperUnitriangularGroup.exists_eq_mul_transvectionUnit hij hu
  refine ⟨n, hn, hn0, ?_⟩
  set z := (u : Matrix m m K) i j
  rw [hun]
  rcases eq_or_ne z 0 with hz | hz
  · exact ⟨μ, κ, hκ, 0, .inl (by simp [hz])⟩
  obtain ⟨k, v, hk⟩ := _root_.IsDiscreteValuationRing.exists_eq_zpow_mul_unitsMap_algebraMap hϖ
    hπ.symm (Units.mk0 z hz)
  replace hk : z = ((π ^ k : Kˣ) : K) * algebraMap R K v := congrArg Units.val hk
  by_cases h₀ : 0 ≤ k
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h₀
    refine ⟨μ, κ, hκ, ϖ ^ k * v, .inl ?_⟩
    rw [hk]
    simp [hπ, mul_assoc]
  by_cases h₁ : μ i ≤ k + μ j
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h₁)
    refine ⟨μ, transvectionUnit hij.ne (algebraMap R K (ϖ ^ d * v)) * κ,
      mul_mem (transvectionUnit_algebraMap_mem_integralGL _ _) hκ, 0, .inl ?_⟩
    have := transvectionUnit_mul_diagonal hπ hij.ne μ (d := d) (k := k) (by omega) v
    rw [hk, mul_assoc n, this]
    simp [mul_assoc]
  obtain ⟨ν, κ', hκ', c, h⟩ := exists_transvectionUnit_mul_diagonal_eq hϖ hπ hij.ne (not_le.1 h₀)
    (not_le.1 h₁) v
  refine ⟨ν, κ' * κ, mul_mem hκ' hκ, c, .inr ?_⟩
  rw [hk, mul_assoc n, h]
  simp only [mul_assoc]

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The relation between opposite transvections with parameters in `R`, moved past a diagonal
matrix. -/
private theorem exists_transvectionUnit_mul_opposite_mul_diagonal {p q : m} (hpq : p ≠ q)
    {a b : R} {γ : Rˣ} (hγ : (γ : R) = 1 + a * b) :
    ∃ κ ∈ integralGL R K m, ∀ μ : m → ℤ,
      transvectionUnit hpq (algebraMap R K a) *
          (transvectionUnit hpq.symm (algebraMap R K b) * 𝐃(μ)) =
        transvectionUnit hpq.symm (algebraMap R K ((γ⁻¹ : Rˣ) * b)) *
          (transvectionUnit hpq (algebraMap R K (γ * a)) * 𝐃(μ)) * κ := by
  refine ⟨_, diagonal_unitsMap_mem_integralGL (Pi.mulSingle p γ * Pi.mulSingle q γ⁻¹), fun μ ↦ ?_⟩
  set d : m → Kˣ := fun l ↦ Units.map (algebraMap R K : R →* K)
    ((Pi.mulSingle p γ * Pi.mulSingle q γ⁻¹ : m → Rˣ) l)
  have h := transvectionUnit_mul_opposite hpq (algebraMap R K a) (algebraMap R K b)
    (Units.map (algebraMap R K : R →* K) γ) (by simp [hγ]) d (by simp [d, hpq])
    (by simp [d, hpq.symm]) fun l hlp hlq ↦ by simp [d, hlp, hlq]
  have hconj := transvectionUnit_mul_diagGL hpq d (algebraMap R K (γ * a))
  have hcomm : GeneralLinearGroup.diagonal d * 𝐃(μ) = 𝐃(μ) * GeneralLinearGroup.diagonal d := by
    rw [← map_mul, ← map_mul, mul_comm]
  rw [← mul_assoc, h]
  simp only [mul_assoc]
  rw [← hcomm, ← mul_assoc (transvectionUnit hpq _) (GeneralLinearGroup.diagonal d), hconj]
  simp only [mul_assoc]
  congr 4
  · simp
  · have hγ0 : algebraMap R K γ ≠ 0 := (γ.isUnit.map (algebraMap R K)).ne_zero
    simp [d, hpq, hpq.symm, hγ0]
    field_simp

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- A lower transvection at `ϖ ^ μ` as an upper one at the permuted diagonal matrix. -/
private theorem apply_transvectionUnit_symm_mul_diagonal
    (hK : ∀ g, ∀ κ ∈ integralGL R K m, Ψ (g * κ) = Ψ g) (hij : i ≠ j) (μ : m → ℤ) (x : K) :
    Ψ (transvectionUnit hij.symm x * 𝐃(μ)) =
      Ψ (𝐬 * transvectionUnit hij x * 𝐃(μ ∘ Equiv.swap i j)) := by
  rw [← permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap hij, mul_assoc,
    swap_mul_diagonal, ← mul_assoc, hK _ _ (permutationGL_mem_integralGL _)]

/-- `1 + ϖ x` is a unit. -/
private theorem exists_units_eq_one_add_mul (hϖ : Irreducible ϖ) (x : R) :
    ∃ γ : Rˣ, (γ : R) = 1 + ϖ * x := by
  obtain ⟨γ, hγ⟩ := isUnit_one_sub_self_of_mem_nonunits (ϖ * -x) fun h ↦
    hϖ.not_isUnit (isUnit_of_mul_isUnit_left h)
  exact ⟨γ, by rw [hγ]; ring⟩

omit [Fintype m] in
/-- The rearrangement of the entries `μ_i` and `μ_j` in decreasing order is the same for `μ` and for
the vector with these entries exchanged. -/
private theorem ite_comp_swap (μ : m → ℤ) :
    (if (μ ∘ Equiv.swap i j) i ≤ (μ ∘ Equiv.swap i j) j
      then (μ ∘ Equiv.swap i j) ∘ Equiv.swap i j else μ ∘ Equiv.swap i j) =
        if μ i ≤ μ j then μ ∘ Equiv.swap i j else μ := by
  have hinv : (μ ∘ Equiv.swap i j) ∘ Equiv.swap i j = μ := by ext l; simp
  simp only [hinv]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  split_ifs with h h' h'
  · have heq := le_antisymm h h'
    ext l
    simp [Equiv.apply_swap_eq_self heq.symm]
  · rfl
  · rfl
  · omega

section Opposite

variable [AddCommGroup V]

/-- A lower transvection with parameter in `ϖ R`, moved past an upper one with integral
parameter. -/
private theorem apply_transvectionUnit_symm_mul_transvectionUnit (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hN : ∀ u ∈ upperUnitriangularGroup m K, ∀ g, Ψ (u * g) = Ψ g)
    (hK : ∀ g, ∀ κ ∈ integralGL R K m, Ψ (g * κ) = Ψ g) (hij : i < j) (μ : m → ℤ) (e c : R) :
    Ψ (transvectionUnit hij.ne' (algebraMap R K (ϖ * e)) *
        (transvectionUnit hij.ne (algebraMap R K c) * 𝐃(μ))) =
      Ψ (𝐬 * transvectionUnit hij.ne (algebraMap R K (ϖ * e)) * 𝐃(μ ∘ Equiv.swap i j)) := by
  obtain ⟨γ, hγ⟩ := exists_units_eq_one_add_mul hϖ (e * c)
  obtain ⟨κ, hκ, h⟩ := exists_transvectionUnit_mul_opposite_mul_diagonal (π := π) (K := K)
    hij.ne' (γ := γ) (a := ϖ * e) (b := c) (by rw [hγ, mul_assoc])
  rw [h, hK _ _ hκ, hN _ (transvectionUnit_mem_upperUnitriangularGroup hij _),
    apply_transvectionUnit_symm_mul_diagonal hK hij.ne,
    apply_swap_mul_transvectionUnit_units_mul hϖ hπ hN hK hij]

/-- An upper transvection with integral parameter, moved past a lower one with parameter in
`ϖ R`. -/
private theorem apply_swap_mul_transvectionUnit_mul_transvectionUnit_symm (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hN : ∀ u ∈ upperUnitriangularGroup m K, ∀ g, Ψ (u * g) = Ψ g)
    (hK : ∀ g, ∀ κ ∈ integralGL R K m, Ψ (g * κ) = Ψ g) (hij : i < j) (μ : m → ℤ) (e c : R) :
    Ψ (𝐬 * transvectionUnit hij.ne (algebraMap R K e) *
        (transvectionUnit hij.ne' (algebraMap R K (ϖ * c)) * 𝐃(μ))) =
      Ψ (𝐬 * transvectionUnit hij.ne (algebraMap R K e) * 𝐃(μ)) := by
  obtain ⟨γ, hγ⟩ := exists_units_eq_one_add_mul hϖ (e * c)
  obtain ⟨κ, hκ, h⟩ := exists_transvectionUnit_mul_opposite_mul_diagonal (π := π) (K := K)
    hij.ne (γ := γ) (a := e) (b := ϖ * c) (by rw [hγ]; ring)
  rw [mul_assoc, h, ← mul_assoc, hK _ _ hκ,
    ← permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap hij.ne,
    ← apply_swap_mul_transvectionUnit_units_mul hϖ hπ hN hK hij μ γ]
  simp only [← mul_assoc, permutationGL_swap_mul_self, one_mul]
  simp only [mul_assoc]
  rw [hN _ (transvectionUnit_mem_upperUnitriangularGroup hij _)]

end Opposite

/-- **The rank one step.** Let the residue field be finite, and let `Ψ` be left invariant under
the upper unitriangular matrices, right invariant under `GL_m(R)`, and suppose that its values at
the matrices `ϖ ^ μ` satisfy the rank one relation `hrel` for the covering pair `i ⋖ j`. For every
`y`, the sums of `Ψ (s u(e) y)` and of `Ψ (v(ϖ e) y)` over the classes `e` modulo `ϖ ^ M` agree if
`M` is large. Here `s` is the permutation matrix of the transposition of `i` and `j`, and `u` and
`v` are the transvections at `(i, j)` and `(j, i)`. -/
theorem exists_forall_finsum_apply_swap_mul_eq [IsFractionRing R K] [Finite (ResidueField R)]
    [Field V]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hN : ∀ u ∈ upperUnitriangularGroup m K, ∀ g, Ψ (u * g) = Ψ g)
    (hK : ∀ g, ∀ κ ∈ integralGL R K m, Ψ (g * κ) = Ψ g) (hij : i ⋖ j)
    (hrel : ∀ (μ : m → ℤ) (d : ℕ), μ i = μ j + d →
      ∑ k ∈ range d, (Nat.card (ResidueField R) : V)⁻¹ ^ k *
        (Ψ (𝐃(μ + ((k : ℤ) + 1) • (Pi.single j 1 - Pi.single i 1))) -
          Ψ (𝐃(μ + (k : ℤ) • (Pi.single j 1 - Pi.single i 1)))) = 0)
    (y : GL m K) :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M →
      ∑ᶠ e : R ⧸ maximalIdeal R ^ M,
          Ψ (𝐬 * (transvectionUnit hij.1.ne (algebraMap R K e.out) * y)) =
        ∑ᶠ e : R ⧸ maximalIdeal R ^ M,
          Ψ (transvectionUnit hij.1.ne' (algebraMap R K (ϖ * e.out)) * y) := by
  have hlt := hij.1
  obtain ⟨n, hn, hn0, μ, κ, hκ, c, hy⟩ :=
    exists_eq_mul_transvectionUnit_mul_diagonal_mul hϖ hπ hlt y
  refine ⟨(μ i - μ j).natAbs + 1, fun M hM ↦ ?_⟩
  have := Fintype.ofFinite (R ⧸ maximalIdeal R ^ M)
  simp only [finsum_eq_sum_of_fintype]
  -- both sides are sums over `e` of values at `s u(x) ϖ ^ μ`
  have hL (c : R) := sum_apply_swap_mul_transvectionUnit hϖ hπ hN hK hlt hrel μ hM zero_le_one c
  have hR (c : R) := sum_apply_swap_mul_transvectionUnit hϖ hπ hN hK hlt hrel
    (μ ∘ Equiv.swap i j) (M := M) (by simpa using by omega) le_rfl c
  rw [ite_comp_swap] at hR
  rcases hy with rfl | rfl
  · have hl (e : R) : Ψ (𝐬 * (transvectionUnit hlt.ne (algebraMap R K e) *
        (n * (transvectionUnit hlt.ne (algebraMap R K c) * 𝐃(μ)) * κ))) =
          Ψ (𝐬 * transvectionUnit hlt.ne (algebraMap R K (ϖ ^ 0 * (e + c))) * 𝐃(μ)) := by
      rw [← mul_assoc, ← mul_assoc, hK _ _ hκ,
        apply_swap_mul_transvectionUnit_mul_mul hij hN hn hn0, pow_zero, one_mul, map_add,
        transvectionUnit_add]
      simp only [mul_assoc]
    have hr (e : R) : Ψ (transvectionUnit hlt.ne' (algebraMap R K (ϖ * e)) *
        (n * (transvectionUnit hlt.ne (algebraMap R K c) * 𝐃(μ)) * κ)) =
          Ψ (𝐬 * transvectionUnit hlt.ne (algebraMap R K (ϖ ^ 1 * (e + 0))) *
            𝐃(μ ∘ Equiv.swap i j)) := by
      rw [← mul_assoc, hK _ _ hκ, apply_transvectionUnit_symm_mul_mul hij hN hn hn0,
        apply_transvectionUnit_symm_mul_transvectionUnit hϖ hπ hN hK hlt, pow_one, add_zero]
    exact (sum_congr rfl fun e _ ↦ hl e.out).trans ((hL c).trans
      ((hR 0).symm.trans (sum_congr rfl fun e _ ↦ hr e.out).symm))
  · have hl (e : R) : Ψ (𝐬 * (transvectionUnit hlt.ne (algebraMap R K e) *
        (n * (transvectionUnit hlt.ne' (algebraMap R K (ϖ * c)) * 𝐃(μ)) * κ))) =
          Ψ (𝐬 * transvectionUnit hlt.ne (algebraMap R K (ϖ ^ 0 * (e + 0))) * 𝐃(μ)) := by
      rw [← mul_assoc, ← mul_assoc, hK _ _ hκ,
        apply_swap_mul_transvectionUnit_mul_mul hij hN hn hn0,
        apply_swap_mul_transvectionUnit_mul_transvectionUnit_symm hϖ hπ hN hK hlt, pow_zero,
        one_mul, add_zero]
    have hr (e : R) : Ψ (transvectionUnit hlt.ne' (algebraMap R K (ϖ * e)) *
        (n * (transvectionUnit hlt.ne' (algebraMap R K (ϖ * c)) * 𝐃(μ)) * κ)) =
          Ψ (𝐬 * transvectionUnit hlt.ne (algebraMap R K (ϖ ^ 1 * (e + c))) *
            𝐃(μ ∘ Equiv.swap i j)) := by
      rw [← mul_assoc, hK _ _ hκ, apply_transvectionUnit_symm_mul_mul hij hN hn hn0, ← mul_assoc,
        ← transvectionUnit_add, ← map_add, ← mul_add,
        apply_transvectionUnit_symm_mul_diagonal hK hlt.ne, pow_one]
    exact (sum_congr rfl fun e _ ↦ hl e.out).trans ((hL 0).trans
      ((hR c).symm.trans (sum_congr rfl fun e _ ↦ hr e.out).symm))

end Matrix

end HeckeRing.GLn
