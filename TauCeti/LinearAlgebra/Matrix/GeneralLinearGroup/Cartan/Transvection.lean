/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import Mathlib.GroupTheory.DoubleCoset
import TauCeti.Algebra.Order.BigOperators.Majorization.RobinHood
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

/-!
# The relative position of a diagonal matrix times a transvection

Let `R → K` be a homomorphism of commutative rings and let `ϖ ∈ R` have a unit `π ∈ Kˣ` as its
image. For an integer vector `a` write `π^a` for the diagonal matrix with entries `π^(aᵢ)`. This
file finds the double coset of `π^a · xᵢⱼ(π^(-m) c)` for the image of `GLₙ(R)` in `GLₙ(K)`.

* If `m ≤ aᵢ - aⱼ`, the transvection can be moved to the left of `π^a` as an element of `GLₙ(R)`,
  so the double coset is that of `π^a`.
* If `m ≥ 0`, `m ≥ aᵢ - aⱼ` and `c` is a unit of `R`, the double coset is that of
  `π^(a - m(eᵢ - eⱼ))`. This comes from the factorization of a transvection with unit parameter in
  the Bruhat cell of the transposition `(i j)`.

With `R = k[[t]]`, `K = k((t))` and `π = t`, this is the relative position of the points of the
affine root curve `c ↦ t^a xᵢⱼ(t^(-m) c)` in the affine Grassmannian of `GLₙ`.

## Main results

* `TauCeti.diagGL_zpow_mul_transvectionUnit_mem_doubleCoset_self`: the case `m ≤ aᵢ - aⱼ`.
* `TauCeti.diagGL_zpow_mul_transvectionUnit_mem_doubleCoset_sub`: the case `m ≥ 0`,
  `m ≥ aᵢ - aⱼ` with a unit parameter.
* `TauCeti.transvectionUnit_zpow_mul_algebraMap_mul_diagGL_zpow`: a transvection which can be moved
  to the right of `π^a` as an element of `GLₙ(R)`.
* `TauCeti.exists_permutationGL_swap_mul_transvectionUnit_mul_diagonal_eq`: for `s` the permutation
  matrix of `(i j)`, the factorization of `s xᵢⱼ(π^k c) π^a` for a unit `c` and `k ≤ aᵢ - aⱼ`.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, §4.2.
-/

public section

open DoubleCoset Matrix

namespace TauCeti

variable {R K ι : Type*} [CommRing R] [CommRing K] [Algebra R K] [Fintype ι] [DecidableEq ι]
  {ϖ : R} {π : Kˣ} {i j : ι}

/-- The image in `K` of `ϖ^n c` is `π^n` times the image of `c`. -/
private theorem algebraMap_pow_mul_eq_zpow_mul (hπ : algebraMap R K ϖ = π) (n : ℕ) (c : R) :
    algebraMap R K (ϖ ^ n * c) = ((π ^ (n : ℤ) : Kˣ) : K) * algebraMap R K c := by
  simp [hπ]

/-- If `m ≤ aᵢ - aⱼ`, then `π^a · xᵢⱼ(π^(-m) c)` lies in the double coset of `π^a`, for every `c` in
the base ring. -/
theorem diagGL_zpow_mul_transvectionUnit_mem_doubleCoset_self (hπ : algebraMap R K ϖ = π)
    (hij : i ≠ j) {a : ι → ℤ} {m : ℤ} (hm : m ≤ a i - a j) (c : R) :
    GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) *
        transvectionUnit hij (((π ^ (-m) : Kˣ) : K) * algebraMap R K c) ∈
      doubleCoset (GeneralLinearGroup.diagonal fun l ↦ π ^ a l)
        (GeneralLinearGroup.map (n := ι) (algebraMap R K)).range
        (GeneralLinearGroup.map (n := ι) (algebraMap R K)).range := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hm)
  refine mem_doubleCoset.mpr
    ⟨transvectionUnit hij (algebraMap R K (ϖ ^ n * c)), ⟨_, map_transvectionUnit _ hij _⟩,
      1, one_mem _, ?_⟩
  rw [mul_one, algebraMap_pow_mul_eq_zpow_mul hπ, transvectionUnit_zpow_mul_diagGL_zpow,
    show (n : ℤ) + a j - a i = -m by omega]

/-- A transvection with entry `π^k c` can be moved to the right of `π^a` as a transvection over the
base ring if `k + aⱼ - aᵢ ≥ 0`. -/
theorem transvectionUnit_zpow_mul_algebraMap_mul_diagGL_zpow (hπ : algebraMap R K ϖ = π)
    (hij : i ≠ j) (a : ι → ℤ) {k : ℤ} {d : ℕ} (h : k + a j = a i + d) (c : R) :
    transvectionUnit hij (((π ^ k : Kˣ) : K) * algebraMap R K c) *
        GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) =
      GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) *
        transvectionUnit hij (algebraMap R K (ϖ ^ d * c)) := by
  rw [algebraMap_pow_mul_eq_zpow_mul hπ, transvectionUnit_zpow_mul_diagGL_zpow,
    show k + a j - a i = d by omega]

/-- The torus factor of the factorization of `s xᵢⱼ(v)`, for `s` the permutation matrix of `(i j)`
and `v = π^k u` with a unit `u` of the base ring: the matrix with entries `-v⁻¹` at `i` and `v` at
`j` carries `π^a` to `π^(a + k(eⱼ - eᵢ))`, up to a diagonal matrix over the base ring. -/
private theorem diagGL_mulSingle_mul_diagGL_zpow (i j : ι) (a : ι → ℤ) (k : ℤ) (u : Rˣ) {v : Kˣ}
    (hv : v = π ^ k * Units.map (algebraMap R K : R →* K) u) :
    GeneralLinearGroup.diagonal (Pi.mulSingle i (-v⁻¹) * Pi.mulSingle j v) *
      GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) =
        GeneralLinearGroup.map (algebraMap R K)
            (GeneralLinearGroup.diagonal (Pi.mulSingle i (-u⁻¹) * Pi.mulSingle j u)) *
          GeneralLinearGroup.diagonal fun l ↦
            π ^ (a + k • (Pi.single j 1 - Pi.single i 1) : ι → ℤ) l := by
  rw [map_diagGL, ← map_mul, ← map_mul]
  congr 1
  funext l
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne l i with rfl | hli
    · simp
    · simp [hli]
  rcases eq_or_ne l i with rfl | hli
  · simp [hv, hij, _root_.zpow_add, _root_.zpow_neg, mul_assoc, mul_left_comm, mul_comm]
  rcases eq_or_ne l j with rfl | hlj
  · simp [hv, hli, _root_.zpow_add, mul_assoc, mul_left_comm, mul_comm]
  · simp [hli, hlj]

/-- For a unit `v` of the base ring and `x = π^k v` with `k ≤ μᵢ - μⱼ`, the matrix `s xᵢⱼ(x) π^μ`
is `xᵢⱼ(x⁻¹) π^(μ + k(eⱼ - eᵢ))` up to an element of `GLₙ(R)` on the right. Here `s` is the
permutation matrix of the transposition of `i` and `j`. -/
theorem exists_permutationGL_swap_mul_transvectionUnit_mul_diagonal_eq
    (hπ : algebraMap R K ϖ = π) (hij : i ≠ j) {μ : ι → ℤ} {k : ℤ} (hk : μ j + k ≤ μ i) (v : Rˣ) :
    ∃ κ ∈ (GeneralLinearGroup.map (n := ι) (algebraMap R K)).range,
      permutationGL (Equiv.swap i j) * transvectionUnit hij
          (((π ^ k : Kˣ) : K) * algebraMap R K v) *
            GeneralLinearGroup.diagonal (fun l ↦ π ^ μ l) =
        transvectionUnit hij (((π ^ (-k) : Kˣ) : K) * algebraMap R K (v⁻¹ : Rˣ)) *
          GeneralLinearGroup.diagonal
            (fun l ↦ π ^ (μ + k • (Pi.single j 1 - Pi.single i 1) : ι → ℤ) l) * κ := by
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
  let w : Kˣ := π ^ k * Units.map (algebraMap R K : R →* K) v
  have hw : ((π ^ k : Kˣ) : K) * algebraMap R K v = w := by simp [w]
  have hw' : ((π ^ (-k) : Kˣ) : K) * algebraMap R K (v⁻¹ : Rˣ) = ((w⁻¹ : Kˣ) : K) := by
    simp [w, mul_comm]
  set T := GeneralLinearGroup.map (algebraMap R K)
    (GeneralLinearGroup.diagonal (Pi.mulSingle i (-v⁻¹) * Pi.mulSingle j v))
  set D := GeneralLinearGroup.diagonal fun l ↦ π ^ μ l
  set D' := GeneralLinearGroup.diagonal
    fun l ↦ π ^ (μ + k • (Pi.single j 1 - Pi.single i 1) : ι → ℤ) l
  set z := transvectionUnit hij.symm (algebraMap R K (ϖ ^ e * (v⁻¹ : Rˣ)))
  have hTD : T * D' = D' * T := by
    simp only [T, D', map_diagGL, ← map_mul, mul_comm]
  refine ⟨T * z, mul_mem ⟨_, rfl⟩ ⟨_, map_transvectionUnit _ hij.symm _⟩, ?_⟩
  rw [hw, hw']
  calc permutationGL (Equiv.swap i j) * transvectionUnit hij (w : K) * D
      = transvectionUnit hij ((w⁻¹ : Kˣ) : K) *
          GeneralLinearGroup.diagonal (Pi.mulSingle i (-w⁻¹) * Pi.mulSingle j w) *
            (transvectionUnit hij.symm ((w⁻¹ : Kˣ) : K) * D) := by
        rw [permutationGL_swap_mul_transvectionUnit, mul_assoc]
    _ = transvectionUnit hij ((w⁻¹ : Kˣ) : K) *
          (GeneralLinearGroup.diagonal (Pi.mulSingle i (-w⁻¹) * Pi.mulSingle j w) * D) * z := by
        rw [← hw', transvectionUnit_zpow_mul_algebraMap_mul_diagGL_zpow hπ hij.symm μ (d := e)
          (by omega)]
        simp only [D, z, mul_assoc]
    _ = transvectionUnit hij ((w⁻¹ : Kˣ) : K) * D' * (T * z) := by
        rw [diagGL_mulSingle_mul_diagGL_zpow i j μ k v rfl, hTD]
        simp only [mul_assoc]

/-- If `m ≥ 0` and `m ≥ aᵢ - aⱼ`, then `π^a · xᵢⱼ(π^(-m) u)` lies in the double coset of
`π^(a - m(eᵢ - eⱼ))`, for every unit `u` of the base ring. -/
theorem diagGL_zpow_mul_transvectionUnit_mem_doubleCoset_sub (hπ : algebraMap R K ϖ = π)
    (hij : i ≠ j) {a : ι → ℤ} {m : ℕ} (hm : a i - a j ≤ m) (u : Rˣ) :
    GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) *
        transvectionUnit hij (((π ^ (-m : ℤ) : Kˣ) : K) * algebraMap R K u) ∈
      doubleCoset
        (GeneralLinearGroup.diagonal fun l ↦
          π ^ (a - m • (Pi.single i 1 - Pi.single j 1) : ι → ℤ) l)
        (GeneralLinearGroup.map (n := ι) (algebraMap R K)).range
        (GeneralLinearGroup.map (n := ι) (algebraMap R K)).range := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hm)
  have hleft : GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) *
      transvectionUnit hij (((π ^ (-m : ℤ) : Kˣ) : K) * algebraMap R K u) =
        transvectionUnit hij (((π ^ (-n : ℤ) : Kˣ) : K) * algebraMap R K u) *
          GeneralLinearGroup.diagonal fun l ↦ π ^ a l := by
    rw [transvectionUnit_zpow_mul_diagGL_zpow, show -(n : ℤ) + a j - a i = -m by omega]
  obtain ⟨κ, hκ, h⟩ := exists_permutationGL_swap_mul_transvectionUnit_mul_diagonal_eq hπ hij
    (μ := a) (k := -n) (by omega) u
  -- the weight `a - n(eⱼ - eᵢ)` is `a - m(eᵢ - eⱼ)` with its `i`-th and `j`-th entries exchanged
  have hswap : a + (-n : ℤ) • (Pi.single j 1 - Pi.single i 1) =
      (a - m • (Pi.single i 1 - Pi.single j 1)) ∘ Equiv.swap i j := by
    rw [show a - m • (Pi.single i 1 - Pi.single j 1) =
        a + (m : ℤ) • (Pi.single j 1 - Pi.single i 1) by module,
      ← robinHood_eq_add_smul, ← robinHood_eq_add_smul,
      robinHood_eq_robinHood_sub_comp_swap a i j (-n), show a i - a j - -n = m by omega]
  rw [← doubleCoset_diagGL_comp_perm (algebraMap R K) _ (Equiv.swap i j)]
  refine mem_doubleCoset.mpr ⟨GeneralLinearGroup.map (algebraMap R K)
    ((permutationGL (Equiv.swap i j))⁻¹ * transvectionUnit hij (ϖ ^ n * (u⁻¹ : Rˣ))), ⟨_, rfl⟩,
      κ, hκ, ?_⟩
  rw [hleft, map_mul, map_inv, map_permutationGL, map_transvectionUnit,
    algebraMap_pow_mul_eq_zpow_mul hπ, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc, h,
    hswap, neg_neg]
  simp only [mul_assoc, Function.comp_apply]

end TauCeti
