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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection.Opposite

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

The factorizations behind these statements are recorded, too: they write a product of transvections
and a diagonal matrix as another such product times an element of `GLₙ(R)` on the right.

## Main results

* `TauCeti.diagGL_zpow_mul_transvectionUnit_mem_doubleCoset_self`: the case `m ≤ aᵢ - aⱼ`.
* `TauCeti.diagGL_zpow_mul_transvectionUnit_mem_doubleCoset_sub`: the case `m ≥ 0`,
  `m ≥ aᵢ - aⱼ` with a unit parameter.
* `TauCeti.transvectionUnit_zpow_mul_algebraMap_mul_diagGL_zpow`: a transvection which can be moved
  to the right of `π^a` as an element of `GLₙ(R)`.
* `TauCeti.exists_permutationGL_swap_mul_transvectionUnit_mul_diagonal_eq`: for `s` the permutation
  matrix of `(i j)`, the factorization of `s xᵢⱼ(π^k c) π^a` for a unit `c` and `k ≤ aᵢ - aⱼ`.
* `TauCeti.exists_transvectionUnit_mul_diagonal_eq_transvectionUnit_symm_mul`: for a unit `c` and
  `k < 0`, the matrix `xᵢⱼ(π^k c) π^a` is `xⱼᵢ(ϖ d) π^b` up to `GLₙ(R)`, with `d ∈ R`.
* `TauCeti.exists_transvectionUnit_mul_opposite_mul_diagonal`: the relation between opposite
  transvections with entries in `R`, moved past a diagonal matrix.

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

/-- The torus factor in the factorization of `s xᵢⱼ(v)`, for `s` the permutation matrix of `(i j)`
and a unit `v = π^k w` of `K`: the diagonal matrix with entries `-v⁻¹` at `i` and `v` at `j` carries
`π^a` to `π^(a + k(eⱼ - eᵢ))`, up to the same diagonal matrix for `w`. -/
theorem diagGL_mulSingle_mul_diagGL_zpow (i j : ι) (π w : Kˣ) (a : ι → ℤ) (k : ℤ) :
    GeneralLinearGroup.diagonal (Pi.mulSingle i (-(π ^ k * w)⁻¹) * Pi.mulSingle j (π ^ k * w)) *
      GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) =
        GeneralLinearGroup.diagonal (Pi.mulSingle i (-w⁻¹) * Pi.mulSingle j w) *
          GeneralLinearGroup.diagonal fun l ↦
            π ^ (a + k • (Pi.single j 1 - Pi.single i 1) : ι → ℤ) l := by
  rw [← map_mul, ← map_mul]
  congr 1
  funext l
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne l i with rfl | hli
    · simp
    · simp [hli]
  rcases eq_or_ne l i with rfl | hli
  · simp [hij, _root_.zpow_add, _root_.zpow_neg, mul_left_comm, mul_comm]
  rcases eq_or_ne l j with rfl | hlj
  · simp [hli, _root_.zpow_add, mul_assoc, mul_comm]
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
  have hT : T = GeneralLinearGroup.diagonal (Pi.mulSingle i (-(Units.map (algebraMap R K) v)⁻¹) *
      Pi.mulSingle j (Units.map (algebraMap R K : R →* K) v)) := by
    ext a b
    simp only [T, map_diagGL, GeneralLinearGroup.coe_diagonal_apply, diagonal_apply,
      Pi.mul_apply, Pi.mulSingle_apply]
    split_ifs <;> simp
  have hTD : T * D' = D' * T := by
    simp only [hT, D', ← map_mul, mul_comm]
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
        rw [diagGL_mulSingle_mul_diagGL_zpow, ← hT, hTD]
        simp only [mul_assoc]

/-- Let `x = π^k v` with `k < 0` for a unit `v` of the base ring. Then `xᵢⱼ(x) π^μ` is
`xⱼᵢ(ϖ c) π^ν` up to an element of `GLₙ(R)` on the right, for some `c ∈ R` and some `ν`. -/
theorem exists_transvectionUnit_mul_diagonal_eq_transvectionUnit_symm_mul
    (hπ : algebraMap R K ϖ = π) (hij : i ≠ j) (μ : ι → ℤ) {k : ℤ} (hk : k < 0) (v : Rˣ) :
    ∃ ν : ι → ℤ, ∃ κ ∈ (GeneralLinearGroup.map (n := ι) (algebraMap R K)).range, ∃ c : R,
      transvectionUnit hij (((π ^ k : Kˣ) : K) * algebraMap R K v) *
          GeneralLinearGroup.diagonal (fun l ↦ π ^ μ l) =
        transvectionUnit hij.symm (algebraMap R K (ϖ * c)) *
          GeneralLinearGroup.diagonal (fun l ↦ π ^ ν l) * κ := by
  by_cases hkμ : μ i ≤ k + μ j
  · -- the transvection can be moved to the right of `π^μ`
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hkμ)
    refine ⟨μ, _, ⟨_, map_transvectionUnit _ hij (ϖ ^ d * v)⟩, 0, ?_⟩
    rw [transvectionUnit_zpow_mul_algebraMap_mul_diagGL_zpow hπ hij μ (d := d) (by omega)]
    simp
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k - 1 by omega)
  obtain ⟨κ, hκ, h⟩ := exists_permutationGL_swap_mul_transvectionUnit_mul_diagonal_eq hπ hij.symm
    (μ := μ ∘ Equiv.swap j i) (k := k) (by simp; omega) v
  have hc : ((π ^ (-k) : Kˣ) : K) * algebraMap R K (v⁻¹ : Rˣ) =
      algebraMap R K (ϖ * (ϖ ^ r * (v⁻¹ : Rˣ))) := by
    rw [← mul_assoc, ← pow_succ', algebraMap_pow_mul_eq_zpow_mul hπ,
      show ((r + 1 : ℕ) : ℤ) = -k by push_cast; omega]
  rw [hc] at h
  refine ⟨μ ∘ Equiv.swap j i + k • (Pi.single i 1 - Pi.single j 1),
    κ * permutationGL (Equiv.swap j i), mul_mem hκ ⟨_, map_permutationGL _ _⟩,
    ϖ ^ r * (v⁻¹ : Rˣ), ?_⟩
  rw [← mul_assoc, ← h, ← permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap hij.symm]
  simp only [mul_assoc]
  rw [permutationGL_mul_diagGL]
  simp

omit ϖ π in
/-- The relation between opposite transvections with entries in the base ring, moved past a diagonal
matrix: if `γ = 1 + a b` is a unit, then `xᵢⱼ(a) xⱼᵢ(b) t` is `xⱼᵢ(γ⁻¹ b) xᵢⱼ(γ a) t` up to an
element of `GLₙ(R)` on the right which does not depend on the diagonal matrix `t`. -/
theorem exists_transvectionUnit_mul_opposite_mul_diagonal (hij : i ≠ j) {a b : R} {γ : Rˣ}
    (hγ : (γ : R) = 1 + a * b) :
    ∃ κ ∈ (GeneralLinearGroup.map (n := ι) (algebraMap R K)).range, ∀ t : ι → Kˣ,
      transvectionUnit hij (algebraMap R K a) * (transvectionUnit hij.symm (algebraMap R K b) *
          GeneralLinearGroup.diagonal t) =
        transvectionUnit hij.symm (algebraMap R K ((γ⁻¹ : Rˣ) * b)) *
          (transvectionUnit hij (algebraMap R K (γ * a)) * GeneralLinearGroup.diagonal t) * κ := by
  let d : ι → Rˣ := Pi.mulSingle i γ * Pi.mulSingle j γ⁻¹
  -- the relation over `R`, with the diagonal matrix moved to the right
  have h : transvectionUnit hij a * transvectionUnit hij.symm b =
      transvectionUnit hij.symm ((γ⁻¹ : Rˣ) * b) *
        (transvectionUnit hij (γ * a) * GeneralLinearGroup.diagonal d) := by
    rw [transvectionUnit_mul_opposite hij a b γ hγ d (by simp [d, hij]) (by simp [d, hij.symm])
      fun l hli hlj ↦ by simp [d, hli, hlj], mul_assoc, transvectionUnit_mul_diagGL]
    congr 3
    simp [d, hij, hij.symm, mul_assoc, mul_comm]
  refine ⟨_, ⟨GeneralLinearGroup.diagonal d, rfl⟩, fun t ↦ ?_⟩
  have hcomm : GeneralLinearGroup.map (algebraMap R K) (GeneralLinearGroup.diagonal d) *
      GeneralLinearGroup.diagonal t = GeneralLinearGroup.diagonal t *
        GeneralLinearGroup.map (algebraMap R K) (GeneralLinearGroup.diagonal d) := by
    rw [map_diagGL, ← map_mul, ← map_mul, mul_comm]
  have h := congrArg (GeneralLinearGroup.map (algebraMap R K)) h
  simp only [map_mul (GeneralLinearGroup.map _), map_transvectionUnit] at h
  rw [← mul_assoc, h]
  simp only [mul_assoc, hcomm]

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
  set s := permutationGL (k := K) (Equiv.swap i j)
  set u' := transvectionUnit hij (((π ^ (n : ℤ) : Kˣ) : K) * algebraMap R K (u⁻¹ : Rˣ))
  have hmap : GeneralLinearGroup.map (algebraMap R K)
      ((permutationGL (Equiv.swap i j))⁻¹ * transvectionUnit hij (ϖ ^ n * (u⁻¹ : Rˣ))) =
        s⁻¹ * u' := by
    rw [map_mul, map_inv, map_permutationGL, map_transvectionUnit,
      algebraMap_pow_mul_eq_zpow_mul hπ]
  refine mem_doubleCoset.mpr ⟨_, ⟨_, hmap⟩, κ, hκ, ?_⟩
  rw [hswap, neg_neg] at h
  calc _ = s⁻¹ * (s * transvectionUnit hij (((π ^ (-n : ℤ) : Kˣ) : K) * algebraMap R K u) *
          GeneralLinearGroup.diagonal fun l ↦ π ^ a l) := by
        rw [hleft]
        simp only [mul_assoc, inv_mul_cancel_left]
    _ = s⁻¹ * u' * GeneralLinearGroup.diagonal (fun l ↦
          π ^ (a - m • (Pi.single i 1 - Pi.single j 1) : ι → ℤ) (Equiv.swap i j l)) * κ := by
        rw [h]
        simp only [mul_assoc, Function.comp_apply, u']

end TauCeti
