/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import Mathlib.GroupTheory.DoubleCoset
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Pi.Swap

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
* `TauCeti.transvectionUnit_zpow_mul_algebraMap_mul_diagGL_zpow` and
  `TauCeti.diagGL_mulSingle_mul_diagGL_zpow`: the products of `π^a` with a transvection and with the
  torus factor of the Bruhat cell of `(i j)`.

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
theorem diagGL_mulSingle_mul_diagGL_zpow (i j : ι) (a : ι → ℤ) (k : ℤ) (u : Rˣ) {v : Kˣ}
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
  -- `v` is the parameter of the transvection after moving it to the left of `π^a`
  let v : Kˣ := π ^ (-n : ℤ) * Units.map (algebraMap R K : R →* K) u
  have hinv : ((v⁻¹ : Kˣ) : K) = algebraMap R K (ϖ ^ n * (u⁻¹ : Rˣ)) := by
    simp [v, hπ, mul_comm, ← map_inv]
  have hleft : GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) *
      transvectionUnit hij (((π ^ (-m : ℤ) : Kˣ) : K) * algebraMap R K u) =
        transvectionUnit hij (v : K) * GeneralLinearGroup.diagonal fun l ↦ π ^ a l := by
    have hv : (v : K) = ((π ^ (-n : ℤ) : Kˣ) : K) * algebraMap R K u := by simp [v]
    rw [hv, transvectionUnit_zpow_mul_diagGL_zpow, show -(n : ℤ) + a j - a i = -m by omega]
  have hright : transvectionUnit hij.symm ((v⁻¹ : Kˣ) : K) *
      GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) =
        GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) *
          GeneralLinearGroup.map (algebraMap R K)
            (transvectionUnit hij.symm (ϖ ^ m * (u⁻¹ : Rˣ))) := by
    rw [hinv, map_transvectionUnit, algebraMap_pow_mul_eq_zpow_mul hπ,
      transvectionUnit_zpow_mul_algebraMap_mul_diagGL_zpow hπ hij.symm a (d := m) (by omega)]
  -- the weight `a - n(eⱼ - eᵢ)` is `a - m(eᵢ - eⱼ)` with its `i`-th and `j`-th entries exchanged
  have hswap : a + (-n : ℤ) • (Pi.single j 1 - Pi.single i 1) =
      (a - m • (Pi.single i 1 - Pi.single j 1)) ∘ Equiv.swap i j := by
    have h := sub_comp_swap (a - m • (Pi.single i 1 - Pi.single j 1)) i j
    have hb : (a - m • (Pi.single i 1 - Pi.single j 1) : ι → ℤ) i -
        (a - m • (Pi.single i 1 - Pi.single j 1) : ι → ℤ) j = -n - m := by
      simp [hij, hij.symm]
      omega
    rw [hb] at h
    rw [← sub_sub_cancel (a - m • (Pi.single i 1 - Pi.single j 1)) (_ ∘ Equiv.swap i j), h]
    module
  rw [← doubleCoset_diagGL_comp_perm (algebraMap R K) _ (Equiv.swap i j)]
  refine mem_doubleCoset.mpr ⟨GeneralLinearGroup.map (algebraMap R K)
      ((permutationGL (Equiv.swap i j))⁻¹ * transvectionUnit hij (ϖ ^ n * (u⁻¹ : Rˣ)) *
        GeneralLinearGroup.diagonal (Pi.mulSingle i (-u⁻¹) * Pi.mulSingle j u)), ⟨_, rfl⟩,
    GeneralLinearGroup.map (algebraMap R K)
      (transvectionUnit hij.symm (ϖ ^ m * (u⁻¹ : Rˣ))), ⟨_, rfl⟩, ?_⟩
  rw [hleft, ← inv_mul_cancel_left (permutationGL (Equiv.swap i j))
    (transvectionUnit hij (v : K)),
    permutationGL_swap_mul_transvectionUnit, map_mul (GeneralLinearGroup.map (algebraMap R K)),
    map_mul (GeneralLinearGroup.map (algebraMap R K)), map_inv, map_permutationGL,
    map_transvectionUnit, ← hinv]
  simp only [mul_assoc]
  rw [hright, ← mul_assoc (GeneralLinearGroup.diagonal _) (GeneralLinearGroup.diagonal _),
    diagGL_mulSingle_mul_diagGL_zpow i j a _ u rfl, hswap]
  simp only [mul_assoc, Function.comp_apply]

end TauCeti
