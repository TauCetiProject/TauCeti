/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import Mathlib.GroupTheory.DoubleCoset
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

/-!
# The relative position of a diagonal matrix times a transvection

Let `R → K` be a homomorphism of commutative rings and let `ϖ ∈ R` have a unit `π ∈ Kˣ` as its
image. For an integer vector `a` write `π^a` for the diagonal matrix with entries `π^(aᵢ)`. This
file finds the double coset of `π^a · xᵢⱼ(π^(-m) c)` for the subgroup `GLₙ(R)` of `GLₙ(K)`.

* If `m ≤ aᵢ - aⱼ`, the transvection can be moved to the left of `π^a` as an element of `GLₙ(R)`,
  so the double coset is that of `π^a`.
* If `m ≥ aᵢ - aⱼ` and `c` is a unit of `R`, the double coset is that of `π^(a - m(eᵢ - eⱼ))`. This
  comes from the factorization of a transvection with unit parameter in the Bruhat cell of the
  transposition `(i j)`.

With `R = k[[t]]`, `K = k((t))` and `π = t`, this is the relative position of the points of the
affine root curve `c ↦ t^a xᵢⱼ(t^(-m) c)` in the affine Grassmannian of `GLₙ`.

## Main results

* `Matrix.GeneralLinearGroup.diagGL_zpow_mul_transvectionUnit_mem_doubleCoset_self`: the case
  `m ≤ aᵢ - aⱼ`.
* `Matrix.GeneralLinearGroup.diagGL_zpow_mul_transvectionUnit_mem_doubleCoset_sub`: the case
  `m ≥ aᵢ - aⱼ`.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, §4.2.
-/

public section

open DoubleCoset TauCeti

namespace Matrix.GeneralLinearGroup

variable {R K ι : Type*} [CommRing R] [CommRing K] [Algebra R K] [Fintype ι] [DecidableEq ι]
  {ϖ : R} {π : Kˣ} {i j : ι}

/-- If `m ≤ aᵢ - aⱼ`, then `π^a · xᵢⱼ(π^(-m) c)` lies in the double coset of `π^a`, for every `c` in
the base ring. -/
theorem diagGL_zpow_mul_transvectionUnit_mem_doubleCoset_self (hπ : algebraMap R K ϖ = π)
    (hij : i ≠ j) {a : ι → ℤ} {m : ℤ} (hm : m ≤ a i - a j) (c : R) :
    GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) *
        transvectionUnit hij (((π ^ (-m) : Kˣ) : K) * algebraMap R K c) ∈
      doubleCoset (GeneralLinearGroup.diagonal fun l ↦ π ^ a l)
        (map (n := ι) (algebraMap R K)).range (map (n := ι) (algebraMap R K)).range := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hm)
  refine mem_doubleCoset.mpr
    ⟨transvectionUnit hij (algebraMap R K (ϖ ^ n * c)), ⟨_, map_transvectionUnit _ hij _⟩,
      1, one_mem _, ?_⟩
  rw [mul_one, transvectionUnit_mul_diagGL]
  congr 2
  rw [map_mul, map_pow, hπ, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← hn, ← mul_assoc,
    ← Units.val_mul, mul_right_comm, ← Units.val_mul]
  congr 2
  rw [← _root_.zpow_neg, ← _root_.zpow_add, ← _root_.zpow_add]
  congr 1
  ring

/-- The torus factor of the factorization behind
`diagGL_zpow_mul_transvectionUnit_mem_doubleCoset_sub`: for `v = π^(-n) u` with
`n = m - (aᵢ - aⱼ)`, the matrix with entries `-v⁻¹` at `i` and `v` at `j` carries `π^a` to
`π^(a - m(eᵢ - eⱼ))` with its `i`-th and `j`-th entries exchanged, up to a diagonal matrix over the
base ring. -/
private theorem diagGL_mulSingle_mul_diagGL_zpow (hij : i ≠ j) {a : ι → ℤ} {m n : ℕ}
    (hn : (m : ℤ) - (a i - a j) = n) (u : Rˣ) {v : Kˣ}
    (hv : v = π ^ (-n : ℤ) * Units.map (algebraMap R K).toMonoidHom u) :
    GeneralLinearGroup.diagonal (Pi.mulSingle i (-v⁻¹) * Pi.mulSingle j v) *
      GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) =
        map (algebraMap R K)
            (GeneralLinearGroup.diagonal (Pi.mulSingle i (-u⁻¹) * Pi.mulSingle j u)) *
          GeneralLinearGroup.diagonal fun l ↦
            π ^ (a - m • (Pi.single i 1 - Pi.single j 1) : ι → ℤ) (Equiv.swap i j l) := by
  rw [map_diagGL, ← map_mul, ← map_mul]
  congr 1
  funext l
  set b : ι → ℤ := a - m • (Pi.single i 1 - Pi.single j 1) with hb
  by_cases hli : l = i
  · subst hli
    have h : b j = n + a l := by simp [hb, hij.symm]; omega
    simp [hv, hij, h, _root_.zpow_add, mul_assoc, mul_left_comm]
  by_cases hlj : l = j
  · subst hlj
    have h : b i = -n + a l := by simp [hb, hij]; omega
    simp [hv, hli, h, _root_.zpow_add, mul_assoc, mul_left_comm]
  · have hbl : b l = a l := by simp [hb, hli, hlj]
    simp [hli, hlj, Equiv.swap_apply_of_ne_of_ne hli hlj, hbl]

/-- If `m ≥ aᵢ - aⱼ`, then `π^a · xᵢⱼ(π^(-m) u)` lies in the double coset of
`π^(a - m(eᵢ - eⱼ))`, for every unit `u` of the base ring. -/
theorem diagGL_zpow_mul_transvectionUnit_mem_doubleCoset_sub (hπ : algebraMap R K ϖ = π)
    (hij : i ≠ j) {a : ι → ℤ} {m : ℕ} (hm : a i - a j ≤ m) (u : Rˣ) :
    GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) *
        transvectionUnit hij (((π ^ (-m : ℤ) : Kˣ) : K) * algebraMap R K u) ∈
      doubleCoset
        (GeneralLinearGroup.diagonal fun l ↦
          π ^ (a - m • (Pi.single i 1 - Pi.single j 1) : ι → ℤ) l)
        (map (n := ι) (algebraMap R K)).range (map (n := ι) (algebraMap R K)).range := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hm)
  -- `v` is the parameter of the transvection after moving it to the left of `π^a`
  let v : Kˣ := π ^ (-n : ℤ) * Units.map (algebraMap R K).toMonoidHom u
  have hinv : ((v⁻¹ : Kˣ) : K) = algebraMap R K (ϖ ^ n * (u⁻¹ : Rˣ)) := by
    simp [v, hπ, mul_comm, ← map_inv]
  have hleft : GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) *
      transvectionUnit hij (((π ^ (-m : ℤ) : Kˣ) : K) * algebraMap R K u) =
        transvectionUnit hij (v : K) * GeneralLinearGroup.diagonal fun l ↦ π ^ a l := by
    rw [transvectionUnit_mul_diagGL]
    congr 2
    simp only [v, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
      ← mul_assoc]
    rw [mul_right_comm, ← Units.val_mul, ← Units.val_mul]
    congr 2
    rw [← _root_.zpow_neg, ← _root_.zpow_add, ← _root_.zpow_add]
    congr 1
    omega
  have hright : transvectionUnit hij.symm ((v⁻¹ : Kˣ) : K) *
      GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) =
        GeneralLinearGroup.diagonal (fun l ↦ π ^ a l) *
          map (algebraMap R K) (transvectionUnit hij.symm (ϖ ^ m * (u⁻¹ : Rˣ))) := by
    rw [transvectionUnit_mul_diagGL, map_transvectionUnit]
    congr 2
    rw [hinv, map_mul, map_mul, map_pow, map_pow, hπ, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, ← mul_assoc, mul_right_comm, ← Units.val_mul, ← Units.val_mul,
      ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← _root_.zpow_add, ← _root_.zpow_add]
    congr 4
    omega
  rw [← doubleCoset_diagGL_comp_perm (R := R) _ (Equiv.swap i j)]
  refine mem_doubleCoset.mpr ⟨map (algebraMap R K) ((permutationGL (Equiv.swap i j))⁻¹ *
    transvectionUnit hij (ϖ ^ n * (u⁻¹ : Rˣ)) *
    GeneralLinearGroup.diagonal (Pi.mulSingle i (-u⁻¹) * Pi.mulSingle j u)), ⟨_, rfl⟩,
    map (algebraMap R K) (transvectionUnit hij.symm (ϖ ^ m * (u⁻¹ : Rˣ))), ⟨_, rfl⟩, ?_⟩
  rw [hleft, ← inv_mul_cancel_left (permutationGL (Equiv.swap i j))
    (transvectionUnit hij (v : K)),
    permutationGL_swap_mul_transvectionUnit, map_mul (map (algebraMap R K)),
    map_mul (map (algebraMap R K)), map_inv, map_permutationGL,
    map_transvectionUnit, ← hinv]
  simp only [mul_assoc]
  rw [hright, ← mul_assoc (GeneralLinearGroup.diagonal _) (GeneralLinearGroup.diagonal _),
    diagGL_mulSingle_mul_diagGL_zpow hij hn u rfl]
  simp only [mul_assoc]

end Matrix.GeneralLinearGroup
