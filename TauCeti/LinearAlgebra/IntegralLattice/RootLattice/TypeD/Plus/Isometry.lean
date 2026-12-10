/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Plus.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Signed
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeD.Basic
import TauCeti.Data.Int.SumSquares

/-!
# The isometry group of `Dₙ⁺` beyond rank eight

For `8 ∣ n` the spinor glue lattice `Dₙ⁺ = Dₙ ∪ (s + Dₙ)`, `s = (1/2, …, 1/2)`, is even and
unimodular (`TauCeti.IntegralLattice.checkerboardPlusLattice`). This file computes its full
isometry group when `n > 8`: it is the group `W(Dₙ)` of signed permutations of the coordinates
with an even number of sign changes (`TauCeti.DynkinType.typeDWeylSubgroup`), of order
`2ⁿ⁻¹ · n!`. In particular `|O(D₁₆⁺)| = 2¹⁵ · 16! = 685597979049984000`.

The proof follows the roots and the glue.

* Every signed permutation `w` preserves the dot product and the checkerboard lattice `Dₙ`.
  It moves the spinor vector to `w • s`, whose coordinates are `±1/2`, and `w • s - s` lies in
  `Dₙ` exactly when the number of sign changes is even. So the signed permutations stabilizing
  the spinor class are the even-sign subgroup, and these are the isometries of `Dₙ⁺` they give.
* Conversely let `e` be an isometry of `Dₙ⁺`. Beyond rank eight the roots of `Dₙ⁺` lie in `Dₙ`
  (`TauCeti.IntegralLattice.mem_checkerboardLattice_carrier_of_mem_vectorsOfNorm_two`), so `e`
  sends `eᵢ ± eⱼ` to integral vectors. Hence the image `e eᵢ` of a standard basis vector has
  half-integral coordinates, and all `e eⱼ` have the same coordinates modulo `ℤ`. A coordinate
  `k` in which they are not integral would give `∑ⱼ (e eⱼ)ₖ² ≥ n / 4 > 1`, while this sum is
  `‖e⁻¹ eₖ‖² = 1`. So each `e eᵢ` is an integral vector of norm one, that is `±e_{σ i}`, and
  orthogonality makes `σ` a permutation. Thus `e` acts by a signed permutation, which stabilizes
  the spinor class because `e s ∈ Dₙ⁺` and `e s ∉ Dₙ`.

At `n = 8` the spinor coset contains roots, `D₈⁺` is the `E₈` root lattice, and the even-sign
subgroup is a proper subgroup of its isometry group: the hypothesis `8 < n` cannot be dropped.

## Main definitions

* `TauCeti.IntegralLattice.checkerboardPlusSignedIsometry`: the even-sign signed permutations
  act on `Dₙ⁺` by isometries.
* `TauCeti.IntegralLattice.checkerboardPlusIsometryEquiv`: for `n > 8` this action is an
  isomorphism `W(Dₙ) ≃* O(Dₙ⁺)`.

## Main results

* `TauCeti.IntegralLattice.smul_mem_checkerboardCarrier_iff`: signed permutations preserve `Dₙ`.
* `smul_checkerboardSpinor_sub_checkerboardSpinor_mem_checkerboardCarrier_iff`: a signed
  permutation fixes the spinor class exactly when it changes an even number of signs.
* `TauCeti.IntegralLattice.natCard_isometry_checkerboardPlusLattice`: for `8 ∣ n` and `n > 8`,
  `|O(Dₙ⁺)| = 2ⁿ⁻¹ · n!`.
* `TauCeti.IntegralLattice.natCard_isometry_checkerboardPlusLattice_sixteen`:
  `|O(D₁₆⁺)| = 2¹⁵ · 16!`.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Chapter 4,
  §§7.1 and 8.1, and Chapter 16, Table 16.7.
* W. Ebeling, *Lattices and Codes*, Chapter 1, §1.4.
-/

public section

namespace TauCeti.IntegralLattice

open DynkinType _root_.Matrix

variable {n : ℕ}

/-! ### Signed permutations of the coordinates -/

/-- A signed permutation acting on the coordinates of `ℚⁿ`, as a rational linear equivalence. -/
private noncomputable def signedPermLinearEquiv (w : WreathProduct ℤˣ (Fin n)) :
    (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) where
  toFun x := w • x
  invFun x := w⁻¹ • x
  map_add' x y := funext fun i ↦ by simp [smul_add]
  map_smul' c x := funext fun i ↦ by simp [Units.smul_def, zsmul_eq_mul, mul_left_comm]
  left_inv x := inv_smul_smul w x
  right_inv x := smul_inv_smul w x

@[simp]
private theorem signedPermLinearEquiv_apply (w : WreathProduct ℤˣ (Fin n)) (x : Fin n → ℚ) :
    signedPermLinearEquiv w x = w • x :=
  (rfl)

/-- A signed permutation sends `eᵢ` to `±e_{σ i}`, with the sign it attaches to `σ i`. -/
private theorem smul_single_one (w : WreathProduct ℤˣ (Fin n)) (i : Fin n) :
    w • (Pi.single i 1 : Fin n → ℚ) = Pi.single (w.right i) ((w.left (w.right i) : ℤ) : ℚ) := by
  funext k
  rw [WreathProduct.product_smul]
  by_cases hk : k = w.right i
  · subst hk
    simp [Units.smul_def]
  · have hk' : w.right⁻¹ k ≠ i := fun h ↦ hk (by rw [← h]; simp)
    rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk', smul_zero]

/-- Permuting the coordinates preserves the checkerboard lattice. -/
private theorem comp_perm_mem_checkerboardCarrier_iff (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℚ) : (fun k ↦ x (σ k)) ∈ checkerboardCarrier n ↔ x ∈ checkerboardCarrier n := by
  simp only [mem_checkerboardCarrier_iff, Equiv.sum_comp σ x]
  rw [σ.forall_congr_right (q := fun k ↦ ∃ z : ℤ, x k = z)]

/-- **Signed permutations preserve the checkerboard lattice `Dₙ`**: they keep a vector integral,
and they change its coordinate sum by an even integer. -/
theorem smul_mem_checkerboardCarrier_iff (w : WreathProduct ℤˣ (Fin n)) (x : Fin n → ℚ) :
    w • x ∈ checkerboardCarrier n ↔ x ∈ checkerboardCarrier n := by
  have h : w • x = signedEquiv w.left (Equiv.refl _) (fun k ↦ x (w.right⁻¹ k)) := by
    funext k
    simp [Units.smul_def, zsmul_eq_mul]
  rw [h, signedEquiv_mem_checkerboardCarrier_iff, comp_perm_mem_checkerboardCarrier_iff]

/-- **The stabilizer of the spinor class is the even-sign subgroup.** A signed permutation `w`
moves the spinor vector `s` by an element of `Dₙ` exactly when it changes an even number of
signs: `w • s - s` has a coordinate `-1` for each sign change and `0` elsewhere. -/
theorem smul_checkerboardSpinor_sub_checkerboardSpinor_mem_checkerboardCarrier_iff
    (w : WreathProduct ℤˣ (Fin n)) :
    w • checkerboardSpinor n - checkerboardSpinor n ∈ checkerboardCarrier n ↔
      w ∈ typeDWeylSubgroup n := by
  set c : Fin n → ℕ := fun k ↦ if w.left k = 1 then 0 else 1 with hc
  have hcoord (k : Fin n) :
      (w • checkerboardSpinor n - checkerboardSpinor n) k = ((-(c k : ℤ) : ℤ) : ℚ) := by
    rcases Int.units_eq_one_or (w.left k) with h | h
    · simp [hc, h, checkerboardSpinor_apply]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp [hc, h, hne, checkerboardSpinor_apply, Units.smul_def]
      norm_num
  have hprod : ∏ k, w.left k = (-1 : ℤˣ) ^ ∑ k, c k := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rcases Int.units_eq_one_or (w.left k) with h | h <;> simp [hc, h]
  rw [mem_checkerboardCarrier_iff_even_sum _ hcoord, mem_typeDWeylSubgroup_iff, hprod,
    neg_one_pow_eq_one_iff_even (by decide), Finset.sum_neg_distrib, even_neg, ← Nat.cast_sum,
    Int.even_natCast]

/-- **Even-sign permutations preserve `Dₙ⁺`**, in even rank: they preserve `Dₙ` and the spinor
class. -/
theorem smul_mem_checkerboardPlusCarrier_iff (hn : Even n) {w : WreathProduct ℤˣ (Fin n)}
    (hw : w ∈ typeDWeylSubgroup n) (x : Fin n → ℚ) :
    w • x ∈ (checkerboardPlusCarrier n).val ↔ x ∈ (checkerboardPlusCarrier n).val := by
  rw [mem_checkerboardPlusCarrier_iff_of_sub_mem n hn
      ((smul_checkerboardSpinor_sub_checkerboardSpinor_mem_checkerboardCarrier_iff w).mpr hw),
    mem_checkerboardPlusCarrier_iff n hn, checkerboardLattice_carrier,
    smul_mem_checkerboardCarrier_iff]
  have hsub : w • x - w • checkerboardSpinor n = w • (x - checkerboardSpinor n) := by
    funext k
    simp [smul_sub]
  rw [hsub, smul_mem_checkerboardCarrier_iff]

/-! ### The even-sign subgroup acts on `Dₙ⁺` -/

/-- The form of `Dₙ⁺` is the dot product. -/
private theorem checkerboardPlusLattice_form_apply (hn : 8 ∣ n) (x y : Fin n → ℚ) :
    (checkerboardPlusLattice n hn).form x y = x ⬝ᵥ y := by
  rw [checkerboardPlusLattice_form, checkerboardLattice_form_apply]
  rfl

/-- The signed permutation `w`, an element of the even-sign subgroup, as an isometry of `Dₙ⁺`. -/
private noncomputable def signedIsometry (hn : 8 ∣ n) (w : typeDWeylSubgroup n) :
    Isometry (checkerboardPlusLattice n hn) (checkerboardPlusLattice n hn) where
  toIsometryEquiv :=
    { toLinearEquiv := signedPermLinearEquiv w
      map_app' x y := by
        rw [checkerboardPlusLattice_form_apply, checkerboardPlusLattice_form_apply]
        exact WreathProduct.smul_dotProduct_smul _ x y }
  map_carrier := by
    have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide) hn)
    have hmem (v : typeDWeylSubgroup n) (x : Fin n → ℚ) :
        (v : WreathProduct ℤˣ (Fin n)) • x ∈ (checkerboardPlusLattice n hn).carrier ↔
          x ∈ (checkerboardPlusLattice n hn).carrier := by
      rw [checkerboardPlusLattice_carrier]
      exact smul_mem_checkerboardPlusCarrier_iff heven v.property x
    ext x
    refine ⟨?_, fun hx ↦ ⟨(w⁻¹ : typeDWeylSubgroup n) • x, (hmem w⁻¹ x).mpr hx, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hmem w y).mpr hy
    · change (w : WreathProduct ℤˣ (Fin n)) • ((w : WreathProduct ℤˣ (Fin n))⁻¹ • x) = x
      exact smul_inv_smul _ x

/-- **The even-sign subgroup acts on `Dₙ⁺` by isometries**: for `8 ∣ n`, a signed permutation of
the coordinates with an even number of sign changes preserves the dot product, `Dₙ` and the
spinor class, hence `Dₙ⁺`. -/
noncomputable def checkerboardPlusSignedIsometry (hn : 8 ∣ n) :
    typeDWeylSubgroup n →* Isometry (checkerboardPlusLattice n hn) (checkerboardPlusLattice n hn)
    where
  toFun := signedIsometry hn
  map_one' := Isometry.ext fun x ↦ by
    rw [Isometry.one_apply]
    exact one_smul (WreathProduct ℤˣ (Fin n)) x
  map_mul' w v := Isometry.ext fun x ↦ by
    rw [Isometry.mul_apply]
    exact mul_smul (w : WreathProduct ℤˣ (Fin n)) v x

/-- The isometry of `Dₙ⁺` attached to an even-sign permutation acts by that signed
permutation of the coordinates. -/
@[simp]
theorem checkerboardPlusSignedIsometry_apply (hn : 8 ∣ n) (w : typeDWeylSubgroup n)
    (x : Fin n → ℚ) :
    checkerboardPlusSignedIsometry hn w x = (w : WreathProduct ℤˣ (Fin n)) • x :=
  (rfl)

/-- Distinct even-sign permutations give distinct isometries of `Dₙ⁺`: the signed permutation is
read off the images of the standard basis vectors. -/
theorem checkerboardPlusSignedIsometry_injective (hn : 8 ∣ n) :
    Function.Injective (checkerboardPlusSignedIsometry hn) := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ Subtype.ext ?_
  have key (i : Fin n) : (w : WreathProduct ℤˣ (Fin n)).right i = i ∧
      (w : WreathProduct ℤˣ (Fin n)).left i = 1 := by
    have h := congrArg (fun e ↦ e (Pi.single i 1)) hw
    simp only [checkerboardPlusSignedIsometry_apply, Isometry.one_apply, smul_single_one] at h
    have hval := congrFun h ((w : WreathProduct ℤˣ (Fin n)).right i)
    rw [Pi.single_eq_same] at hval
    by_cases hr : (w : WreathProduct ℤˣ (Fin n)).right i = i
    · rw [hr, Pi.single_eq_same] at hval
      exact ⟨hr, Units.ext (Int.cast_injective (α := ℚ) (by simpa using hval))⟩
    · rw [Pi.single_eq_of_ne hr] at hval
      exact absurd hval (Int.cast_ne_zero.mpr (Units.ne_zero _))
  exact SemidirectProduct.ext (funext fun i ↦ (key i).2) (Equiv.ext fun i ↦ (key i).1)

/-! ### Every isometry of `Dₙ⁺` is a signed permutation beyond rank eight -/

/-- An integral vector of norm one is `±eₖ`. -/
private theorem exists_eq_single_of_dotProduct_self_eq_one {v : Fin n → ℚ}
    (hv : ∀ k, ∃ z : ℤ, v k = z) (h1 : v ⬝ᵥ v = 1) :
    ∃ (k : Fin n) (u : ℤˣ), v = Pi.single k ((u : ℤ) : ℚ) := by
  choose z hz using hv
  have hsum : ∑ l, z l ^ 2 = 1 := by
    have : ((∑ l, z l ^ 2 : ℤ) : ℚ) = 1 := by
      push_cast
      rw [← h1, dotProduct]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hz l, sq]
    exact_mod_cast this
  obtain ⟨k, hk | hk⟩ := sum_sq_eq_one_iff.mp hsum
  · refine ⟨k, 1, funext fun l ↦ ?_⟩
    rw [hz l, hk]
    by_cases hl : l = k <;> simp [hl]
  · refine ⟨k, -1, funext fun l ↦ ?_⟩
    rw [hz l, hk]
    by_cases hl : l = k <;> simp [hl]

section Surjective

variable (hn : 8 ∣ n) (hn8 : 8 < n) (e : Isometry (checkerboardPlusLattice n hn)
  (checkerboardPlusLattice n hn))

include hn8 in
/-- An isometry of `Dₙ⁺` maps `Dₙ` vectors of norm two into `Dₙ`, beyond rank eight. -/
private theorem apply_mem_checkerboardCarrier_of_dotProduct_self_eq_two {x : Fin n → ℚ}
    (hx : x ∈ checkerboardCarrier n) (h2 : x ⬝ᵥ x = 2) : e x ∈ checkerboardCarrier n := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide) hn)
  have hxL : e x ∈ (checkerboardPlusLattice n hn).carrier := by
    rw [e.apply_mem_carrier_iff, checkerboardPlusLattice_carrier,
      mem_checkerboardPlusCarrier_iff n heven, checkerboardLattice_carrier]
    exact Or.inl hx
  have hroot := mem_checkerboardLattice_carrier_of_mem_vectorsOfNorm_two n hn hn8
    (x := ⟨e x, hxL⟩) (by
      rw [mem_vectorsOfNorm, norm_apply, e.map_app, checkerboardPlusLattice_form_apply, h2])
  rwa [checkerboardLattice_carrier] at hroot

/-- For distinct `i` and `j`, the vectors `eᵢ + eⱼ` and `eᵢ - eⱼ` are roots of `Dₙ`. -/
private theorem single_add_single_mem_checkerboardCarrier {i j : Fin n} (hij : i ≠ j) (a : ℤˣ) :
    (Pi.single i 1 + ((a : ℤ) : ℚ) • Pi.single j 1 : Fin n → ℚ) ∈ checkerboardCarrier n ∧
      (Pi.single i 1 + ((a : ℤ) : ℚ) • Pi.single j 1 : Fin n → ℚ) ⬝ᵥ
        (Pi.single i 1 + ((a : ℤ) : ℚ) • Pi.single j 1) = 2 := by
  refine ⟨mem_checkerboardCarrier_of_even_sum (Pi.single i 1 + (a : ℤ) • Pi.single j 1)
    (fun k ↦ ?_) ?_, ?_⟩
  · by_cases hki : k = i
    · subst hki
      simp [Pi.single_eq_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [Pi.single_eq_of_ne hki]
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  · rcases Int.units_eq_one_or a with h | h <;> simp [Finset.sum_add_distrib, h]
  · rcases Int.units_eq_one_or a with h | h <;>
      simp [h, dotProduct_add, Pi.single_eq_of_ne hij,
        Pi.single_eq_of_ne hij.symm] <;> norm_num

include hn8 in
/-- The images under an isometry of `Dₙ⁺` of two standard basis vectors differ by an integral
vector, the image of the root `eᵢ - eⱼ`. -/
private theorem apply_single_sub_apply_single_integral (i j k : Fin n) :
    ∃ z : ℤ, e (Pi.single i 1) k - e (Pi.single j 1) k = z := by
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨0, by simp⟩
  obtain ⟨hmem, h2⟩ := single_add_single_mem_checkerboardCarrier hij (-1)
  have h := apply_mem_checkerboardCarrier_of_dotProduct_self_eq_two hn hn8 e hmem h2
  obtain ⟨z, hz⟩ := ((mem_checkerboardCarrier_iff _).mp h).1 k
  refine ⟨z, ?_⟩
  rw [← hz, map_add, map_smul]
  simp [sub_eq_add_neg]

include hn8 in
/-- Twice the image of a standard basis vector under an isometry of `Dₙ⁺` is integral, the sum of
the images of the roots `eᵢ + eⱼ` and `eᵢ - eⱼ`. -/
private theorem two_mul_apply_single_integral (i k : Fin n) :
    ∃ z : ℤ, 2 * e (Pi.single i 1) k = z := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨hmem, h2⟩ := single_add_single_mem_checkerboardCarrier hji.symm 1
  have h := apply_mem_checkerboardCarrier_of_dotProduct_self_eq_two hn hn8 e hmem h2
  obtain ⟨z, hk⟩ := ((mem_checkerboardCarrier_iff _).mp h).1 k
  obtain ⟨y, hy⟩ := apply_single_sub_apply_single_integral hn hn8 e i j k
  refine ⟨z + y, ?_⟩
  rw [map_add, map_smul] at hk
  simp only [Units.val_one, Int.cast_one, one_smul, Pi.add_apply] at hk
  push_cast
  linarith

/-- An isometry of `Dₙ⁺` preserves the dot product. -/
private theorem dotProduct_apply_apply (x y : Fin n → ℚ) : e x ⬝ᵥ e y = x ⬝ᵥ y := by
  rw [← checkerboardPlusLattice_form_apply hn, ← checkerboardPlusLattice_form_apply hn, e.map_app]

/-- The `k`-th coordinates of the images of the standard basis vectors have squares summing to
one: they are the coordinates of `e⁻¹ eₖ`. -/
private theorem sum_apply_single_sq (k : Fin n) :
    ∑ j, e (Pi.single j 1) k * e (Pi.single j 1) k = 1 := by
  have hcoord (j : Fin n) : e (Pi.single j 1) k = e.symm (Pi.single k 1) j := by
    have h := dotProduct_apply_apply hn e (Pi.single j 1) (e.symm (Pi.single k 1))
    rwa [e.apply_symm_apply, dotProduct_single_one, single_one_dotProduct] at h
  simp_rw [hcoord]
  have h := dotProduct_apply_apply hn e (e.symm (Pi.single k 1)) (e.symm (Pi.single k 1))
  rw [e.apply_symm_apply, single_one_dotProduct, Pi.single_eq_same] at h
  exact h.symm

include hn8 in
/-- **Beyond rank eight, an isometry of `Dₙ⁺` maps standard basis vectors to integral
vectors.** A non-integral coordinate `k` would be half-integral in every image `e eⱼ`, so that
`∑ⱼ (e eⱼ)ₖ² ≥ n / 4 > 1`. -/
private theorem apply_single_integral (i k : Fin n) : ∃ z : ℤ, e (Pi.single i 1) k = z := by
  obtain ⟨t, ht⟩ := two_mul_apply_single_integral hn hn8 e i k
  by_contra hnot
  have hodd : t % 2 = 1 := by
    by_contra h
    exact hnot ⟨t / 2, by
      rw [show t = 2 * (t / 2) by omega] at ht
      push_cast at ht
      linarith⟩
  have hquarter (j : Fin n) : 1 / 4 ≤ e (Pi.single j 1) k * e (Pi.single j 1) k := by
    obtain ⟨y, hy⟩ := apply_single_sub_apply_single_integral hn hn8 e j i k
    have hne : t + 2 * y ≠ 0 := by omega
    have hsq : (1 : ℤ) ≤ (t + 2 * y) * (t + 2 * y) := by
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    have hval : 2 * e (Pi.single j 1) k = ((t + 2 * y : ℤ) : ℚ) := by
      push_cast
      linarith
    have hsq' : (1 : ℚ) ≤ ((t + 2 * y : ℤ) : ℚ) * ((t + 2 * y : ℤ) : ℚ) := by exact_mod_cast hsq
    rw [← hval] at hsq'
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hquarter j
  rw [sum_apply_single_sq hn e k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have : (8 : ℚ) < n := by exact_mod_cast hn8
  linarith

include hn8 in
/-- **Beyond rank eight, every isometry of `Dₙ⁺` is an even-sign signed permutation.** -/
private theorem exists_eq_smul :
    ∃ w ∈ typeDWeylSubgroup n, ∀ x, e x = w • x := by
  have hnorm (i : Fin n) : e (Pi.single i 1) ⬝ᵥ e (Pi.single i 1) = 1 := by
    rw [dotProduct_apply_apply hn e, single_one_dotProduct, Pi.single_eq_same]
  choose σ u hσ using fun i ↦
    exists_eq_single_of_dotProduct_self_eq_one (apply_single_integral hn hn8 e i) (hnorm i)
  have hinj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    have h := dotProduct_apply_apply hn e (Pi.single i 1) (Pi.single j 1)
    rw [hσ i, hσ j, hij, single_dotProduct, Pi.single_eq_same, single_one_dotProduct,
      Pi.single_eq_of_ne hne] at h
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _))
      (Int.cast_ne_zero.mpr (Units.ne_zero _)) h
  let τ := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
  let w : WreathProduct ℤˣ (Fin n) := ⟨fun k ↦ u (τ.symm k), τ⟩
  have hw (x : Fin n → ℚ) : e x = w • x := by
    have hlin : (e : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)).toLinearMap =
        (signedPermLinearEquiv w).toLinearMap := (Pi.basisFun ℚ (Fin n)).ext fun i ↦ by
      have hτ : τ.symm (σ i) = i := τ.symm_apply_apply i
      simp only [Pi.basisFun_apply, LinearEquiv.coe_toLinearMap, Isometry.coe_toLinearEquiv,
        signedPermLinearEquiv_apply, smul_single_one, hσ]
      simp [w, τ, hτ]
    exact LinearMap.congr_fun hlin x
  refine ⟨w, ?_, hw⟩
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide) hn)
  have hs : e (checkerboardSpinor n) ∈ (checkerboardPlusLattice n hn).carrier := by
    rw [e.apply_mem_carrier_iff, checkerboardPlusLattice_carrier,
      mem_checkerboardPlusCarrier_iff n heven, sub_self]
    exact Or.inr (zero_mem _)
  rw [checkerboardPlusLattice_carrier, mem_checkerboardPlusCarrier_iff n heven,
    checkerboardLattice_carrier, hw, smul_mem_checkerboardCarrier_iff] at hs
  have : NeZero n := ⟨by omega⟩
  exact (smul_checkerboardSpinor_sub_checkerboardSpinor_mem_checkerboardCarrier_iff w).mp
    (hs.resolve_left (checkerboardSpinor_notMem_checkerboardCarrier n))

end Surjective

/-- **Beyond rank eight, every isometry of `Dₙ⁺` is an even-sign permutation.** Its roots lie in
`Dₙ`, which forces it to permute the lines of the coordinate axes, and it must fix the spinor
class. -/
theorem checkerboardPlusSignedIsometry_surjective (hn : 8 ∣ n) (hn8 : 8 < n) :
    Function.Surjective (checkerboardPlusSignedIsometry hn) := fun e ↦ by
  obtain ⟨w, hw, he⟩ := exists_eq_smul hn hn8 e
  exact ⟨⟨w, hw⟩, Isometry.ext fun x ↦ (he x).symm⟩

/-- **The isometry group of `Dₙ⁺` is `W(Dₙ)` beyond rank eight.** For `8 ∣ n` with `n > 8`, the
isometries of `Dₙ⁺` are exactly the signed permutations of the coordinates with an even number
of sign changes. -/
noncomputable def checkerboardPlusIsometryEquiv (hn : 8 ∣ n) (hn8 : 8 < n) :
    typeDWeylSubgroup n ≃* Isometry (checkerboardPlusLattice n hn) (checkerboardPlusLattice n hn) :=
  MulEquiv.ofBijective (checkerboardPlusSignedIsometry hn)
    ⟨checkerboardPlusSignedIsometry_injective hn, checkerboardPlusSignedIsometry_surjective hn hn8⟩

/-- The isometry of `Dₙ⁺` attached to an even-sign permutation acts by that signed
permutation of the coordinates. -/
@[simp]
theorem checkerboardPlusIsometryEquiv_apply (hn : 8 ∣ n) (hn8 : 8 < n) (w : typeDWeylSubgroup n)
    (x : Fin n → ℚ) :
    checkerboardPlusIsometryEquiv hn hn8 w x = (w : WreathProduct ℤˣ (Fin n)) • x :=
  (rfl)

/-- **The order of the isometry group of `Dₙ⁺`.** For `8 ∣ n` with `n > 8`,
`|O(Dₙ⁺)| = 2ⁿ⁻¹ · n!`. -/
theorem natCard_isometry_checkerboardPlusLattice (hn : 8 ∣ n) (hn8 : 8 < n) :
    Nat.card (Isometry (checkerboardPlusLattice n hn) (checkerboardPlusLattice n hn)) =
      2 ^ (n - 1) * n.factorial := by
  rw [← Nat.card_congr (checkerboardPlusIsometryEquiv hn hn8).toEquiv,
    card_typeDWeylSubgroup (by omega)]

/-- **The order of the isometry group of `D₁₆⁺`** is `2¹⁵ · 16! = 685597979049984000`. -/
theorem natCard_isometry_checkerboardPlusLattice_sixteen :
    Nat.card (Isometry (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2))
      (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2))) = 2 ^ 15 * Nat.factorial 16 :=
  natCard_isometry_checkerboardPlusLattice _ (by norm_num)

end TauCeti.IntegralLattice
