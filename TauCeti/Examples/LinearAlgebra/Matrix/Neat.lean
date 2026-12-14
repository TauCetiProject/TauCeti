/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Neat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Neat.InnerAut
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Neat.TwoPrimes
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Tactic.NormNum.Prime

/-!
# Examples of neat and non-neat complex matrices

Neatness of a rational matrix is tested on its complex eigenvalues. This file computes three
standard examples in `GL₂(ℂ)`, and tests the criterion that congruences at two primes force
neatness:

* `TauCeti.isNeat_toLin_diagGL_two_inv_two`: `diag(2, 1/2)` is neat, since its eigenvalues
  generate the infinite cyclic group `2 ^ ℤ`.
* `TauCeti.not_isNeat_toLin_orderThree`: the element `(0, -1; 1, -1)` of order three of `SL₂(ℤ)`
  is not neat, as no nontrivial element of finite order is.
* `TauCeti.not_isNeat_toLin_twoMulOrderSix` and `TauCeti.not_isOfFinOrder_twoMulOrderSix`: the
  matrix `2 • (0, -1; 1, 1) = (0, -2; 2, 2)` has determinant `4`, hence infinite order, yet it
  is not neat. Its eigenvalues are `2ω` and `2ω⁻¹` for a primitive sixth root of unity `ω`, and
  their quotient `ω²` is a primitive cube root of unity. So neatness is strictly stronger than
  generating a torsion-free cyclic group.
* `TauCeti.isNeat_toLin_map_of_mem_upperUnitriangularCongruenceSubgroup_two_three`: an element of
  `GLₙ(ℤ)` that is upper unitriangular modulo `2` and modulo `3` is neat.
* `TauCeti.exists_mem_upperUnitriangularCongruenceSubgroup_three_not_isNeat`: one prime does not
  suffice, since `(1, 1; -3, -2)` is upper unitriangular modulo `3` and has order three.

For `PGL₂` neatness is measured in the adjoint representation, conjugation on `M₂(ℂ)`. The level
`K(5)K(13)`, principal at `5` and `13` and maximal elsewhere, meets `PGL₂(ℚ)` in the classes of
integral matrices that are scalar modulo `5` and modulo `13`:

* `TauCeti.isNeat_ofLinearEquiv_innerAut_map_of_map_eq_one_five_thirteen`: every element of
  `PGLₙ(ℤ)` that is trivial modulo `5` and modulo `13` acts neatly on `Mₙ(ℂ)` by conjugation.
* `TauCeti.isNeat_ofLinearEquiv_innerAut_map_mk_fiveThirteen` and
  `TauCeti.not_isNeat_toLin_map_fiveThirteen`: the matrix `γ = (57, 455; 455, 3632)` of
  determinant `-1` is `≡ 57 · 1` modulo `65`, so its class in `PGL₂(ℤ)` acts neatly by
  conjugation, although `γ` itself is not neat in `GL₂(ℂ)`: the product of its two eigenvalues
  is `det γ = -1`. Neatness in `PGL₂` therefore allows elements of negative determinant, which
  reverse the orientation of the upper half-plane.
* `TauCeti.map_mk_eq_one_two_and_not_isNeat_ofLinearEquiv_innerAut_diag_one_neg_one`: one prime
  does not suffice for `PGL₂` either, since `diag(1, -1)` is trivial modulo `2` and conjugation by
  it has eigenvalue `-1`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §3, p. 34.
* P. Allen et al., *Potential automorphy over CM fields*, Ann. of Math. 197 (2023), §6.5.1,
  Lemma 6.5.2.
* J. Newton and J. A. Thorne, *Torsion Galois representations over CM fields and Hecke algebras
  in the derived category*, Forum Math. Sigma 4 (2016), §3.1, p. 41, for the remark that neat
  arithmetic groups preserve orientation, which the example of `γ` qualifies.
-/

public section

namespace TauCeti

open LinearMap.GeneralLinearGroup Matrix.GeneralLinearGroup

/-- The diagonal matrix `diag(2, 1/2)`, the image in `GL₂(ℂ)` of an element of `SL₂(ℚ)`, is
neat: its eigenvalues `2` and `1/2` generate the infinite cyclic group `2 ^ ℤ`. -/
theorem isNeat_toLin_diagGL_two_inv_two :
    IsNeat (toLin (diagGL
      ![Units.mk0 (2 : ℂ) two_ne_zero, (Units.mk0 (2 : ℂ) two_ne_zero)⁻¹])) := by
  set u := Units.mk0 (2 : ℂ) two_ne_zero
  refine isNeat_iff.mpr fun z hz hfin ↦ ?_
  rw [eigenvalueSubgroup_toLin_diagGL] at hz
  have hle : Subgroup.closure (Set.range ![u, u⁻¹]) ≤ Subgroup.zpowers u := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Subgroup.mem_zpowers u
    · exact inv_mem (Subgroup.mem_zpowers u)
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hle hz)
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hnorm : ‖((u ^ k : ℂˣ) : ℂ)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one])
      hm.ne'
  have hk : k = 0 := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_mk0, Complex.norm_two] at hnorm
    exact (zpow_eq_one_iff_right₀ zero_le_two (by norm_num)).mp hnorm
  rw [hk, zpow_zero]

/-- The element `(0, -1; 1, -1)` of order three of `SL₂(ℤ)`, viewed in `GL₂(ℂ)`, is not neat:
a neat element of finite order is trivial. -/
theorem not_isNeat_toLin_orderThree :
    ¬ IsNeat (toLin (mkOfDetNeZero !![(0 : ℂ), -1; 1, -1] (by simp [Matrix.det_fin_two]))) := by
  set g := mkOfDetNeZero !![(0 : ℂ), -1; 1, -1] (by simp [Matrix.det_fin_two])
  have hg3 : g ^ 3 = 1 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, val_mkOfDetNeZero, Units.val_one]
    simp [pow_succ, Matrix.one_fin_two]
  have hg1 : g ≠ 1 := by
    intro h
    simpa [g] using congr(($h : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
  intro hneat
  have hfin : IsOfFinOrder (toLin g) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, by rw [← map_pow, hg3, map_one]⟩
  exact hg1 (toLin.injective ((hneat.eq_one_of_isOfFinOrder hfin).trans (map_one toLin).symm))

/-- If `r` is a root of `X² - X + 1`, then `2r` is an eigenvalue of `(0, -2; 2, 2)`, with
eigenvector `(1, -r)`. -/
private theorem hasEigenvalue_twoMulOrderSix {r : ℂ} (hr : r ^ 2 - r + 1 = 0)
    (h4 : Matrix.det !![(0 : ℂ), -2; 2, 2] ≠ 0) :
    Module.End.HasEigenvalue
      (toLin (mkOfDetNeZero !![(0 : ℂ), -2; 2, 2] h4) : Module.End ℂ (Fin 2 → ℂ)) (2 * r) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, -r])
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ by simpa using congr_fun h 0⟩
  ext i
  fin_cases i
  · simp [val_mkOfDetNeZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [val_mkOfDetNeZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination 2 * hr

/-- The matrix `2 • (0, -1; 1, 1) = (0, -2; 2, 2)` in `GL₂(ℂ)` is not neat: its eigenvalues are
`2ω` and `2(1 - ω)` for a root `ω` of `X² - X + 1`, and their quotient is a nontrivial cube root
of unity. -/
theorem not_isNeat_toLin_twoMulOrderSix :
    ¬ IsNeat (toLin (mkOfDetNeZero !![(0 : ℂ), -2; 2, 2] (by norm_num [Matrix.det_fin_two]))) := by
  intro hneat
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (-3 : ℂ)
  set ω : ℂ := (1 + s) / 2
  have hω : ω ^ 2 - ω + 1 = 0 := by linear_combination (-1 / 4 : ℂ) * hs
  have hω' : (1 - ω) ^ 2 - (1 - ω) + 1 = 0 := by linear_combination hω
  have h0 : 2 * ω ≠ 0 := by
    refine mul_ne_zero two_ne_zero fun h ↦ ?_
    simp [h] at hω
  have h1 : 2 * (1 - ω) ≠ 0 := by
    refine mul_ne_zero two_ne_zero fun h ↦ ?_
    simp [h] at hω'
  set u₁ := Units.mk0 (2 * ω) h0
  set u₂ := Units.mk0 (2 * (1 - ω)) h1
  have hcube : u₁ ^ 3 = u₂ ^ 3 := by
    refine Units.ext ?_
    simp only [Units.val_pow_eq_pow_val, u₁, u₂, Units.val_mk0]
    linear_combination 8 * (2 * ω - 1) * hω
  have hne : u₁ ≠ u₂ := by
    intro h
    have h2 : 2 * ω = 2 * (1 - ω) := by simpa [u₁, u₂] using congr(($h : ℂ))
    have h' : ω = 1 / 2 := by linear_combination h2 / 4
    rw [h'] at hω
    norm_num at hω
  refine hne (mul_inv_eq_one.mp (isNeat_iff.mp hneat _ ?_ ?_))
  · exact mul_mem (mem_eigenvalueSubgroup_of_hasEigenvalue (hasEigenvalue_twoMulOrderSix hω _))
      (inv_mem (mem_eigenvalueSubgroup_of_hasEigenvalue (hasEigenvalue_twoMulOrderSix hω' _)))
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, by rw [mul_pow, inv_pow, hcube,
      mul_inv_cancel]⟩

/-- The matrix `(0, -2; 2, 2)` has determinant `4`, so it has infinite order in `GL₂(ℂ)`. -/
theorem not_isOfFinOrder_twoMulOrderSix :
    ¬ IsOfFinOrder (mkOfDetNeZero !![(0 : ℂ), -2; 2, 2] (by norm_num [Matrix.det_fin_two])) := by
  intro hfin
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (det.isOfFinOrder hfin)
  have hdet : ((det (mkOfDetNeZero !![(0 : ℂ), -2; 2, 2]
      (by norm_num [Matrix.det_fin_two])) : ℂˣ) : ℂ) = 4 := by
    rw [val_det_apply, val_mkOfDetNeZero, Matrix.det_fin_two]
    norm_num
  have hnorm := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one] : (_ : ℂ) ^ m = 1) hm.ne'
  rw [hdet] at hnorm
  norm_num at hnorm

/-- An element of `GLₙ(ℤ)` that is upper unitriangular modulo `2` and modulo `3`, that is, an
integral point of the product of the pro-`2` and pro-`3` Iwahori subgroups, is neat in `GLₙ(ℂ)`. -/
theorem isNeat_toLin_map_of_mem_upperUnitriangularCongruenceSubgroup_two_three {n : Type*}
    [Fintype n] [LinearOrder n] {g : GL n ℤ}
    (h2 : g ∈ upperUnitriangularCongruenceSubgroup n (Ideal.span {2}))
    (h3 : g ∈ upperUnitriangularCongruenceSubgroup n (Ideal.span {3})) :
    IsNeat (toLin (map (algebraMap ℤ ℂ) g)) := by
  have : CharP (ℤ ⧸ Ideal.span {(2 : ℤ)}) 2 := ringChar.of_eq (Int.ringChar_idealQuot 2)
  have : CharP (ℤ ⧸ Ideal.span {(3 : ℤ)}) 3 := ringChar.of_eq (Int.ringChar_idealQuot 3)
  exact isNeat_toLin_map_of_mem_upperUnitriangularCongruenceSubgroup (q := 2) (q' := 3)
    (by norm_num) h2 h3

/-- A congruence at a single prime does not force neatness: the matrix `(1, 1; -3, -2)` of
`SL₂(ℤ)` is upper unitriangular modulo `3`, but it has order three, so it is not neat in
`GL₂(ℂ)`. -/
theorem exists_mem_upperUnitriangularCongruenceSubgroup_three_not_isNeat :
    ∃ g ∈ upperUnitriangularCongruenceSubgroup (Fin 2) (Ideal.span {(3 : ℤ)}),
      ¬ IsNeat (toLin (map (algebraMap ℤ ℂ) g)) := by
  let g : GL (Fin 2) ℤ :=
    Matrix.SpecialLinearGroup.toGL ⟨!![1, 1; -3, -2], by simp [Matrix.det_fin_two]⟩
  have hcoe : (g : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; -3, -2] :=
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix _
  refine ⟨g, ?_, fun hneat ↦ ?_⟩
  · rw [mem_upperUnitriangularCongruenceSubgroup_iff, hcoe]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> simp
  have hg3 : g ^ 3 = 1 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, hcoe, Units.val_one]
    simp [pow_succ, Matrix.one_fin_two]
  have hfin : IsOfFinOrder (toLin (map (algebraMap ℤ ℂ) g)) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, by simp [← map_pow, hg3]⟩
  -- A neat element of finite order is trivial, but the upper right entry of `g` is `1`.
  have h1 := congr(((toLin.symm $(hneat.eq_one_of_isOfFinOrder hfin) : GL (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ) 0 1)
  simp [hcoe, Matrix.GeneralLinearGroup.map_apply] at h1

section ProjGenLinGroup

/-- Every element of `PGLₙ(ℤ)` that is trivial modulo `5` and modulo `13`, that is, every
rational point of the level `K(5)K(13)` of `PGLₙ`, acts neatly on `Mₙ(ℂ)` by conjugation. -/
theorem isNeat_ofLinearEquiv_innerAut_map_of_map_eq_one_five_thirteen {n : Type*} [Fintype n]
    [DecidableEq n] {γ : Matrix.ProjGenLinGroup n ℤ}
    (h5 : Matrix.ProjGenLinGroup.map (Int.castRingHom (ZMod 5)) γ = 1)
    (h13 : Matrix.ProjGenLinGroup.map (Int.castRingHom (ZMod 13)) γ = 1) :
    IsNeat (ofLinearEquiv (Matrix.ProjGenLinGroup.innerAut
      (Matrix.ProjGenLinGroup.map (algebraMap ℤ ℂ) γ)).toLinearEquiv) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact isNeat_ofLinearEquiv_innerAut_map_of_pow_eq_one (q := 5) (q' := 13) (a := 0) (a' := 0)
    (by norm_num) (by rw [pow_zero, pow_one, h5]) (by rw [pow_zero, pow_one, h13])

/-- The class of `γ = (57, 455; 455, 3632)`, a matrix of determinant `-1` congruent to `57 · 1`
modulo `65`, acts neatly on `M₂(ℂ)` by conjugation. -/
theorem isNeat_ofLinearEquiv_innerAut_map_mk_fiveThirteen {γ : GL (Fin 2) ℤ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![57, 455; 455, 3632]) :
    IsNeat (ofLinearEquiv (Matrix.ProjGenLinGroup.innerAut (Matrix.ProjGenLinGroup.map
      (algebraMap ℤ ℂ) (Matrix.ProjGenLinGroup.mk γ))).toLinearEquiv) := by
  refine isNeat_ofLinearEquiv_innerAut_map_of_map_eq_one_five_thirteen
    (Matrix.ProjGenLinGroup.map_mk_eq_one_of_map_eq_scalar _ (c := 2) ?_)
    (Matrix.ProjGenLinGroup.map_mk_eq_one_of_map_eq_scalar _ (c := 5) ?_) <;>
  · rw [hγ]
    decide

/-- An automorphism of a complex vector space whose eigenvalue subgroup contains `-1`, a
nontrivial element of finite order, is not neat. -/
private theorem not_isNeat_of_neg_one_mem_eigenvalueSubgroup {V : Type*} [AddCommGroup V]
    [Module ℂ V] {g : LinearMap.GeneralLinearGroup ℂ V} (h : -1 ∈ eigenvalueSubgroup g) :
    ¬ IsNeat g := fun hneat ↦
  absurd (congrArg Units.val (isNeat_iff.mp hneat (-1) h
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by simp⟩))) (by norm_num)

/-- If `r` is a root of `X² - 3689 X - 1`, then `r` is an eigenvalue of `(57, 455; 455, 3632)`,
with eigenvector `(455, r - 57)`. -/
private theorem hasEigenvalue_fiveThirteen {γ : GL (Fin 2) ℤ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![57, 455; 455, 3632]) {r : ℂ}
    (hr : r ^ 2 - 3689 * r - 1 = 0) :
    Module.End.HasEigenvalue (toLin (map (algebraMap ℤ ℂ) γ) : Module.End ℂ (Fin 2 → ℂ)) r := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![455, r - 57])
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ by simpa using congr_fun h 0⟩
  ext i
  fin_cases i
  · simp [hγ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [hγ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination -hr

/-- The matrix `γ = (57, 455; 455, 3632)` is not neat in `GL₂(ℂ)`: its eigenvalues are the two
roots of `X² - 3689 X - 1`, whose product `-1` has order two. Compare
`TauCeti.isNeat_ofLinearEquiv_innerAut_map_mk_fiveThirteen`. -/
theorem not_isNeat_toLin_map_fiveThirteen {γ : GL (Fin 2) ℤ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![57, 455; 455, 3632]) :
    ¬ IsNeat (toLin (map (algebraMap ℤ ℂ) γ)) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare ((3689 : ℂ) ^ 2 + 4)
  set r : ℂ := (3689 + s) / 2
  have hr : r ^ 2 - 3689 * r - 1 = 0 := by linear_combination (-1 / 4 : ℂ) * hs
  have hr' : (3689 - r) ^ 2 - 3689 * (3689 - r) - 1 = 0 := by linear_combination hr
  have hprod : r * (3689 - r) = -1 := by linear_combination -hr
  have h0 : r ≠ 0 := left_ne_zero_of_mul (hprod ▸ neg_ne_zero.mpr one_ne_zero)
  have h1 : 3689 - r ≠ 0 := right_ne_zero_of_mul (hprod ▸ neg_ne_zero.mpr one_ne_zero)
  -- The product of the two eigenvalues is `-1`, a nontrivial element of finite order.
  have hmem : Units.mk0 r h0 * Units.mk0 (3689 - r) h1 ∈ eigenvalueSubgroup
      (toLin (map (algebraMap ℤ ℂ) γ)) :=
    mul_mem (mem_eigenvalueSubgroup_of_hasEigenvalue (hasEigenvalue_fiveThirteen hγ hr))
      (mem_eigenvalueSubgroup_of_hasEigenvalue (hasEigenvalue_fiveThirteen hγ hr'))
  have hneg : Units.mk0 r h0 * Units.mk0 (3689 - r) h1 = -1 := Units.ext (by simp [hprod])
  rw [hneg] at hmem
  exact not_isNeat_of_neg_one_mem_eigenvalueSubgroup hmem

/-- A congruence at a single prime does not force neatness in `PGL₂`: `g = diag(1, -1)` is the
identity modulo `2`, but conjugation by it multiplies the matrix unit `E₀₁` by `-1`, so it is not
neat on `M₂(ℂ)`. -/
theorem map_mk_eq_one_two_and_not_isNeat_ofLinearEquiv_innerAut_diag_one_neg_one {g : GL (Fin 2) ℤ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, -1]) :
    Matrix.ProjGenLinGroup.map (Int.castRingHom (ZMod 2)) (Matrix.ProjGenLinGroup.mk g) = 1 ∧
      ¬ IsNeat (ofLinearEquiv (Matrix.ProjGenLinGroup.innerAut (Matrix.ProjGenLinGroup.map
        (algebraMap ℤ ℂ) (Matrix.ProjGenLinGroup.mk g))).toLinearEquiv) := by
  refine ⟨Matrix.ProjGenLinGroup.map_mk_eq_one_of_map_eq_scalar _ (c := 1) (by rw [hg]; decide),
    ?_⟩
  have hginv : ((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, -1] := by
    rw [inv_eq_of_mul_eq_one_right (a := g) (b := g)
      (Units.ext (by simp [hg, Matrix.one_fin_two])), hg]
  have hE : Module.End.HasEigenvalue (ofLinearEquiv (Matrix.ProjGenLinGroup.innerAut
      (Matrix.ProjGenLinGroup.map (algebraMap ℤ ℂ) (Matrix.ProjGenLinGroup.mk g))).toLinearEquiv :
        Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (-1) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := Matrix.single 0 1 1)
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ by simpa using congr_fun₂ h 0 1⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.ProjGenLinGroup.map_mk, ← map_inv, hg, hginv, Matrix.mul_apply,
        Fin.sum_univ_two]
  exact not_isNeat_of_neg_one_mem_eigenvalueSubgroup
    (mem_eigenvalueSubgroup_of_hasEigenvalue (by simpa using hE))

end ProjGenLinGroup

end TauCeti
