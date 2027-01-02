/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Step
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DoubleCoset
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.InvariantFactor
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Basic
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.Localization.IntegerMultiple

/-!
# The Cartan decomposition of `GLₙ` over a discretely valued field

Let `R` be a discrete valuation ring with fraction field `K`, `ϖ` a uniformizer of `R`, and `π` its
image in `Kˣ`. The **Cartan decomposition** says that every `g ∈ GLₙ(K)` lies in exactly one
double coset

```text
GLₙ(R) · diag(π^{a₀}, …, π^{aₙ₋₁}) · GLₙ(R),    a₀ ≤ a₁ ≤ ⋯ ≤ aₙ₋₁,
```

of the integral points `GLₙ(R)`, embedded in `GLₙ(K)` by `Matrix.GeneralLinearGroup.map`. For
`K = ℚ_p` and `R = ℤ_p` this is the decomposition `GLₙ(ℚ_p) = ⊔ GLₙ(ℤ_p) p^a GLₙ(ℤ_p)` over the
dominant exponents `a`.

Existence clears denominators (`TauCeti.IsLocalization.exists_matrix_map_eq_smul`) and takes a
Smith normal form over `R` (`Matrix.exists_smith_normal_form_of_preValuationRing`).
Uniqueness is the uniqueness of that Smith normal form (`Matrix.eq_of_mul_mul_eq_diagonal_pow`),
which reads the exponents off the valuations of minors.

## Main results

* `TauCeti.exists_monotone_mem_doubleCoset_diagGL_zpow`: every `g ∈ GLₙ(K)` lies in the double
  coset of `diag(π^{a₀}, …, π^{aₙ₋₁})` for some monotone `a`.
* `TauCeti.exists_mem_doubleCoset_diagGL_prod_pow_mul_center`: modulo the centre, `GLₙ(K)` is
  covered by the double cosets of products of powers of `diag(π, …, π, 1, …, 1)`.
* `TauCeti.eq_of_monotone_of_mem_doubleCoset_diagGL_zpow`: the monotone exponent vector is unique.
* `TauCeti.existsUnique_monotone_mem_doubleCoset_diagGL_zpow`: the two together.
* `TauCeti.exists_conj_diagGL_mem_conjAct`: for `g ∈ GLₙ(K)`, a single `k ∈ GLₙ(R)` conjugates
  every diagonal matrix with unit entries into `g GLₙ(R) g⁻¹`, since writing `g = k d k'` with `d`
  diagonal, those matrices commute with `d`.

The exponents in an integral matrix expressed as a diagonal of uniformizer powers up to
integral changes of basis are nonnegative.

## References

* I. G. Macdonald, *Spherical Functions on a Group of p-adic Type*, Ramanujan Institute (1971),
  Chapter II, §2.6.
* N. Jacobson, *Basic Algebra I*, second edition, W. H. Freeman, 1985, §3.9, for the invariant
  factors.
-/

public section

open Matrix DoubleCoset

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} {π : Kˣ} {n : ℕ}

/-- **Existence in the Cartan decomposition of `GLₙ(K)`.** Every `g ∈ GLₙ(K)` lies in the `GLₙ(R)`
double coset of `diag(π^{a₀}, …, π^{aₙ₋₁})` for some monotone `a`. Here `π` is the image of a
uniformizer of the discrete valuation ring `R` in its fraction field `K`. -/
theorem exists_monotone_mem_doubleCoset_diagGL_zpow (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (g : GL (Fin n) K) :
    ∃ a : Fin n → ℤ, Monotone a ∧ g ∈ doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π ^ a i)
      (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range
      (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range := by
  have := hϖ.isLocalizationAway_fractionRing (K := K)
  obtain ⟨⟨_, m, rfl⟩, A, hA⟩ :=
    IsLocalization.exists_matrix_map_eq_smul (Submonoid.powers ϖ) (g : Matrix (Fin n) (Fin n) K)
  rw [← algebraMap_smul K, map_pow] at hA
  obtain ⟨L, Q, s, hL, hQ, hs, hLAQ⟩ := exists_smith_normal_form_of_preValuationRing A
  set L' : GL (Fin n) R := GeneralLinearGroup.mk'' L hL
  set Q' : GL (Fin n) R := GeneralLinearGroup.mk'' Q hQ
  have hA' : (↑L'⁻¹ : Matrix (Fin n) (Fin n) R) * diagonal s * (↑Q'⁻¹ : Matrix (Fin n) (Fin n) R) =
      A :=
    (GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq L' Q').2 <| by
      rw [GeneralLinearGroup.val_mk'', GeneralLinearGroup.val_mk'', hLAQ]
  -- the diagonal entries are nonzero, since `A` is nonsingular
  have hdetA : A.det ≠ 0 := fun h0 ↦ by
    have hπ0 : algebraMap R K ϖ ≠ 0 := hπ ▸ π.ne_zero
    have h := congrArg (algebraMap R K) h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, det_smul, map_zero] at h
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hπ0))
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero h
  have hs0 (i : Fin n) : s i ≠ 0 := by
    have h := congrArg det hLAQ
    rw [det_diagonal, det_mul, det_mul] at h
    exact Finset.prod_ne_zero_iff.mp (h ▸ mul_ne_zero (mul_ne_zero hL.ne_zero hdetA) hQ.ne_zero)
      i (Finset.mem_univ i)
  choose e u hsu using fun i ↦ IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hs0 i) hϖ
  have he : Monotone e := fun i j hij ↦ by
    have h := hs hij
    rw [hsu, hsu, Units.mul_left_dvd, Units.dvd_mul_left] at h
    exact (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp h
  refine ⟨fun i ↦ (e i : ℤ) + -(m : ℤ), fun i j hij ↦ by have := he hij; dsimp only; omega,
    mem_doubleCoset.mpr ⟨_, ⟨L'⁻¹ * GeneralLinearGroup.diagonal u, rfl⟩, _,
      ⟨Q'⁻¹, rfl⟩, ?_⟩⟩
  -- `π^m g = L⁻¹ diag(u) diag(π^e) Q⁻¹`, so `g = L⁻¹ diag(u) diag(π^{e - m}) Q⁻¹`
  have hmat : GeneralLinearGroup.scalar (Fin n) (π ^ (m : ℤ)) * g =
      GeneralLinearGroup.map (algebraMap R K) (L'⁻¹ * GeneralLinearGroup.diagonal u) *
        GeneralLinearGroup.diagonal (fun i ↦ π ^ (e i : ℤ)) *
          GeneralLinearGroup.map (algebraMap R K) Q'⁻¹ := by
    refine Units.ext ?_
    simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, ← smul_eq_diagonal_mul]
    rw [zpow_natCast π m, Units.val_pow_eq_pow_val, ← hπ, ← hA, ← hA']
    simp only [Units.val_mul, coe_diagGL_zpow_natCast hπ, GeneralLinearGroup.val_map_apply,
      GeneralLinearGroup.coe_diagonal_apply, ← RingHom.mapMatrix_apply, ← map_mul]
    rw [show s = fun i ↦ (u i : R) * ϖ ^ e i from funext hsu, ← diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
  -- `g = π^{-m} (π^m g)`, and the scalar `π^{-m}` is central
  have hg : g = GeneralLinearGroup.scalar (Fin n) (π ^ (-(m : ℤ))) *
      (GeneralLinearGroup.scalar (Fin n) (π ^ (m : ℤ)) * g) := by
    simp [← mul_assoc]
  rw [hg, hmat, diagGL_zpow_add_const]
  simp only [mul_assoc, GeneralLinearGroup.scalar_commute]

/-- **The Cartan decomposition modulo the centre.** For a numbering `e` of the indices by
`0, …, n`, let `t_j`, for `j < n`, be the diagonal matrix with the entry `π` in the rows numbered
`0, …, j` and the entry `1` in the other rows, given by `TauCeti.stepTorus π j.succ`. Every
`g ∈ GL_m(K)` is the product of an element of the `GL_m(R)` double coset of `∏ t_j ^ c_j`, for some
natural numbers `c_j`, and a central element. -/
theorem exists_mem_doubleCoset_diagGL_prod_pow_mul_center {m : Type*} [Fintype m] [DecidableEq m]
    (e : m ≃ Fin (n + 1)) (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (g : GL m K) :
    ∃ c : Fin n → ℕ, ∃ z ∈ Subgroup.center (GL m K), ∃ x ∈ doubleCoset
      (GeneralLinearGroup.diagonal fun i ↦ (∏ j, stepTorus π j.succ ^ c j) (e i))
      (GeneralLinearGroup.map (n := m) (algebraMap R K)).range
      (GeneralLinearGroup.map (n := m) (algebraMap R K)).range, g = x * z := by
  let e' : m ≃ Fin (n + 1) := e.trans Fin.revPerm
  obtain ⟨a, ha, hg⟩ := exists_monotone_mem_doubleCoset_diagGL_zpow hϖ hπ
    (GeneralLinearGroup.reindex K e' g)
  have hg' := GeneralLinearGroup.reindex_mem_doubleCoset_diagonal e'.symm _ hg
  rw [← GeneralLinearGroup.symm_reindex, MulEquiv.symm_apply_apply] at hg'
  let b : Fin (n + 1) → ℤ := fun k ↦ a k.rev
  have hb (j : Fin n) : 0 ≤ b j.castSucc - b j.succ :=
    sub_nonneg.2 (ha (Fin.rev_le_rev.2 (Fin.castSucc_le_succ j)))
  let c : Fin n → ℕ := fun j ↦ (b j.castSucc - b j.succ).toNat
  have hz : GeneralLinearGroup.scalar m (π ^ b (Fin.last n)) ∈ Subgroup.center (GL m K) :=
    GeneralLinearGroup.center_eq_range_scalar.ge ⟨_, rfl⟩
  -- The differences of consecutive values of `b` from `k` onwards add up to `b k - b n`.
  have hsum (k : Fin (n + 1)) :
      ∑ j : Fin n, (if k ≤ j.castSucc then b j.castSucc - b j.succ else 0) =
        b k - b (Fin.last n) := by
    have h := Fin.sum_univ_castSucc_sub_succ fun i ↦ b (max k i)
    rw [max_eq_left (Fin.zero_le k), max_eq_right (Fin.le_last k)] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rw [max_eq_right hj, max_eq_right (hj.trans (Fin.castSucc_le_succ j))]
    · rw [max_eq_left (not_le.1 hj).le, max_eq_left (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hj)),
        sub_self]
  have hprod (k : Fin (n + 1)) :
      (∏ j, stepTorus π j.succ ^ c j) k * π ^ b (Fin.last n) = π ^ b k := by
    simp only [Finset.prod_apply, Pi.pow_apply, stepTorus_apply, ← Fin.le_castSucc_iff]
    rw [← sub_add_cancel (b k) (b (Fin.last n)), _root_.zpow_add, ← hsum,
      ← Finset.prod_zpow_eq_zpow_sum]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [← zpow_natCast, Int.toNat_of_nonneg (hb j)]
    · rw [one_pow, zpow_zero]
  have ht : GeneralLinearGroup.diagonal ((fun i ↦ π ^ a i) ∘ e'.symm.symm) =
      (GeneralLinearGroup.diagonal fun i ↦ (∏ j, stepTorus π j.succ ^ c j) (e i)) *
        GeneralLinearGroup.scalar m (π ^ b (Fin.last n)) := by
    have he' (i : m) : e' i = (e i).rev := by rw [Equiv.trans_apply, Fin.revPerm_apply]
    rw [← diagGL_const, ← map_mul]
    refine congrArg _ (funext fun i ↦ ?_)
    rw [Function.comp_apply, Equiv.symm_symm, he', Pi.mul_apply, hprod]
  obtain ⟨k, hk, k', hk', h⟩ := mem_doubleCoset.1 hg'
  refine ⟨c, _, hz, k * _ * k', mem_doubleCoset.2 ⟨k, hk, k', hk', rfl⟩, ?_⟩
  rw [h, ht]
  simp only [mul_assoc]
  rw [Subgroup.mem_center_iff.1 hz]
/-- Two diagonal elements `diag(π^a)` and `diag(π^b)` of `GLₙ(K)` with monotone exponents lie in the
same `GLₙ(R)` double coset only if `a = b`. -/
private theorem eq_of_monotone_of_diagGL_zpow_mem_doubleCoset (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {a b : Fin n → ℤ} (ha : Monotone a) (hb : Monotone b)
    (hab : (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) ∈ doubleCoset
        (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)
      (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range
      (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range) : a = b := by
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := mem_doubleCoset.mp hab
  -- shift both exponent vectors into the nonnegative range
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i, 0 ≤ a i + m ∧ 0 ≤ b i + m := by
    obtain ⟨c, hc⟩ := (Set.finite_range a).bddBelow
    obtain ⟨d, hd⟩ := (Set.finite_range b).bddBelow
    refine ⟨(-min c d).toNat, fun i ↦ ?_⟩
    have := hc ⟨i, rfl⟩
    have := hd ⟨i, rfl⟩
    have := Int.self_le_toNat (-min c d)
    omega
  set α : Fin n → ℕ := fun i ↦ (a i + m).toNat
  set β : Fin n → ℕ := fun i ↦ (b i + m).toNat
  have hαa : ∀ i, (α i : ℤ) = a i + m := fun i ↦ Int.toNat_of_nonneg (hm i).1
  have hβb : ∀ i, (β i : ℤ) = b i + m := fun i ↦ Int.toNat_of_nonneg (hm i).2
  have hαmono : Monotone α := fun i j hij ↦ Int.toNat_le_toNat (by have := ha hij; omega)
  have hβmono : Monotone β := fun i j hij ↦ Int.toNat_le_toNat (by have := hb hij; omega)
  -- `diag(π^α) = x · diag(π^β) · y`, an equation between images of integral matrices
  have hGL : (GeneralLinearGroup.diagonal fun i ↦ π ^ (α i : ℤ) : GL (Fin n) K) =
      GeneralLinearGroup.map (algebraMap R K) x * GeneralLinearGroup.diagonal (fun i ↦
          π ^ (β i : ℤ)) *
        GeneralLinearGroup.map (algebraMap R K) y := by
    simp only [hαa, hβb, diagGL_zpow_add_const, hxy, ← mul_assoc]
    rw [← GeneralLinearGroup.scalar_commute]
  have hR := congrArg (fun g : GL (Fin n) K ↦ (g : Matrix (Fin n) (Fin n) K)) hGL
  simp only [Units.val_mul, coe_diagGL_zpow_natCast hπ, GeneralLinearGroup.val_map_apply,
    ← RingHom.mapMatrix_apply, ← map_mul] at hR
  have hαβ := eq_of_mul_mul_eq_diagonal_pow (L := 1) (Q := 1) hϖ hαmono hβmono (by simp) (by simp)
    (isUnits_det_units x⁻¹) (isUnits_det_units y⁻¹)
    (by rw [Matrix.one_mul, Matrix.mul_one])
    ((GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq x y).2
      (Matrix.map_injective (IsFractionRing.injective R K) hR).symm)
  funext i
  have := congrFun hαβ i
  have := hαa i
  have := hβb i
  omega

/-- **Uniqueness in the Cartan decomposition of `GLₙ(K)`.** If `g` lies in the `GLₙ(R)` double
cosets of `diag(π^a)` and `diag(π^b)` with `a`, `b` monotone, then `a = b`. Here `π` is the image
of a uniformizer of the discrete valuation ring `R` in its fraction field `K`. -/
theorem eq_of_monotone_of_mem_doubleCoset_diagGL_zpow (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {a b : Fin n → ℤ} (ha : Monotone a) (hb : Monotone b)
    {g : GL (Fin n) K}
    (hga : g ∈ doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π ^ a i)
      (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range
      (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range)
    (hgb : g ∈ doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)
      (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range
      (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range) : a = b := by
  -- `diag(π^a)` lies in the double coset of `diag(π^b)`
  have hab : (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) ∈ doubleCoset
      (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)
      (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range
      (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range := by
    rw [← doubleCoset_eq_of_mem hgb, doubleCoset_eq_of_mem hga]
    exact mem_doubleCoset_self _ _ _
  exact eq_of_monotone_of_diagGL_zpow_mem_doubleCoset hϖ hπ ha hb hab

/-- **The Cartan decomposition of `GLₙ(K)`.** Every `g ∈ GLₙ(K)` lies in the `GLₙ(R)` double
coset of `diag(π^{a₀}, …, π^{aₙ₋₁})` for exactly one monotone exponent vector `a`. Here `π` is the
image of a uniformizer of the discrete valuation ring `R` in its fraction field `K`. -/
theorem existsUnique_monotone_mem_doubleCoset_diagGL_zpow (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (g : GL (Fin n) K) :
    ∃! a : Fin n → ℤ, Monotone a ∧ g ∈ doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π ^ a i)
      (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range
      (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range :=
  let ⟨a, ha, hga⟩ := exists_monotone_mem_doubleCoset_diagGL_zpow hϖ hπ g
  ⟨a, ⟨ha, hga⟩, fun _ ⟨hb, hgb⟩ ↦
    (eq_of_monotone_of_mem_doubleCoset_diagGL_zpow hϖ hπ ha hb hga hgb).symm⟩

open scoped Pointwise in
/-- **Diagonal elements in a conjugate of `GLₙ(R)`.** For `g ∈ GLₙ(K)` there is `k ∈ GLₙ(R)` such
that the conjugate `k t k⁻¹` of every diagonal matrix `t` with unit entries in `R` lies in
`g GLₙ(R) g⁻¹`: by the Cartan decomposition `g = k d k'` with `d` diagonal, and `t` commutes
with `d`. -/
theorem exists_conj_diagGL_mem_conjAct (g : GL (Fin n) K) :
    ∃ k : GL (Fin n) R, ∀ t : Fin n → Rˣ,
      GeneralLinearGroup.map (algebraMap R K) (k * GeneralLinearGroup.diagonal t * k⁻¹) ∈
        ConjAct.toConjAct g • (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).range := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ₀ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  obtain ⟨a, -, hg⟩ := exists_monotone_mem_doubleCoset_diagGL_zpow hϖ (Units.val_mk0 hϖ₀).symm g
  obtain ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, rfl⟩ := mem_doubleCoset.mp hg
  refine ⟨k₁, fun t ↦ Subgroup.mem_conjAct_smul_iff.mpr ⟨k₂⁻¹ * GeneralLinearGroup.diagonal t *
      k₂, ?_⟩⟩
  have hc : Commute (GeneralLinearGroup.diagonal fun i ↦ Units.mk0 _ hϖ₀ ^ a i)
      (GeneralLinearGroup.map (algebraMap R K) (GeneralLinearGroup.diagonal t)) := by
    rw [map_diagGL]
    exact (Commute.all _ _).map GeneralLinearGroup.diagonal
  simp only [map_mul, map_inv]
  calc _ = (GeneralLinearGroup.map (algebraMap R K) k₂)⁻¹ *
        ((GeneralLinearGroup.diagonal fun i ↦ Units.mk0 _ hϖ₀ ^ a i)⁻¹ *
          GeneralLinearGroup.map (algebraMap R K) (GeneralLinearGroup.diagonal t) *
            GeneralLinearGroup.diagonal fun i ↦ Units.mk0 _ hϖ₀ ^ a i) *
        GeneralLinearGroup.map (algebraMap R K) k₂ := by
        rw [hc.inv_mul_cancel]
    _ = _ := by group

open Matrix.GeneralLinearGroup in
/-- If integral changes of basis carry a diagonal of powers of a nonunit to an integral
matrix, every exponent is nonnegative. -/
theorem nonneg_of_mem_range_of_eq_map_mul_diagGL_zpow_mul_map
    {R K ι : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
    [Fintype ι] [DecidableEq ι] {ϖ : R} {π : Kˣ} {g : GL ι K}
    (hent : ∀ i j, (g : Matrix ι ι K) i j ∈ Set.range (algebraMap R K))
    (hϖ : ¬ IsUnit ϖ) (hπ : algebraMap R K ϖ = π) {a : ι → ℤ} {x y : GL ι R}
    (hg : g = map (algebraMap R K) x * GeneralLinearGroup.diagonal (fun k ↦ π ^ a k) *
      map (algebraMap R K) y) (i : ι) :
    0 ≤ a i := by
  by_contra hi; push Not at hi
  let m : ℕ := (-a i).toNat
  have hmpos : 0 < m := by omega
  have hma : a i = -(m : ℤ) := by omega
  let hmat : Matrix ι ι K :=
    ((x⁻¹ : GL ι R) : Matrix ι ι R).map (algebraMap R K) *
      (g : Matrix ι ι K) *
      ((y⁻¹ : GL ι R) : Matrix ι ι R).map (algebraMap R K)
  have hdiag : hmat = ((GeneralLinearGroup.diagonal fun k ↦ π ^ a k : GL ι K) :
      Matrix ι ι K) := by
    have hGL : map (algebraMap R K) x⁻¹ * g * map (algebraMap R K) y⁻¹ =
        GeneralLinearGroup.diagonal fun k ↦ π ^ a k := by rw [hg, map_inv, map_inv]; group
    simpa only [hmat, Units.val_mul, val_map_apply, RingHom.mapMatrix_apply] using
      congrArg (fun u : GL ι K ↦ (u : Matrix ι ι K)) hGL
  let hS := (algebraMap R K).range
  have hmem : hmat i i ∈ hS := by
    exact Matrix.mul_apply_mem (s := hS)
      (Matrix.mul_apply_mem (s := hS) (fun _ _ ↦ RingHom.mem_range_self _ _) hent)
      (fun _ _ ↦ RingHom.mem_range_self _ _) i i
  obtain ⟨r, hr⟩ := hmem
  have hr' : algebraMap R K r = ((π : K) ^ m)⁻¹ := by
    simpa [hdiag, coe_diagonal_apply, hma, Units.val_zpow_eq_zpow_val] using hr
  have hmul : algebraMap R K (ϖ ^ m * r) = algebraMap R K 1 := by
    rw [map_mul, map_one, hr', map_pow, hπ, mul_inv_cancel₀ (pow_ne_zero m π.ne_zero)]
  exact hϖ ((isUnit_pow_iff hmpos.ne').mp
    (isUnit_iff_exists_inv.mpr ⟨r, FaithfulSMul.algebraMap_injective R K hmul⟩))

open Matrix.GeneralLinearGroup in
/-- Associated elements give the same diagonal double coset for a fixed exponent vector. -/
theorem doubleCoset_diagGL_zpow_eq_of_associated
    {R K ι : Type*} [CommRing R] [CommRing K] [Algebra R K] [Fintype ι] [DecidableEq ι]
    {ϖ₁ ϖ₂ : R} {π₁ π₂ : Kˣ} (hϖ : Associated ϖ₁ ϖ₂)
    (hπ₁ : algebraMap R K ϖ₁ = π₁) (hπ₂ : algebraMap R K ϖ₂ = π₂) (a : ι → ℤ) :
    doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π₁ ^ a i)
        (map (n := ι) (algebraMap R K)).range
        (map (n := ι) (algebraMap R K)).range =
      doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π₂ ^ a i)
        (map (n := ι) (algebraMap R K)).range
        (map (n := ι) (algebraMap R K)).range := by
  obtain ⟨u, hu⟩ := hϖ
  have hπu : π₂ = π₁ * Units.map (algebraMap R K).toMonoidHom u :=
    Units.ext (by simpa [hπ₁, hπ₂] using (congrArg (algebraMap R K) hu).symm)
  let d : GL ι K := map (algebraMap R K) (GeneralLinearGroup.diagonal fun i ↦ u ^ a i)
  have hdiag : GeneralLinearGroup.diagonal (fun i ↦ π₂ ^ a i) =
      GeneralLinearGroup.diagonal (fun i ↦ π₁ ^ a i) * d := by
    dsimp only [d]; rw [map_diagGL, ← map_mul]
    congr 1; funext i; simp [hπu, mul_zpow]
  have hd : d ∈ (map (n := ι) (algebraMap R K)).range := ⟨_, rfl⟩
  exact (doubleCoset_eq_of_mem (mem_doubleCoset.mpr
    ⟨1, one_mem _, d, hd, by rw [one_mul, hdiag]⟩)).symm

end TauCeti
