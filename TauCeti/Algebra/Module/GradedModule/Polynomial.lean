/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Polynomial.Degree.Support
public import TauCeti.Algebra.Module.GradedModule.HomogeneousPart
public import TauCeti.Algebra.MonoidAlgebra.Grading
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# Graded modules over a polynomial ring

This file records the basic behavior of the action of `k[X]` on an internally `ℤ`-graded module on
which `X` lowers degree by a fixed `d`, and equips `k[X]` itself with the internal grading that
places `X ^ n` in degree `-n`, or, as a graded algebra, with the standard grading placing `X ^ n` in
degree `n`. It also constructs polynomial-linear homogeneous parts of maps
when `X` shifts both gradings by the same integer, without a sign condition on that shift.

## Main definitions

* `TauCeti.InternalGrading.homogeneousPartPolynomial`: polynomial-linear components of maps.
* `TauCeti.Polynomial.negDegreeGrading`: the grading of `k[X]` placing `X ^ n` in degree `-n`.
* `TauCeti.Polynomial.degreeGrade`: the grading of `k[X]` placing `X ^ n` in degree `n`, for
  which `k[X]` is a graded algebra.

## Main results

* `TauCeti.InternalGrading.X_pow_smul_mem_piece`: if `X` lowers degree by `d`, then `X ^ n` lowers
  degree by `n • d`.
* `TauCeti.InternalGrading.bddAbove_setOf_piece_ne_bot`: a finitely generated graded `k[X]`-module
  on which `X` lowers degree has no nonzero homogeneous elements above some degree.
* `TauCeti.InternalGrading.coe_decompose_smul_of_mem`: when `X` lowers degree by a nonzero `d`, the
  homogeneous components of `a • x`, for `x` homogeneous, are the terms `a.coeff n • X ^ n • x`.
* `TauCeti.InternalGrading.coe_decompose_smul_eq_sum_of_mem`: for any `d`, the component of
  `a • x` in degree `q` is the sum of the terms `a.coeff n • X ^ n • x` lying in degree `q`.
* `TauCeti.InternalGrading.coe_decompose_X_pow_smul`: multiplication by `X ^ n` shifts every
  homogeneous component down by `n * d`.
* `TauCeti.InternalGrading.coe_decompose_smul_of_support_le`: at an upper bound for the support,
  polynomial multiplication acts on the component by the constant coefficient.
* `TauCeti.InternalGrading.le_of_forall_mem_piece_exists_sub_X_smul_mem`: graded Nakayama for an
  action lowering degree on a module with degrees bounded above.
* `TauCeti.InternalGrading.isSMulRegular_of_coeff_zero`: a polynomial acts injectively when its
  constant coefficient does.
* `TauCeti.Polynomial.mem_negDegreeGrading_piece`: membership in a homogeneous piece is
  characterized coefficientwise.
* `TauCeti.Polynomial.X_smul_mem_negDegreeGrading_piece`: multiplication by `X` lowers degree by
  one.
* `TauCeti.Polynomial.X_pow_mem_negDegreeGrading_piece`: `X ^ n` has degree `-n`.
* `TauCeti.Polynomial.mem_degreeGrade_iff`: membership in a piece of `degreeGrade` is characterized
  coefficientwise.
* `TauCeti.Polynomial.degreeGrade_eq_bot_of_neg` and
  `TauCeti.Polynomial.degreeGrade_zero_eq_span_one`: the standard grading is nonnegative, and its
  degree-zero piece is the line of constants.
-/

public section

open Polynomial

namespace TauCeti

namespace InternalGrading

section Powers

variable {k M ι : Type*} [Semiring k]
  [AddCommMonoid M] [Module k M] [MulAction k[X] M] [DecidableEq ι] [AddCommGroup ι]
  {G : InternalGrading k M ι} {d : ι}

/-- If `X` lowers degree by `d`, then `X ^ n` lowers degree by `n • d`. The degrees lie in any
additive commutative group, such as `ℤ` or `ℚ`. -/
theorem X_pow_smul_mem_piece
    (hX : ∀ ⦃p : ι⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - d)) (n : ℕ)
    {p : ι} {x : M} (hx : x ∈ G.piece p) : (X ^ n : k[X]) • x ∈ G.piece (p - n • d) := by
  induction n generalizing p x with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ, mul_smul]
    convert ih (hX hx) using 2
    rw [succ_nsmul, sub_sub, add_comm]

end Powers

variable {k M : Type*} [CommSemiring k]
  [AddCommMonoid M] [Module k M] [Module k[X] M] [IsScalarTower k k[X] M]
  {G : InternalGrading k M ℤ} {d : ℕ}

/-- A finitely generated graded `k[X]`-module on which `X` lowers degree has no nonzero homogeneous
elements above some degree: every element is a `k[X]`-combination of the finitely many homogeneous
components of a finite generating set, and multiplication by a polynomial never raises degree. -/
theorem bddAbove_setOf_piece_ne_bot [Module.Finite k[X] M]
    (hX : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - d)) :
    BddAbove {p | G.piece p ≠ ⊥} := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k[X]) (M := M)
  -- `D` bounds the degrees of the homogeneous components of the generators.
  obtain ⟨D, hD⟩ : BddAbove (⋃ g ∈ s, ((DirectSum.decompose G.piece g).support : Set ℤ)) :=
    (s.finite_toSet.biUnion fun g _ ↦ Finset.finite_toSet _).bddAbove
  -- `L` is the span of the homogeneous elements of degree at most `D`.
  let L : Submodule k M := ⨆ q : Set.Iic D, G.piece q
  have hXL : ∀ y ∈ L, (X : k[X]) • y ∈ L := by
    intro y hy
    refine Submodule.iSup_induction _ (motive := fun y ↦ (X : k[X]) • y ∈ L) hy
      (fun q y hy ↦ ?_) (by simp) fun y z hy hz ↦ by simpa only [smul_add] using L.add_mem hy hz
    exact Submodule.mem_iSup_of_mem ⟨(q : ℤ) - d, by grind⟩ (hX hy)
  have hAL : ∀ (a : k[X]), ∀ y ∈ L, a • y ∈ L := fun a _ hy ↦
    L.smul_mem_of_mem_adjoin (s := {X}) (by simpa using hXL)
      (adjoin_X (R := k) ▸ Algebra.mem_top) hy
  let L' : Submodule k[X] M := { L.toAddSubmonoid with smul_mem' := hAL }
  have hL : ∀ y : M, y ∈ L := by
    have hsL : Submodule.span k[X] (s : Set M) ≤ L' := by
      refine Submodule.span_le.mpr fun g hg ↦ ?_
      rw [← DirectSum.sum_support_decompose G.piece g]
      refine L.sum_mem fun q hq ↦ Submodule.mem_iSup_of_mem ⟨q, ?_⟩
          (DirectSum.decompose _ g q).property
      exact hD (Set.mem_biUnion hg hq)
    exact fun y ↦ hsL (hs ▸ Submodule.mem_top)
  refine ⟨D, fun p hp ↦ ?_⟩
  by_contra! hDp
  refine hp (eq_bot_iff.mpr fun x hx ↦ ?_)
  refine Submodule.disjoint_def.mp (G.isInternal.submodule_iSupIndep p) x hx ?_
  refine (iSup_le fun q ↦ ?_ : L ≤ ⨆ j, ⨆ (_ : j ≠ p), G.piece j) (hL x)
  exact le_iSup₂_of_le (q : ℤ) (q.property.trans_lt hDp).ne le_rfl

/-- If `X` lowers degree by `d`, the component of `a • x` in degree `q`, for `x` homogeneous of
degree `p`, is the sum of the terms `a.coeff n • X ^ n • x` with `p - n * d = q`. In particular it
vanishes unless `q = p - n * d` for some `n`. When `d ≠ 0` at most one term survives
(`coe_decompose_smul_of_mem`). -/
theorem coe_decompose_smul_eq_sum_of_mem
    (hX : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - d))
    {p : ℤ} {x : M} (hx : x ∈ G.piece p) (a : k[X]) (q : ℤ) :
    (DirectSum.decompose G.piece (a • x) q : M) =
      ∑ n ∈ a.support with p - ((n : ℕ) : ℤ) * d = q, a.coeff n • (X ^ n : k[X]) • x := by
  classical
  have hmem : ∀ l : ℕ, a.coeff l • (X ^ l : k[X]) • x ∈ G.piece (p - l * d) :=
    fun l ↦ Submodule.smul_mem _ _ (X_pow_smul_mem_piece hX l hx)
  conv_lhs => rw [a.as_sum_support_C_mul_X_pow, Finset.sum_smul, DirectSum.coe_decompose_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_smul, ← algebraMap_eq, algebraMap_smul]
  split_ifs with h
  · exact h ▸ DirectSum.decompose_of_mem_same _ (hmem l)
  · exact DirectSum.decompose_of_mem_ne _ (hmem l) h

/-- If `X` lowers degree by `d ≠ 0`, the terms `a.coeff n • X ^ n • x` of `a • x`, for `x`
homogeneous of degree `p`, lie in the pairwise distinct degrees `p - n * d`; so the component of
`a • x` in degree `p - n * d` is the `n`-th of them. -/
theorem coe_decompose_smul_of_mem (hd : d ≠ 0)
    (hX : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - d))
    {p : ℤ} {x : M} (hx : x ∈ G.piece p) (a : k[X]) (n : ℕ) :
    (DirectSum.decompose G.piece (a • x) (p - n * d) : M) = a.coeff n • (X ^ n : k[X]) • x := by
  have hinj (l : ℕ) : p - (l : ℤ) * d = p - n * d ↔ l = n := by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have : (l : ℤ) * d = n * d := by omega
    exact_mod_cast mul_right_cancel₀ (by exact_mod_cast hd : (d : ℤ) ≠ 0) this
  rw [coe_decompose_smul_eq_sum_of_mem hX hx, Finset.sum_filter]
  simp only [hinj, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, zero_smul]

omit [IsScalarTower k k[X] M] in
/-- If `X` lowers degree by `d`, the component of `X ^ n • x` in degree `p` is `X ^ n` times the
component of `x` in degree `p + n * d`. No homogeneity of `x` is assumed. -/
theorem coe_decompose_X_pow_smul
    (hX : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - d)) (n : ℕ)
    (p : ℤ) (x : M) :
    (DirectSum.decompose G.piece ((X ^ n : k[X]) • x) p : M) =
      (X ^ n : k[X]) • (DirectSum.decompose G.piece x (p + n * d) : M) := by
  have hf : LinearMap.IsHomogeneous (_root_.LinearMap.lsmul k[X] M (X ^ n))
      G.piece G.piece (-(n : ℤ) * d) := by
    apply LinearMap.isHomogeneous_def.mpr
    intro q y hy
    simpa only [neg_mul, sub_eq_add_neg, nsmul_eq_mul, _root_.LinearMap.lsmul_apply] using
      X_pow_smul_mem_piece hX n hy
  have key := hf.map_decompose (p + n * d) x
  have hi : p + (n : ℤ) * (d : ℤ) + (-(n : ℤ)) * (d : ℤ) = p := by ring
  simp only [_root_.LinearMap.lsmul_apply] at key
  rw [hi] at key
  exact key.symm

/-- At an upper bound for the degrees of the nonzero components of `x`, polynomial multiplication
acts on the component by its constant coefficient, provided `X` strictly lowers degree. -/
theorem coe_decompose_smul_of_support_le (hd : d ≠ 0)
    (hX : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - d))
    {p : ℤ} {x : M} (hx : ∀ q, p < q → (DirectSum.decompose G.piece x q : M) = 0)
    (a : k[X]) :
    (DirectSum.decompose G.piece (a • x) p : M) =
      a.coeff 0 • (DirectSum.decompose G.piece x p : M) := by
  classical
  have hterm (n : ℕ) : (C (a.coeff n) * X ^ n) • x =
      a.coeff n • (X ^ n : k[X]) • x := by
    rw [mul_smul, ← algebraMap_eq, algebraMap_smul]
  conv_lhs => rw [a.as_sum_support_C_mul_X_pow, Finset.sum_smul, DirectSum.coe_decompose_sum]
  simp only [hterm, DirectSum.decompose_smul]
  rw [Finset.sum_eq_single 0]
  · simp [DirectSum.smul_apply]
  · intro n _ hn
    rw [DirectSum.smul_apply, SetLike.val_smul, coe_decompose_X_pow_smul hX, hx]
    · simp
    · have : 0 < (n : ℤ) * d := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn)
        (by exact_mod_cast Nat.pos_of_ne_zero hd)
      omega
  · intro ha
    simp [notMem_support_iff.mp ha]

section HomogeneousParts

variable {k M N : Type*} [CommSemiring k] [AddCommMonoid M] [AddCommMonoid N]
  [Module k M] [Module k N] [Module k[X] M] [Module k[X] N]
  [IsScalarTower k k[X] M] [IsScalarTower k k[X] N]
  (G : InternalGrading k M ℤ) (H : InternalGrading k N ℤ) {δ : ℤ}
  (hX : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p + δ))
  (hY : ∀ ⦃p : ℤ⦄ ⦃y : N⦄, y ∈ H.piece p → (X : k[X]) • y ∈ H.piece (p + δ))

include hX hY in
private theorem homogeneousPart_map_polynomial_smul (f : M →ₗ[k[X]] N) (r : ℤ)
    (a : k[X]) (x : M) :
    G.homogeneousPart H (f.restrictScalars k) r (a • x) =
      a • G.homogeneousPart H (f.restrictScalars k) r x := by
  have hXsmul (y : M) : G.homogeneousPart H (f.restrictScalars k) r (X • y) =
      X • G.homogeneousPart H (f.restrictScalars k) r y :=
    G.homogeneousPart_apply_smul H (f.restrictScalars k) r δ X (f.map_smul X) hX hY y
  have hpow (n : ℕ) (y : M) :
      G.homogeneousPart H (f.restrictScalars k) r ((X ^ n : k[X]) • y) =
        (X ^ n : k[X]) • G.homogeneousPart H (f.restrictScalars k) r y := by
    induction n generalizing y with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, ih, hXsmul, mul_smul]
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simp only [add_smul, map_add, ha, hb]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_smul, ← algebraMap_eq, algebraMap_smul,
      map_smul, hpow, mul_smul, algebraMap_smul]

/-- The homogeneous part remains polynomial-linear when `X` shifts both gradings by the same
integer. No injectivity or sign condition on that shift is required. -/
noncomputable def homogeneousPartPolynomial (f : M →ₗ[k[X]] N) (r : ℤ) : M →ₗ[k[X]] N where
  toFun := G.homogeneousPart H (f.restrictScalars k) r
  map_add' := map_add _
  map_smul' := homogeneousPart_map_polynomial_smul G H hX hY f r

/-- Restricting polynomial scalars gives the coefficient-linear homogeneous part. -/
@[simp]
theorem homogeneousPartPolynomial_restrictScalars (f : M →ₗ[k[X]] N) (r : ℤ) :
    (G.homogeneousPartPolynomial H hX hY f r).restrictScalars k =
      G.homogeneousPart H (f.restrictScalars k) r := (rfl)

/-- The value of the polynomial-linear homogeneous part on a homogeneous input. -/
theorem homogeneousPartPolynomial_apply_of_mem (f : M →ₗ[k[X]] N) (r : ℤ)
    {p : ℤ} {x : M} (hx : x ∈ G.piece p) :
    G.homogeneousPartPolynomial H hX hY f r x =
      (DirectSum.decompose H.piece (f x) (p + r) : N) :=
  G.homogeneousPart_apply_of_mem H (f.restrictScalars k) r hx

/-- The polynomial-linear homogeneous part has the selected degree. -/
@[simp]
theorem isHomogeneous_homogeneousPartPolynomial (f : M →ₗ[k[X]] N) (r : ℤ) :
    LinearMap.IsHomogeneous (G.homogeneousPartPolynomial H hX hY f r)
      G.piece H.piece r := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [G.homogeneousPartPolynomial_apply_of_mem H hX hY f r hx]
  exact (DirectSum.decompose H.piece (f x) (p + r)).property

/-- Taking the component at the degree of a homogeneous polynomial-linear map recovers the map. -/
@[simp]
theorem homogeneousPartPolynomial_eq_self (f : M →ₗ[k[X]] N) (r : ℤ)
    (hf : LinearMap.IsHomogeneous f G.piece H.piece r) :
    G.homogeneousPartPolynomial H hX hY f r = f := by
  apply _root_.LinearMap.restrictScalars_injective k
  rw [G.homogeneousPartPolynomial_restrictScalars H hX hY f r]
  apply G.homogeneousPart_eq_self H (f.restrictScalars k) r
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  simpa only [_root_.LinearMap.restrictScalars_apply] using hf.map_mem hx

/-- A polynomial-linear map is fixed by its degree-`r` component exactly when it has degree `r`. -/
@[simp]
theorem homogeneousPartPolynomial_eq_self_iff (f : M →ₗ[k[X]] N) (r : ℤ) :
    G.homogeneousPartPolynomial H hX hY f r = f ↔
      LinearMap.IsHomogeneous f G.piece H.piece r := by
  constructor
  · intro hf
    rw [← hf]
    exact G.isHomogeneous_homogeneousPartPolynomial H hX hY f r
  · exact G.homogeneousPartPolynomial_eq_self H hX hY f r

/-- Every homogeneous part of the zero polynomial-linear map is zero. This also simplifies
using `homogeneousPartPolynomial_eq_self`, since zero is homogeneous in every degree. -/
theorem homogeneousPartPolynomial_zero (r : ℤ) :
    G.homogeneousPartPolynomial H hX hY 0 r = 0 := by
  apply _root_.LinearMap.restrictScalars_injective k
  simp

/-- Taking a homogeneous part preserves addition of polynomial-linear maps. -/
@[simp]
theorem homogeneousPartPolynomial_add (f g : M →ₗ[k[X]] N) (r : ℤ) :
    G.homogeneousPartPolynomial H hX hY (f + g) r =
      G.homogeneousPartPolynomial H hX hY f r + G.homogeneousPartPolynomial H hX hY g r := by
  apply _root_.LinearMap.restrictScalars_injective k
  simp

end HomogeneousParts

end InternalGrading

namespace InternalGrading

variable {k M : Type*} [Semiring k] [AddCommGroup M] [Module k M] [Module k[X] M]
  {G : InternalGrading k M ℤ} {d : ℕ}

/-- **Graded Nakayama for an action lowering degree.** Let the degrees of `M` be bounded above,
and let `L` be a homogeneous `k[X]`-submodule. Suppose each homogeneous element of `L` of
degree `p` is congruent modulo `N` to `X` times an element of `L` of degree `p + d`, where
`d ≠ 0`. Then `L ≤ N`. -/
theorem le_of_forall_mem_piece_exists_sub_X_smul_mem (hd : d ≠ 0)
    (hbdd : BddAbove {p | G.piece p ≠ ⊥}) {L N : Submodule k[X] M}
    (hL : DirectSum.SetLike.IsHomogeneous G.piece L)
    (h : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → x ∈ L →
      ∃ y ∈ G.piece (p + d), y ∈ L ∧ x - (X : k[X]) • y ∈ N) :
    L ≤ N := by
  classical
  obtain ⟨B, hB⟩ := hbdd
  have hpiece {p : ℤ} (hp : B < p) : G.piece p = ⊥ := by
    by_contra hne
    exact (hB hne).not_gt hp
  -- Downward induction on the degree `B - n`, in steps of `d`.
  have hN (n : ℕ) : ∀ x ∈ G.piece (B - n), x ∈ L → x ∈ N := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxG hxL
      obtain ⟨y, hyG, hyL, hxy⟩ := h hxG hxL
      rw [← sub_add_cancel x ((X : k[X]) • y)]
      refine N.add_mem hxy (N.smul_mem X ?_)
      by_cases hnd : d ≤ n
      · have hdeg : B - n + d = B - ((n - d : ℕ) : ℤ) := by push_cast [hnd]; ring
        exact ih (n - d) (by omega) y (hdeg ▸ hyG) hyL
      · rw [hpiece (by omega), Submodule.mem_bot] at hyG
        rw [hyG]
        exact N.zero_mem
  intro x hx
  rw [← DirectSum.sum_support_decompose G.piece x]
  refine N.sum_mem fun p _ ↦ ?_
  by_cases hp : p ≤ B
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = B - n := ⟨(B - p).toNat, by omega⟩
    exact hN n _ (DirectSum.decompose G.piece x _).property (hL _ hx)
  · rw [(Submodule.eq_bot_iff _).mp (hpiece (not_le.mp hp)) _
      (DirectSum.decompose G.piece x p).property]
    exact N.zero_mem

end InternalGrading

namespace InternalGrading

variable {k M : Type*} [CommSemiring k] [AddCommGroup M]
  [Module k M] [Module k[X] M] [IsScalarTower k k[X] M]
  {G : InternalGrading k M ℤ} {d : ℕ}

/-- A polynomial acts injectively on a graded module if its constant coefficient does and `X`
strictly lowers degree. The coefficients may have zero divisors, and the module may have torsion. -/
theorem isSMulRegular_of_coeff_zero (hd : d ≠ 0)
    (hX : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - d))
    {a : k[X]} (ha : IsSMulRegular M (a.coeff 0)) : IsSMulRegular M a := by
  classical
  refine IsSMulRegular.of_right_eq_zero_of_smul fun x hax ↦ ?_
  by_contra hx
  have hs : (DirectSum.decompose G.piece x).support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hs
    have hz := DFinsupp.support_eq_empty.mp hs
    exact hx ((DirectSum.decompose G.piece).injective
      (hz.trans (DirectSum.decompose_zero G.piece).symm))
  -- The largest nonzero component detects multiplication by the constant coefficient.
  let p := (DirectSum.decompose G.piece x).support.max' hs
  have hp : (DirectSum.decompose G.piece x p : M) ≠ 0 := by
    have hp' := DFinsupp.mem_support_iff.mp (Finset.max'_mem _ hs)
    exact fun h ↦ hp' (Subtype.ext h)
  have htop : ∀ q, p < q → (DirectSum.decompose G.piece x q : M) = 0 := by
    intro q hq
    by_contra h
    have hmem : q ∈ (DirectSum.decompose G.piece x).support :=
      DFinsupp.mem_support_iff.mpr (fun hz ↦ h (congrArg Subtype.val hz))
    exact (not_le_of_gt hq) (Finset.le_max' _ q hmem)
  have key := coe_decompose_smul_of_support_le hd hX htop a
  rw [hax, DirectSum.decompose_zero] at key
  exact hp (ha.right_eq_zero_of_smul key.symm)

end InternalGrading

namespace Polynomial

variable (k : Type*) [CommSemiring k]

/-- The grading of the polynomial ring `k[X]` placing the monomial `X ^ n` in degree `-n`, so that
multiplication by `X` lowers degree by one. -/
noncomputable def negDegreeGrading : InternalGrading k k[X] ℤ :=
  ⟨AddMonoidAlgebra.gradeBy k ⇑(-Nat.castAddMonoidHom ℤ), AddMonoidAlgebra.gradeBy.isInternal _⟩

variable {k}

/-- A polynomial has degree `p` in `negDegreeGrading` exactly when each of its monomials `X ^ n`
has `-n = p`. -/
@[simp]
theorem mem_negDegreeGrading_piece {p : ℤ} {x : k[X]} :
    x ∈ (negDegreeGrading k).piece p ↔ ∀ n, x.coeff n ≠ 0 → -(n : ℤ) = p := by
  rw [negDegreeGrading]
  simp

/-- Multiplication by `X` lowers the degree of `negDegreeGrading` by one. -/
theorem X_smul_mem_negDegreeGrading_piece {p : ℤ} {x : k[X]}
    (hx : x ∈ (negDegreeGrading k).piece p) :
    (X : k[X]) • x ∈ (negDegreeGrading k).piece (p - 1) := by
  rw [mem_negDegreeGrading_piece] at hx ⊢
  intro n hn
  rw [smul_eq_mul] at hn
  cases n with
  | zero => simp at hn
  | succ n =>
    have := hx n (by rwa [coeff_X_mul] at hn)
    push_cast
    omega

/-- The monomial `X ^ n` has degree `-n` in `negDegreeGrading`. -/
theorem X_pow_mem_negDegreeGrading_piece (n : ℕ) :
    (X ^ n : k[X]) ∈ (negDegreeGrading k).piece (-n) := by
  rw [mem_negDegreeGrading_piece]
  intro m hm
  rw [coeff_X_pow] at hm
  split_ifs at hm with h
  · rw [h]
  · exact absurd rfl hm

/-! ### The standard grading -/

variable (k) in
/-- The standard grading of the polynomial ring `k[X]` by integer degrees: the degree-`p` piece
consists of the polynomials all of whose monomials `X ^ n` have `n = p`, so pieces of negative
degree vanish. It is the grading by `AddMonoidAlgebra.gradeBy` along `ℕ → ℤ`. -/
noncomputable def degreeGrade : ℤ → Submodule k k[X] :=
  AddMonoidAlgebra.gradeBy k ⇑(Nat.castAddMonoidHom ℤ)

variable (k) in
/-- Multiplication adds degrees in the standard grading of `k[X]`. -/
theorem gradedMonoid_degreeGrade : SetLike.GradedMonoid (degreeGrade k) := by
  rw [degreeGrade]
  infer_instance

variable (k) in
/-- The polynomial ring is the internal direct sum of the pieces of its standard grading. -/
theorem isInternal_degreeGrade : DirectSum.IsInternal (degreeGrade k) := by
  rw [degreeGrade]
  exact AddMonoidAlgebra.gradeBy.isInternal _

/-- The polynomial ring is a graded algebra for its standard grading. -/
noncomputable instance : GradedAlgebra (degreeGrade k) :=
  letI := gradedMonoid_degreeGrade k
  DirectSum.IsInternal.gradedAlgebra (isInternal_degreeGrade k)

/-- A polynomial has degree `p` in `degreeGrade` exactly when each of its monomials `X ^ n` has
`n = p`. -/
@[simp]
theorem mem_degreeGrade_iff {p : ℤ} {x : k[X]} :
    x ∈ degreeGrade k p ↔ ∀ n, x.coeff n ≠ 0 → (n : ℤ) = p := by
  rw [degreeGrade]
  simp

/-- The monomial `X ^ n` has degree `n` in `degreeGrade`. -/
theorem X_pow_mem_degreeGrade (n : ℕ) : (X ^ n : k[X]) ∈ degreeGrade k n := by
  rw [X_pow_eq_monomial]
  exact AddMonoidAlgebra.single_mem_gradeBy _ n 1

/-- The standard grading of `k[X]` vanishes in negative degrees. -/
theorem degreeGrade_eq_bot_of_neg {p : ℤ} (hp : p < 0) : degreeGrade k p = ⊥ := by
  have : ⇑(Nat.castAddMonoidHom ℤ) ⁻¹' {p} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun n hn ↦ by simp at hn; omega
  rw [degreeGrade, AddMonoidAlgebra.gradeBy_eq_supported, this,
    AddMonoidAlgebra.supported_eq_span_single, Set.image_empty, Submodule.span_empty]

/-- **The degree-zero piece of the standard grading is the line of constants.** -/
theorem degreeGrade_zero_eq_span_one : degreeGrade k 0 = k ∙ (1 : k[X]) := by
  have : ⇑(Nat.castAddMonoidHom ℤ) ⁻¹' {0} = {0} := by ext; simp
  rw [degreeGrade, AddMonoidAlgebra.gradeBy_eq_supported, this,
    AddMonoidAlgebra.supported_eq_span_single, Set.image_singleton, AddMonoidAlgebra.one_def]

end Polynomial

end TauCeti
