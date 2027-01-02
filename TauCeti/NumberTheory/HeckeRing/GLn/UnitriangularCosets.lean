/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.Algebra.Group.Units.Hom
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation

/-!
# The cosets `ϖ ^ a * u * GL_m(R)` for `u` upper unitriangular

Let `R` be a commutative ring which embeds in a commutative ring `K`, let `ϖ` be a non-unit of `R`
which becomes a unit in `K`, and let `N(K)` be the group of upper unitriangular matrices. By the
Iwasawa decomposition, for a discrete valuation ring `R` with fraction field `K` and uniformizer `ϖ`
every left coset of `GL_m(R)` in `GL_m(K)` contains an element `ϖ ^ a * u` with `a : m → ℤ` and
`u` in `N(K)`. This file shows that the coset determines `a`, by comparing diagonal entries: an
invertible upper triangular matrix over `R` has units of `R` on the diagonal, and `ϖ ^ k` is not the
image of a unit of `R` for `k ≠ 0`.

## Main results

* `HeckeRing.GLn.eq_of_diagGL_zpow_mul_inv_mul_mem_integralGL`: the coset `ϖ ^ a * u * GL_m(R)`
  determines the exponents `a`.
* `HeckeRing.GLn.eq_of_mul_diagonal_zpow_mul_eq`: the exponents `a` of a matrix `u * ϖ ^ a * k` with
  `k` in `GL_m(R)` are unique.
* `HeckeRing.GLn.exists_diagGL_mul_mul_inv_mem_integralGL`: if `K` is a localization of `R`, every
  upper unitriangular matrix over `K` is conjugate to one over `R` by a diagonal matrix.
* `HeckeRing.GLn.map_eq_one_of_mem_upperUnitriangularGroup`: so a homomorphism from the upper
  triangular group which is trivial on the matrices over `R` is trivial on the unitriangular ones.
-/

public section

open Matrix TauCeti

namespace HeckeRing.GLn

variable {R K m : Type*} [CommRing R] [CommRing K] [Algebra R K] [FaithfulSMul R K] [Fintype m]
  {ϖ : R} {π : Kˣ}

/-- **The diagonal exponents of a coset are unique.** Suppose that `R` embeds in `K`, let `ϖ` be a
non-unit of `R` which becomes a unit in `K`, and let `u` and `u'` be upper unitriangular. If
`ϖ ^ a * u` and `ϖ ^ b * u'` lie in the same left coset of `GL_m(R)`, then `a = b`. -/
theorem eq_of_diagGL_zpow_mul_inv_mul_mem_integralGL [LinearOrder m] (hϖ : ¬IsUnit ϖ)
    (hπ : algebraMap R K ϖ = π) {a b : m → ℤ}
    {u u' : GL m K} (hu : u ∈ upperUnitriangularGroup m K) (hu' : u' ∈ upperUnitriangularGroup m K)
    (h : (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u)⁻¹ *
      (GeneralLinearGroup.diagonal (fun i ↦ π ^ b i) * u') ∈ integralGL R K m) :
    a = b := by
  -- An invertible integral upper triangular matrix has units of `R` on the diagonal.
  have hinj := FaithfulSMul.algebraMap_injective R K
  let x (c : m → ℤ) {w : GL m K} (hw : w ∈ upperUnitriangularGroup m K) :
      upperTriangularGroup m K :=
    UpperTriangularGroup.diagonalHom (fun i ↦ π ^ c i) *
      ⟨w, UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hw⟩
  have hx (c) {w} (hw : w ∈ upperUnitriangularGroup m K) :
      UpperTriangularGroup.diag (x c hw) = fun i ↦ π ^ c i := by
    rw [map_mul, UpperTriangularGroup.diag_diagonalHom, UpperTriangularGroup.diag_eq_one_iff.2 hw,
      mul_one]
  obtain ⟨g, hg⟩ := h
  replace hg : GeneralLinearGroup.map (algebraMap R K) g =
      ((x a hu)⁻¹ * x b hu' : upperTriangularGroup m K) := by simpa [x] using hg
  have hgtri : g ∈ upperTriangularGroup m R := UpperTriangularGroup.mem_iff.2 fun i j hij ↦
    hinj <| by
      rw [← GeneralLinearGroup.map_apply, hg, map_zero]
      exact UpperTriangularGroup.isUpperTriangular _ hij
  have hmap : UpperTriangularGroup.map (algebraMap R K) ⟨g, hgtri⟩ = (x a hu)⁻¹ * x b hu' :=
    Subtype.ext ((UpperTriangularGroup.coe_map _ _).trans hg)
  funext i
  have hdiag : Units.map (algebraMap R K) (UpperTriangularGroup.diag ⟨g, hgtri⟩ i) =
      π ^ (b i - a i) := by
    have hi := congrFun (congrArg UpperTriangularGroup.diag hmap) i
    simp only [map_mul, map_inv, hx, Pi.mul_apply, Pi.inv_apply] at hi
    rw [sub_eq_neg_add, _root_.zpow_add, _root_.zpow_neg, ← hi]
    ext
    simp
  -- A power of `ϖ` with a nonzero exponent is not the image of a unit of `R`.
  exact (sub_eq_zero.1 (eq_zero_of_map_eq_val_zpow hπ (hinj.val_inv_notMem_range hϖ hπ)
    (UpperTriangularGroup.diag ⟨g, hgtri⟩ i).isUnit (by rw [← hdiag]; simp))).symm

/-- **Uniqueness of the exponents in the Iwasawa decomposition.** Suppose that `R` embeds in `K`,
and let `ϖ` be a non-unit of `R` which becomes a unit in `K`. The exponents `a` are determined by
the matrix `u * ϖ ^ a * k` with `u` upper unitriangular and `k` in `GL_m(R)`. -/
theorem eq_of_mul_diagonal_zpow_mul_eq [LinearOrder m] (hϖ : ¬IsUnit ϖ)
    (hπ : algebraMap R K ϖ = π) {a b : m → ℤ} {u u' k k' : GL m K}
    (hu : u ∈ upperUnitriangularGroup m K) (hu' : u' ∈ upperUnitriangularGroup m K)
    (hk : k ∈ integralGL R K m) (hk' : k' ∈ integralGL R K m)
    (h : u * GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k =
      u' * GeneralLinearGroup.diagonal (fun i ↦ π ^ b i) * k') : a = b := by
  have hconj (c : m → ℤ) {w : GL m K} (hw : w ∈ upperUnitriangularGroup m K) :=
    (Subgroup.mem_normalizer_iff''.1
      (UpperUnitriangularGroup.diagGL_mem_normalizer fun i ↦ π ^ c i) w).1 hw
  refine eq_of_diagGL_zpow_mul_inv_mul_mem_integralGL hϖ hπ (hconj a hu) (hconj b hu') ?_
  convert mul_mem hk (inv_mem hk') using 1
  rw [mul_assoc _ u, mul_assoc _ u', mul_inv_cancel_left, mul_inv_cancel_left,
    inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, h]

/-- **Clearing denominators by the diagonal torus.** If `K` is a localization of `R`, every upper
unitriangular matrix over `K` has a conjugate by a diagonal matrix in the image of `GL_m(R)`. -/
theorem exists_diagGL_mul_mul_inv_mem_integralGL {R K m : Type*} [CommRing R] [CommRing K]
    [Algebra R K] (S : Submonoid R) [IsLocalization S K] [Fintype m] [LinearOrder m] {u : GL m K}
    (hu : u ∈ upperUnitriangularGroup m K) :
    ∃ t : m → Kˣ, GeneralLinearGroup.diagonal t * u * (GeneralLinearGroup.diagonal t)⁻¹ ∈
      integralGL R K m := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite S
    fun p : m × m ↦ (u : Matrix m m K) p.1 p.2
  -- conjugate by the diagonal matrix with entries the powers `b ^ #{j | i < j}`
  let c : Kˣ := (IsLocalization.map_units K b).unit
  let e (i : m) : ℕ := (Finset.univ.filter (i < ·)).card
  let t : m → Kˣ := fun i ↦ c ^ e i
  obtain ⟨w, hw⟩ := UpperUnitriangularGroup.mem_range_map_iff (f := algebraMap R K)
    (g := UpperUnitriangularGroup.diagGLConj t ⟨u, hu⟩) |>.2
    fun i j hij ↦ by
      obtain ⟨r, hr⟩ := hb (i, j)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt
        (Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _
          fun _ _ h ↦ hij.trans h) |>.2 ⟨j, by simp [hij]⟩) : e j < e i)
      refine ⟨b ^ k * r, ?_⟩
      have hc : (c : K) = algebraMap R K b := IsUnit.unit_spec _
      have ht : (t i : K) * ((t j)⁻¹ : Kˣ) = (c : K) ^ (k + 1) := by
        rw [← Units.val_mul, ← Units.val_pow_eq_pow_val]
        congr 1
        rw [mul_inv_eq_iff_eq_mul, ← pow_add]
        exact congrArg (c ^ ·) (by simp only [e, hk]; ring)
      rw [UpperUnitriangularGroup.coe_diagGLConj_apply_apply, map_mul, hr, map_pow, ← hc,
        Algebra.smul_def, ← hc]
      calc (c : K) ^ k * (c * (u : Matrix m m K) i j)
          = c ^ (k + 1) * (u : Matrix m m K) i j := by ring
        _ = t i * (u : Matrix m m K) i j * ((t j)⁻¹ : Kˣ) := by rw [← ht]; ring
  refine ⟨t, w, ?_⟩
  rw [← UpperUnitriangularGroup.coe_map, hw, UpperUnitriangularGroup.coe_diagGLConj_apply]

/-- A homomorphism from the upper triangular group over a localization of `R` to a monoid is trivial
on all unitriangular matrices if it is trivial on the matrices in the image of `GL_m(R)`. -/
theorem map_eq_one_of_mem_upperUnitriangularGroup {R K m M : Type*} [CommRing R] [CommRing K]
    [Algebra R K] (S : Submonoid R) [IsLocalization S K] [Fintype m] [LinearOrder m] [Monoid M]
    {φ : upperTriangularGroup m K →* M}
    (hφ : ∀ b : upperTriangularGroup m K, (b : GL m K) ∈ integralGL R K m → φ b = 1)
    {b : upperTriangularGroup m K} (hb : (b : GL m K) ∈ upperUnitriangularGroup m K) :
    φ b = 1 := by
  obtain ⟨t, ht⟩ := exists_diagGL_mul_mul_inv_mem_integralGL S hb
  let d := UpperTriangularGroup.diagonalHom (R := K) t
  have h : d * b * d⁻¹ ∈ φ.ker := MonoidHom.mem_ker.2 (hφ _ (by simpa [d] using ht))
  simpa [mul_assoc] using φ.normal_ker.conj_mem _ h d⁻¹

end HeckeRing.GLn
