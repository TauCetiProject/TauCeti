/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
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
* `HeckeRing.GLn.exists_forall_apply_diagonal_zpow_eq`: a function on `N(K) \ GL_m(K) / GL_m(R)` can
  have arbitrary values at the matrices `ϖ ^ a`.
* `HeckeRing.GLn.finite_setOf_exists_apply_diagGL_zpow_mul_ne_zero`: a right `GL_m(R)`-invariant
  function supported on finitely many cosets is nonzero somewhere on `ϖ ^ a N(K)` for only finitely
  many `a`.
* `HeckeRing.GLn.finite_setOf_apply_diagGL_zpow_ne_zero`: such a function is nonzero at `ϖ ^ a` for
  only finitely many `a`.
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
  -- A power of `ϖ` with a negative exponent is not the image of an element of `R`.
  have hnonneg {c : ℤ} (t : Rˣ) (ht : Units.map (algebraMap R K) t = π ^ c) : 0 ≤ c := by
    have hdvd := (hinj.val_inv_zpow_mul_algebraMap_mem_range_iff hπ (-c) 1).1
      ⟨t, by simp [← ht]⟩
    by_contra! hc
    exact hϖ ((isUnit_pow_iff (by omega)).1 (isUnit_of_dvd_one hdvd))
  funext i
  have hdiag : Units.map (algebraMap R K) (UpperTriangularGroup.diag ⟨g, hgtri⟩ i) =
      π ^ (b i - a i) := by
    have hi := congrFun (congrArg UpperTriangularGroup.diag hmap) i
    simp only [map_mul, map_inv, hx, Pi.mul_apply, Pi.inv_apply] at hi
    rw [sub_eq_neg_add, _root_.zpow_add, _root_.zpow_neg, ← hi]
    ext
    simp
  have hab := hnonneg _ hdiag
  have hba := hnonneg (c := a i - b i) (UpperTriangularGroup.diag ⟨g, hgtri⟩ i)⁻¹
    (by rw [map_inv, hdiag, ← _root_.zpow_neg, neg_sub])
  omega

/-- For every function `F` on exponent vectors there is a function on `GL_m(K)`, left invariant
under the upper unitriangular matrices and right invariant under `GL_m(R)`, whose value at `ϖ ^ a`
is `F a`. -/
theorem exists_forall_apply_diagonal_zpow_eq [LinearOrder m] {V : Type*} (hϖ : ¬IsUnit ϖ)
    (hπ : algebraMap R K ϖ = π) (F : (m → ℤ) → V) :
    ∃ Ψ : GL m K → V, (∀ u ∈ upperUnitriangularGroup m K, ∀ g, Ψ (u * g) = Ψ g) ∧
      (∀ g, ∀ κ ∈ integralGL R K m, Ψ (g * κ) = Ψ g) ∧
      ∀ a, Ψ (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) = F a := by
  -- `P g a` says that `g` lies in `N(K) * ϖ ^ a * GL_m(R)`, and `Ψ g` is `F a` for such an `a`
  let P (g : GL m K) (a : m → ℤ) : Prop := ∃ u ∈ upperUnitriangularGroup m K,
    ∃ κ ∈ integralGL R K m, g = u * GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * κ
  have hP {g : GL m K} {a b : m → ℤ} (ha : P g a) (hb : P g b) : a = b := by
    obtain ⟨u, hu, κ, hκ, rfl⟩ := ha
    obtain ⟨v, hv, κ', hκ', h⟩ := hb
    have hconj (c : m → ℤ) {w : GL m K} (hw : w ∈ upperUnitriangularGroup m K) :=
      (Subgroup.mem_normalizer_iff''.1
        (UpperUnitriangularGroup.diagGL_mem_normalizer fun i ↦ π ^ c i) w).1 hw
    have key := mul_mem hκ (inv_mem hκ')
    rw [← inv_mul_eq_iff_eq_mul.2 ((eq_mul_inv_iff_mul_eq.2 h.symm).trans (mul_assoc _ _ _))]
      at key
    exact eq_of_diagGL_zpow_mul_inv_mul_mem_integralGL hϖ hπ (hconj a hu) (hconj b hv)
      (by simpa [mul_assoc] using key)
  refine ⟨fun g ↦ F (Classical.epsilon (P g)), fun v hv g ↦ ?_, fun g κ' hκ' ↦ ?_, fun a ↦ ?_⟩
  · refine congrArg (F <| Classical.epsilon ·) (funext fun a ↦ propext ⟨?_, ?_⟩)
    · rintro ⟨u, hu, κ, hκ, h⟩
      exact ⟨v⁻¹ * u, mul_mem (inv_mem hv) hu, κ, hκ, by
        rw [mul_assoc, mul_assoc, ← mul_assoc u, ← h, inv_mul_cancel_left]⟩
    · rintro ⟨u, hu, κ, hκ, rfl⟩
      exact ⟨v * u, mul_mem hv hu, κ, hκ, by simp only [mul_assoc]⟩
  · refine congrArg (F <| Classical.epsilon ·) (funext fun a ↦ propext ⟨?_, ?_⟩)
    · rintro ⟨u, hu, κ, hκ, h⟩
      exact ⟨u, hu, κ * κ'⁻¹, mul_mem hκ (inv_mem hκ'), by
        rw [← mul_assoc, ← h, mul_inv_cancel_right]⟩
    · rintro ⟨u, hu, κ, hκ, rfl⟩
      exact ⟨u, hu, κ * κ', mul_mem hκ hκ', by simp only [mul_assoc]⟩
  · have ha : P (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) a :=
      ⟨1, one_mem _, 1, one_mem _, by simp⟩
    exact congrArg F (hP (Classical.epsilon_spec ⟨a, ha⟩) ha)

/-- Let `f` be a function on `GL_m(K)` which is right invariant under the image of `GL_m(R)` and
supported on finitely many cosets. For only finitely many exponents `a` is `f` nonzero somewhere on
`ϖ ^ a N(K)`. Here `R` embeds in `K`, and `ϖ` is a non-unit of `R` which becomes a unit in `K`. -/
theorem finite_setOf_exists_apply_diagGL_zpow_mul_ne_zero [LinearOrder m] (hϖ : ¬IsUnit ϖ)
    (hπ : algebraMap R K ϖ = π) {X : Type*} [Zero X] {f : GL m K → X}
    (hf : ∀ g, ∀ k ∈ integralGL R K m, f (g * k) = f g)
    (hf_fin : (Function.support fun q : GL m K ⧸ integralGL R K m ↦ f q.out).Finite) :
    {a : m → ℤ | ∃ u ∈ upperUnitriangularGroup m K,
      f (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u) ≠ 0}.Finite := by
  choose! u hu using fun a (ha : a ∈ {a : m → ℤ | ∃ u ∈ upperUnitriangularGroup m K,
    f (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u) ≠ 0}) ↦ ha
  refine Set.Finite.of_finite_image (f := fun a ↦
    ((GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u a : GL m K) : GL m K ⧸ integralGL R K m))
    (hf_fin.subset ?_) fun a ha b hb hab ↦
      eq_of_diagGL_zpow_mul_inv_mul_mem_integralGL hϖ hπ (hu a ha).1 (hu b hb).1
        (QuotientGroup.eq.1 hab)
  rintro _ ⟨a, ha, rfl⟩
  exact (QuotientGroup.apply_out_mk hf _).trans_ne (hu a ha).2

/-- A function on `GL_m(K)` which is right invariant under the image of `GL_m(R)` and supported on
finitely many cosets is nonzero at `ϖ ^ a` for only finitely many `a`. Here `R` embeds in `K`, and
`ϖ` is a non-unit of `R` which becomes a unit in `K`. -/
theorem finite_setOf_apply_diagGL_zpow_ne_zero [DecidableEq m] (hϖ : ¬IsUnit ϖ)
    (hπ : algebraMap R K ϖ = π) {X : Type*} [Zero X] {f : GL m K → X}
    (hf : ∀ g, ∀ k ∈ integralGL R K m, f (g * k) = f g)
    (hf_fin : (Function.support fun q : GL m K ⧸ integralGL R K m ↦ f q.out).Finite) :
    {a : m → ℤ | f (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) ≠ 0}.Finite := by
  -- The statement does not depend on an order of `m`, so choose any.
  let : LinearOrder m := LinearOrder.lift' (Fintype.equivFin m) (Fintype.equivFin m).injective
  obtain rfl : ‹DecidableEq m› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  exact (finite_setOf_exists_apply_diagGL_zpow_mul_ne_zero hϖ hπ hf hf_fin).subset fun _ ha ↦
    ⟨1, one_mem _, by simpa using ha⟩

end HeckeRing.GLn
