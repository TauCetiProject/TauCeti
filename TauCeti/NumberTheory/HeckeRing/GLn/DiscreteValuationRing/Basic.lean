/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing

import TauCeti.GroupTheory.Coset.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair
import TauCeti.NumberTheory.HeckeRing.GLn.UnitriangularCosets
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Integral points of `GL_ι` over a discrete valuation ring and diagonal matrices

Let `R` be a discrete valuation ring with uniformizer `ϖ`, `K` an `R`-algebra in which `ϖ` maps to
the unit `π`, and `ι` a finite index type. For a predicate `p` on `ι` let `d` be `π` at the indices
satisfying `p` and `1` at the others. Conjugation `γ ↦ diag(d)⁻¹ γ diag(d)` divides the entries
`γ_{ab}` with `p a` and `¬ p b` by `π`, multiplies those with `¬ p a` and `p b` by `π` and fixes the
others. So it sends an element `γ` of `GL_ι(R)` back into `GL_ι(R)` when the entries of the first
kind lie in the maximal ideal (`HeckeRing.GLn.diagGL_inv_mul_map_mul_mem_integralGL`). The
minuscule double cosets (`TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule`) and
the stabiliser of a line
(`TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.LineParahoric.Basic`) use this
integrality step. More generally, `diag(π ^ λ)⁻¹ γ diag(π ^ λ)` is integral for an integer vector
`λ` if `ϖ ^ (λ_a - λ_b)` divides `γ_{ab}` whenever `λ_b ≤ λ_a`
(`HeckeRing.GLn.diagGL_zpow_inv_mul_map_mul_mem_integralGL`).

If `K` is the fraction field of `R` and `ι` is linearly ordered, then every element of `GL_ι(K)` is
the product of an upper unitriangular matrix, a diagonal matrix of powers of `π` and an element of
`GL_ι(R)`: this is the Iwasawa decomposition (`HeckeRing.GLn.exists_eq_mul_diagonal_zpow_mul`). The
powers of `π` are determined by the left coset of `GL_ι(R)`, and the unitriangular matrix up to
right multiplication by integral ones (`HeckeRing.GLn.bijective_mk_diagGL_zpow_mul_out`).

## Main results

* `HeckeRing.GLn.diagGL_zpow_inv_mul_map_mul_mem_integralGL`: `diag(π ^ λ)⁻¹ γ diag(π ^ λ)` is
  integral when `ϖ ^ (λ_a - λ_b)` divides `γ_{ab}` for all `a`, `b` with `λ_b ≤ λ_a`.
* `HeckeRing.GLn.diagGL_inv_mul_map_mul_mem_integralGL`: for `d` equal to `π` on a set of indices
  and to `1` off it, `diag(d)⁻¹ γ diag(d)` is integral when the entries `γ_{ab}` with `a` in the
  set and `b` outside it lie in the maximal ideal.
* `HeckeRing.GLn.exists_diagonal_eq_diagonal_zpow_mul`: an invertible diagonal matrix is the product
  of a diagonal matrix of powers of `π` and an element of `GL_ι(R)`.
* `HeckeRing.GLn.exists_eq_upperTriangular_mul`: over a valuation ring, every element of `GL_ι(K)`
  is the product of an upper triangular matrix and an element of `GL_ι(R)`.
* `HeckeRing.GLn.exists_eq_mul_diagonal_zpow_mul`: the Iwasawa decomposition
  `GL_ι(K) = ⋃_λ N(K) π^λ GL_ι(R)`.
* `HeckeRing.GLn.bijective_mk_diagGL_zpow_mul_out`: the cosets of `GL_ι(R)` in Iwasawa coordinates.
-/

public section

open Matrix IsLocalRing TauCeti

namespace HeckeRing.GLn

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {ϖ : R} {π : Kˣ}

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- **Integral conjugates by a diagonal matrix of powers.** Conjugation by `π ^ λ` keeps an element
`γ` of `GL_ι(R)` integral if `ϖ ^ (λ_a - λ_b)` divides the entry `γ_{ab}` whenever `λ_b ≤ λ_a`. -/
theorem diagGL_zpow_inv_mul_map_mul_mem_integralGL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hinj : Function.Injective (algebraMap R K)) (hπ : algebraMap R K ϖ = π) {lam : ι → ℤ}
    {γ : GL ι R}
    (h : ∀ a b, lam b ≤ lam a → ϖ ^ (lam a - lam b).toNat ∣ (γ : Matrix ι ι R) a b) :
    (GeneralLinearGroup.diagonal fun a ↦ π ^ lam a)⁻¹ * GeneralLinearGroup.map (algebraMap R K) γ *
      GeneralLinearGroup.diagonal (fun a ↦ π ^ lam a) ∈ integralGL R K ι := by
  -- every entry `π ^ (λ_b - λ_a) γ_{ab}` of the conjugate lies in `R`
  have hent (a b : ι) : ∃ r : R, algebraMap R K r =
      (((GeneralLinearGroup.diagonal fun a ↦ π ^ lam a)⁻¹ *
        GeneralLinearGroup.map (algebraMap R K) γ *
          GeneralLinearGroup.diagonal (fun a ↦ π ^ lam a) : GL ι K) : Matrix ι ι K) a b := by
    rw [diagGL_inv_mul_mul_apply, GeneralLinearGroup.map_apply]
    rcases le_total (lam b) (lam a) with hab | hab
    · obtain ⟨c, hc⟩ := h a b hab
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hab)
      refine ⟨c, ?_⟩
      rw [hc, hd, Int.toNat_natCast, map_mul, map_pow, hπ,
        show lam a = lam b + d by omega, _root_.zpow_add, zpow_natCast]
      simp
      field_simp
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hab)
      refine ⟨ϖ ^ d * (γ : Matrix ι ι R) a b, ?_⟩
      rw [map_mul, map_pow, hπ, show lam b = lam a + d by omega, _root_.zpow_add, zpow_natCast]
      simp
      field_simp
  choose A hA using hent
  exact inv_mul_map_mul_mem_integralGL_of_map_eq hinj (A := Matrix.of A) (by ext a b; exact hA a b)

/-- **Integral conjugates by a diagonal matrix.** Let `d` be `π` at the indices satisfying `p` and
`1` at the others. Conjugation `γ ↦ diag(d)⁻¹ γ diag(d)` divides the entries `γ_{ab}` with `p a`
and `¬ p b` by `π`, multiplies those with `¬ p a` and `p b` by `π` and fixes the others, so for
`γ ∈ GL_ι(R)` whose entries of the first kind lie in the maximal ideal it lands in `GL_ι(R)`. -/
theorem diagGL_inv_mul_map_mul_mem_integralGL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (p : ι → Prop) [DecidablePred p]
    {γ : GL ι R} (h : ∀ a b, p a → ¬ p b → (γ : Matrix ι ι R) a b ∈ maximalIdeal R) :
    (GeneralLinearGroup.diagonal fun a ↦ if p a then π else 1)⁻¹ *
        GeneralLinearGroup.map (algebraMap R K) γ *
          GeneralLinearGroup.diagonal (fun a ↦ if p a then π else 1) ∈ integralGL R K ι := by
  have key := diagGL_zpow_inv_mul_map_mul_mem_integralGL (lam := fun a ↦ if p a then 1 else 0)
    (γ := γ) (IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ) hπ fun a b _ ↦ by
      by_cases ha : p a <;> by_cases hb : p b <;> simp only [ha, hb, ite_true, ite_false]
      case neg => simpa [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] using h a b ha hb
      all_goals simp
  have hlam (a : ι) : π ^ (if p a then 1 else 0 : ℤ) = if p a then π else 1 := by split <;> simp
  simpa only [hlam] using key

/-- Every invertible diagonal matrix over the fraction field is the product of a diagonal matrix of
powers of the uniformizer and an element of `GL_ι(R)`. -/
theorem exists_diagonal_eq_diagonal_zpow_mul [IsFractionRing R K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (t : ι → Kˣ) :
    ∃ l : ι → ℤ, ∃ κ ∈ integralGL R K ι,
      GeneralLinearGroup.diagonal t = GeneralLinearGroup.diagonal (fun i ↦ π ^ l i) * κ := by
  choose l w hwl using fun i ↦
    IsDiscreteValuationRing.exists_eq_zpow_mul_unitsMap_algebraMap hϖ hπ.symm (t i)
  refine ⟨l, _, ⟨GeneralLinearGroup.diagonal w, rfl⟩, ?_⟩
  rw [map_diagGL, ← map_mul]
  exact congrArg _ (funext hwl)

omit [IsDiscreteValuationRing R] in
variable (R) in
/-- **The Iwasawa decomposition over a valuation ring.** Every element of `GL_ι(K)` is the product
of an upper triangular matrix and an element of `GL_ι(R)`, for `K` the fraction field of a valuation
ring `R`. -/
theorem exists_eq_upperTriangular_mul [ValuationRing R] [IsFractionRing R K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] (g : GL ι K) :
    ∃ b ∈ upperTriangularGroup ι K, ∃ κ ∈ integralGL R K ι, g = b * κ := by
  obtain ⟨κ, hκ⟩ := ValuationRing.exists_mul_map_blockTriangular R (id : ι → ι) (g : Matrix ι ι K)
  exact ⟨g * GeneralLinearGroup.map (algebraMap R K) κ, UpperTriangularGroup.mem_iff.2 hκ,
    _, inv_mem ⟨κ, rfl⟩, (mul_inv_cancel_right _ _).symm⟩

/-- **The Iwasawa decomposition** `GL_ι(K) = ⋃_λ N(K) π^λ GL_ι(R)`, with `N` the group of upper
unitriangular matrices and `λ` running over the integer vectors. -/
theorem exists_eq_mul_diagonal_zpow_mul [IsFractionRing R K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (g : GL ι K) :
    ∃ u ∈ upperUnitriangularGroup ι K, ∃ l : ι → ℤ, ∃ κ ∈ integralGL R K ι,
      g = u * GeneralLinearGroup.diagonal (fun i ↦ π ^ l i) * κ := by
  obtain ⟨b, hb, κ, hκ, rfl⟩ := exists_eq_upperTriangular_mul R g
  lift b to upperTriangularGroup ι K using hb
  obtain ⟨l, κ', hκ', hd⟩ :=
    exists_diagonal_eq_diagonal_zpow_mul hϖ hπ (UpperTriangularGroup.diag b)
  refine ⟨b * (GeneralLinearGroup.diagonal (UpperTriangularGroup.diag b))⁻¹,
    (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff b _).2 rfl, l,
    κ' * κ, mul_mem hκ' hκ, ?_⟩
  rw [hd]
  group

/-- **The cosets of `GL_m(R)` in `GL_m(K)`, by the Iwasawa decomposition.** For a uniformizer `ϖ`,
every left coset of `GL_m(R)` contains `ϖ ^ a * u` for exactly one `a : m → ℤ` and one coset `u` of
`N(R)` in the upper unitriangular group `N(K)`. -/
theorem bijective_mk_diagGL_zpow_mul_out [IsFractionRing R K] {m : Type*} [Fintype m]
    [LinearOrder m] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    Function.Bijective fun p : (m → ℤ) × (upperUnitriangularGroup m K ⧸
        (integralGL R K m).subgroupOf (upperUnitriangularGroup m K)) ↦
      ((GeneralLinearGroup.diagonal (fun i ↦ π ^ p.1 i) * (p.2.out : GL m K) : GL m K) :
        GL m K ⧸ integralGL R K m) := by
  refine ⟨fun ⟨a, u⟩ ⟨b, v⟩ h ↦ ?_, fun q ↦ ?_⟩
  · have h := QuotientGroup.eq.1 h
    obtain rfl : a = b := eq_of_diagGL_zpow_mul_inv_mul_mem_integralGL hϖ.not_isUnit hπ
      u.out.property v.out.property h
    exact Prod.ext rfl (QuotientGroup.eq_of_out_inv_mul_out_mem (by simpa [mul_assoc] using h))
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u, hu, a, k, hk, rfl⟩ := exists_eq_mul_diagonal_zpow_mul hϖ hπ g
    set d := GeneralLinearGroup.diagonal fun i ↦ π ^ a i
    obtain ⟨v, hv⟩ := QuotientGroup.exists_out_inv_mul_mem (Set.mul_mem_mul
      ((Subgroup.mem_normalizer_iff''.1 (UpperUnitriangularGroup.diagGL_mem_normalizer _) u).1 hu :
        d⁻¹ * u * d ∈ upperUnitriangularGroup m K) hk)
    exact ⟨(a, v), QuotientGroup.eq.2 (by simpa [d, mul_assoc] using hv)⟩

end HeckeRing.GLn

end
