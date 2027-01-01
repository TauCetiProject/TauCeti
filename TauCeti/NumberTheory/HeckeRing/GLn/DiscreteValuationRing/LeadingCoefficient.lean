/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.HeckeRing.Multiplicity.Basic
import TauCeti.LinearAlgebra.Matrix.ChainConjugate
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Support
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Valuation

/-!
# The leading coefficient of a product of double cosets of `GL_n(R)`

Let `R` be a discrete valuation ring with fraction field `K`, let `ϖ ≠ 0` be an element of `R`, for
example a uniformizer, and let `a` and `b` be increasing vectors of integers. The double coset of
`ϖ^(a + b)` occurs in the product of the double cosets of `ϖ^a` and `ϖ^b` for `GL_n(R)` with
multiplicity one (`HeckeRing.GLn.multiplicity_diagonal_zpow_add`). For `SL_n(ℤ)` and positive
divisibility chains this is `HeckeRing.GLn.diagElem_mul_apply_diagCoset_mul`.

The multiplicity counts the left cosets `σ ϖ^a GL_n(R)` in the double coset of `ϖ^a` for which
`σ ϖ^a τ ϖ^b` lies in `ϖ^(a + b) GL_n(R)` for some `τ` in `GL_n(R)`. The coset of `σ = 1` is the
only one, by `Matrix.dvd_apply_mul_of_dvd_mul_diagonal_mul_diagonal_apply`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, §3.2, the proof of
  Theorem 3.20.
-/

public section

open DoubleCoset Matrix TauCeti

namespace HeckeRing.GLn

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {n : ℕ} {ϖ : R} {π : Kˣ}

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- Powers `π ^ a i` with `c ≤ a i`, as `π ^ c` times a diagonal matrix over `R`. -/
private theorem coe_diagonal_zpow_eq_smul (hπ : algebraMap R K ϖ = π) {a : Fin n → ℤ} {c : ℤ}
    (hc : ∀ i, c ≤ a i) : (GeneralLinearGroup.diagonal fun i ↦ π ^ a i : GL (Fin n) K).val =
      ((π ^ c : Kˣ) : K) • (diagonal fun i ↦ ϖ ^ (a i - c).toNat).map (algebraMap R K) := by
  have h : (GeneralLinearGroup.diagonal fun i ↦ π ^ a i : GL (Fin n) K) =
      GeneralLinearGroup.scalar (Fin n) (π ^ c) *
        GeneralLinearGroup.diagonal fun i ↦ π ^ ((a i - c).toNat : ℤ) := by
    simp only [← diagGL_zpow_add_const, Int.toNat_of_nonneg (sub_nonneg.2 (hc _)), sub_add_cancel]
  rw [h, Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, ← smul_eq_diagonal_mul,
    coe_diagGL_zpow_natCast hπ]

/-- **A product landing in `ϖ^(a + b) GL_n(R)` has a trivial first factor.** If
`σ ϖ^a τ ϖ^b = ϖ^a ϖ^b γ` with `σ`, `τ`, `γ` in `GL_n(R)` and `a`, `b` increasing, then
`ϖ^(-a) σ ϖ^a` lies in `GL_n(R)`. -/
private theorem diagonal_zpow_inv_mul_mul_mem (hπ : algebraMap R K ϖ = π)
    {a b : Fin n → ℤ} (ha : Monotone a) (hb : Monotone b) {σ τ γ : GL (Fin n) K}
    (hσ : σ ∈ integralGL R K (Fin n)) (hτ : τ ∈ integralGL R K (Fin n))
    (hγ : γ ∈ integralGL R K (Fin n))
    (h : σ * (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) * τ *
        (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) =
      (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) *
        (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) * γ) :
    (GeneralLinearGroup.diagonal fun i ↦ π ^ a i)⁻¹ * σ *
      (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) ∈ integralGL R K (Fin n) := by
  have hϖ : ϖ ≠ 0 := by
    rintro rfl
    exact π.ne_zero (hπ.symm.trans (map_zero _))
  obtain ⟨c, hc⟩ := (Set.finite_range a).bddBelow
  obtain ⟨d, hd⟩ := (Set.finite_range b).bddBelow
  replace hc (i) : c ≤ a i := hc ⟨i, rfl⟩
  replace hd (i) : d ≤ b i := hd ⟨i, rfl⟩
  have hdet := ((IsDiscreteValuationRing.integers_valuation_maximalIdeal
    (R := R) K).mem_range_map_algebraMap_iff.1 hσ).2
  obtain ⟨σ, rfl⟩ := hσ
  obtain ⟨τ, rfl⟩ := hτ
  obtain ⟨γ, rfl⟩ := hγ
  -- after division by `π ^ c` and `π ^ d` this is an equation of matrices over `R`
  have hR : σ.val * diagonal (fun i ↦ ϖ ^ (a i - c).toNat) * τ.val *
      diagonal (fun i ↦ ϖ ^ (b i - d).toNat) = diagonal (fun i ↦ ϖ ^ (a i - c).toNat) *
        diagonal (fun i ↦ ϖ ^ (b i - d).toNat) * γ.val := by
    refine Matrix.map_injective (IsFractionRing.injective R K)
      (smul_right_injective _ (π ^ c * π ^ d : Kˣ).ne_zero ?_)
    have h' := congrArg Units.val h
    simp only [Units.val_mul, coe_diagonal_zpow_eq_smul hπ hc, coe_diagonal_zpow_eq_smul hπ hd,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul] at h'
    simpa [Matrix.map_mul, mul_comm, GeneralLinearGroup.val_map_apply] using h'
  have key := dvd_apply_mul_of_dvd_mul_diagonal_mul_diagonal_apply (σ := σ.val) (τ := τ.val)
    (a := fun i ↦ ϖ ^ (a i - c).toNat) (b := fun i ↦ ϖ ^ (b i - d).toNat)
    (fun i j hij ↦ pow_dvd_pow _ (Int.toNat_le_toNat (sub_le_sub_right (ha hij) c)))
    (fun i j hij ↦ pow_dvd_pow _ (Int.toNat_le_toNat (sub_le_sub_right (hb hij) d)))
    (fun _ ↦ pow_ne_zero _ hϖ) (fun _ ↦ pow_ne_zero _ hϖ)
    (isUnits_det_units σ) (isUnits_det_units τ) fun i j ↦ by
      rw [hR, diagonal_mul_diagonal, diagonal_mul]
      exact dvd_mul_right _ _
  refine (IsDiscreteValuationRing.integers_valuation_maximalIdeal
    (R := R) K).mem_range_map_algebraMap_iff.2 ⟨fun i j ↦ ?_, ?_⟩
  · obtain ⟨r, hr⟩ := key i j
    have h1 := congrFun₂ (coe_diagonal_zpow_eq_smul (n := n) hπ hc)
    have h2 (i) : ((π ^ a i : Kˣ) : K) = (π ^ c : Kˣ) * algebraMap R K (ϖ ^ (a i - c).toNat) := by
      simpa using h1 i i
    have h3 : (((π ^ a i)⁻¹ : Kˣ) : K) * algebraMap R K (σ.val i j) * (π ^ a j : Kˣ) =
        algebraMap R K r := by
      rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul, h2, h2, mul_left_comm, ← map_mul, hr, map_mul,
        mul_assoc]
    rw [diagGL_inv_mul_mul_apply, GeneralLinearGroup.map_apply, h3]
    exact (IsDiscreteValuationRing.integers_valuation_maximalIdeal K).map_le_one r
  · rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj']
    exact hdet

/-- **The leading coefficient of a product of double cosets of `GL_n(R)`.** For increasing `a` and
`b`, the double coset of `ϖ^(a + b)` occurs in the product of those of `ϖ^a` and `ϖ^b` with
multiplicity one. The residue field of `R` may be infinite. -/
theorem multiplicity_diagonal_zpow_add (hπ : algebraMap R K ϖ = π) {a b : Fin n → ℤ}
    (ha : Monotone a) (hb : Monotone b) :
    multiplicity (integralGL R K (Fin n)) (integralGL R K (Fin n)) (integralGL R K (Fin n))
      (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)
      (GeneralLinearGroup.diagonal fun i ↦ π ^ (a + b) i) = 1 := by
  have hab : (GeneralLinearGroup.diagonal fun i ↦ π ^ (a + b) i) =
      (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) *
        GeneralLinearGroup.diagonal fun i ↦ π ^ b i := by
    simp only [← map_mul, Pi.mul_def, Pi.add_apply, _root_.zpow_add]
  rw [hab]
  set x := GeneralLinearGroup.diagonal fun i ↦ π ^ a i
  set y := GeneralLinearGroup.diagonal fun i ↦ π ^ b i
  rw [multiplicity_def]
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, nonempty_multiplicity_fibre_iff.2 <|
    mem_doubleCoset.2 ⟨x, mem_doubleCoset_self _ _ x, 1, one_mem _, (mul_one _).symm⟩⟩
  -- the first component of a pair in the fibre is the class of `1`
  have key {i : DecompQuotient (integralGL R K (Fin n)) (integralGL R K (Fin n)) x}
      {j : DecompQuotient (integralGL R K (Fin n)) (integralGL R K (Fin n)) y}
      (h : ((i.out : GL (Fin n) K) * x * ((j.out : GL (Fin n) K) * y) :
        GL (Fin n) K ⧸ integralGL R K (Fin n)) = (x * y : GL (Fin n) K)) :
      ((i.out : GL (Fin n) K) * x : GL (Fin n) K ⧸ integralGL R K (Fin n)) = x := by
    refine (QuotientGroup.eq.2 ?_).symm
    rw [← mul_assoc]
    refine diagonal_zpow_inv_mul_mul_mem hπ ha hb i.out.property j.out.property
      (inv_mem (QuotientGroup.eq.1 h)) ?_
    simp only [x, y]
    group
  rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩
  obtain rfl : i₁ = i₂ := mk_out_mul_injective _ _ _ ((key h₁).trans (key h₂).symm)
  obtain rfl : j₁ = j₂ := snd_eq_of_fst_eq h₁ h₂
  rfl

end HeckeRing.GLn
