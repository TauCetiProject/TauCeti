/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.DiagonalCosetDegree
public import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Conjugation
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Generator

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing

/-!
# Checks: the `p`-adic comparison of the `p`-local integral Hecke ring

Small cases of the comparison `HeckeRing.GLn.pLocalSubringPadicEquiv` between Shimura's `p`-local
ring `R_p` and the integral local Hecke ring `H(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))`:

* in rank two, `T(1, p)` and its image, the double coset of `diag(1, p)` in `GL₂(ℚ_p)`, both have
  degree `p + 1`, which is `3` at `p = 2`;
* the central double cosets `T(p, …, p)` and `GL_n(ℤ_p) (p I) GL_n(ℤ_p)` have degree `1`, the
  comparison sends the first to the second, and in the rational local ring the latter times the
  double coset of `p⁻¹ I` is `1`;
* in rank one, the double cosets of the integral local ring are those of `p^e` with `e ≥ 0` and
  those of the rational local ring are those of `p^a` with `a ∈ ℤ`; `p⁻¹` lies in the rational
  local monoid `GL₁(ℚ_p)` but not in the integral one;
* the double coset `SL_n(ℤ) γ SL_n(ℤ)` is invariant under simultaneous sign changes of the rows
  and columns of `γ`, also by a sign matrix of determinant `-1`.
-/

public section

open HeckeRing.GLn TauCeti

namespace TauCeti.Examples.PadicComparison

variable (p : ℕ) [Fact p.Prime]

/-- The exponents `(0, 1)` of `diag(1, p)` are monotone. -/
theorem monotone_zero_one : Monotone (![0, 1] : Fin 2 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `T(1, p) = T(p⁰, p¹)` has degree `p + 1`. -/
theorem degree_diagCoset_one_p :
    (diagCoset (primePowDiag 2 p ![0, 1])).degree = p + 1 := by
  rw [HeckeRing.GL2.degree_diagCoset_of_ratio_eq_prime_pow p Fact.out _
    (isDvdChain_primePowDiag 2 p _ monotone_zero_one) 1 one_pos (by simp [primePowDiag_apply])]
  simp

/-- The double coset of `diag(1, p)` in the integral local Hecke ring of `GL₂` has degree
`p + 1`: it is the image of `T(1, p)` under the comparison, which preserves degrees. -/
theorem degree_padic_diag_one_p :
    (HeckeCoset.mk (GLPadicInt (Fin 2) p) (GLPadicInt (Fin 2) p)
      ⟨Matrix.GeneralLinearGroup.diagonal fun i ↦ padicPrimeUnit p ^ (![0, 1] : Fin 2 → ℕ) i,
        diagGL_padicPrimeUnit_pow_mem_padicIntEntries 2 p ![0, 1]⟩).degree = p + 1 := by
  have h := deg_pLocalSubringPadicEquiv 2 p
    ⟨_, diagElem_primePowDiag_mem_pLocalSubring 2 p ![0, 1]⟩
  rw [pLocalSubringPadicEquiv_diagElem 2 p, LeftCosetModule.deg_single] at h
  simp only [diagElem_def, LeftCosetModule.deg_single, degree_diagCoset_one_p, nsmul_eq_mul,
    mul_one] at h
  exact_mod_cast h

/-- **Rank two, global side**: `T(1, p)` has degree `p + 1`. -/
example : (diagCoset (primePowDiag 2 p ![0, 1])).degree = p + 1 :=
  degree_diagCoset_one_p p

/-- **Rank two, local side**: the double coset of `diag(1, p)` has degree `p + 1`. -/
example : (HeckeCoset.mk (GLPadicInt (Fin 2) p) (GLPadicInt (Fin 2) p)
      ⟨Matrix.GeneralLinearGroup.diagonal fun i ↦ padicPrimeUnit p ^ (![0, 1] : Fin 2 → ℕ) i,
        diagGL_padicPrimeUnit_pow_mem_padicIntEntries 2 p ![0, 1]⟩).degree = p + 1 :=
  degree_padic_diag_one_p p

/-- At `p = 2`, `T(1, 2)` has degree `3`. -/
example : (diagCoset (primePowDiag 2 2 ![0, 1])).degree = 3 :=
  degree_diagCoset_one_p 2

/-- At `p = 2`, the double coset of `diag(1, 2)` in `GL₂(ℚ_2)` has degree `3`. -/
example : (HeckeCoset.mk (GLPadicInt (Fin 2) 2) (GLPadicInt (Fin 2) 2)
      ⟨Matrix.GeneralLinearGroup.diagonal fun i ↦ padicPrimeUnit 2 ^ (![0, 1] : Fin 2 → ℕ) i,
        diagGL_padicPrimeUnit_pow_mem_padicIntEntries 2 2 ![0, 1]⟩).degree = 3 :=
  degree_padic_diag_one_p 2

/-- **The central coset, global side**: `T(p, …, p)` has degree `1`. -/
example (n : ℕ) : (diagCoset (primePowDiag n p fun _ ↦ 1)).degree = 1 := by
  rw [primePowDiag_one]
  exact degree_diagCoset_const n p

/-- **The central coset, local side**: `GL_n(ℤ_p) (p I) GL_n(ℤ_p)` has degree `1`, since `p I` is
central. -/
example (n : ℕ) : (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
    ⟨padicScalar n p, padicScalar_mem_padicIntEntries n p⟩).degree = 1 := by
  rw [HeckeCoset.degree_mk, Subgroup.conjAct_pointwise_smul_eq_self
    (Subgroup.center_le_normalizer _ (padicScalar_mem_center n p)), Subgroup.relIndex_self]

/-- **The central coset in the localization**: in the rational local Hecke ring, the double
coset of `p I` times the double coset of `p⁻¹ I` is `1`. -/
example (n : ℕ) :
    padicIntegralToRationalRingHom n p ℤ (HeckeCosetModule.single ℤ
        (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
          ⟨padicScalar n p, padicScalar_mem_padicIntEntries n p⟩) 1) *
      HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨(padicScalar n p)⁻¹, Submonoid.mem_top _⟩) 1 = 1 := by
  rw [← padicScalarElem_def, ← val_padicScalarUnit, ← val_inv_padicScalarUnit, Units.mul_inv]

/-- **The localization generator**: the comparison sends `T(p, …, p)` to the double coset of
`p I`, whose image in the rational local Hecke ring is the unit `padicScalarUnit`. -/
example (n : ℕ) [NeZero n] :
    padicIntegralToRationalRingHom n p ℤ
        (pLocalSubringPadicEquiv n p ⟨heckeGen n p (Fin.rev 0), heckeGen_mem_pLocalSubring n p _⟩) =
      padicScalarUnit n p ℤ := by
  rw [pLocalSubringPadicEquiv_heckeGen_rev_zero, val_padicScalarUnit]

/-- **Rank one, integral side**: every double coset of the integral local Hecke ring of `GL₁` is
that of `p^e` for some `e ≥ 0`. -/
example (D : HeckeCoset (padicIntEntries (Fin 1) p) (GLPadicInt (Fin 1) p)
    (GLPadicInt (Fin 1) p)) :
    ∃ e : Fin 1 → ℕ, D = HeckeCoset.mk _ _ ⟨Matrix.GeneralLinearGroup.diagonal fun i ↦
        padicPrimeUnit p ^ e i,
      diagGL_padicPrimeUnit_pow_mem_padicIntEntries 1 p e⟩ :=
  let ⟨e, _, he⟩ := exists_monotone_eq_mk_diagGL 1 p D
  ⟨e, he⟩

/-- **Rank one, rational side**: every element of `GL₁(ℚ_p)` lies in the double coset of `p^a`
for some `a ∈ ℤ`. -/
example (g : GL (Fin 1) ℚ_[p]) : ∃ a : ℤ, g ∈ DoubleCoset.doubleCoset
    (Matrix.GeneralLinearGroup.diagonal fun _ ↦ padicPrimeUnit p ^ a) (GLPadicInt (Fin 1) p)
        (GLPadicInt (Fin 1) p) := by
  obtain ⟨a, -, ha⟩ := exists_monotone_mem_doubleCoset_diagGL_zpow
    (PadicInt.irreducible_p (p := p)) (π := padicPrimeUnit p)
    (by rw [coe_padicPrimeUnit, map_natCast]) g
  have hconst : (fun i : Fin 1 ↦ padicPrimeUnit p ^ a i) = fun _ ↦ padicPrimeUnit p ^ a 0 :=
    funext fun i ↦ by rw [Subsingleton.elim i 0]
  rw [hconst, ← integralGL, ← glPadicInt_eq_integralGL] at ha
  exact ⟨a 0, ha⟩

/-- **Rank one, `p⁻¹`**: the scalar `p⁻¹` does not have entries in `ℤ_p`. -/
example : (padicScalar 1 p)⁻¹ ∉ padicIntEntries (Fin 1) p :=
  padicScalar_inv_notMem_padicIntEntries 1 p

/-- **Rank one, `p⁻¹`**: the scalar `p⁻¹` lies in the rational local monoid `GL₁(ℚ_p)`. -/
example : (padicScalar 1 p)⁻¹ ∈ (⊤ : Submonoid (GL (Fin 1) ℚ_[p])) :=
  Submonoid.mem_top _

/-- **Simultaneous sign changes**: conjugating `γ ∈ Δ` by a sign matrix `s = diag(±1)`, also when
`det s = -1`, does not change its double coset `SL_n(ℤ) γ SL_n(ℤ)`. -/
example (n : ℕ) (ε : Fin n → ℤˣ) (γ : posDetInt n) :
    HeckeCoset.mk (SLnZ n) (SLnZ n)
        ⟨Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)
            (Matrix.GeneralLinearGroup.diagonal ε) * γ *
            (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)
                (Matrix.GeneralLinearGroup.diagonal ε))⁻¹,
          mul_mul_inv_mem_posDetInt n (map_intCast_mem_GLnZ n _) γ.property⟩ =
      HeckeCoset.mk (SLnZ n) (SLnZ n) γ :=
  mk_mul_mul_inv_of_mem_GLnZ (map_intCast_mem_GLnZ n _) γ

end TauCeti.Examples.PadicComparison
