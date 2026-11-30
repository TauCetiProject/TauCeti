/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightBounds
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.IntegralNormOne

/-!
# Unit compatibility of the first theta-lift weight

The initial weight is the two-cutoff weight plus the common half-gap. At an integral
norm-one point, the two-cutoff weight contributes trivially because it is divisible by
the cyclotomic order. The contribution of the half-gap is a power of the relative norm
of the point to the quadratic base, which is one. Taking the `q₂`-th powers of the
residue characters kills the cyclotomic torsion since its order divides `q₂`.

The compatibility calculation is that of `New.Data.exists_char_hasWeight` and
`New.Data.prod_phi_zeta_pow_pow_liftWeight_zero_eq_one` in
[lsernau/grh-lean, `New/Derivatives/Field/ChosenPlaces.lean`][short-proof]. The unit
compatibility condition for algebraic Hecke characters is classical (Weil, *On a certain type
of characters of the idèle-class group of an algebraic number-field*, 1956).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/ChosenPlaces.lean
-/

public noncomputable section

open IntermediateField IsDedekindDomain IsCyclotomicExtension NumberField NumberField.IsCMField
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e
local notation "E" => P.hostField s

/-- The initial lift weight at a cyclotomic place label: the base weight at that place
plus one half-gap. -/
def initialLiftWeight (v : (ZMod (P.q₁ s))ˣ) : ℕ :=
  (if v ∈ D.bPlaces then D.b else x * D.b / D.x₁) + ((3 : ℕ) ^ D.e') ^ 8

/-- The initial lift weight is the large or small cutoff weight, shifted by the same half-gap. -/
theorem initialLiftWeight_def (v : (ZMod (P.q₁ s))ˣ) :
    D.initialLiftWeight v =
      (if v ∈ D.bPlaces then D.b else x * D.b / D.x₁) + ((3 : ℕ) ^ D.e') ^ 8 := (rfl)

private theorem initialLiftWeight_modEq (v : (ZMod (P.q₁ s))ˣ) :
    D.initialLiftWeight v ≡ ((3 : ℕ) ^ D.e') ^ 8 [MOD P.q₁ s] := by
  have hx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have h := (dvd_and_cutoffWeight_mem_Icc (v ∈ D.bPlaces) hx₁ D.order_mul_dvd_b).1
  rw [D.initialLiftWeight_def]
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr h).add_right (((3 : ℕ) ^ D.e') ^ 8)

-- Classify the integral norm-one point in the fixed complex realization of the host.
private theorem exists_hostRoot_pow_eq [IsCMField E] {u : E} (hu : IsIntegral ℤ u)
    (hu₁ : u * complexConj E u = 1) : ∃ k : ℕ, P.hostRoot s ^ k = u := by
  have hD : P.d % 4 = 3 := by have := P.d_mod_eight; omega
  have heven : Even (P.q₁ s) := even_iff_two_dvd.mpr (P.two_dvd_q₀.trans (P.q₀_dvd_q₁ s))
  have ht := (isOfFinOrder_iff_isIntegral_and_mul_complexConj_eq_one).mpr ⟨hu, hu₁⟩
  let f := (E).val
  have hx : (P.baseRoot : ℂ) ^ 2 = (Multiquadratic.oddPrimeDiscriminant P.d : ℂ) := by
    rw [Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three hD]
    simpa only [map_pow, map_neg, map_natCast, Int.cast_neg, Int.cast_natCast,
      IntermediateField.algebraMap_apply] using congrArg (algebraMap P.baseField ℂ) P.baseRoot_sq
  have hmem : (u : ℂ) ∈ ℚ⟮(P.hostRoot s : ℂ)⟯ ⊔ ℚ⟮(P.baseRoot : ℂ)⟯ := by
    rw [sup_comm, P.coe_hostRoot, P.coe_baseRoot, ← P.baseField_eq_adjoin,
      ← P.hostField_restrictScalars]
    exact u.property
  obtain ⟨j, -, hj⟩ := ((P.isPrimitiveRoot_hostRoot s).map_of_injective
    f.injective).eq_pow_of_mem_sup_adjoin_of_sq_eq_oddPrimeDiscriminant heven
    P.prime_d (by have := P.sixty_four_lt_d; omega) hx (f.toMonoidHom.isOfFinOrder ht) hmem
  exact ⟨j, f.injective ((map_pow f _ _).trans hj)⟩

private theorem prod_hostEmbedding_pow_zpow_initialLiftWeight_eq_one (a : ℤ) (k : ℕ) :
    (∏ v : (ZMod (P.q₁ s))ˣ,
      P.hostEmbedding s v (P.hostRoot s ^ k) ^ (-a * D.initialLiftWeight v)) = 1 := by
  have hord : 2 < P.q₁ s := by
    have := P.le_q₀.trans (Nat.le_of_dvd (P.q₁_pos s) (P.q₀_dvd_q₁ s))
    omega
  let hζ := P.isPrimitiveRoot_hostRoot s
  let e := (autEquivPow E (P.irreducible_cyclotomic_baseField s)).symm
  have hprod : (∏ v : (ZMod (P.q₁ s))ˣ, P.hostEmbedding s v (P.hostRoot s)) = 1 := by
    calc
      _ = ∏ g : E ≃ₐ[P.baseField] E, (E).val (g (P.hostRoot s)) := by
        refine Fintype.prod_equiv e.toEquiv _ _ fun v ↦ ?_
        rw [P.hostEmbedding_hostRoot,
          autEquivPow_apply_of_pow_eq_one E (P.irreducible_cyclotomic_baseField s) _ hζ.pow_eq_one,
          map_pow]
        have he : autEquivPow E (P.irreducible_cyclotomic_baseField s) (e.toEquiv v) = v :=
          (autEquivPow E (P.irreducible_cyclotomic_baseField s)).apply_symm_apply v
        rw [he, coe_val]
      _ = 1 := by
        rw [← map_prod (E).val, ← Algebra.norm_eq_prod_automorphisms,
          hζ.norm_eq_one hord.ne' (P.irreducible_cyclotomic_baseField s), map_one, map_one]
  calc
    _ = ∏ v : (ZMod (P.q₁ s))ˣ,
        P.hostEmbedding s v (P.hostRoot s ^ k) ^ (-a * ((3 : ℤ) ^ D.e') ^ 8) := by
      refine Finset.prod_congr rfl ?_
      intro v _
      apply TauCeti.zpow_eq_zpow_of_modEq (n := P.q₁ s)
      · rw [← map_pow, pow_right_comm, hζ.pow_eq_one, one_pow, map_one]
      · have h := (Int.natCast_modEq_iff.mpr (D.initialLiftWeight_modEq v)).mul_left (-a)
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    _ = 1 := by
      simp only [map_pow]
      rw [Finset.prod_zpow, Finset.prod_pow, hprod, one_pow, one_zpow]

/-- The weight `-a • w₀` and tame part `(ψ ^ q₂) ^ n` are compatible on the integral
principal norm-one points, as required for extension to an automorphic character.
The completed residue characters `ψ` can be taken at any finite set of places. -/
theorem prod_initialLiftWeight_mul_prod_residue_eq_one [IsCMField E]
    (a n : ℤ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
    (u : (𝓞 E)ˣ) (hu : (u.val : E) * complexConj E (u.val : E) = 1) :
    (∏ v : (ZMod (P.q₁ s))ˣ, P.hostEmbedding s v (u.val : E) ^ (-a * D.initialLiftWeight v)) *
      (∏ w : Q, ((ψ w ^ P.q₂ s) (Units.map
        ((IsLocalRing.residue (w.val.adicCompletionIntegers E)).comp
          (algebraMap (𝓞 E) (w.val.adicCompletionIntegers E))) u) : ℂ) ^ n) = 1 := by
  obtain ⟨k, hk⟩ := D.exists_hostRoot_pow_eq (RingOfIntegers.isIntegral_coe u.val) hu
  have harch := D.prod_hostEmbedding_pow_zpow_initialLiftWeight_eq_one a k
  rw [hk] at harch
  rw [harch, one_mul]
  have hpow : u ^ P.q₁ s = 1 := by
    apply Units.ext
    apply RingOfIntegers.coe_injective
    rw [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one, ← hk,
      pow_right_comm, (P.isPrimitiveRoot_hostRoot s).pow_eq_one, one_pow]
  have hpow₂ : u ^ P.q₂ s = 1 := by
    obtain ⟨j, hj⟩ := (dvd_mul_right (P.q₁ s) P.d).trans (P.q₁_mul_d_dvd_q₂ s)
    rw [hj, pow_mul, hpow, one_pow]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  rw [MonoidHom.pow_apply, ← map_pow (ψ w), ← map_pow (Units.map _), hpow₂,
    map_one, map_one, Circle.coe_one, one_zpow]

end TauCeti.OneSidedBound.AdmissibleData
