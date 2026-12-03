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
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightBounds
import TauCeti.RingTheory.Norm.Embeddings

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

/-- At a large-cutoff label, the initial weight is the large cutoff plus the half-gap. -/
@[simp] theorem initialLiftWeight_of_mem {v : (ZMod (P.q₁ s))ˣ} (h : v ∈ D.bPlaces) :
    D.initialLiftWeight v = D.b + ((3 : ℕ) ^ D.e') ^ 8 := by
  simp [D.initialLiftWeight_def, h]

/-- At a small-cutoff label, the initial weight is the small cutoff plus the half-gap. -/
@[simp] theorem initialLiftWeight_of_notMem {v : (ZMod (P.q₁ s))ˣ} (h : v ∉ D.bPlaces) :
    D.initialLiftWeight v = x * D.b / D.x₁ + ((3 : ℕ) ^ D.e') ^ 8 := by
  simp [D.initialLiftWeight_def, h]

/-- Every initial weight is congruent to the common half-gap modulo the cyclotomic order. -/
theorem initialLiftWeight_modEq (v : (ZMod (P.q₁ s))ˣ) :
    D.initialLiftWeight v ≡ ((3 : ℕ) ^ D.e') ^ 8 [MOD P.q₁ s] := by
  have hx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have h := (dvd_and_cutoffWeight_mem_Icc (v ∈ D.bPlaces) hx₁ D.order_mul_dvd_b).1
  rw [D.initialLiftWeight_def]
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr h).add_right (((3 : ℕ) ^ D.e') ^ 8)

private theorem prod_hostEmbedding_pow_zpow_initialLiftWeight_eq_one (a : ℤ) (k : ℕ) :
    (∏ v : (ZMod (P.q₁ s))ˣ,
      P.hostEmbedding s v (P.hostRoot s ^ k) ^ (-a * D.initialLiftWeight v)) = 1 := by
  let : Normal P.baseField E := (P.instIsAbelianGaloisHostField s).toIsGalois.to_normal
  let e := (autEquivPow E (P.irreducible_cyclotomic_baseField s)).symm.toEquiv.trans
    (Normal.algHomEquivAut P.baseField ℂ E).symm
  have hζ := P.isPrimitiveRoot_hostRoot s
  have he (v : (ZMod (P.q₁ s))ˣ) : e v = P.hostEmbedding s v := by
    apply (hζ.powerBasis P.baseField).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen, P.hostEmbedding_hostRoot]
    change (algebraMap E ℂ) (((autEquivPow E (P.irreducible_cyclotomic_baseField s)).symm v)
      (P.hostRoot s)) = _
    rw [autEquivPow_apply_of_pow_eq_one E (P.irreducible_cyclotomic_baseField s) _ hζ.pow_eq_one]
    simp
  have hord : 2 < P.q₁ s := by
    have := P.le_q₀.trans (Nat.le_of_dvd (P.q₁_pos s) (P.q₀_dvd_q₁ s))
    omega
  have hpow : (P.hostRoot s ^ k) ^ P.q₁ s = 1 := by
    rw [pow_right_comm]
    simp [hζ.pow_eq_one]
  calc
    _ = ∏ σ : E →ₐ[P.baseField] ℂ,
        σ (P.hostRoot s ^ k) ^ (-a * D.initialLiftWeight (e.symm σ)) := by
      refine Fintype.prod_equiv e _ _ fun v ↦ ?_
      rw [e.symm_apply_apply, he]
    _ = algebraMap P.baseField ℂ
        (Algebra.norm P.baseField (P.hostRoot s ^ k) ^ (-a * ((3 : ℤ) ^ D.e') ^ 8)) := by
      apply Algebra.prod_embeddings_zpow_eq_norm_zpow_of_modEq hpow
      intro σ
      have h := (Int.natCast_modEq_iff.mpr (D.initialLiftWeight_modEq (e.symm σ))).mul_left (-a)
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    _ = 1 := by
      simp [hζ.norm_eq_one hord.ne' (P.irreducible_cyclotomic_baseField s)]

/-- The weight `-a • w₀` and tame part `(ψ ^ q₂) ^ n` are compatible on the integral
principal norm-one points, as required for extension to an automorphic character.
The completed residue characters `ψ` can be taken at any finite set of places. -/
theorem prod_initialLiftWeight_mul_prod_residue_eq_one
    (a n : ℤ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
    (u : (𝓞 E)ˣ) (hu : (u.val : E) * complexConj E (u.val : E) = 1) :
    (∏ v : (ZMod (P.q₁ s))ˣ, P.hostEmbedding s v (u.val : E) ^ (-a * D.initialLiftWeight v)) *
      (∏ w : Q, ((ψ w ^ P.q₂ s) (Units.map
        ((IsLocalRing.residue (w.val.adicCompletionIntegers E)).comp
          (algebraMap (𝓞 E) (w.val.adicCompletionIntegers E))) u) : ℂ) ^ n) = 1 := by
  obtain ⟨k, -, hk⟩ := P.exists_hostRoot_pow_eq_of_isIntegral_of_mul_complexConj_eq_one s
    (RingOfIntegers.isIntegral_coe u.val) hu
  have harch := D.prod_hostEmbedding_pow_zpow_initialLiftWeight_eq_one a k
  rw [hk] at harch
  rw [harch, one_mul]
  have hpow : u ^ P.q₁ s = 1 := by
    apply Units.ext
    apply RingOfIntegers.coe_injective
    simp [← hk, pow_right_comm (P.hostRoot s) k,
      (P.isPrimitiveRoot_hostRoot s).pow_eq_one]
  have hpow₂ : u ^ P.q₂ s = 1 := by
    obtain ⟨j, hj⟩ := (dvd_mul_right (P.q₁ s) P.d).trans (P.q₁_mul_d_dvd_q₂ s)
    rw [hj, pow_mul, hpow, one_pow]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  simp [MonoidHom.pow_apply, ← map_pow, hpow₂]

end TauCeti.OneSidedBound.AdmissibleData
