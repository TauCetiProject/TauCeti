/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ResidueCharacter
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Bounds
import TauCeti.RingTheory.Norm.Embeddings
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.UnitQuotient
import TauCeti.NumberTheory.NumberField.CMField.IntegralNormOne
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.NumberTheory.MulChar.Circle

/-!
# Unit compatibility of the first theta-lift weight

The initial weight is the two-cutoff weight plus the common half-gap. At an integral
norm-one point, the two-cutoff weight contributes trivially because it is divisible by
the cyclotomic order. The contribution of the half-gap is a power of the relative norm
of the point to the quadratic base, which is one. The point is a `q₁`-th root of unity, so
every tame family trivial on the `q₁`-torsion of the residue fields is compatible with it.

## Main results

* `AdmissibleData.prod_hostEmbedding_zpow_initialLiftWeight_eq_one`: at an integral element `y`
  of the host with `y * conj y = 1`, the product over the labels `v` of `σ_v(y) ^ (-a · w₀(v))`
  is `1`.
* `AdmissibleData.prod_initialLiftWeight_mul_prod_residue_eq_one`: the weight and any tame family
  trivial on `q₁`-torsion are compatible on the integral principal norm-one points.
* `AdmissibleData.exists_hasWeightTamePart_initialLiftWeight`: hence, by the existence theorem
  `TauCeti.CMType.exists_hasWeightTamePart` at the host CM type, some character of the norm-one
  ideles, trivial on the principal ones, has that weight and tame part; for example the tame part
  `(ψ ^ q₂) ^ n` (`exists_hasWeightTamePart_initialLiftWeight_pow`).
* `AdmissibleData.exists_hasWeightTamePart_auxiliaryResidueChar`: the tame part `ω ^ n` for the
  residue characters `ω = D.auxiliaryResidueChar` of the auxiliary places, read on the
  completions (`completedAuxiliaryResidueChar`).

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

private theorem prod_hostEmbedding_hostRoot_pow_zpow_initialLiftWeight_eq_one (a : ℤ) (k : ℕ) :
    (∏ v : (ZMod (P.q₁ s))ˣ,
      P.hostEmbedding s v (P.hostRoot s ^ k) ^ (-a * D.initialLiftWeight v)) = 1 := by
  let e := Equiv.ofBijective (P.hostEmbedding s) (P.hostEmbedding_bijective s)
  have hζ := P.isPrimitiveRoot_hostRoot s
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
      rw [e.symm_apply_apply, Equiv.ofBijective_apply]
    _ = algebraMap P.baseField ℂ
        (Algebra.norm P.baseField (P.hostRoot s ^ k) ^ (-a * ((3 : ℤ) ^ D.e') ^ 8)) := by
      apply Algebra.prod_embeddings_zpow_eq_norm_zpow_of_modEq hpow
      intro σ
      have h := (Int.natCast_modEq_iff.mpr (D.initialLiftWeight_modEq (e.symm σ))).mul_left (-a)
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    _ = 1 := by
      simp [hζ.norm_eq_one hord.ne' (P.irreducible_cyclotomic_baseField s)]

/-- At an integral element `y` of the host with `y * conj y = 1`, the product over the labels
`v` of `σ_v(y) ^ (-a · w₀(v))` is `1`, where `w₀` is the initial lift weight. -/
theorem prod_hostEmbedding_zpow_initialLiftWeight_eq_one (a : ℤ) {y : E} (hy : IsIntegral ℤ y)
    (hc : y * complexConj E y = 1) :
    ∏ v : (ZMod (P.q₁ s))ˣ, P.hostEmbedding s v y ^ (-a * D.initialLiftWeight v) = 1 := by
  obtain ⟨k, -, hk⟩ := P.exists_hostRoot_pow_eq_of_isIntegral_of_mul_complexConj_eq_one s hy hc
  have h := D.prod_hostEmbedding_hostRoot_pow_zpow_initialLiftWeight_eq_one a k
  rwa [hk] at h

/-- An integral unit `u` of the host with `u * conj u = 1` is a root of unity, so its
`q₁`-th power is `1`. -/
theorem pow_q₁_eq_one_of_mul_complexConj_eq_one (u : (𝓞 E)ˣ)
    (hu : (u.val : E) * complexConj E (u.val : E) = 1) : u ^ P.q₁ s = 1 := by
  have hfin : IsOfFinOrder ((u.val : 𝓞 E) : E) :=
    IsCMField.isOfFinOrder_iff_isIntegral_and_mul_complexConj_eq_one.mpr
      ⟨RingOfIntegers.isIntegral_coe u.val, hu⟩
  apply Units.ext
  apply RingOfIntegers.coe_injective
  simpa using P.pow_q₁_eq_one_of_isOfFinOrder s hfin

/-- The weight `-a` times the initial lift weight is compatible with every tame family `ψ`
trivial on the `q₁`-torsion of the residue fields, on the integral principal norm-one points:
the condition for extension to an automorphic character. The residue characters `ψ` can be
taken at any finite set `Q` of places. -/
theorem prod_initialLiftWeight_mul_prod_residue_eq_one
    (a : ℤ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
    (hψ : ∀ w r, r ^ P.q₁ s = 1 → ψ w r = 1)
    (u : (𝓞 E)ˣ) (hu : (u.val : E) * complexConj E (u.val : E) = 1) :
    (∏ v : (ZMod (P.q₁ s))ˣ, P.hostEmbedding s v (u.val : E) ^ (-a * D.initialLiftWeight v)) *
      ∏ w : Q, (ψ w (w.val.integralUnitsReduction
        ⟨FiniteAdeleRing.unitEmbedding (𝓞 E) E (Units.map (algebraMap (𝓞 E) E : 𝓞 E →* E) u),
          FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u⟩) : ℂ) = 1 := by
  have harch :=
    D.prod_hostEmbedding_zpow_initialLiftWeight_eq_one a (RingOfIntegers.isIntegral_coe u.val) hu
  refine (congrArg (· * _) harch).trans ((one_mul _).trans (Finset.prod_eq_one fun w _ ↦ ?_))
  -- The reduction of `u` is `q₁`-torsion, since `u` is.
  have hx : (⟨_, FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u⟩ :
      FiniteAdeleRing.integralUnits (𝓞 E) E) ^ P.q₁ s = 1 :=
    Subtype.ext (by simp [← map_pow, D.pow_q₁_eq_one_of_mul_complexConj_eq_one u hu])
  rw [hψ w _ (by rw [← map_pow, hx, map_one]), Circle.coe_one]

open TauCeti.GlobalNumberFields in
/-- **Characters of weight `-a • w₀` and a given tame part**, where `w₀` is the initial lift
weight `D.initialLiftWeight` read through `hostPlaceEquiv`. For every integer `a` and every
family `ψ` of residue characters at a finite set `Q` of places, trivial on the `q₁`-torsion of
the residue fields, some continuous character of the norm-one ideles of the host, trivial on
the principal ones, has weight `-a • w₀` and tame part `ψ`, read in the host CM type. -/
theorem exists_hasWeightTamePart_initialLiftWeight
    (a : ℤ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
    (hψ : ∀ w r, r ^ P.q₁ s = 1 → ψ w r = 1) :
    ∃ χ : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
        (ideleNormMap (maximalRealSubfield E) E)) →ₜ* Circle,
      (∀ x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1) ∧
        (P.hostCMType s).HasWeightTamePart
          (fun w ↦ -a * D.initialLiftWeight (P.hostPlaceEquiv s w)) ψ χ := by
  refine TauCeti.CMType.exists_hasWeightTamePart _ _ _ fun u hU hu ↦ ?_
  -- `u` is the image of a unit `u'` of `𝓞 E`, a root of unity since its idele has norm one.
  obtain ⟨u', rfl⟩ := MonoidHom.mem_range.mp
    ((FiniteAdeleRing.comap_unitEmbedding_integralUnits (𝓞 E) E).le hu)
  have htor := u'.ideleNormMap_unitEmbedding_ringOfIntegers_eq_one_iff.mp (MonoidHom.mem_ker.mp hU)
  have hfin : IsOfFinOrder ((u' : 𝓞 E) : E) :=
    (algebraMap (𝓞 E) E).toMonoidHom.isOfFinOrder
      ((Units.coeHom _).isOfFinOrder ((CommGroup.mem_torsion _).mp htor))
  have hconj := (IsCMField.isOfFinOrder_iff_isIntegral_and_mul_complexConj_eq_one.mp hfin).2
  -- Read the labelled embeddings through `hostPlaceEquiv` and apply the compatibility.
  simp only [P.embedding_hostCMType, Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe,
    ← RingOfIntegers.coe_eq_algebraMap]
  rw [Fintype.prod_equiv (P.hostPlaceEquiv s) _
    (fun v ↦ P.hostEmbedding s v (u'.val : E) ^ (-a * D.initialLiftWeight v)) fun _ ↦ rfl]
  exact D.prod_initialLiftWeight_mul_prod_residue_eq_one a Q ψ hψ u' hconj

open TauCeti.GlobalNumberFields in
/-- The tame part `(ψ ^ q₂) ^ n`, for any residue characters `ψ`, is trivial on `q₁`-torsion
since `q₁ ∣ q₂`, so it is the tame part of a character of weight `-a • w₀`. -/
theorem exists_hasWeightTamePart_initialLiftWeight_pow
    (a n : ℤ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle) :
    ∃ χ : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
        (ideleNormMap (maximalRealSubfield E) E)) →ₜ* Circle,
      (∀ x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1) ∧
        (P.hostCMType s).HasWeightTamePart
          (fun w ↦ -a * D.initialLiftWeight (P.hostPlaceEquiv s w))
          (fun w ↦ (ψ w ^ P.q₂ s) ^ n) χ :=
  D.exists_hasWeightTamePart_initialLiftWeight a Q _ fun w r hr ↦ by
    obtain ⟨j, hj⟩ := (dvd_mul_right (P.q₁ s) P.d).trans (P.q₁_mul_d_dvd_q₂ s)
    simp [MonoidHom.pow_apply, ← map_pow, hj, pow_mul, hr]

/-- The residue character `ω_w` of the auxiliary places, read on the residue field of the
completion at `w` and restricted to its units, as a circle-valued character. -/
def completedAuxiliaryResidueChar (w : HeightOneSpectrum (𝓞 E)) :
    (IsLocalRing.ResidueField (w.adicCompletionIntegers E))ˣ →* Circle :=
  have : Finite (𝓞 E ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  (MulChar.mulEquivToCircleValuedHom isMulTorsion_of_finite
    (D.auxiliaryResidueChar w)).comp
    (Units.map (w.residueFieldEquivAdicCompletionIntegers (K := E)).symm.toMonoidHom)

/-- `ω_w`, read on the completion, is trivial on the `q₁`-torsion of the residue field. -/
theorem completedAuxiliaryResidueChar_apply_eq_one_of_pow_q₁_eq_one
    (w : HeightOneSpectrum (𝓞 E))
    {r : (IsLocalRing.ResidueField (w.adicCompletionIntegers E))ˣ} (hr : r ^ P.q₁ s = 1) :
    D.completedAuxiliaryResidueChar w r = 1 := by
  apply Circle.ext
  rw [completedAuxiliaryResidueChar, MonoidHom.comp_apply,
    MulChar.coe_mulEquivToCircleValuedHom_apply, Circle.coe_one]
  exact D.auxiliaryResidueChar_apply_eq_one_of_pow_q₁_eq_one w (by rw [← map_pow, hr, map_one])

open TauCeti.GlobalNumberFields in
/-- **Characters of weight `-a • w₀` and tame part `ω ^ n`.** For all integers `a` and `n`,
some continuous character of the norm-one ideles of the host, trivial on the principal ones,
has weight `-a • w₀` and tame part `ω ^ n`, where `ω` is the family `D.auxiliaryResidueChar`
at the auxiliary places, read on the residue fields of the completions. -/
theorem exists_hasWeightTamePart_auxiliaryResidueChar (a n : ℤ) :
    ∃ χ : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
        (ideleNormMap (maximalRealSubfield E) E)) →ₜ* Circle,
      (∀ x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1) ∧
        (P.hostCMType s).HasWeightTamePart
          (fun w ↦ -a * D.initialLiftWeight (P.hostPlaceEquiv s w))
          (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ n) χ :=
  D.exists_hasWeightTamePart_initialLiftWeight a _ _ fun w r hr ↦ by
    rw [MonoidHom.zpow_apply, D.completedAuxiliaryResidueChar_apply_eq_one_of_pow_q₁_eq_one w hr,
      one_zpow]

end TauCeti.OneSidedBound.AdmissibleData
