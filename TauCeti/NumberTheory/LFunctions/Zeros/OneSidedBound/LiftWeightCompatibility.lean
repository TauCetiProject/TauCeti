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
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Bounds
import TauCeti.RingTheory.Norm.Embeddings
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.UnitQuotient
import TauCeti.NumberTheory.NumberField.CMField.IntegralNormOne
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# Unit compatibility of the first theta-lift weight

The initial weight is the two-cutoff weight plus the common half-gap. At an integral
norm-one point, the two-cutoff weight contributes trivially because it is divisible by
the cyclotomic order. The contribution of the half-gap is a power of the relative norm
of the point to the quadratic base, which is one. Taking the `q₂`-th powers of the
residue characters kills the cyclotomic torsion since its order divides `q₂`.

## Main results

* `AdmissibleData.prod_hostEmbedding_zpow_initialLiftWeight_eq_one`: at an integral element `y`
  of the host with `y * conj y = 1`, the product over the labels `v` of `σ_v(y) ^ (-a · w₀(v))`
  is `1`.
* `AdmissibleData.prod_initialLiftWeight_mul_prod_residue_eq_one`: the weight and the tame part
  `(ψ ^ q₂) ^ n` are compatible on the integral principal norm-one points.
* `AdmissibleData.exists_hasWeightTamePart_initialLiftWeight`: hence, by the existence theorem
  `TauCeti.CMType.exists_hasWeightTamePart` at the host CM type, some character of the norm-one
  ideles, trivial on the principal ones, has that weight and tame part.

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

/-- The weight `-a` times the initial lift weight and the tame part `(ψ ^ q₂) ^ n` are
compatible on the integral principal norm-one points, as required for extension to an
automorphic character. The completed residue characters `ψ` can be taken at any finite set of
places. -/
theorem prod_initialLiftWeight_mul_prod_residue_eq_one
    (a n : ℤ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
    (u : (𝓞 E)ˣ) (hu : (u.val : E) * complexConj E (u.val : E) = 1) :
    (∏ v : (ZMod (P.q₁ s))ˣ, P.hostEmbedding s v (u.val : E) ^ (-a * D.initialLiftWeight v)) *
      (∏ w : Q, ((ψ w ^ P.q₂ s) (Units.map
        ((IsLocalRing.residue (w.val.adicCompletionIntegers E)).comp
          (algebraMap (𝓞 E) (w.val.adicCompletionIntegers E))) u) : ℂ) ^ n) = 1 := by
  rw [D.prod_hostEmbedding_zpow_initialLiftWeight_eq_one a (RingOfIntegers.isIntegral_coe u.val) hu,
    one_mul]
  obtain ⟨k, -, hk⟩ := P.exists_hostRoot_pow_eq_of_isIntegral_of_mul_complexConj_eq_one s
    (RingOfIntegers.isIntegral_coe u.val) hu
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

open TauCeti.GlobalNumberFields in
/-- **Characters of weight `-a • w₀` and tame part `(ψ ^ q₂) ^ n`**, where `w₀` is the initial
lift weight `D.initialLiftWeight` read through `hostPlaceEquiv`. For all integers `a` and `n` and
any residue characters `ψ` at a finite set `Q` of places, some continuous character of the
norm-one ideles of the host, trivial on the principal ones, has weight `-a • w₀` and tame part
`(ψ ^ q₂) ^ n`, read in the host CM type. -/
theorem exists_hasWeightTamePart_initialLiftWeight
    (a n : ℤ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle) :
    ∃ χ : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
        (ideleNormMap (maximalRealSubfield E) E)) →ₜ* Circle,
      (∀ x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1) ∧
        (P.hostCMType s).HasWeightTamePart
          (fun w ↦ -a * D.initialLiftWeight (P.hostPlaceEquiv s w))
          (fun w ↦ (ψ w ^ P.q₂ s) ^ n) χ := by
  refine TauCeti.CMType.exists_hasWeightTamePart _ _ _ fun u hU hu ↦ ?_
  -- `u` is the image of a unit `u'` of `𝓞 E`, a root of unity since its idele has norm one.
  obtain ⟨u', rfl⟩ := MonoidHom.mem_range.mp
    ((FiniteAdeleRing.comap_unitEmbedding_integralUnits (𝓞 E) E).le hu)
  have htor := u'.ideleNormMap_unitEmbedding_ringOfIntegers_eq_one_iff.mp (MonoidHom.mem_ker.mp hU)
  have hfin : IsOfFinOrder ((u' : 𝓞 E) : E) :=
    (algebraMap (𝓞 E) E).toMonoidHom.isOfFinOrder
      ((Units.coeHom _).isOfFinOrder ((CommGroup.mem_torsion _).mp htor))
  have hconj := (IsCMField.isOfFinOrder_iff_isIntegral_and_mul_complexConj_eq_one.mp hfin).2
  -- The labelled archimedean product is `1`, and each residue factor is trivial since
  -- `u' ^ q₂ = 1`.
  have hpow : Units.map (algebraMap (𝓞 E) E : 𝓞 E →* E) u' ^ P.q₂ s = 1 := by
    obtain ⟨j, hj⟩ := (dvd_mul_right (P.q₁ s) P.d).trans (P.q₁_mul_d_dvd_q₂ s)
    ext
    simp [hj, pow_mul, P.pow_q₁_eq_one_of_isOfFinOrder s hfin]
  simp only [P.embedding_hostCMType, Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe,
    ← RingOfIntegers.coe_eq_algebraMap]
  rw [Fintype.prod_equiv (P.hostPlaceEquiv s) _
    (fun v ↦ P.hostEmbedding s v (u'.val : E) ^ (-a * D.initialLiftWeight v)) fun _ ↦ rfl,
    D.prod_hostEmbedding_zpow_initialLiftWeight_eq_one a (RingOfIntegers.isIntegral_coe u'.val)
      hconj, one_mul]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  have hr : v.val.integralUnitsReduction ⟨_, hu⟩ ^ P.q₂ s = 1 := by
    have hx : (⟨_, hu⟩ : FiniteAdeleRing.integralUnits (𝓞 E) E) ^ P.q₂ s = 1 :=
      Subtype.ext (by simp [← map_pow, hpow])
    rw [← map_pow, hx, map_one]
  have h1 : ((ψ v ^ P.q₂ s) ^ n) (v.val.integralUnitsReduction ⟨_, hu⟩) = 1 := by
    simp [MonoidHom.pow_apply, ← map_pow, hr]
  rw [h1, Circle.coe_one]

end TauCeti.OneSidedBound.AdmissibleData
