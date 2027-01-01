/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ResidueCharacter
public import TauCeti.NumberTheory.ModularForms.ThetaLift.LiftCharacters
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Bounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Admissible
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Row.Budget
import TauCeti.RingTheory.Norm.Embeddings
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.UnitQuotient
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM

/-!
# Unit compatibility of the first theta-lift weight

The initial weight is the two-cutoff weight plus the common half-gap. At an integral
norm-one point, the two-cutoff weight contributes trivially because it is divisible by
the cyclotomic order. The contribution of the half-gap is a power of the relative norm
of the point to the quadratic base, which is one. The point is a `q₁`-th root of unity, so
every tame family trivial on the `q₁`-torsion of the residue fields is compatible with it.

## Main definitions

* `AdmissibleData.liftWeight`: the lift-weight parameter `κ_j = w₀ + j Δ` of the `j`-th lift; the
  character of the `j`-th lift has weight `-κ_j`.
* `AdmissibleData.chiZero` (`χ₀`) and `AdmissibleData.chiM` (`χ_M`): fixed characters of weight
  `-w₀` with trivial tame part, and of weight `0` with tame part `ω`, with their specifications
  `hasWeightTamePart_chiZero`, `hasWeightTamePart_chiM`, `chiZero_apply_eq_one` and
  `chiM_apply_eq_one`.
* `AdmissibleData.untwistedLiftChar` (`μ_j⁰ = χ₀ (υ^{-Δ} χ_M)^j`): the character of lift `j` at
  the trivial twist, `ThetaLift.untwistedLiftCharacter` of `χ₀`, `υ` and `χ_M`, with
  `hasWeightTamePart_untwistedLiftChar` (weight `-κ_j`, tame part `ω ^ j`), its form
  `hasWeightTamePart_untwistedLiftChar_of_weight` for `υ` of arbitrary weight,
  `hasWeightTamePart_untwistedLiftChar_mul_untwistedLiftChar` (weight `-(κ_i + κ_j)`, tame part
  `ω ^ (i + j)`) and
  `untwistedLiftChar_add_div_untwistedLiftChar` (`μ_{i+n}⁰ / μ_i⁰ = (υ^{-Δ} χ_M)^n`, of weight
  `-n Δ` and tame part `ω ^ n` by `hasWeightTamePart_zpow_mul_chiM_pow`).

## Main results

* `AdmissibleData.liftWeight_eq_cutoffWeight_add`: `κ_j(v) = cutoffWeight v + (2 j + 1) g`, with
  half-gap `g = (3 ^ D.e') ^ 8`.
* `AdmissibleData.cutoffWeight_add_five_mul_rank_le_liftWeight`:
  `cutoffWeight v + 5 · 3 ^ D.e' ≤ κ_j(v)`.
* `AdmissibleData.liftWeight_le_cutoffWeight_add_pow`: `κ_j(v) ≤ cutoffWeight v + x ^ 42` for
  `j ≤ 2 m`.
* `AdmissibleData.two_mul_sq_add_lt_liftWeight`: `2 g ² + 5 · 3 ^ D.e' < κ_j(v)`.

* `AdmissibleData.prod_hostEmbedding_zpow_initialLiftWeight_eq_one`: at a `q₁`th root of unity
  `y` of the host, the product over the labels `v` of `σ_v(y) ^ (-a · w₀(v))` is `1`.
* `AdmissibleData.prod_initialLiftWeight_mul_prod_residue_eq_one`: the weight and any tame family
  trivial on `q₁`-torsion are compatible on the units `u` of `𝓞 E` with `u ^ q₁ = 1`, which are
  the integral principal norm-one points.
* `AdmissibleData.exists_hasWeightTamePart_initialLiftWeight`: hence, by the existence theorem
  `TauCeti.CMType.exists_hasWeightTamePart` at the host CM type, some character of the norm-one
  ideles, trivial on the principal ones, has that weight and tame part.
* `AdmissibleData.exists_hasWeightTamePart_auxiliaryResidueChar`: the tame part `ω ^ n` for the
  residue characters `ω = D.auxiliaryResidueChar` of the auxiliary places, read on the
  completions (`completedAuxiliaryResidueChar`).

The compatibility calculation is that of `New.Data.exists_char_hasWeight` and
`New.Data.prod_phi_zeta_pow_pow_liftWeight_zero_eq_one` in
[lsernau/grh-lean, `New/Derivatives/Field/ChosenPlaces.lean`][short-proof]. The unit
compatibility condition for algebraic Hecke characters is classical (Weil, *On a certain type
of characters of the idèle-class group of an algebraic number-field*, 1956). The lift weight
`liftWeight` follows `New.Data.liftWeight` and `New.Data.shiftedWeight` in
[`New/Reduction/Data/AdmissibleData.lean`][lift-weight] of grh-lean.
The quotient `untwistedLiftChar_add_div_untwistedLiftChar` is adapted from
`New.Data.quotientPair_character` in `src/New/Determinant/Chain/Moduli.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/ChosenPlaces.lean
[lift-weight]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean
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

/-- The lift-weight parameter `κ_j = κ + (j + 1/2) Δ = w₀ + j Δ` of the `j`-th lift at a place
label (the character of the `j`-th lift has weight `-κ_j`), where `w₀ = κ + Δ / 2` is the
initial lift weight and `Δ / 2 = (3 ^ D.e') ^ 8` the half-gap. -/
def liftWeight (j : ℕ) (v : (ZMod (P.q₁ s))ˣ) : ℕ :=
  D.initialLiftWeight v + 2 * j * ((3 : ℕ) ^ D.e') ^ 8

/-- The defining formula of `AdmissibleData.liftWeight`. -/
theorem liftWeight_def (j : ℕ) (v : (ZMod (P.q₁ s))ˣ) :
    D.liftWeight j v = D.initialLiftWeight v + 2 * j * ((3 : ℕ) ^ D.e') ^ 8 :=
  (rfl)

/-- At step `0` the lift weight is the initial lift weight `w₀`. -/
@[simp] theorem liftWeight_zero (v : (ZMod (P.q₁ s))ˣ) :
    D.liftWeight 0 v = D.initialLiftWeight v := by
  simp [liftWeight_def]

/-- The lift weight is the cutoff weight plus `2 j + 1` half-gaps. -/
theorem liftWeight_eq_cutoffWeight_add (j : ℕ) (v : (ZMod (P.q₁ s))ˣ) :
    D.liftWeight j v = D.cutoffWeight v + (2 * j + 1) * ((3 : ℕ) ^ D.e') ^ 8 := by
  rw [liftWeight_def, initialLiftWeight_def, cutoffWeight_def]
  ring

/-- Every lift weight exceeds the cutoff weight by at least `5 r`, with rank `r = 3 ^ D.e'`. -/
theorem cutoffWeight_add_five_mul_rank_le_liftWeight (j : ℕ) (v : (ZMod (P.q₁ s))ˣ) :
    D.cutoffWeight v + 5 * 3 ^ D.e' ≤ D.liftWeight j v := by
  rw [D.liftWeight_eq_cutoffWeight_add]
  have h5 := D.five_mul_rank_le_halfGap
  have hg : ((3 : ℕ) ^ D.e') ^ 8 ≤ (2 * j + 1) * ((3 : ℕ) ^ D.e') ^ 8 :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

/-- Through lift index `2 m`, the lift weight exceeds the cutoff weight by at most `x ^ 42`. -/
theorem liftWeight_le_cutoffWeight_add_pow {j : ℕ} (hj : j ≤ 2 * 2 ^ D.e)
    (v : (ZMod (P.q₁ s))ˣ) :
    D.liftWeight j v ≤ D.cutoffWeight v + x ^ 42 := by
  rw [D.liftWeight_eq_cutoffWeight_add]
  exact (D.shiftedWeight_mem_Icc (D.cutoffWeight v) (by omega : 2 * j ≤ 4 * 2 ^ D.e)).2

/-- Every lift weight exceeds `2 g ² + 5 r`, with rank `r = 3 ^ D.e'` and half-gap `g = r ^ 8`. -/
theorem two_mul_sq_add_lt_liftWeight (j : ℕ) (v : (ZMod (P.q₁ s))ˣ) :
    2 * (((3 : ℕ) ^ D.e') ^ 8) ^ 2 + 5 * 3 ^ D.e' < D.liftWeight j v := by
  have hx : 3 ^ 8 ≤ x := D.three_pow_eight_le_cutoff
  have hg := D.halfGap_le_pow_forty_one
  have hκ : x ^ 100 ≤ x * D.b / D.x₁ := (OneSidedBound.cutoffWeight_mem_Icc (k := 100) D.x_pos
    (D.pow_x_le_x₁_of_le (by norm_num)) (D.pow_x₁_le_b_of_le (by norm_num))).1
  have hw : x * D.b / D.x₁ ≤ D.liftWeight j v := by
    have := (D.cutoffWeight_mem_Icc v).1
    rw [D.liftWeight_eq_cutoffWeight_add]
    omega
  have h41 : x ^ 41 ≤ x ^ 96 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h16 : (((3 : ℕ) ^ D.e') ^ 8) ^ 2 ≤ x ^ 96 := (Nat.pow_le_pow_left hg 2).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num))
  have hr : 3 ^ D.e' ≤ x ^ 96 := ((Nat.le_self_pow (n := 8) (by norm_num) _).trans hg).trans h41
  have h4 : 8 ≤ x ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hx 4)
  have hpos : 0 < x ^ 96 := by positivity
  have h100 : x ^ 100 = x ^ 4 * x ^ 96 := by rw [← pow_add]
  rw [h100] at hκ
  nlinarith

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

/-- At a `q₁`th root of unity `y` of the host, the product over the labels `v` of
`σ_v(y) ^ (-a · w₀(v))` is `1`, where `w₀` is the initial lift weight. -/
theorem prod_hostEmbedding_zpow_initialLiftWeight_eq_one (a : ℤ) {y : E}
    (hy : y ^ P.q₁ s = 1) :
    ∏ v : (ZMod (P.q₁ s))ˣ, P.hostEmbedding s v y ^ (-a * D.initialLiftWeight v) = 1 := by
  obtain ⟨k, -, rfl⟩ := (P.isPrimitiveRoot_hostRoot s).eq_pow_of_pow_eq_one hy
  exact D.prod_hostEmbedding_hostRoot_pow_zpow_initialLiftWeight_eq_one a k

/-- The weight `-a` times the initial lift weight is compatible with every tame family `ψ`
trivial on the `q₁`-torsion of the residue fields, on the units `u` of `𝓞 E` with
`u ^ q₁ = 1`: the condition for extension to an automorphic character. The residue characters
`ψ` can be taken at any finite set `Q` of places. -/
theorem prod_initialLiftWeight_mul_prod_residue_eq_one
    (a : ℤ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
    (hψ : ∀ w r, r ^ P.q₁ s = 1 → ψ w r = 1)
    (u : (𝓞 E)ˣ) (hu : u ^ P.q₁ s = 1) :
    (∏ v : (ZMod (P.q₁ s))ˣ, P.hostEmbedding s v (u.val : E) ^ (-a * D.initialLiftWeight v)) *
      ∏ w : Q, (ψ w (w.val.integralUnitsReduction
        ⟨FiniteAdeleRing.unitEmbedding (𝓞 E) E (Units.map (algebraMap (𝓞 E) E : 𝓞 E →* E) u),
          FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u⟩) : ℂ) = 1 := by
  have harch := D.prod_hostEmbedding_zpow_initialLiftWeight_eq_one a (y := (u.val : E))
    (by simpa using congrArg (fun x : (𝓞 E)ˣ ↦ (x : E)) hu)
  refine (congrArg (· * _) harch).trans ((one_mul _).trans (Finset.prod_eq_one fun w _ ↦ ?_))
  have hx : (⟨_, FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u⟩ :
      FiniteAdeleRing.integralUnits (𝓞 E) E) ^ P.q₁ s = 1 :=
    Subtype.ext (by simp [← map_pow, hu])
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
  obtain ⟨u', rfl, hfin⟩ :=
    exists_isOfFinOrder_of_ideleNormMap_unitEmbedding_eq_one (MonoidHom.mem_ker.mp hU) hu
  have hq : u' ^ P.q₁ s = 1 := NumberField.Units.coe_injective E <| by
    beta_reduce
    rw [NumberField.Units.coe_pow, NumberField.Units.coe_one]
    exact P.pow_q₁_eq_one_of_isOfFinOrder s hfin
  -- Read the labelled embeddings through `hostPlaceEquiv` and apply the compatibility.
  simp only [P.embedding_hostCMType, Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe,
    ← RingOfIntegers.coe_eq_algebraMap]
  rw [Fintype.prod_equiv (P.hostPlaceEquiv s) _
    (fun v ↦ P.hostEmbedding s v (u'.val : E) ^ (-a * D.initialLiftWeight v)) fun _ ↦ rfl]
  exact D.prod_initialLiftWeight_mul_prod_residue_eq_one a Q ψ hψ u' hq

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
    rw [pow_apply, D.completedAuxiliaryResidueChar_apply_eq_one_of_pow_q₁_eq_one w hr,
      one_zpow]

open TauCeti.GlobalNumberFields in
/-- `χ₀`: a fixed character of the norm-one ideles of the host, trivial on the principal ones,
of weight `-w₀` and trivial tame part (the case `(a, n) = (1, 0)`). -/
def chiZero : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (ideleNormMap (maximalRealSubfield E) E)) →ₜ* Circle :=
  (D.exists_hasWeightTamePart_auxiliaryResidueChar 1 0).choose

open TauCeti.GlobalNumberFields in
/-- `χ₀` is trivial on the principal norm-one ideles. -/
theorem chiZero_apply_eq_one {x : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (ideleNormMap (maximalRealSubfield E) E))}
    (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) : D.chiZero x = 1 :=
  (D.exists_hasWeightTamePart_auxiliaryResidueChar 1 0).choose_spec.1 x hx

/-- `χ₀` has weight `-w₀` and trivial tame part at the auxiliary places. -/
theorem hasWeightTamePart_chiZero :
    (P.hostCMType s).HasWeightTamePart
      (fun w ↦ -(D.initialLiftWeight (P.hostPlaceEquiv s w) : ℤ))
      (fun _ : D.auxiliaryPrimePlaces ↦ 1) D.chiZero := by
  rw [chiZero]
  simpa only [neg_one_mul, zpow_zero] using
    (D.exists_hasWeightTamePart_auxiliaryResidueChar 1 0).choose_spec.2

open TauCeti.GlobalNumberFields in
/-- `χ_M`: a fixed character of the norm-one ideles of the host, trivial on the principal ones,
of weight `0` and tame part `ω` (the case `(a, n) = (0, 1)`). -/
def chiM : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (ideleNormMap (maximalRealSubfield E) E)) →ₜ* Circle :=
  (D.exists_hasWeightTamePart_auxiliaryResidueChar 0 1).choose

open TauCeti.GlobalNumberFields in
/-- `χ_M` is trivial on the principal norm-one ideles. -/
theorem chiM_apply_eq_one {x : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (ideleNormMap (maximalRealSubfield E) E))}
    (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) : D.chiM x = 1 :=
  (D.exists_hasWeightTamePart_auxiliaryResidueChar 0 1).choose_spec.1 x hx

/-- `χ_M` has weight `0` and tame part `ω` at the auxiliary places. -/
theorem hasWeightTamePart_chiM :
    (P.hostCMType s).HasWeightTamePart (fun _ ↦ 0)
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w) D.chiM := by
  rw [chiM]
  simpa only [neg_zero, zero_mul, zpow_one] using
    (D.exists_hasWeightTamePart_auxiliaryResidueChar 0 1).choose_spec.2

/-- The `k`-th power of `χ_M` has weight zero and tame part `ω ^ k` at the auxiliary places. -/
theorem hasWeightTamePart_chiM_zpow (k : ℤ) :
    (P.hostCMType s).HasWeightTamePart 0
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ k) (D.chiM ^ k) := by
  have hψ := funext fun w : D.auxiliaryPrimePlaces ↦
    Pi.pow_apply (fun u : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar u) k w
  simpa only [← Pi.zero_def, smul_zero, hψ] using D.hasWeightTamePart_chiM.zpow k

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (GlobalNumberFields.ideleNormMap (maximalRealSubfield E) E))

/-- `κ_j ≤ 2b` for `j ≤ 2m`. -/
theorem liftWeight_le_two_mul_b {j : ℕ} (hj : j ≤ 2 * 2 ^ D.e) (v : (ZMod (P.q₁ s))ˣ) :
    D.liftWeight j v ≤ 2 * D.b := by
  have hx₁ := D.x_le_x₁_and_x₁_le_b.1
  have h := D.shiftedWeight_le_two_mul (i := 2 * j)
    (dvd_and_cutoffWeight_mem_Icc (v ∈ D.bPlaces) hx₁ D.order_mul_dvd_b).2.2 (by omega)
  linarith [D.liftWeight_def j v, D.initialLiftWeight_def v]

/-- `μ_j⁰ = χ₀ (υ^{-Δ} χ_M)^j` with `Δ = 2 (3 ^ e') ^ 8`, the character of lift `j` at the trivial
twist: `TauCeti.ThetaLift.untwistedLiftCharacter` of `χ₀`, `υ` and `χ_M`. -/
def untwistedLiftChar (υ : U →ₜ* Circle) (j : ℕ) : U →ₜ* Circle :=
  ThetaLift.untwistedLiftCharacter (((3 : ℕ) ^ D.e') ^ 8) j D.chiZero υ D.chiM

/-- `μ_j⁰` is `ThetaLift.untwistedLiftCharacter` of `χ₀`, `υ` and `χ_M`. -/
@[simp] theorem untwistedLiftChar_def (υ : U →ₜ* Circle) (j : ℕ) :
    D.untwistedLiftChar υ j =
      ThetaLift.untwistedLiftCharacter (((3 : ℕ) ^ D.e') ^ 8) j D.chiZero υ D.chiM := (rfl)

/-- `μ_j⁰` is trivial at a principal point where `υ` is trivial. -/
theorem untwistedLiftChar_apply_eq_one_of_mem_principalSubgroup {υ : U →ₜ* Circle} (j : ℕ)
    {y : U} (hy : y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) (hυ : υ y = 1) :
    D.untwistedLiftChar υ j y = 1 :=
  ThetaLift.untwistedLiftCharacter_apply_eq_one _ j (D.chiZero_apply_eq_one hy) hυ
    (D.chiM_apply_eq_one hy)

/-- The quotient `μ_{i+n}⁰ / μ_i⁰` is `(υ ^ (-Δ) χ_M) ^ n` with `Δ = 2 (3 ^ e') ^ 8`, for every
`i`. -/
theorem untwistedLiftChar_add_div_untwistedLiftChar (υ : U →ₜ* Circle) (i n : ℕ) :
    D.untwistedLiftChar υ (i + n) / D.untwistedLiftChar υ i =
      (υ ^ (-(2 * ((((3 : ℕ) ^ D.e') ^ 8 : ℕ) : ℤ))) * D.chiM) ^ n := by
  ext y
  simp [pow_apply, div_apply, ContinuousMonoidHom.zpow_apply, pow_add, ← mul_assoc]

/-- If `υ` has weight `e` and trivial tame part, `(υ ^ (-Δ) χ_M) ^ n` with `Δ = 2 (3 ^ e') ^ 8`
has weight `-n Δ e` and tame part `ω ^ n`. -/
theorem hasWeightTamePart_zpow_mul_chiM_pow_of_weight {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType s).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ) (n : ℕ) :
    (P.hostCMType s).HasWeightTamePart
      (fun w ↦ -((2 * n * ((3 : ℕ) ^ D.e') ^ 8 : ℕ) : ℤ) * e w)
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ n)
      ((υ ^ (-(2 * ((((3 : ℕ) ^ D.e') ^ 8 : ℕ) : ℤ))) * D.chiM) ^ n) := by
  convert ((hυ.zpow (-(2 * ((((3 : ℕ) ^ D.e') ^ 8 : ℕ) : ℤ)))).mul D.hasWeightTamePart_chiM).pow n
    using 1
  · funext w; simp; ring
  · funext w; simp

/-- If `υ` has weight one and trivial tame part, `(υ ^ (-Δ) χ_M) ^ n` with `Δ = 2 (3 ^ e') ^ 8`
has weight `-n Δ` and tame part `ω ^ n`. -/
theorem hasWeightTamePart_zpow_mul_chiM_pow {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType s).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ) (n : ℕ) :
    (P.hostCMType s).HasWeightTamePart (fun _ ↦ -((2 * n * ((3 : ℕ) ^ D.e') ^ 8 : ℕ) : ℤ))
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ n)
      ((υ ^ (-(2 * ((((3 : ℕ) ^ D.e') ^ 8 : ℕ) : ℤ))) * D.chiM) ^ n) := by
  simpa only [Pi.one_apply, mul_one] using D.hasWeightTamePart_zpow_mul_chiM_pow_of_weight hυ n

/-- If `υ` has weight `e` and trivial tame part, `μ_j⁰` has weight `-(w₀ + j Δ e)`, with `w₀` the
initial lift weight and `Δ = 2 (3 ^ e') ^ 8`, and tame part `ω ^ j`. -/
theorem hasWeightTamePart_untwistedLiftChar_of_weight {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType s).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ) (j : ℕ) :
    (P.hostCMType s).HasWeightTamePart
      (fun w ↦ -((D.initialLiftWeight (P.hostPlaceEquiv s w) : ℤ) +
        (2 * j * ((3 : ℕ) ^ D.e') ^ 8 : ℕ) * e w))
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ j)
      (D.untwistedLiftChar υ j) := by
  have h : D.untwistedLiftChar υ j = D.chiZero *
      (υ ^ (-(2 * ((((3 : ℕ) ^ D.e') ^ 8 : ℕ) : ℤ))) * D.chiM) ^ j := by
    ext x; simp [pow_apply, ContinuousMonoidHom.zpow_apply]
  rw [h]
  convert D.hasWeightTamePart_chiZero.mul (D.hasWeightTamePart_zpow_mul_chiM_pow_of_weight hυ j)
    using 1
  · funext w; simp; ring
  · funext w; simp

/-- If `υ` has weight one and trivial tame part, `μ_j⁰` has weight `-κ_j` and tame part `ω ^ j`. -/
theorem hasWeightTamePart_untwistedLiftChar {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType s).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ) (j : ℕ) :
    (P.hostCMType s).HasWeightTamePart
      (fun w ↦ -(D.liftWeight j (P.hostPlaceEquiv s w) : ℤ))
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ j)
      (D.untwistedLiftChar υ j) := by
  convert D.hasWeightTamePart_untwistedLiftChar_of_weight hυ j using 1
  funext w
  simp [liftWeight_def]

/-- If `υ` has weight one and trivial tame part, `μ_i⁰ μ_j⁰` has weight `-(κ_i + κ_j)` and tame
part `ω ^ (i + j)`. -/
theorem hasWeightTamePart_untwistedLiftChar_mul_untwistedLiftChar {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType s).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ) (i j : ℕ) :
    (P.hostCMType s).HasWeightTamePart
      (fun w ↦ -((D.liftWeight i (P.hostPlaceEquiv s w) +
        D.liftWeight j (P.hostPlaceEquiv s w) : ℕ) : ℤ))
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ (i + j))
      (D.untwistedLiftChar υ i * D.untwistedLiftChar υ j) := by
  convert (D.hasWeightTamePart_untwistedLiftChar hυ i).mul
    (D.hasWeightTamePart_untwistedLiftChar hυ j) using 1
  · funext w; simp; ring
  · funext w; simp [pow_add]

end TauCeti.OneSidedBound.AdmissibleData
