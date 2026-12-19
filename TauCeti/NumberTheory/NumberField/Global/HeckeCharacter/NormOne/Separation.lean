/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AlgebraicValues
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IdealCharacter
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM

/-!
# Two characters of `U(1)` with separated algebraic values

Let `E` be a CM field with CM type `Φ`, `υ` a Hecke character of `E` and `μ` a character of the
norm-one ideles `U(1)(𝔸_E)`, trivial on the rational points. For integers `k` and `j`, the algebraic
character `θ_{k,j}(μ)` is the Hecke character `x ↦ μ(x / conj x) · υ(x)^{-k} · |x|^{j - k/2}`
(`HeckeCharacter.normOneTwist`); for `υ` the splitting character of Weil data on `E` it is the
algebraic Hecke character of IdelicReciprocityCountsAndCyclotomicClassGroups §8.5 (c).

We show that for every `e : InfinitePlace E → ℤ` there are two such characters `μ₀`, `μ₁` with
trivial tame part and weights `c₀, c₁ ≤ e` whose algebraic characters are separated at every split
finite place `w`: `θ_{k,j}(μ₀)(ϖ_w) ≠ θ_{k,j'}(μ₁)(ϖ_w)` for all integers `k, j, j'` and every
`ϖ_w ∈ E_wˣ` that is not a unit, for instance a uniformizer
(`HeckeCharacter.exists_pair_heckeCoeff_finitePart_normOneTwist_ne`). This is
GaloisRepresentationsOfUnitaryEigenforms §7.2 (a).

The weights are multiples of the number `t` of roots of unity of `E`, so that the characters exist
(`TauCeti.CMType.exists_hasWeightTamePart`); they differ by `t` at one infinite place `v₀`. Equal
values at `ϖ_w` make the base change of `μ₀ / μ₁` trivial at `ϖ_w`; a power of `ϖ_w` is then, up to
an integral unit, an element `γ ∈ E` with `(conj γ / γ) ^ t = 1`, which is impossible since `γ` has
nonzero valuation at `w` and valuation zero at `conj w ≠ w`.

## Main definitions

* `TauCeti.Circle.toUnitsHom`: the circle as a subgroup of `ℂˣ`, as a continuous homomorphism.
* `TauCeti.GlobalNumberFields.HeckeCharacter.normOneTwist`: the algebraic character `θ_{k,j}(μ)`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.coe_finitePart_normOneTwist_apply`: the value of
  `θ_{k,j}(μ)` at a finite idele `y` is `μ(y / conj y) · υ(y)^{-k} · [y]^{k/2 - j}`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.exists_pair_heckeCoeff_finitePart_normOneTwist_ne`:
  GaloisRepresentationsOfUnitaryEigenforms §7.2 (a).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/Lib/GaloisRep/Main/AllRanks.lean`
(`New.AutChar.exists_pair_heckeCoeff_ne`). There `υ` is the splitting character of Weil data and
`ϖ_w` a uniformizer; here `υ` is any Hecke character and `ϖ_w` any non-unit.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.IsCMField
open IsDedekindDomain.FiniteAdeleRing
open scoped NumberField

namespace TauCeti.Circle

/-- The circle as a subgroup of `ℂˣ`, as a continuous homomorphism (`Circle.toUnits`). -/
noncomputable def toUnitsHom : Circle →ₜ* ℂˣ where
  toMonoidHom := Circle.toUnits
  continuous_toFun := Units.continuous_iff.mpr
    ⟨continuous_subtypeVal, (Complex.continuous_conj.comp continuous_subtypeVal).congr fun z ↦ by
      change (starRingEnd ℂ) (z : ℂ) = ((Circle.toUnits z)⁻¹ : ℂˣ)
      exact ((Circle.coe_inv_eq_conj z).symm.trans (Circle.coe_inv z)).trans
        (Units.val_inv_eq_inv_val (Circle.toUnits z)).symm⟩

/-- `toUnitsHom` does not change the underlying complex number. -/
@[simp]
theorem coe_toUnitsHom_apply (z : Circle) : (toUnitsHom z : ℂ) = z :=
  (rfl)

end TauCeti.Circle

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- The algebraic character `θ_{k,j}(μ)`: for a character `μ` of the norm-one ideles, trivial on the
principal ones, a Hecke character `υ` and integers `k`, `j`, the Hecke character
`x ↦ μ(x / conj x) · υ(x)^{-k} · |x|^{j - k/2}`. -/
noncomputable def normOneTwist (υ : HeckeCharacter E) (μ : U →ₜ* Circle)
    (hμ : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ x = 1) (k j : ℤ) :
    HeckeCharacter E :=
  ofNormOne (Circle.toUnitsHom.comp μ) (fun x hx ↦ by simp [hμ x hx]) * υ ^ (-k) *
    normPow E ((j : ℂ) - (k : ℂ) / 2)

/-- A character of the norm-one ideles of weight `e` (read in `Φ`) and some tame part is, at a
norm-one idele with trivial finite part, the product of the powers `e` of the default coordinates
read in `Φ`; this is the form of the weight used by `exists_pow_finitePart_ofNormOne_eq_prod`. -/
private theorem coe_apply_of_toFiniteIdele_eq_one {Φ : CMType E} {e : InfinitePlace E → ℤ}
    {Q : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {μ : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ μ) (x : U)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1) :
    ((Circle.toUnitsHom.comp μ x : ℂˣ) : ℂ) =
      ∏ w, Completion.extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^
        Φ.weightToDefault e w := by
  rw [ContinuousMonoidHom.comp_toFun, Circle.coe_toUnitsHom_apply,
    h.apply_of_toFiniteIdele_eq_one x hx, CMType.normOneWeightCharacter_def,
    normOneWeightCharacter_apply]
  rw [show ((∏ w, normOneCircleCoord w x ^ Φ.weightToDefault e w : Circle) : ℂ) =
      ∏ w, ((normOneCircleCoord w x : ℂ) ^ Φ.weightToDefault e w) from
    map_prod Circle.coeHom _ _]
  exact Finset.prod_congr rfl fun w _ ↦ congrArg (· ^ _) (coe_normOneCircleCoord w x)

/-- For `γ ∈ Eˣ` and a weight `e` supported at one infinite place `v₀`, the value
`∏_τ τ(γ)^{-n_τ}` of the base change of a character of weight `e` at `γ` (with
`n = normOneInfinityType e`) is the power `e(v₀)` of `σ(conj γ / γ)` for `σ = v₀.embedding`. -/
private theorem prod_zpow_neg_normOneInfinityType_of_support {e : InfinitePlace E → ℤ}
    {v₀ : InfinitePlace E} (he : ∀ v, v ≠ v₀ → e v = 0) (γ : Eˣ) :
    ∏ τ : E →+* ℂ, τ (γ : E) ^ (-normOneInfinityType e τ) =
      v₀.embedding ((complexConj E (γ : E)) / γ) ^ e v₀ := by
  have hne : ComplexEmbedding.conjugate v₀.embedding ≠ v₀.embedding := fun hc ↦
    (isComplex_iff.mp (IsTotallyComplex.isComplex v₀)) (ComplexEmbedding.isReal_iff.2 hc)
  rw [Fintype.prod_eq_mul v₀.embedding (ComplexEmbedding.conjugate v₀.embedding) hne.symm
    fun τ hτ ↦ ?_]
  · rw [normOneInfinityType_embedding, normOneInfinityType_conjugate, neg_neg,
      ComplexEmbedding.conjugate_coe_eq, ← complexEmbedding_complexConj, map_div₀, div_zpow,
      zpow_neg, div_eq_mul_inv, mul_comm]
  · have hmk : mk τ ≠ v₀ := by
      rintro rfl
      rcases embedding_mk_eq τ with h | h
      · exact hτ.1 h.symm
      · exact hτ.2 (by rw [h, ComplexEmbedding.conjugate, ComplexEmbedding.conjugate, star_star])
    obtain ⟨v, hv⟩ : ∃ v, mk τ = v := ⟨_, rfl⟩
    have hv₀ : v ≠ v₀ := hv ▸ hmk
    have h0 : normOneInfinityType e τ = 0 := by
      rcases hv ▸ embedding_mk_eq τ with h | h
      · rw [← h, normOneInfinityType_embedding, he v hv₀]
      · rw [show τ = ComplexEmbedding.conjugate v.embedding by
          rw [h, ComplexEmbedding.conjugate, ComplexEmbedding.conjugate, star_star],
          normOneInfinityType_conjugate, he v hv₀, neg_zero]
    simp [h0]

/-- **Characters of weight a multiple of the number of roots of unity.** For every
`d : InfinitePlace E → ℤ`, some character of the norm-one ideles, trivial on the principal ones,
has trivial tame part and weight `t • d` (read in `Φ`), where `t` is the number of roots of unity
of `E`: such weights are trivial on the integers `u` of `E` with `u ū = 1`, which are roots of
unity. -/
private theorem exists_hasWeightTamePart_torsionOrder_mul (Φ : CMType E)
    (d : InfinitePlace E → ℤ) :
    ∃ μ : U →ₜ* Circle,
      (∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ x = 1) ∧
        Φ.HasWeightTamePart (Q := ∅) (fun v ↦ (Units.torsionOrder E : ℤ) * d v) 1 μ := by
  refine CMType.exists_hasWeightTamePart Φ _ 1 fun u hU hu ↦ ?_
  -- `u` is the image of a unit of `𝓞 E`, a root of unity since its idele has norm one.
  obtain ⟨u', rfl⟩ := MonoidHom.mem_range.mp
    ((FiniteAdeleRing.comap_unitEmbedding_integralUnits (𝓞 E) E).le hu)
  have htor := u'.ideleNormMap_unitEmbedding_ringOfIntegers_eq_one_iff.mp (MonoidHom.mem_ker.mp hU)
  have hpow : ((u' : 𝓞 E) : E) ^ Units.torsionOrder E = 1 := by
    simpa using congrArg (fun x : (𝓞 E)ˣ ↦ ((x : 𝓞 E) : E)) (Units.pow_torsionOrder_eq_one E htor)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  rw [zpow_mul, zpow_natCast]
  simp [← map_pow, hpow]

/-- The value of `θ_{k,j}(μ)` at a finite idele `y`:
`μ(y / conj y) · υ(y)^{-k} · [y]^{k/2 - j}`, where `[y]` is the generalized index of `y`
(`NumberField.FiniteAdeleRing.genIndex`). -/
theorem coe_finitePart_normOneTwist_apply (υ : HeckeCharacter E) (μ : U →ₜ* Circle)
    (hμ : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ x = 1) (k j : ℤ)
    (y : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    ((normOneTwist υ μ hμ k j).finitePart y : ℂ) =
      (ofNormOne (Circle.toUnitsHom.comp μ) (fun x hx ↦ by simp [hμ x hx])).finitePart y *
        ((υ ^ (-k)).finitePart y : ℂ) *
        (((FiniteAdeleRing.genIndex E (y : FiniteAdeleRing (𝓞 E) E) : ℝ) ^
          (-((j : ℝ) - k / 2)) : ℝ) : ℂ) := by
  rw [normOneTwist, map_mul, map_mul, _root_.mul_apply, _root_.mul_apply, Units.val_mul,
    Units.val_mul, finitePart_normPow_apply,
    Complex.ofReal_cpow (Rat.cast_nonneg.mpr (FiniteAdeleRing.genIndex_units_pos y).le)]
  push_cast
  ring

/-- If `θ_{k,j}(μ₀)` and `θ_{k,j'}(μ₁)` agree at a finite idele `y`, so do the base changes of `μ₀`
and `μ₁`: these lie on the unit circle, and the other factors are a common nonzero value of
`υ^{-k}` and positive real numbers. -/
private theorem apply_ideleDivConj_eq_of_normOneTwist_eq {μ₀ μ₁ : U →ₜ* Circle}
    (hμ₀ : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ₀ x = 1)
    (hμ₁ : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ₁ x = 1)
    (υ : HeckeCharacter E) {k j j' : ℤ} {y : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (heq : ((normOneTwist υ μ₀ hμ₀ k j).finitePart y : ℂ) =
      (normOneTwist υ μ₁ hμ₁ k j').finitePart y) :
    μ₀ (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y)) =
      μ₁ (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y)) := by
  rw [coe_finitePart_normOneTwist_apply, coe_finitePart_normOneTwist_apply] at heq
  have hb (μ : U →ₜ* Circle) (hμ : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      Circle.toUnitsHom.comp μ x = 1) : ‖((ofNormOne _ hμ).finitePart y : ℂ)‖ = 1 := by
    simp only [finitePart_apply, ofNormOne_apply_mk, ContinuousMonoidHom.comp_toFun,
      Circle.coe_toUnitsHom_apply, Circle.norm_coe]
  have hυ : ((υ ^ (-k)).finitePart y : ℂ) ≠ 0 := Units.ne_zero _
  have hr (l : ℤ) : 0 < (FiniteAdeleRing.genIndex E (y : FiniteAdeleRing (𝓞 E) E) : ℝ) ^
      (-((l : ℝ) - k / 2)) :=
    Real.rpow_pos_of_pos (Rat.cast_pos.mpr (FiniteAdeleRing.genIndex_units_pos y)) _
  have hnorm := congrArg norm heq
  simp only [norm_mul, hb, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr _)]
    at hnorm
  rw [mul_left_cancel₀ (norm_ne_zero_iff.mpr hυ) hnorm] at heq
  have h := mul_right_cancel₀ hυ (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (hr j').ne') heq)
  simp only [finitePart_apply, ofNormOne_apply_mk] at h
  exact Circle.ext (by simpa using h)

/-- **The base change of a character of weight supported at one place is nontrivial at split
non-units.** Let `ν` be a character of the norm-one ideles, trivial on the principal ones, of
weight `d` (read in `Φ`) and some tame part, with `d` supported at one infinite place `v₀` and
nonzero there. At a finite place `w` with `conj w ≠ w` and a non-unit `ϖ` of `E_w`, the base change
`y ↦ ν(y / conj y)` is not `1` at the finite idele `ϖ` concentrated at `w`. A power of `ϖ` is, up
to an integral unit, an element `γ ∈ E` with `(conj γ / γ) ^ d(v₀) = 1`; but `γ` has nonzero
valuation at `w` and valuation zero at `conj w`. -/
private theorem finitePart_ofNormOne_unitsOfAdicCompletion_ne_one {Φ : CMType E}
    {Q : Finset (HeightOneSpectrum (𝓞 E))} {d : InfinitePlace E → ℤ}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : U →ₜ* Circle} (hν : Φ.HasWeightTamePart d ψ ν)
    (hνp : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      Circle.toUnitsHom.comp ν x = 1)
    {v₀ : InfinitePlace E} (hsupp : ∀ v, v ≠ v₀ → Φ.weightToDefault d v = 0)
    (hd : Φ.weightToDefault d v₀ ≠ 0) {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {ϖ : (w.adicCompletion E)ˣ} (hϖ : Valued.v (ϖ : w.adicCompletion E) ≠ 1) :
    (ofNormOne (Circle.toUnitsHom.comp ν) hνp).finitePart (unitsOfAdicCompletion E w ϖ) ≠ 1 := by
  intro hνy
  obtain ⟨N, hN, hpow⟩ :=
    exists_pow_finitePart_ofNormOne_eq_prod hνp (coe_apply_of_toFiniteIdele_eq_one hν)
  obtain ⟨γ, hγ, hγpow⟩ := hpow (unitsOfAdicCompletion E w ϖ)
  rw [hνy, Units.val_one, one_pow, prod_zpow_neg_normOneInfinityType_of_support hsupp,
    ← map_zpow₀] at hγpow
  have hγ' : (complexConj E (γ : E) / γ) ^ Φ.weightToDefault d v₀ = 1 :=
    v₀.embedding.injective (by rw [hγpow.symm, map_one])
  -- The valuations of `γ` at `w` and at `conj w`.
  have hcomp (v : HeightOneSpectrum (𝓞 E)) :
      Valued.v ((unitsProj E v (unitsOfAdicCompletion E w ϖ) : v.adicCompletion E)) ^ N =
        v.valuation E (γ : E) := by
    have h := (mem_integralUnits_iff.mp hγ) v
    rw [← coe_unitsProj_apply, map_div, map_pow, unitsProj_unitEmbedding, Units.val_div_eq_div_val,
      Units.val_pow_eq_pow_val, map_div₀, map_pow] at h
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (div_eq_one_iff_eq (by simp)).mp h
  have h1 := hcomp w
  rw [unitsProj_unitsOfAdicCompletion] at h1
  have h2 := hcomp w.conjPlace
  rw [unitsProj_unitsOfAdicCompletion_of_ne hw, Units.val_one, map_one, one_pow] at h2
  have hconj : w.valuation E (complexConj E (γ : E)) = 1 := by
    rw [h2, ← HeightOneSpectrum.valuation_complexConj]
    rfl
  have h3 := congrArg (w.valuation E) hγ'
  rw [map_zpow₀, map_div₀, hconj, map_one, ← h1, one_div, inv_zpow, inv_eq_one, ← zpow_natCast,
    ← zpow_mul] at h3
  -- `Valued.v ϖ ≠ 1` has no nonzero power equal to `1`.
  rw [zpow_eq_one_iff_right₀ zero_le hϖ] at h3
  exact mul_ne_zero (by exact_mod_cast hN.ne') hd h3

/-- **GaloisRepresentationsOfUnitaryEigenforms §7.2 (a).** Let `E` be a CM field with CM type `Φ`
and `υ` a Hecke character of `E`. For every `e : InfinitePlace E → ℤ` there are characters `μ₀`,
`μ₁` of the norm-one ideles, trivial on the principal ones, with trivial tame part and weights
`c₀, c₁ ≤ e` (read in `Φ`), such that for all integers `k, j, j'`, every finite place `w` with
`conj w ≠ w` and every non-unit `ϖ_w` of `E_w`, the algebraic characters `θ_{k,j}(μ₀)` and
`θ_{k,j'}(μ₁)` take different values at `ϖ_w`. -/
theorem exists_pair_heckeCoeff_finitePart_normOneTwist_ne (Φ : CMType E) (υ : HeckeCharacter E)
    (e : InfinitePlace E → ℤ) :
    ∃ (μ : Fin 2 → (U →ₜ* Circle))
      (hμ : ∀ i x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ i x = 1)
      (c : Fin 2 → InfinitePlace E → ℤ),
      (∀ i, Φ.HasWeightTamePart (Q := ∅) (c i) 1 (μ i)) ∧ (∀ i, c i ≤ e) ∧
      ∀ (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)
        {w : HeightOneSpectrum (𝓞 E)} {k j j' : ℤ}, w.conjPlace ≠ w →
        Valued.v (ϖ w : w.adicCompletion E) ≠ 1 →
        ((normOneTwist υ (μ 0) (hμ 0) k j).finitePart : _ →* ℂˣ).heckeCoeff ϖ w ≠
          ((normOneTwist υ (μ 1) (hμ 1) k j').finitePart : _ →* ℂˣ).heckeCoeff ϖ w := by
  classical
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace E) := inferInstance
  set t : ℤ := (Units.torsionOrder E : ℤ) with ht
  have ht_pos : 0 < t := by simpa [ht] using Units.torsionOrder_pos E
  -- The weights `c i = -t · ((-e)₊ + i · [v = v₀])`: multiples of `t`, differing by `t` at `v₀`.
  choose μ hμ hc using fun i : Fin 2 ↦ exists_hasWeightTamePart_torsionOrder_mul Φ
    fun v ↦ -((-e v).toNat + if v = v₀ then (i : ℤ) else 0)
  refine ⟨μ, hμ, _, hc, fun i v ↦ ?_, fun ϖ w k j j' hw hϖ heq ↦ ?_⟩
  · have h0 : (0 : ℤ) ≤ if v = v₀ then (i : ℤ) else 0 := by split_ifs <;> simp
    have h1 : (0 : ℤ) ≤ ((-e v).toNat : ℤ) := by positivity
    change t * -(((-e v).toNat : ℤ) + _) ≤ e v
    nlinarith [Int.self_le_toNat (-e v), h0, h1]
  -- Equal values make the base change of `ν = μ 0 / μ 1` trivial at `ϖ_w`.
  rw [MonoidHom.heckeCoeff_def, MonoidHom.heckeCoeff_def] at heq
  have h := apply_ideleDivConj_eq_of_normOneTwist_eq (hμ 0) (hμ 1) υ
    (y := unitsOfAdicCompletion E w (ϖ w)) heq
  let ν : U →ₜ* Circle := μ 0 * (μ 1)⁻¹
  have hχν : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      Circle.toUnitsHom.comp ν x = 1 :=
    fun x hx ↦ by simp [ν, hμ 0 x hx, hμ 1 x hx]
  refine finitePart_ofNormOne_unitsOfAdicCompletion_ne_one ((hc 0).mul (hc 1).inv) hχν
    (v₀ := v₀) (fun v hv ↦ ?_) ?_ hw hϖ (Units.ext ?_)
  · simp [CMType.weightToDefault_apply, hv]
  · have hx : ∀ x : ℤ, x = t → (if v₀.embedding ∈ Φ then x else -x) ≠ 0 := by
      rintro x rfl
      split_ifs <;> omega
    rw [CMType.weightToDefault_apply]
    refine hx _ ?_
    simp only [Pi.add_apply, Pi.neg_apply, ↓reduceIte, Fin.isValue, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, Nat.mod_succ, Nat.cast_zero, Nat.cast_one]
    ring
  · simp only [finitePart_apply, ofNormOne_apply_mk]
    simp [h]

end TauCeti.GlobalNumberFields.HeckeCharacter
