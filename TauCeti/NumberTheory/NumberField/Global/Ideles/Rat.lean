/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# The ideles of `ℚ`

The ideles of `ℚ` are `𝔸^× = ℝ^× × 𝔸_f^×`, with the finite ideles taken over any Dedekind domain
with fraction field `ℚ`. Over `ℤ` they are also the direct product
`𝔸^× = ℚ^× · ℝ_{>0} · Ô^×`, where `Ô^×` is the group of everywhere-integral units of `𝔸_f`. The
real number `t` gives the idele `ratEquiv.symm (t, 1)`, and the finite idele `v` gives the idele
`NumberField.IdeleGroup.ofFiniteIdele ℤ ℚ v`. So a
character `ψ` of `Ô^×` extends in exactly one way to a character of `𝔸^×` trivial on `ℚ^×` and on
`ℝ_{>0}`, which is `NumberField.IdeleGroup.ratCharacter ψ`.

## Main definitions

* `NumberField.IdeleGroup.ratEquiv`: the group isomorphism `𝔸^× ≃ ℝ^× × 𝔸_f^×`.
* `NumberField.IdeleGroup.ratRealPos`: the subgroup `ℚ^× · ℝ_{>0}` of `𝔸^×`.
* `NumberField.IdeleGroup.integralUnitsEquivQuotient`: the isomorphism `Ô^× ≃ 𝔸^× / ℚ^× ℝ_{>0}`.
* `NumberField.IdeleGroup.ratCharacter ψ`: the extension of `ψ` to `𝔸^×`.

## Main results

* `TauCeti.GlobalNumberFields.unitsMap_ratRealComponent_twoInf`: the real component of the idele
  `2_∞` is `2`.
* `NumberField.IdeleGroup.exists_rat_mul_real_mul_integralUnits_eq`: `𝔸^× = ℚ^× · ℝ_{>0} · Ô^×`.
* `NumberField.IdeleGroup.eq_ratCharacter`: uniqueness of the extension.
* `NumberField.IdeleGroup.ratCharacter_real_neg_one`: its value at `-1 ∈ ℝ^×` is its value at the
  finite idele `-1`.
* `TauCeti.GlobalNumberFields.coe_ideleNorm_ofInfiniteIdele_rat`: the idele norm of an infinite
  idele is the absolute value of the corresponding real number.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

namespace NumberField.IdeleGroup

section Components

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]

/-- The ideles of `ℚ` are `ℝ^× × 𝔸_f^×`. -/
def ratEquiv : (AdeleRing R ℚ)ˣ ≃* ℝˣ × (FiniteAdeleRing R ℚ)ˣ :=
  (Units.mapEquiv AdeleRing.ratEquiv.toMulEquiv).trans MulEquiv.prodUnits

/-- The real coordinate of an idele is the real component of the underlying adele. -/
@[simp]
theorem val_ratEquiv_fst (z : (AdeleRing R ℚ)ˣ) :
    ((ratEquiv z).1 : ℝ) = AdeleRing.ratRealComponent (z : AdeleRing R ℚ) :=
  -- `ratEquiv z` unfolds here: Mathlib has no lemma for the components of `MulEquiv.prodUnits`.
  AdeleRing.ratEquiv_fst _

/-- The finite coordinate of an idele is its finite component. -/
@[simp]
theorem ratEquiv_snd (z : (AdeleRing R ℚ)ˣ) : (ratEquiv z).2 = toFiniteIdele R ℚ z :=
  -- `ratEquiv z` unfolds here, as in `val_ratEquiv_fst`.
  Units.ext ((AdeleRing.ratEquiv_snd _).trans (coe_toFiniteIdele R ℚ z).symm)

/-- The finite component of the idele with components `p.1` and `p.2` is `p.2`. -/
@[simp]
theorem toFiniteIdele_ratEquiv_symm (p : ℝˣ × (FiniteAdeleRing R ℚ)ˣ) :
    toFiniteIdele R ℚ (ratEquiv.symm p) = p.2 := by
  rw [← ratEquiv_snd, MulEquiv.apply_symm_apply]

/-- The components of a rational idele are its images in `ℝ^×` and `𝔸_f^×`. -/
@[simp]
theorem ratEquiv_unitEmbedding (q : ℚˣ) :
    ratEquiv (unitEmbedding R ℚ q) =
      (Units.map (algebraMap ℚ ℝ) q, FiniteAdeleRing.unitEmbedding R ℚ q) :=
  Prod.ext (Units.ext (by simp)) (by simp)

/-- The components of the idele with finite component `v` and trivial real component are `1` and
`v`. -/
@[simp]
theorem ratEquiv_ofFiniteIdele (v : (FiniteAdeleRing R ℚ)ˣ) :
    ratEquiv (ofFiniteIdele R ℚ v) = (1, v) := by
  refine Prod.ext (Units.ext ?_) (by simp)
  rw [val_ratEquiv_fst, coe_ofFiniteIdele, AdeleRing.ratRealComponent_apply]
  dsimp only
  rw [Pi.one_apply, map_one, Units.val_one]

/-- The idele with components `1` and `v` is `ofFiniteIdele R ℚ v`. -/
@[simp]
theorem ratEquiv_symm_one_mk (v : (FiniteAdeleRing R ℚ)ˣ) :
    ratEquiv.symm (1, v) = ofFiniteIdele R ℚ v :=
  ratEquiv.symm_apply_eq.mpr (ratEquiv_ofFiniteIdele v).symm

/-- The idele with components `-1` and `1` is the product of the rational idele `-1` and the idele
with finite component `-1` and trivial real component. -/
theorem ratEquiv_symm_neg_one_one :
    ratEquiv.symm (-1, 1) = unitEmbedding R ℚ (-1) * ofFiniteIdele R ℚ (-1) := by
  refine ratEquiv.injective ?_
  rw [map_mul, ratEquiv_unitEmbedding, MulEquiv.apply_symm_apply, ratEquiv_ofFiniteIdele,
    Prod.mk_mul_mk]
  exact Prod.ext (Units.ext (by simp)) (Units.ext (by simp [unitEmbedding_apply]))

end Components

/-- The real component of the idele `2_∞` of `ℚ` is `2`. Powers simplify using `map_zpow`. -/
@[simp]
theorem _root_.TauCeti.GlobalNumberFields.unitsMap_ratRealComponent_twoInf :
    Units.map (AdeleRing.ratRealComponent (R := 𝓞 ℚ) : AdeleRing (𝓞 ℚ) ℚ →* ℝ)
      (TauCeti.GlobalNumberFields.twoInf ℚ) = Units.mk0 2 two_ne_zero := by
  ext1
  rw [Units.coe_map, MonoidHom.coe_ofClass, TauCeti.GlobalNumberFields.coe_twoInf,
    AdeleRing.ratRealComponent_apply, ← InfiniteAdeleRing.ratContinuousAlgEquiv_apply,
    Units.val_mk0]
  exact map_ofNat InfiniteAdeleRing.ratContinuousAlgEquiv 2

/-- **`𝔸^× = ℚ^× · ℝ_{>0} · Ô^×`** for `ℚ`. -/
theorem exists_rat_mul_real_mul_integralUnits_eq (z : (AdeleRing ℤ ℚ)ˣ) :
    ∃ (q : ℚˣ) (t : ℝˣ) (v : integralUnits ℤ ℚ), 0 < (t : ℝ) ∧
      unitEmbedding ℤ ℚ q * ratEquiv.symm (t, 1) * ofFiniteIdele ℤ ℚ v = z := by
  obtain ⟨⟨r, b⟩, rfl⟩ := ratEquiv.symm.surjective z
  obtain ⟨_, hq', v, hv, rfl⟩ := Subgroup.mem_sup.mp
    (ideleRatPos_sup_integralUnits_eq_top.symm ▸ Subgroup.mem_top b :
      b ∈ ideleRatPos ⊔ integralUnits ℤ ℚ)
  obtain ⟨q, hq, rfl⟩ := mem_ideleRatPos_iff.mp hq'
  have hqR : (0 : ℝ) < (q : ℚ) := by exact_mod_cast hq
  -- It suffices to give `q'` of the sign of `r` with `q' v' = q v`.
  suffices h : ∃ (q' : ℚˣ) (v' : integralUnits ℤ ℚ), 0 < (((q' : ℚ) : ℝ))⁻¹ * (r : ℝ) ∧
      FiniteAdeleRing.unitEmbedding ℤ ℚ q' * v' = FiniteAdeleRing.unitEmbedding ℤ ℚ q * v by
    obtain ⟨q', v', hpos, h⟩ := h
    refine ⟨q', (Units.map (algebraMap ℚ ℝ) q')⁻¹ * r, v', by simpa using hpos, ?_⟩
    exact ratEquiv.injective (by simp only [map_mul, ratEquiv_unitEmbedding,
      MulEquiv.apply_symm_apply, ratEquiv_ofFiniteIdele, Prod.mk_mul_mk, mul_one,
      mul_inv_cancel_left, h])
  rcases r.ne_zero.lt_or_gt with hr | hr
  · refine ⟨-q, ⟨-v, by simpa [mem_integralUnits_iff] using hv⟩, ?_, ?_⟩
    · have := mul_pos (inv_pos.mpr hqR) (neg_pos.mpr hr)
      simpa [inv_neg] using this
    · ext : 1
      simp [unitEmbedding_apply]
  · exact ⟨q, ⟨v, hv⟩, by positivity, rfl⟩

/-- The subgroup `ℚ^× · ℝ_{>0}` of `𝔸^×`. -/
def ratRealPos : Subgroup (AdeleRing ℤ ℚ)ˣ :=
  (unitEmbedding ℤ ℚ).range ⊔
    (Units.posSubgroup ℝ).map (ratEquiv.symm.toMonoidHom.comp (MonoidHom.inl _ _))

/-- An idele lies in `ℚ^× · ℝ_{>0}` exactly when it is the product of a rational idele and the idele
of a positive real number. -/
theorem mem_ratRealPos_iff {z : (AdeleRing ℤ ℚ)ˣ} :
    z ∈ ratRealPos ↔ ∃ (q : ℚˣ) (t : ℝˣ), 0 < (t : ℝ) ∧
      unitEmbedding ℤ ℚ q * ratEquiv.symm (t, 1) = z := by
  rw [ratRealPos, Subgroup.mem_sup]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨q, t, ht, rfl⟩
  · rintro ⟨q, t, ht, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩

private theorem mk_ofFiniteIdele_eq (q : ℚˣ) {t : ℝˣ} (ht : 0 < (t : ℝ))
    (v : integralUnits ℤ ℚ) :
    (ofFiniteIdele ℤ ℚ v : (AdeleRing ℤ ℚ)ˣ ⧸ ratRealPos) =
      (unitEmbedding ℤ ℚ q * ratEquiv.symm (t, 1) * ofFiniteIdele ℤ ℚ v : (AdeleRing ℤ ℚ)ˣ) :=
  QuotientGroup.eq.mpr (mem_ratRealPos_iff.mpr ⟨q, t, ht, by simp [mul_comm]⟩)

private theorem mk_comp_ofFiniteIdele_bijective :
    Function.Bijective (((QuotientGroup.mk' ratRealPos).comp (ofFiniteIdele ℤ ℚ)).comp
      (integralUnits ℤ ℚ).subtype) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro v hv
    obtain ⟨q, t, ht, h⟩ := mem_ratRealPos_iff.mp ((QuotientGroup.eq_one_iff _).mp hv)
    have h' := congrArg ratEquiv h
    simp only [map_mul, ratEquiv_unitEmbedding, MulEquiv.apply_symm_apply, Subgroup.coe_subtype,
      ratEquiv_ofFiniteIdele, Prod.mk_mul_mk, mul_one, Prod.mk.injEq] at h'
    have hq : (0 : ℝ) < (q : ℚ) := by
      have h₁ : ((q : ℚ) : ℝ) * t = 1 := by simpa using congrArg Units.val h'.1
      exact pos_of_mul_pos_left (h₁ ▸ one_pos) ht.le
    have hq1 : q = 1 := eq_one_of_pos_of_mem_integralUnits (by exact_mod_cast hq)
      (h'.2 ▸ v.property)
    exact Subtype.ext (by rw [← h'.2, hq1, map_one, Subgroup.coe_one])
  · intro z
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective _ z
    obtain ⟨q, t, v, ht, rfl⟩ := exists_rat_mul_real_mul_integralUnits_eq z
    exact ⟨v, mk_ofFiniteIdele_eq q ht v⟩

/-- **`Ô^× ≃ 𝔸^× / ℚ^× ℝ_{>0}`** for `ℚ`: every idele class modulo `ℝ_{>0}` has exactly one
representative in `Ô^×`. -/
def integralUnitsEquivQuotient : integralUnits ℤ ℚ ≃* (AdeleRing ℤ ℚ)ˣ ⧸ ratRealPos :=
  MulEquiv.ofBijective _ mk_comp_ofFiniteIdele_bijective

/-- The isomorphism `Ô^× ≃ 𝔸^× / ℚ^× ℝ_{>0}` sends `v` to the class of the idele with finite
component `v` and trivial real component. -/
@[simp]
theorem integralUnitsEquivQuotient_apply (v : integralUnits ℤ ℚ) :
    integralUnitsEquivQuotient v = (ofFiniteIdele ℤ ℚ v : (AdeleRing ℤ ℚ)ˣ ⧸ ratRealPos) :=
  (rfl)

/-- The inverse of `Ô^× ≃ 𝔸^× / ℚ^× ℝ_{>0}` sends the class of `q t v`, for `q ∈ ℚ^×`, `t ∈ ℝ_{>0}`
and `v ∈ Ô^×`, to `v`. -/
theorem integralUnitsEquivQuotient_symm_apply (q : ℚˣ) {t : ℝˣ} (ht : 0 < (t : ℝ))
    (v : integralUnits ℤ ℚ) :
    integralUnitsEquivQuotient.symm ((unitEmbedding ℤ ℚ q * ratEquiv.symm (t, 1) *
      ofFiniteIdele ℤ ℚ v : (AdeleRing ℤ ℚ)ˣ) : (AdeleRing ℤ ℚ)ˣ ⧸ ratRealPos) = v := by
  rw [← mk_ofFiniteIdele_eq q ht, ← integralUnitsEquivQuotient_apply, MulEquiv.symm_apply_apply]

variable {M : Type*} [MulOneClass M]

/-- The character of `𝔸^×` that extends the character `ψ` of `Ô^×` and is trivial on `ℚ^×` and on
`ℝ_{>0}`. -/
def ratCharacter (ψ : integralUnits ℤ ℚ →* M) : (AdeleRing ℤ ℚ)ˣ →* M :=
  (ψ.comp integralUnitsEquivQuotient.symm.toMonoidHom).comp (QuotientGroup.mk' _)

/-- `ratCharacter ψ` is trivial on `ℚ^× · ℝ_{>0}`. -/
theorem ratCharacter_of_mem_ratRealPos (ψ : integralUnits ℤ ℚ →* M) {z : (AdeleRing ℤ ℚ)ˣ}
    (hz : z ∈ ratRealPos) : ratCharacter ψ z = 1 := by
  rw [ratCharacter, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    (QuotientGroup.eq_one_iff z).mpr hz, map_one]

/-- `ratCharacter ψ` is trivial on `ℚ^×`. -/
@[simp]
theorem ratCharacter_unitEmbedding (ψ : integralUnits ℤ ℚ →* M) (q : ℚˣ) :
    ratCharacter ψ (unitEmbedding ℤ ℚ q) = 1 :=
  ratCharacter_of_mem_ratRealPos ψ (Subgroup.mem_sup_left ⟨q, rfl⟩)

/-- `ratCharacter ψ` is trivial on `ℝ_{>0}`. -/
theorem ratCharacter_real (ψ : integralUnits ℤ ℚ →* M) {t : ℝˣ} (ht : 0 < (t : ℝ)) :
    ratCharacter ψ (ratEquiv.symm (t, 1)) = 1 :=
  ratCharacter_of_mem_ratRealPos ψ (Subgroup.mem_sup_right ⟨t, ht, rfl⟩)

/-- **The sign at the real place**: `ratCharacter ψ` takes the same value at `-1 ∈ ℝ^×` and at the
finite idele `-1`, because it is trivial at `-1 ∈ ℚ^×`. -/
theorem ratCharacter_real_neg_one (ψ : integralUnits ℤ ℚ →* M) :
    ratCharacter ψ (ratEquiv.symm (-1, 1)) = ratCharacter ψ (ofFiniteIdele ℤ ℚ (-1)) := by
  rw [ratEquiv_symm_neg_one_one, map_mul, ratCharacter_unitEmbedding, one_mul]

/-- `ratCharacter ψ` extends `ψ`. -/
@[simp]
theorem ratCharacter_integralUnits (ψ : integralUnits ℤ ℚ →* M) (v : integralUnits ℤ ℚ) :
    ratCharacter ψ (ofFiniteIdele ℤ ℚ v) = ψ v := by
  rw [ratCharacter, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    ← integralUnitsEquivQuotient_apply, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, MulEquiv.symm_apply_apply]

/-- `ratCharacter ψ` is the only character of `𝔸^×` that extends `ψ` and is trivial on `ℚ^×` and
on `ℝ_{>0}`. -/
theorem eq_ratCharacter {ψ : integralUnits ℤ ℚ →* M} {ω : (AdeleRing ℤ ℚ)ˣ →* M}
    (hrat : ∀ q : ℚˣ, ω (unitEmbedding ℤ ℚ q) = 1)
    (hreal : ∀ t : ℝˣ, 0 < (t : ℝ) → ω (ratEquiv.symm (t, 1)) = 1)
    (hfin : ∀ v : integralUnits ℤ ℚ, ω (ofFiniteIdele ℤ ℚ v) = ψ v) :
    ω = ratCharacter ψ := by
  ext z
  obtain ⟨q, t, v, ht, rfl⟩ := exists_rat_mul_real_mul_integralUnits_eq z
  simp only [map_mul, hrat, hreal t ht, hfin, ratCharacter_unitEmbedding,
    ratCharacter_real ψ ht, ratCharacter_integralUnits]

end NumberField.IdeleGroup

namespace TauCeti.GlobalNumberFields

open NumberField NumberField.InfinitePlace
open scoped NNReal

/-- The idele norm of an infinite idele of `ℚ` is the absolute value of the corresponding real
number. -/
@[simp]
theorem coe_ideleNorm_ofInfiniteIdele_rat (a : (InfiniteAdeleRing ℚ)ˣ) :
    ((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 ℚ) ℚ a) : ℝ≥0) : ℝ) =
      |InfiniteAdeleRing.ratContinuousAlgEquiv (a : InfiniteAdeleRing ℚ)| := by
  rw [coe_ideleNorm_ofInfiniteIdele, Fintype.prod_subsingleton _ Rat.infinitePlace,
    completionNormalizedAbsValue_of_isReal _ Rat.isReal_infinitePlace,
    InfiniteAdeleRing.ratContinuousAlgEquiv_apply, Completion.abs_extensionEmbeddingOfIsReal]

end TauCeti.GlobalNumberFields
