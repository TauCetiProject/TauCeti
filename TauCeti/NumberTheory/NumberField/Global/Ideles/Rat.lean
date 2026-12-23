/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# The ideles of `ℚ`

The ideles of `ℚ` are `𝔸^× = ℝ^× × 𝔸_f^×`. They are also the direct product
`𝔸^× = ℚ^× · ℝ_{>0} · Ô^×`, where `Ô^×` is the group of everywhere-integral units of `𝔸_f`. So a
character `ψ` of `Ô^×` extends in exactly one way to a character of `𝔸^×` trivial on `ℚ^×` and on
`ℝ_{>0}`, which is `NumberField.IdeleGroup.ratCharacter ψ`.

## Main definitions

* `NumberField.IdeleGroup.ratEquiv`: the group isomorphism `𝔸^× ≃ ℝ^× × 𝔸_f^×`.
* `NumberField.IdeleGroup.ratCharacter ψ`: the extension of `ψ` to `𝔸^×`.

## Main results

* `NumberField.IdeleGroup.exists_rat_mul_real_mul_integralUnits_eq`: `𝔸^× = ℚ^× · ℝ_{>0} · Ô^×`.
* `NumberField.IdeleGroup.eq_ratCharacter`: uniqueness of the extension.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

namespace NumberField.IdeleGroup

/-- The ideles of `ℚ` are `ℝ^× × 𝔸_f^×`. -/
def ratEquiv : (AdeleRing ℤ ℚ)ˣ ≃* ℝˣ × (FiniteAdeleRing ℤ ℚ)ˣ :=
  (Units.mapEquiv AdeleRing.ratEquiv.toMulEquiv).trans MulEquiv.prodUnits

/-- The components of an idele are those of the underlying adele. -/
theorem ratEquiv_apply (z : (AdeleRing ℤ ℚ)ˣ) :
    (((ratEquiv z).1 : ℝ), ((ratEquiv z).2 : FiniteAdeleRing ℤ ℚ)) =
      AdeleRing.ratEquiv (z : AdeleRing ℤ ℚ) :=
  (rfl)

/-- The components of a rational idele are its images in `ℝ^×` and `𝔸_f^×`. -/
@[simp]
theorem ratEquiv_unitEmbedding (q : ℚˣ) :
    ratEquiv (unitEmbedding ℤ ℚ q) =
      (Units.map (algebraMap ℚ ℝ) q, FiniteAdeleRing.unitEmbedding ℤ ℚ q) := by
  have h : _ = ((q : ℝ), algebraMap ℚ (FiniteAdeleRing ℤ ℚ) q) :=
    (ratEquiv_apply (unitEmbedding ℤ ℚ q)).trans (AdeleRing.ratEquiv_algebraMap q)
  exact Prod.ext (Units.ext (congrArg Prod.fst h)) (Units.ext (congrArg Prod.snd h))

/-- An idele is the product of its real and finite parts. -/
theorem ratEquiv_symm_mk (t : ℝˣ) (v : (FiniteAdeleRing ℤ ℚ)ˣ) :
    ratEquiv.symm (t, v) = ratEquiv.symm (t, 1) * ratEquiv.symm (1, v) := by
  rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- **`𝔸^× = ℚ^× · ℝ_{>0} · Ô^×`** for `ℚ`. -/
theorem exists_rat_mul_real_mul_integralUnits_eq (z : (AdeleRing ℤ ℚ)ˣ) :
    ∃ (q : ℚˣ) (t : ℝˣ) (v : integralUnits ℤ ℚ), 0 < (t : ℝ) ∧
      unitEmbedding ℤ ℚ q * ratEquiv.symm (t, v) = z := by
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
    refine ratEquiv.injective ?_
    rw [map_mul, ratEquiv_unitEmbedding, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      Prod.mk_mul_mk, mul_inv_cancel_left, h]
  rcases r.ne_zero.lt_or_gt with hr | hr
  · refine ⟨-q, ⟨-v, by simpa [mem_integralUnits_iff] using hv⟩, ?_, ?_⟩
    · have := mul_pos (inv_pos.mpr hqR) (neg_pos.mpr hr)
      simpa [inv_neg] using this
    · ext : 1
      simp [unitEmbedding_apply]
  · exact ⟨q, ⟨v, hv⟩, by positivity, rfl⟩

/-- The subgroup `ℚ^× · ℝ_{>0}` of `𝔸^×`. -/
private def ratRealPos : Subgroup (AdeleRing ℤ ℚ)ˣ :=
  (unitEmbedding ℤ ℚ).range ⊔
    (Units.posSubgroup ℝ).map (ratEquiv.symm.toMonoidHom.comp (MonoidHom.inl _ _))

private theorem mem_ratRealPos_iff {z : (AdeleRing ℤ ℚ)ˣ} :
    z ∈ ratRealPos ↔ ∃ (q : ℚˣ) (t : ℝˣ), 0 < (t : ℝ) ∧
      unitEmbedding ℤ ℚ q * ratEquiv.symm (t, 1) = z := by
  rw [ratRealPos, Subgroup.mem_sup]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨q, t, ht, rfl⟩
  · rintro ⟨q, t, ht, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩

/-- The map `Ô^× → 𝔸^× / ℚ^× ℝ_{>0}`. -/
private def integralUnitsToQuotient : integralUnits ℤ ℚ →* (AdeleRing ℤ ℚ)ˣ ⧸ ratRealPos :=
  (QuotientGroup.mk' _).comp <|
    (ratEquiv.symm.toMonoidHom.comp (MonoidHom.inr _ _)).comp (integralUnits ℤ ℚ).subtype

private theorem integralUnitsToQuotient_apply (v : integralUnits ℤ ℚ) :
    integralUnitsToQuotient v = QuotientGroup.mk' ratRealPos (ratEquiv.symm (1, v)) :=
  rfl

private theorem integralUnitsToQuotient_bijective : Function.Bijective integralUnitsToQuotient := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro v hv
    rw [integralUnitsToQuotient_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      mem_ratRealPos_iff] at hv
    obtain ⟨q, t, ht, h⟩ := hv
    have h' := congrArg ratEquiv h
    rw [map_mul, ratEquiv_unitEmbedding, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      Prod.mk_mul_mk, mul_one, Prod.mk.injEq] at h'
    have hq : (0 : ℝ) < (q : ℚ) := by
      have h₁ : ((q : ℚ) : ℝ) * t = 1 := by simpa using congrArg Units.val h'.1
      exact pos_of_mul_pos_left (h₁ ▸ one_pos) ht.le
    have hq1 : q = 1 := eq_one_of_pos_of_mem_integralUnits (by exact_mod_cast hq)
      (h'.2 ▸ v.property)
    exact Subtype.ext (by rw [← h'.2, hq1, map_one, Subgroup.coe_one])
  · intro z
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective _ z
    obtain ⟨q, t, v, ht, rfl⟩ := exists_rat_mul_real_mul_integralUnits_eq z
    refine ⟨v, ?_⟩
    rw [integralUnitsToQuotient_apply, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq, mem_ratRealPos_iff]
    refine ⟨q, t, ht, ratEquiv.injective ?_⟩
    simp [mul_comm, mul_left_comm]

variable {M : Type*} [MulOneClass M]

/-- The character of `𝔸^×` that extends the character `ψ` of `Ô^×` and is trivial on `ℚ^×` and on
`ℝ_{>0}`. -/
def ratCharacter (ψ : integralUnits ℤ ℚ →* M) : (AdeleRing ℤ ℚ)ˣ →* M :=
  (ψ.comp (MulEquiv.ofBijective _ integralUnitsToQuotient_bijective).symm.toMonoidHom).comp
    (QuotientGroup.mk' _)

private theorem ratCharacter_of_mem (ψ : integralUnits ℤ ℚ →* M) {z : (AdeleRing ℤ ℚ)ˣ}
    (hz : z ∈ ratRealPos) : ratCharacter ψ z = 1 := by
  rw [ratCharacter, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    (QuotientGroup.eq_one_iff z).mpr hz, map_one]

/-- `ratCharacter ψ` is trivial on `ℚ^×`. -/
@[simp]
theorem ratCharacter_unitEmbedding (ψ : integralUnits ℤ ℚ →* M) (q : ℚˣ) :
    ratCharacter ψ (unitEmbedding ℤ ℚ q) = 1 :=
  ratCharacter_of_mem ψ (mem_ratRealPos_iff.mpr ⟨q, 1, by simp, by
    rw [← Prod.one_eq_mk, map_one, mul_one]⟩)

/-- `ratCharacter ψ` is trivial on `ℝ_{>0}`. -/
theorem ratCharacter_real (ψ : integralUnits ℤ ℚ →* M) {t : ℝˣ} (ht : 0 < (t : ℝ)) :
    ratCharacter ψ (ratEquiv.symm (t, 1)) = 1 :=
  ratCharacter_of_mem ψ (mem_ratRealPos_iff.mpr ⟨1, t, ht, by rw [map_one, one_mul]⟩)

/-- `ratCharacter ψ` extends `ψ`. -/
@[simp]
theorem ratCharacter_integralUnits (ψ : integralUnits ℤ ℚ →* M) (v : integralUnits ℤ ℚ) :
    ratCharacter ψ (ratEquiv.symm (1, v)) = ψ v := by
  rw [ratCharacter, MonoidHom.comp_apply, ← integralUnitsToQuotient_apply]
  exact congrArg ψ
    ((MulEquiv.ofBijective _ integralUnitsToQuotient_bijective).symm_apply_apply v)

/-- `ratCharacter ψ` is the only character of `𝔸^×` that extends `ψ` and is trivial on `ℚ^×` and
on `ℝ_{>0}`. -/
theorem eq_ratCharacter {ψ : integralUnits ℤ ℚ →* M} {ω : (AdeleRing ℤ ℚ)ˣ →* M}
    (hrat : ∀ q : ℚˣ, ω (unitEmbedding ℤ ℚ q) = 1)
    (hreal : ∀ t : ℝˣ, 0 < (t : ℝ) → ω (ratEquiv.symm (t, 1)) = 1)
    (hfin : ∀ v : integralUnits ℤ ℚ, ω (ratEquiv.symm (1, v)) = ψ v) :
    ω = ratCharacter ψ := by
  ext z
  obtain ⟨q, t, v, ht, rfl⟩ := exists_rat_mul_real_mul_integralUnits_eq z
  simp only [ratEquiv_symm_mk t v, map_mul, hrat, hreal t ht, hfin, ratCharacter_unitEmbedding,
    ratCharacter_real ψ ht, ratCharacter_integralUnits]

end NumberField.IdeleGroup
