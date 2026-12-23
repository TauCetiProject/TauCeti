/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
public import TauCeti.NumberTheory.ModularForms.Adelization.Basic
public import TauCeti.RepresentationTheory.Automorphic.CentralCharacter
import TauCeti.NumberTheory.ModularForms.Adelization.Inverse

/-!
# The central character of an adelic lift

The ideles of `ℚ` are `𝔸^× = ℚ^× · ℝ_{>0} · Ô^×`, a direct product. So a character `ψ` of `Ô^×`
extends in exactly one way to a character of `𝔸^×` trivial on `ℚ^×` and on `ℝ_{>0}`, which is
`TauCeti.AdelicGL2.ideleCharacter ψ`.

Let `J` be a subgroup of `GL₂(𝔸_f)` containing the scalar matrices of `Ô^×`, such as `K₀(N)`, and
let `η` be a character of `J`. The **central character** attached to `η` is the extension of
`v ↦ η(v · 1)`. If moreover `J` is open and `Ô^× ⊆ det J`, then every adelic lift for the level `J`
and the character `η` has this central character. The value of the central character at the real
scalar `-1` is `η(-1)`, as `-1 ∈ ℚ^×` has the finite part `-1`: the sign at the real place is
dictated by the compatibility with the rational centre.

## Main definitions

* `TauCeti.AdelicGL2.ideleCharacter ψ`: the extension of `ψ` to `𝔸^×`.
* `TauCeti.AdelicGL2.centralCharacter η h`: the central character attached to `η`.

## Main results

* `TauCeti.AdelicGL2.exists_rat_mul_real_mul_integralUnits_eq`: `𝔸^× = ℚ^× · ℝ_{>0} · Ô^×`.
* `TauCeti.AdelicGL2.IsAdelicLift.mul_scalar`: for `J` open with `Ô^× ⊆ det J`, right translation of
  an adelic lift by a scalar idele is multiplication by the central character.
* `TauCeti.AdelicGL2.IsAdelicLift.hasCentralCharacter`: the same statement, under the same
  hypotheses, for `TauCeti.HasCentralCharacter`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

namespace AdelicGL2

/-! ### Characters of the ideles of `ℚ` -/

/-- **`𝔸^× = ℚ^× · ℝ_{>0} · Ô^×`** for `ℚ`. -/
theorem exists_rat_mul_real_mul_integralUnits_eq (z : (AdeleRing ℤ ℚ)ˣ) :
    ∃ (q : ℚˣ) (t : ℝˣ) (v : integralUnits ℤ ℚ), 0 < (t : ℝ) ∧
      IdeleGroup.unitEmbedding ℤ ℚ q * ideleEquiv.symm (t, v) = z := by
  obtain ⟨⟨r, b⟩, rfl⟩ := ideleEquiv.symm.surjective z
  obtain ⟨_, hq', v, hv, rfl⟩ := Subgroup.mem_sup.mp
    (ideleRatPos_sup_integralUnits_eq_top.symm ▸ Subgroup.mem_top b :
      b ∈ ideleRatPos ⊔ integralUnits ℤ ℚ)
  obtain ⟨q, hq, rfl⟩ := mem_ideleRatPos_iff.mp hq'
  have hqR : (0 : ℝ) < (q : ℚ) := by exact_mod_cast hq
  -- It suffices to give `q'` of the sign of `r` with `q' v' = q v`.
  suffices h : ∃ (q' : ℚˣ) (v' : integralUnits ℤ ℚ), 0 < (((q' : ℚ) : ℝ))⁻¹ * (r : ℝ) ∧
      unitEmbedding ℤ ℚ q' * v' = unitEmbedding ℤ ℚ q * v by
    obtain ⟨q', v', hpos, h⟩ := h
    refine ⟨q', (Units.map (algebraMap ℚ ℝ) q')⁻¹ * r, v', by simpa using hpos, ?_⟩
    refine ideleEquiv.injective ?_
    rw [map_mul, ideleEquiv_unitEmbedding, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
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
  (IdeleGroup.unitEmbedding ℤ ℚ).range ⊔
    (Units.posSubgroup ℝ).map (ideleEquiv.symm.toMonoidHom.comp (MonoidHom.inl _ _))

private theorem mem_ratRealPos_iff {z : (AdeleRing ℤ ℚ)ˣ} :
    z ∈ ratRealPos ↔ ∃ (q : ℚˣ) (t : ℝˣ), 0 < (t : ℝ) ∧
      IdeleGroup.unitEmbedding ℤ ℚ q * ideleEquiv.symm (t, 1) = z := by
  rw [ratRealPos, Subgroup.mem_sup]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨q, t, ht, rfl⟩
  · rintro ⟨q, t, ht, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩

/-- The map `Ô^× → 𝔸^× / ℚ^× ℝ_{>0}`. -/
private def integralUnitsToQuotient : integralUnits ℤ ℚ →* (AdeleRing ℤ ℚ)ˣ ⧸ ratRealPos :=
  (QuotientGroup.mk' _).comp <|
    (ideleEquiv.symm.toMonoidHom.comp (MonoidHom.inr _ _)).comp (integralUnits ℤ ℚ).subtype

private theorem integralUnitsToQuotient_apply (v : integralUnits ℤ ℚ) :
    integralUnitsToQuotient v = QuotientGroup.mk' ratRealPos (ideleEquiv.symm (1, v)) :=
  rfl

private theorem integralUnitsToQuotient_bijective : Function.Bijective integralUnitsToQuotient := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro v hv
    rw [integralUnitsToQuotient_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      mem_ratRealPos_iff] at hv
    obtain ⟨q, t, ht, h⟩ := hv
    have h' := congrArg ideleEquiv h
    rw [map_mul, ideleEquiv_unitEmbedding, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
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
    refine ⟨q, t, ht, ideleEquiv.injective ?_⟩
    simp [mul_comm, mul_left_comm]

variable {M : Type*} [MulOneClass M]

/-- The character of `𝔸^×` that extends the character `ψ` of `Ô^×` and is trivial on `ℚ^×` and on
`ℝ_{>0}`. -/
def ideleCharacter (ψ : integralUnits ℤ ℚ →* M) : (AdeleRing ℤ ℚ)ˣ →* M :=
  (ψ.comp (MulEquiv.ofBijective _ integralUnitsToQuotient_bijective).symm.toMonoidHom).comp
    (QuotientGroup.mk' _)

private theorem ideleCharacter_of_mem (ψ : integralUnits ℤ ℚ →* M) {z : (AdeleRing ℤ ℚ)ˣ}
    (hz : z ∈ ratRealPos) : ideleCharacter ψ z = 1 := by
  rw [ideleCharacter, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    (QuotientGroup.eq_one_iff z).mpr hz, map_one]

/-- `ideleCharacter ψ` is trivial on `ℚ^×`. -/
@[simp]
theorem ideleCharacter_unitEmbedding (ψ : integralUnits ℤ ℚ →* M) (q : ℚˣ) :
    ideleCharacter ψ (IdeleGroup.unitEmbedding ℤ ℚ q) = 1 :=
  ideleCharacter_of_mem ψ (mem_ratRealPos_iff.mpr ⟨q, 1, by simp, by
    rw [← Prod.one_eq_mk, map_one, mul_one]⟩)

/-- `ideleCharacter ψ` is trivial on `ℝ_{>0}`. -/
theorem ideleCharacter_real (ψ : integralUnits ℤ ℚ →* M) {t : ℝˣ} (ht : 0 < (t : ℝ)) :
    ideleCharacter ψ (ideleEquiv.symm (t, 1)) = 1 :=
  ideleCharacter_of_mem ψ (mem_ratRealPos_iff.mpr ⟨1, t, ht, by rw [map_one, one_mul]⟩)

/-- `ideleCharacter ψ` extends `ψ`. -/
@[simp]
theorem ideleCharacter_integralUnits (ψ : integralUnits ℤ ℚ →* M) (v : integralUnits ℤ ℚ) :
    ideleCharacter ψ (ideleEquiv.symm (1, v)) = ψ v := by
  rw [ideleCharacter, MonoidHom.comp_apply, ← integralUnitsToQuotient_apply]
  exact congrArg ψ
    ((MulEquiv.ofBijective _ integralUnitsToQuotient_bijective).symm_apply_apply v)

/-- `ideleCharacter ψ` is the only character of `𝔸^×` that extends `ψ` and is trivial on `ℚ^×` and
on `ℝ_{>0}`. -/
theorem eq_ideleCharacter {ψ : integralUnits ℤ ℚ →* M} {ω : (AdeleRing ℤ ℚ)ˣ →* M}
    (hrat : ∀ q : ℚˣ, ω (IdeleGroup.unitEmbedding ℤ ℚ q) = 1)
    (hreal : ∀ t : ℝˣ, 0 < (t : ℝ) → ω (ideleEquiv.symm (t, 1)) = 1)
    (hfin : ∀ v : integralUnits ℤ ℚ, ω (ideleEquiv.symm (1, v)) = ψ v) :
    ω = ideleCharacter ψ := by
  ext z
  obtain ⟨q, t, v, ht, rfl⟩ := exists_rat_mul_real_mul_integralUnits_eq z
  have h : ideleEquiv.symm (t, (v : (FiniteAdeleRing ℤ ℚ)ˣ)) =
      ideleEquiv.symm (t, 1) * ideleEquiv.symm (1, v) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  simp only [h, map_mul, hrat, hreal t ht, hfin, ideleCharacter_unitEmbedding,
    ideleCharacter_real ψ ht, ideleCharacter_integralUnits]

/-! ### The central character -/

variable {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {η : J →* ℂˣ} {k : ℤ} {f : ℍ → ℂ}
  {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}

variable (η) in
/-- The **central character** attached to a character `η` of a level `J` that contains the scalar
matrices of `Ô^×`: the character of `𝔸^×` trivial on `ℚ^×` and `ℝ_{>0}` with value `η(v · 1)` at
`v ∈ Ô^×`. -/
def centralCharacter (h : (integralUnits ℤ ℚ).map (GeneralLinearGroup.scalar (Fin 2)) ≤ J) :
    (AdeleRing ℤ ℚ)ˣ →* ℂˣ :=
  ideleCharacter ((η.comp (Subgroup.inclusion h)).comp
    ((GeneralLinearGroup.scalar (Fin 2)).subgroupMap (integralUnits ℤ ℚ)))

/-- The central character is trivial on `ℚ^×`. -/
@[simp]
theorem centralCharacter_unitEmbedding
    (h : (integralUnits ℤ ℚ).map (GeneralLinearGroup.scalar (Fin 2)) ≤ J) (q : ℚˣ) :
    centralCharacter η h (IdeleGroup.unitEmbedding ℤ ℚ q) = 1 :=
  ideleCharacter_unitEmbedding _ q

/-- The central character is trivial on `ℝ_{>0}`. -/
theorem centralCharacter_real
    (h : (integralUnits ℤ ℚ).map (GeneralLinearGroup.scalar (Fin 2)) ≤ J) {t : ℝˣ}
    (ht : 0 < (t : ℝ)) : centralCharacter η h (ideleEquiv.symm (t, 1)) = 1 :=
  ideleCharacter_real _ ht

/-- The central character at `v ∈ Ô^×` is `η(v · 1)`. -/
@[simp]
theorem centralCharacter_integralUnits
    (h : (integralUnits ℤ ℚ).map (GeneralLinearGroup.scalar (Fin 2)) ≤ J)
    (v : integralUnits ℤ ℚ) :
    centralCharacter η h (ideleEquiv.symm (1, v)) =
      η ⟨GeneralLinearGroup.scalar (Fin 2) (v : (FiniteAdeleRing ℤ ℚ)ˣ),
        h (Subgroup.mem_map_of_mem _ v.property)⟩ :=
  ideleCharacter_integralUnits _ v

/-- **The sign at the real place**: the central character at `-1 ∈ ℝ^×` is its value `η(-1)` at the
finite idele `-1`, because `-1 ∈ ℚ^×`. -/
theorem centralCharacter_real_neg_one
    (h : (integralUnits ℤ ℚ).map (GeneralLinearGroup.scalar (Fin 2)) ≤ J) :
    centralCharacter η h (ideleEquiv.symm (-1, 1)) =
      centralCharacter η h (ideleEquiv.symm (1, -1)) := by
  have hneg : ideleEquiv.symm (-1, 1) = IdeleGroup.unitEmbedding ℤ ℚ (-1) *
      ideleEquiv.symm (1, -1) := by
    refine ideleEquiv.injective ?_
    rw [map_mul, ideleEquiv_unitEmbedding, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      Prod.mk_mul_mk]
    refine Prod.ext (Units.ext (by simp)) (Units.ext (by simp [unitEmbedding_apply]))
  rw [hneg, map_mul, centralCharacter_unitEmbedding, one_mul]

/-- **The central character of an adelic lift**: if `J` is open, contains the scalar matrices of
`Ô^×`, and `det J` contains `Ô^×`, then right translation of an adelic lift by the scalar matrix of
an idele `z` is multiplication by `centralCharacter η h z`. -/
theorem IsAdelicLift.mul_scalar (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det)
    (h : (integralUnits ℤ ℚ).map (GeneralLinearGroup.scalar (Fin 2)) ≤ J)
    (hφ : IsAdelicLift J η k f φ) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) (z : (AdeleRing ℤ ℚ)ˣ) :
    φ (x * GeneralLinearGroup.scalar (Fin 2) z) = centralCharacter η h z * φ x := by
  obtain ⟨q, t, v, ht, rfl⟩ := exists_rat_mul_real_mul_integralUnits_eq z
  let w : J := ⟨GeneralLinearGroup.scalar (Fin 2) (v : (FiniteAdeleRing ℤ ℚ)ˣ),
    h (Subgroup.mem_map_of_mem _ v.property)⟩
  have hsplit : ideleEquiv.symm (t, (v : (FiniteAdeleRing ℤ ℚ)ˣ)) =
      ideleEquiv.symm (t, 1) * ideleEquiv.symm (1, v) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  have hrat : GeneralLinearGroup.scalar (Fin 2) (IdeleGroup.unitEmbedding ℤ ℚ q) =
      ofRat (GeneralLinearGroup.scalar (Fin 2) q) := by
    rw [ofRat_def, GeneralLinearGroup.map_scalar]
    exact congrArg _ (Units.ext (by simp))
  have hreal : GeneralLinearGroup.scalar (Fin 2) (ideleEquiv.symm (t, 1)) =
      ofReal (GeneralLinearGroup.scalar (Fin 2) t) := glEquiv.injective (by simp)
  have hfin : GeneralLinearGroup.scalar (Fin 2)
      (ideleEquiv.symm (1, (v : (FiniteAdeleRing ℤ ℚ)ˣ))) = ofFinite w :=
    glEquiv.injective (by simp [w])
  have hcomm : x * ofRat (GeneralLinearGroup.scalar (Fin 2) q) =
      ofRat (GeneralLinearGroup.scalar (Fin 2) q) * x := by
    rw [← hrat, GeneralLinearGroup.scalar_commute]
  rw [hsplit, map_mul, map_mul, map_mul, map_mul, centralCharacter_unitEmbedding,
    centralCharacter_real h ht, centralCharacter_integralUnits, one_mul, one_mul, hrat, hreal, hfin,
    ← mul_assoc, ← mul_assoc, hφ.mul_ofFinite, hφ.mul_ofReal_scalar hJ hdet _ ht, hcomm,
    hφ.ofRat_mul]

/-- If `J` is open, contains the scalar matrices of `Ô^×`, and `det J` contains `Ô^×`, then an
adelic lift has the central character `centralCharacter η h`, in the sense of
`TauCeti.HasCentralCharacter` for the subgroup of scalar matrices of `GL₂(𝔸)`. -/
theorem IsAdelicLift.hasCentralCharacter
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det)
    (h : (integralUnits ℤ ℚ).map (GeneralLinearGroup.scalar (Fin 2)) ≤ J)
    (hφ : IsAdelicLift J η k f φ) :
    HasCentralCharacter (GeneralLinearGroup.scalar (Fin 2)).range
      ((centralCharacter η h).comp
        (MonoidHom.ofInjective GeneralLinearGroup.scalar_injective).symm.toMonoidHom) φ := by
  rw [hasCentralCharacter_iff]
  intro z x
  obtain ⟨z, rfl⟩ := (MonoidHom.ofInjective GeneralLinearGroup.scalar_injective).surjective z
  rw [MonoidHom.ofInjective_apply, hφ.mul_scalar hJ hdet h]
  simp

end AdelicGL2

end TauCeti
