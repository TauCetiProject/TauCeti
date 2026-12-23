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

A character `ψ` of `Ô^×` extends in exactly one way to a character of the ideles `𝔸^×` of `ℚ`
trivial on `ℚ^×` and on `ℝ_{>0}`, which is `NumberField.IdeleGroup.ratCharacter ψ`.

Let `J` be a subgroup of `GL₂(𝔸_f)` containing the scalar matrices of `Ô^×`, such as `K₀(N)`, and
let `η` be a character of `J`. The **central character** attached to `η` is the extension of
`v ↦ η(v · 1)`. If moreover `J` is open and `Ô^× ⊆ det J`, then every adelic lift for the level `J`
and the character `η` has this central character. The value of the central character at the real
scalar `-1` is `η(-1)`, as `-1 ∈ ℚ^×` has the finite part `-1`: the sign at the real place is
dictated by the compatibility with the rational centre.

## Main definitions

* `TauCeti.AdelicGL2.centralCharacter η h`: the central character attached to `η`.

## Main results

* `TauCeti.AdelicGL2.eq_centralCharacter`: uniqueness of the central character.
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

variable {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {η : J →* ℂˣ} {k : ℤ} {f : ℍ → ℂ}
  {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}

variable (η) in
/-- The **central character** attached to a character `η` of a level `J` that contains the scalar
matrices of `Ô^×`: the character of `𝔸^×` trivial on `ℚ^×` and `ℝ_{>0}` with value `η(v · 1)` at
`v ∈ Ô^×`. -/
def centralCharacter (h : (integralUnits ℤ ℚ).map (GeneralLinearGroup.scalar (Fin 2)) ≤ J) :
    (AdeleRing ℤ ℚ)ˣ →* ℂˣ :=
  IdeleGroup.ratCharacter ((η.comp (Subgroup.inclusion h)).comp
    ((GeneralLinearGroup.scalar (Fin 2)).subgroupMap (integralUnits ℤ ℚ)))

variable (η) in
/-- The central character is the extension of `v ↦ η(v · 1)` to `𝔸^×` by
`NumberField.IdeleGroup.ratCharacter`. -/
theorem centralCharacter_def
    (h : (integralUnits ℤ ℚ).map (GeneralLinearGroup.scalar (Fin 2)) ≤ J) :
    centralCharacter η h = IdeleGroup.ratCharacter ((η.comp (Subgroup.inclusion h)).comp
      ((GeneralLinearGroup.scalar (Fin 2)).subgroupMap (integralUnits ℤ ℚ))) :=
  (rfl)

/-- The central character is trivial on `ℚ^×`. -/
@[simp]
theorem centralCharacter_unitEmbedding
    (h : (integralUnits ℤ ℚ).map (GeneralLinearGroup.scalar (Fin 2)) ≤ J) (q : ℚˣ) :
    centralCharacter η h (IdeleGroup.unitEmbedding ℤ ℚ q) = 1 :=
  IdeleGroup.ratCharacter_unitEmbedding _ q

/-- The central character is trivial on `ℝ_{>0}`. -/
theorem centralCharacter_real
    (h : (integralUnits ℤ ℚ).map (GeneralLinearGroup.scalar (Fin 2)) ≤ J) {t : ℝˣ}
    (ht : 0 < (t : ℝ)) : centralCharacter η h (IdeleGroup.ratEquiv.symm (t, 1)) = 1 :=
  IdeleGroup.ratCharacter_real _ ht

/-- The central character at `v ∈ Ô^×` is `η(v · 1)`. -/
@[simp]
theorem centralCharacter_integralUnits
    (h : (integralUnits ℤ ℚ).map (GeneralLinearGroup.scalar (Fin 2)) ≤ J)
    (v : integralUnits ℤ ℚ) :
    centralCharacter η h (IdeleGroup.ofFiniteIdele ℤ ℚ v) =
      η ⟨GeneralLinearGroup.scalar (Fin 2) (v : (FiniteAdeleRing ℤ ℚ)ˣ),
        h (Subgroup.mem_map_of_mem _ v.property)⟩ := by
  rw [centralCharacter_def, IdeleGroup.ratCharacter_integralUnits, MonoidHom.comp_apply,
    MonoidHom.comp_apply]
  exact congrArg η (Subtype.ext (by simp))

/-- **Uniqueness of the central character**: `centralCharacter η h` is the only character of `𝔸^×`
that is trivial on `ℚ^×` and on `ℝ_{>0}` and has the value `η(v · 1)` at `v ∈ Ô^×`. -/
theorem eq_centralCharacter
    (h : (integralUnits ℤ ℚ).map (GeneralLinearGroup.scalar (Fin 2)) ≤ J)
    {ω : (AdeleRing ℤ ℚ)ˣ →* ℂˣ} (hrat : ∀ q : ℚˣ, ω (IdeleGroup.unitEmbedding ℤ ℚ q) = 1)
    (hreal : ∀ t : ℝˣ, 0 < (t : ℝ) → ω (IdeleGroup.ratEquiv.symm (t, 1)) = 1)
    (hfin : ∀ v : integralUnits ℤ ℚ, ω (IdeleGroup.ofFiniteIdele ℤ ℚ v) =
      η ⟨GeneralLinearGroup.scalar (Fin 2) (v : (FiniteAdeleRing ℤ ℚ)ˣ),
        h (Subgroup.mem_map_of_mem _ v.property)⟩) :
    ω = centralCharacter η h :=
  IdeleGroup.eq_ratCharacter hrat hreal fun v ↦ by
    rw [hfin, ← centralCharacter_integralUnits h, centralCharacter_def,
      IdeleGroup.ratCharacter_integralUnits]

/-- **The sign at the real place**: the central character at `-1 ∈ ℝ^×` is its value `η(-1)` at the
finite idele `-1`, because `-1 ∈ ℚ^×`. -/
theorem centralCharacter_real_neg_one
    (h : (integralUnits ℤ ℚ).map (GeneralLinearGroup.scalar (Fin 2)) ≤ J) :
    centralCharacter η h (IdeleGroup.ratEquiv.symm (-1, 1)) =
      centralCharacter η h (IdeleGroup.ofFiniteIdele ℤ ℚ (-1)) := by
  have hneg : IdeleGroup.ratEquiv.symm (-1, 1) = IdeleGroup.unitEmbedding ℤ ℚ (-1) *
      IdeleGroup.ofFiniteIdele ℤ ℚ (-1) := by
    refine IdeleGroup.ratEquiv.injective ?_
    rw [map_mul, IdeleGroup.ratEquiv_unitEmbedding, MulEquiv.apply_symm_apply,
      IdeleGroup.ratEquiv_ofFiniteIdele, Prod.mk_mul_mk]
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
  obtain ⟨q, t, v, ht, rfl⟩ := IdeleGroup.exists_rat_mul_real_mul_integralUnits_eq z
  let w : J := ⟨GeneralLinearGroup.scalar (Fin 2) (v : (FiniteAdeleRing ℤ ℚ)ˣ),
    h (Subgroup.mem_map_of_mem _ v.property)⟩
  have hrat : GeneralLinearGroup.scalar (Fin 2) (IdeleGroup.unitEmbedding ℤ ℚ q) =
      ofRat (GeneralLinearGroup.scalar (Fin 2) q) := by
    rw [ofRat_def, GeneralLinearGroup.map_scalar]
    exact congrArg _ (Units.ext (by simp))
  -- The scalar matrix of `z` is the product of those of `q`, `t` and `v`.
  have hscalar : GeneralLinearGroup.scalar (Fin 2) (IdeleGroup.unitEmbedding ℤ ℚ q *
      IdeleGroup.ratEquiv.symm (t, 1) * IdeleGroup.ofFiniteIdele ℤ ℚ v) =
      ofRat (GeneralLinearGroup.scalar (Fin 2) q) *
        (ofReal (GeneralLinearGroup.scalar (Fin 2) t) * ofFinite w) := by
    rw [map_mul, map_mul, hrat, mul_assoc]
    exact congrArg _ (glEquiv.injective (by simp [w]))
  have hchar : centralCharacter η h (IdeleGroup.unitEmbedding ℤ ℚ q *
      IdeleGroup.ratEquiv.symm (t, 1) * IdeleGroup.ofFiniteIdele ℤ ℚ v) = η w := by
    rw [map_mul, map_mul, centralCharacter_unitEmbedding, centralCharacter_real h ht,
      centralCharacter_integralUnits, one_mul, one_mul]
  have hcomm : x * ofRat (GeneralLinearGroup.scalar (Fin 2) q) =
      ofRat (GeneralLinearGroup.scalar (Fin 2) q) * x := by
    rw [← hrat, GeneralLinearGroup.scalar_commute]
  rw [hscalar, hchar, ← mul_assoc, ← mul_assoc, hφ.mul_ofFinite,
    hφ.mul_ofReal_scalar hJ hdet _ ht, hcomm, hφ.ofRat_mul]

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
