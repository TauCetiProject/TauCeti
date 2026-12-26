/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.RaisesDegree
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant

/-!
# The determinant of rational points and of unipotent isometries

As the idele `(det a, det a)` of `a ∈ GL_n(E)` is the principal idele of `det a`
(`NumberField.IdeleGroup.ofInfiniteIdele_map_mul_ofFiniteIdele_map`), the determinant of
a rational point `γ ∈ Γ_V` of a hermitian space `V` with an adelic frame is a principal idele.
Automorphic characters of `U(1)` are trivial on principal ideles, hence on these determinants.

The determinant can also be read off the rational coordinates `x g x⁻¹` of an adelic isometry `g`.
In particular it is `1` if these differ from the identity by matrices raising a degree by a
positive amount.

## Main results

* `TauCeti.adelicUnitaryGroup.coe_det_rationalEmbedding`: the determinant of the rational
  embedding of `γ ∈ U(J)(E⁺)` is the principal idele of `det γ`.
* `TauCeti.adelicUnitaryGroup.det_mem_principalSubgroup_of_mem_rationalPoints`: the determinant
  of a rational point is principal.
* `TauCeti.FramedHermitianSpace.coe_det_eq_det_rationalCoords`: the components of `det g` are the
  determinants of the rational coordinates of `g`; so `det g = 1` iff these determinants are `1`
  (`TauCeti.FramedHermitianSpace.det_eq_one_iff_det_rationalCoords`).
* `TauCeti.FramedHermitianSpace.det_eq_one_of_raisesDegree`: an adelic isometry whose rational
  coordinates, at the infinite and at the finite places, differ from the identity by matrices
  raising a degree by positive amounts has determinant `1`.
-/

public section

open NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]

namespace adelicUnitaryGroup

variable [IsCMField E] {s : n → ℤˣ} (V : FramedHermitianSpace E s)

/-- The determinant of the rational embedding `x⁻¹ γ x` of `γ ∈ U(J)(E⁺)` is the principal idele
of `det γ`. -/
@[simp]
theorem coe_det_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    (det E s (V.rationalEmbedding γ) : IdeleGroup (𝓞 E) E) =
      IdeleGroup.unitEmbedding (𝓞 E) E (GeneralLinearGroup.det (γ : GL n E)) := by
  -- The determinant of a conjugate `x⁻¹ m x` is `det m`.
  rw [coe_det, FramedHermitianSpace.coe_rationalEmbedding]
  simp only [map_mul, map_inv, inv_mul_cancel_comm]
  rw [GeneralLinearGroup.map_det, GeneralLinearGroup.map_det]
  exact IdeleGroup.ofInfiniteIdele_map_mul_ofFiniteIdele_map (𝓞 E) E _

variable {V} in
/-- The determinant of a rational point `γ ∈ Γ_V` is a principal idele. -/
theorem det_mem_principalSubgroup_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    (hγ : γ ∈ V.rationalPoints) :
    (det E s γ : IdeleGroup (𝓞 E) E) ∈ IdeleGroup.principalSubgroup (𝓞 E) E := by
  rw [FramedHermitianSpace.rationalPoints_def] at hγ
  obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.1 hγ
  rw [coe_det_rationalEmbedding]
  exact ⟨_, rfl⟩

end adelicUnitaryGroup

namespace FramedHermitianSpace

variable [IsCMField E] {s : n → ℤˣ} (V : FramedHermitianSpace E s)

/-- **The determinant in rational coordinates**: the components of the idele `det g` are the
determinants of the rational coordinates `x g x⁻¹` of `g` at the infinite and at the finite
places. -/
theorem coe_det_eq_det_rationalCoords (g : adelicUnitaryGroup E s) :
    ((adelicUnitaryGroup.det E s g : IdeleGroup (𝓞 E) E) : AdeleRing (𝓞 E) E) =
      ((V.rationalCoords g).1.det, (V.rationalCoords g).2.det) := by
  -- The rational coordinates are conjugate to the components of `g`.
  rw [rationalCoords_fst, rationalCoords_snd, ← coe_units_inv, ← coe_units_inv, det_units_conj,
    det_units_conj, adelicUnitaryGroup.coe_det]
  simp only [Units.val_mul, IdeleGroup.coe_ofInfiniteIdele, IdeleGroup.coe_ofFiniteIdele,
    GeneralLinearGroup.val_det_apply]
  -- Adeles are multiplied componentwise.
  exact Prod.ext (mul_one _) (one_mul _)

/-- An adelic isometry has determinant `1` exactly when its rational coordinates have determinant
`1` at the infinite and at the finite places. -/
theorem det_eq_one_iff_det_rationalCoords {g : adelicUnitaryGroup E s} :
    adelicUnitaryGroup.det E s g = 1 ↔
      (V.rationalCoords g).1.det = 1 ∧ (V.rationalCoords g).2.det = 1 := by
  rw [← OneMemClass.coe_eq_one, ← Units.val_eq_one, V.coe_det_eq_det_rationalCoords]
  exact Prod.mk_eq_one

/-- If the rational coordinates of an adelic isometry `g` differ from the identity by a matrix
raising a degree by at least `k₁ > 0` at the infinite places, and by one raising a possibly
different degree by at least `k₂ > 0` at the finite places, then `det g = 1`. -/
theorem det_eq_one_of_raisesDegree {deg₁ deg₂ : n → ℤ} {k₁ k₂ : ℤ} {g : adelicUnitaryGroup E s}
    (h₁ : RaisesDegree deg₁ k₁ ((V.rationalCoords g).1 - 1)) (hk₁ : 0 < k₁)
    (h₂ : RaisesDegree deg₂ k₂ ((V.rationalCoords g).2 - 1)) (hk₂ : 0 < k₂) :
    adelicUnitaryGroup.det E s g = 1 :=
  V.det_eq_one_iff_det_rationalCoords.2
    ⟨h₁.det_eq_one_of_sub_one hk₁, h₂.det_eq_one_of_sub_one hk₂⟩

end FramedHermitianSpace

end TauCeti
