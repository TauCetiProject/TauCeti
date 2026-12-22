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
* `TauCeti.FramedHermitianSpace.det_eq_one_of_raisesDegree`: an adelic isometry whose rational
  coordinates, at the infinite and at the finite places, differ from the identity by matrices
  raising the degree by at least `k > 0` has determinant `1`.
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

/-- If the rational coordinates of an adelic isometry `g`, at the infinite and at the finite places,
differ from the identity by matrices raising a degree by at least `k > 0`, then `det g = 1`. -/
theorem FramedHermitianSpace.det_eq_one_of_raisesDegree [IsCMField E] {s : n → ℤˣ}
    (V : FramedHermitianSpace E s) {deg : n → ℤ} {k : ℤ} {g : adelicUnitaryGroup E s}
    (h₁ : RaisesDegree deg k ((V.rationalCoords g).1 - 1))
    (h₂ : RaisesDegree deg k ((V.rationalCoords g).2 - 1)) (hk : 0 < k) :
    adelicUnitaryGroup.det E s g = 1 := by
  have hd₁ := h₁.det_eq_one_of_sub_one hk
  have hd₂ := h₂.det_eq_one_of_sub_one hk
  -- The rational coordinates are conjugate to the components of `g`.
  rw [V.rationalCoords_fst, ← coe_units_inv, det_units_conj] at hd₁
  rw [V.rationalCoords_snd, ← coe_units_inv, det_units_conj] at hd₂
  have hg₁ : GeneralLinearGroup.det (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 = 1 :=
    Units.ext (by rw [GeneralLinearGroup.val_det_apply, Units.val_one, hd₁])
  have hg₂ : GeneralLinearGroup.det (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 = 1 :=
    Units.ext (by rw [GeneralLinearGroup.val_det_apply, Units.val_one, hd₂])
  refine Subtype.ext ?_
  rw [adelicUnitaryGroup.coe_det, hg₁, hg₂]
  simp

end TauCeti
