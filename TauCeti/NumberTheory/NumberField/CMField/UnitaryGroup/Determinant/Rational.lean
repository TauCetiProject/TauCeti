/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic

/-!
# The determinant of rational points

As the idele `(det a, det a)` of `a ∈ GL_n(E)` is the principal idele of `det a`
(`NumberField.IdeleGroup.ofInfiniteIdele_map_mul_ofFiniteIdele_map`), the determinant of
a rational point `γ ∈ Γ_V` of a hermitian space `V` with an adelic frame is a principal idele.
Automorphic characters of `U(1)` are trivial on principal ideles, hence on these determinants.

## Main results

* `TauCeti.adelicUnitaryGroup.coe_det_rationalEmbedding`: the determinant of the rational
  embedding of `γ ∈ U(J)(E⁺)` is the principal idele of `det γ`.
* `TauCeti.adelicUnitaryGroup.det_mem_principalSubgroup_of_mem_rationalPoints`: the determinant
  of a rational point is principal.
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

end TauCeti
