/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Algebra.AlgebraicGroup.CharacterVariety.ReductiveHom
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Points
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Adjoint.Points
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.OfGL.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Reductive homomorphisms to `GLₙ` and `SLₙ`

A homomorphism `ρ` from a group to a subgroup of `GLₙ(k)` or `SLₙ(k)` is reductive in the sense of
`TauCeti.IsReductiveRep` exactly when the conjugation action `X ↦ ρ(γ) X ρ(γ)⁻¹` on all
matrices, respectively on trace-zero matrices, is semisimple. In particular:

* a homomorphism whose values are diagonal matrices is reductive;
* a homomorphism whose values are unipotent matrices is reductive only if it is trivial.

No hypothesis is made on the field `k`.

## Main results

* `TauCeti.GeneralLinear.isReductiveRep_iff`, `TauCeti.SpecialLinear.isReductiveRep_iff`:
  reductivity as semisimplicity of conjugation on matrices.
* `TauCeti.GeneralLinear.isReductiveRep_of_isDiag`,
  `TauCeti.SpecialLinear.isReductiveRep_of_isDiag`: diagonal homomorphisms.
* `TauCeti.GeneralLinear.isReductiveRep_iff_eq_one_of_isUnipotent`,
  `TauCeti.SpecialLinear.isReductiveRep_iff_eq_one_of_isUnipotent`: unipotent homomorphisms.
-/

public section

namespace TauCeti

universe u

variable {k : Type u} [Field k] {Γ : Type*} [Group Γ] {n : ℕ}

namespace GeneralLinear

variable {G : Subgroup (WithConv (coordinateHopfAlgebra k n →ₐ[k] k))} {ρ : Γ →* G}

/-- A homomorphism to a subgroup of `GLₙ(k)` is reductive exactly when its conjugation action on
matrices is semisimple. -/
theorem isReductiveRep_iff : IsReductiveRep G ρ ↔
    (adRepresentation ((pointsMulEquiv (R := k) (A := k) n).toMonoidHom.comp
      (G.subtype.comp ρ))).IsSemisimpleRepresentation := by
  rw [isReductiveRep_def, adRepresentation_comp]
  exact ((adjointRepresentationEquiv k k n).res _).isSemisimpleRepresentation_iff

/-- A homomorphism to `GLₙ(k)` with diagonal values is reductive. -/
theorem isReductiveRep_of_isDiag
    (h : ∀ γ, (pointsMulEquiv n (ρ γ : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) :
      Matrix (Fin n) (Fin n) k).IsDiag) : IsReductiveRep G ρ :=
  isReductiveRep_iff.2 (isSemisimpleRepresentation_adRepresentation_of_isDiag h)

/-- **A homomorphism to `GLₙ(k)` with unipotent values is reductive exactly when it is trivial.** -/
theorem isReductiveRep_iff_eq_one_of_isUnipotent
    (h : ∀ γ, IsNilpotent ((pointsMulEquiv n
      (ρ γ : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) : Matrix (Fin n) (Fin n) k) - 1)) :
    IsReductiveRep G ρ ↔ ρ = 1 := by
  rw [isReductiveRep_iff, isSemisimpleRepresentation_adRepresentation_iff_eq_one h]
  refine ⟨fun h ↦ MonoidHom.ext fun γ ↦ Subtype.ext ?_, ?_⟩
  swap
  · rintro rfl
    ext1
    exact map_one (pointsMulEquiv n)
  exact (map_eq_one_iff _ (pointsMulEquiv n).injective).1 (DFunLike.congr_fun h γ)

end GeneralLinear

namespace SpecialLinear

variable {G : Subgroup (WithConv (coordinateHopfAlgebra k n →ₐ[k] k))} {ρ : Γ →* G}

/-- A homomorphism to a subgroup of `SLₙ(k)` is reductive exactly when its conjugation action on
trace-zero matrices is semisimple. -/
theorem isReductiveRep_iff : IsReductiveRep G ρ ↔
    (adZeroRepresentation ((pointsToGL k k n).comp
      (G.subtype.comp ρ))).IsSemisimpleRepresentation := by
  rw [isReductiveRep_def, adZeroRepresentation_comp]
  exact ((adjointRepresentationEquiv k k n).res _).isSemisimpleRepresentation_iff

private theorem coe_pointsToGL_comp (γ : Γ) :
    ((pointsToGL k k n).comp (G.subtype.comp ρ) γ : Matrix (Fin n) (Fin n) k) =
      pointsMulEquiv (R := k) (A := k) n (ρ γ : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) := by
  rw [MonoidHom.comp_apply, pointsToGL_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  rfl

/-- A homomorphism to `SLₙ(k)` with diagonal values is reductive. -/
theorem isReductiveRep_of_isDiag
    (h : ∀ γ, (pointsMulEquiv (R := k) (A := k) n
      (ρ γ : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) :
        Matrix (Fin n) (Fin n) k).IsDiag) : IsReductiveRep G ρ :=
  isReductiveRep_iff.2 (isSemisimpleRepresentation_adZeroRepresentation_of_isDiag fun γ ↦ by
    rw [coe_pointsToGL_comp]
    exact h γ)

/-- **A homomorphism to `SLₙ(k)` with unipotent values is reductive exactly when it is trivial.** -/
theorem isReductiveRep_iff_eq_one_of_isUnipotent
    (h : ∀ γ, IsNilpotent ((pointsMulEquiv (R := k) (A := k) n
      (ρ γ : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) : Matrix (Fin n) (Fin n) k) - 1)) :
    IsReductiveRep G ρ ↔ ρ = 1 := by
  rw [isReductiveRep_iff, isSemisimpleRepresentation_adZeroRepresentation_iff_eq_one fun γ ↦ by
    rw [coe_pointsToGL_comp]
    exact h γ]
  refine ⟨fun h ↦ MonoidHom.ext fun γ ↦ Subtype.ext ?_, ?_⟩
  swap
  · rintro rfl
    ext1
    exact map_one (pointsToGL k k n)
  refine (map_eq_one_iff _ (pointsMulEquiv (R := k) (A := k) n).injective).1 ?_
  refine (map_eq_one_iff _ Matrix.SpecialLinearGroup.toGL_injective).1 ?_
  rw [← pointsToGL_apply]
  exact DFunLike.congr_fun h γ

end SpecialLinear

end TauCeti
