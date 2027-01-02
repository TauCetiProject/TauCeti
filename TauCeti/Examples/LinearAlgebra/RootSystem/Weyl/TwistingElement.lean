/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.Base
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TwistingElement

/-!
# Twisting elements of special linear groups and of `PGL₂`

For the trivial action on the diagonal root datum of `SL_{r+1}`, there is exactly one twisting
element, the sum of the fundamental weights. For `PGL₂` there is none, because the simple coroot is
twice a cocharacter.
-/

public section

namespace TauCeti.Examples

open RootPairing

universe u

variable {Γ : Type*} [Monoid Γ]

/-- **The only twisting element of `SL_{r+1}` is the sum of the fundamental weights**, the vector
`(1, …, 1)` in the basis of fundamental weights. For `SL₂` it is the fundamental weight. -/
theorem isTwistingElement_specialLinear_iff {r : ℕ} {θ : ULift.{u} (Fin r) →₀ ℤ} :
    (SpecialLinear.diagonalRootBase.{u} r).IsTwistingElement (1 : Γ →* _) θ ↔ ∀ i, θ i = 1 := by
  rw [Base.isTwistingElement_one_iff]
  simp only [SpecialLinear.mem_diagonalRootBase_support, forall_exists_index,
    forall_apply_eq_imp_iff, ULift.forall]
  refine forall_congr' fun i ↦ ?_
  have hi : SpecialLinear.diagonalSimpleRootIndex r i =
      ⟨(i.castSucc, i.succ), Fin.castSucc_lt_succ.ne⟩ :=
    Subtype.ext <| Prod.ext (SpecialLinear.diagonalSimpleRootIndex_fst r i)
      (SpecialLinear.diagonalSimpleRootIndex_snd r i)
  rw [hi, RootPairing.coroot', LinearMap.flip_apply,
    SpecialLinear.diagonalRootDatum_coroot_castSucc_succ,
    SpecialLinear.diagonalRootDatum_toLinearMap, SplitTorus.dotPairing_single, mul_one]

/-- **`PGL₂` has no twisting element**: its simple coroot is twice a cocharacter. -/
theorem not_isTwistingElement_projectiveGeneralLinear_two {θ : ULift.{u} (Fin 1) →₀ ℤ} :
    ¬ (ProjectiveGeneralLinear.diagonalRootBase.{u} 1).IsTwistingElement (1 : Γ →* _) θ := by
  refine Base.not_isTwistingElement_of_coroot_eq_two_smul (y := 1) (by decide)
    ((ProjectiveGeneralLinear.mem_diagonalRootBase_support 1 _).mpr ⟨0, rfl⟩) ?_
  ext i
  simp [Subsingleton.elim i ⟨0⟩]

end TauCeti.Examples
