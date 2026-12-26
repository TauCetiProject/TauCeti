/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Recovering a character twist from the operators

If the operators of two group representations are pointwise proportional on a
faithful module, the proportionality factors form a unique unit-valued character.
The kernel of the character records exactly where the two actions agree.
-/

public section

namespace Representation

variable {R G M : Type*} [CommSemiring R] [Group G] [AddCommMonoid M] [Module R M]
  [FaithfulSMul R M]

/-- On a faithful module, a scalar multiplying a group operator can be recovered from
the scaled operator. -/
theorem smul_apply_injective (ρ : Representation R G M) (g : G) :
    Function.Injective fun a : R ↦ a • ρ g := by
  intro a b h
  refine FaithfulSMul.eq_of_smul_eq_smul fun x : M ↦ ?_
  simpa only [LinearMap.smul_apply, self_inv_apply] using LinearMap.congr_fun h (ρ g⁻¹ x)

/-- The subgroup on which a twist and the original representation coincide is the
kernel of the twisting character. -/
@[simp]
theorem eqLocus_charTwist (χ : G →* Rˣ) (ρ : Representation R G M) :
    (charTwist χ ρ).eqLocus ρ = χ.ker := by
  ext g
  rw [MonoidHom.mem_eqLocus, MonoidHom.mem_ker, charTwist_apply, ← Units.val_eq_one]
  simpa using (ρ.smul_apply_injective g).eq_iff (a := (χ g : R)) (b := 1)

/-- Pointwise proportionality of group operators gives a unique character twist. -/
theorem existsUnique_charTwist_of_forall_exists_smul {ρ σ : Representation R G M}
    (h : ∀ g, ∃ a : R, σ g = a • ρ g) :
    ∃! χ : G →* Rˣ, σ = charTwist χ ρ := by
  choose a ha using h
  let ψ : G →* R :=
    { toFun := a
      map_one' := ρ.smul_apply_injective 1 (by simpa using (ha 1).symm)
      map_mul' := fun g t ↦ ρ.smul_apply_injective (g * t) (by
        dsimp only
        rw [← ha]
        simp only [map_mul, ha g, ha t, smul_mul_assoc, mul_smul_comm, smul_smul,
          mul_comm (a t)]) }
  refine ⟨ψ.toHomUnits, MonoidHom.ext fun g ↦ ?_, ?_⟩
  · rw [charTwist_apply, MonoidHom.coe_toHomUnits]
    exact ha g
  · intro χ hχ
    refine MonoidHom.ext fun g ↦ Units.ext (ρ.smul_apply_injective g ?_)
    dsimp only
    rw [MonoidHom.coe_toHomUnits, ← charTwist_apply, ← hχ]
    exact ha g

end Representation
