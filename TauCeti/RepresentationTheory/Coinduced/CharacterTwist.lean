/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Character.Twist

/-!
# Character twists and coinduction

Pointwise scaling by a character turns the twisted right translation action into ordinary
right translation on functions with a twisted transformation law. This identifies the twist
of a coinduced representation with coinduction from the restricted character twist.
-/

public noncomputable section

namespace Representation

variable {k G H W : Type*} [CommSemiring k] [Monoid G] [Monoid H]
  [AddCommMonoid W] [Module k W] (σ : Representation k H W) (φ : H →* G) (χ : G →* kˣ)

/-- Twisting coinduction by `χ` amounts to twisting the inducing representation by `χ ∘ φ`. -/
def charTwistCoindEquiv :
    (charTwist χ (coind φ σ)).Equiv (coind φ (charTwist (χ.comp φ) σ)) := by
  let e : (G → W) ≃ₗ[k] (G → W) :=
    LinearEquiv.piCongrRight fun g ↦ LinearEquiv.smulOfUnit (χ g)
  have he (f : G → W) (g : G) : e f g = (χ g : k) • f g := rfl
  refine .mk (e.ofSubmodules _ _ (Submodule.ext fun f ↦ ?_)) fun g ↦ ?_
  · obtain ⟨f, rfl⟩ := e.surjective f
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_coindV, mem_coindV]
    refine forall_congr' fun h ↦ forall_congr' fun g ↦ ?_
    simp only [he, map_mul, Units.val_mul, charTwist_apply_apply, MonoidHom.comp_apply,
      map_smul, smul_smul]
    rw [mul_comm (χ g : k), ← Units.val_mul, (χ (φ h) * χ g).isUnit.smul_left_cancel]
  · ext f x
    simp [he, smul_smul, mul_comm]

/-- The twist multiplies values pointwise by the character. -/
@[simp]
theorem charTwistCoindEquiv_apply (f : coindV φ σ) (g : G) :
    (σ.charTwistCoindEquiv φ χ f).val g = (χ g : k) • f.val g := by
  rfl

/-- The inverse scales values by the inverse character. -/
@[simp]
theorem charTwistCoindEquiv_symm_apply (f : coindV φ (charTwist (χ.comp φ) σ)) (g : G) :
    ((σ.charTwistCoindEquiv φ χ).symm f).val g = (↑(χ g)⁻¹ : k) • f.val g := by
  rfl

end Representation
