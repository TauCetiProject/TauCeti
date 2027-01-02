/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import TauCeti.NumberTheory.HeckeRing.Algebra
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.NumberTheory.HeckeRing.LinearExtension

/-!
# Twists of the Hecke ring by a character

Let `H` be a subgroup of a group `G` and `Δ` a submonoid of `G` that forms a Hecke pair with `H`.
Let `χ : Δ → R` be a multiplicative character with values in a commutative semiring that is trivial
on `H`. Then `[H g H] ↦ χ(g) [H g H]` is an endomorphism of the `R`-algebra `𝕋 Δ H R`, the *twist*
by `χ`. It is an automorphism if the values of `χ` are units.

The character is defined only on the submonoid `Δ`, and its values need not be units. For a
character `G → Aˣ` of the whole group, the twist of the algebra of Hecke functions is
`Subgroup.HeckeFunctionAlgebra.charTwist`.

## Main definitions

* `HeckeCosetModule.charTwistAlgHom`: the twist by a character, as a homomorphism of algebras.

## Main results

* `HeckeCosetModule.charTwistAlgHom_apply_mk`, `HeckeCosetModule.charTwistAlgHom_single_mk`: the
  twist multiplies the coefficient of `H g H` by `χ(g)`.
* `HeckeCosetModule.charTwistAlgHom_charTwistAlgHom`: the twist by a product of characters.
* `HeckeCosetModule.charTwistAlgHom_bijective`: the twist by a character with values in the units is
  bijective.
-/

public section

open DoubleCoset
open scoped HeckeCosetModule

namespace HeckeCosetModule

variable {G R : Type*} [Group G] [CommSemiring R] {Δ : Submonoid G} {H : Subgroup G}
  [IsHeckeTriple Δ H H]

/-- The twist by a character as a linear map. -/
private noncomputable def charTwistLinearMap (χ : Δ →* R) : 𝕋 Δ H R →ₗ[R] 𝕋 Δ H R :=
  -- `𝕋 Δ H R` is a type synonym for the finitely supported functions on the double cosets.
  Finsupp.linearCombination R fun D : HeckeCoset Δ H H ↦ Finsupp.single D (χ D.rep)

omit [IsHeckeTriple Δ H H] in
private theorem charTwistLinearMap_apply (χ : Δ →* R) (f : 𝕋 Δ H R) (D : HeckeCoset Δ H H) :
    charTwistLinearMap χ f D = χ D.rep * f D :=
  -- Both sides are, by definition, those of the lemma on finitely supported functions.
  (Finsupp.linearCombination_single_apply_eq_mul _ f D).trans (_root_.mul_comm _ _)

omit [IsHeckeTriple Δ H H] in
private theorem charTwistLinearMap_single (χ : Δ →* R) (D : HeckeCoset Δ H H) (r : R) :
    charTwistLinearMap χ (single R D r) = single R D (χ D.rep * r) := by
  classical
  ext E
  rw [charTwistLinearMap_apply, single_apply, single_apply]
  split_ifs with h <;> simp [h]

private theorem charTwistLinearMap_mul {χ : Δ →* R} (hχ : ∀ g : Δ, (g : G) ∈ H → χ g = 1)
    (f f' : 𝕋 Δ H R) :
    charTwistLinearMap χ (f * f') = charTwistLinearMap χ f * charTwistLinearMap χ f' := by
  classical
  refine LinearMap.map_mul_of_basis _ (fun D₁ D₂ ↦ DFunLike.ext _ _ fun D ↦ ?_) f f'
  have hsmul : (single R D₁ (χ D₁.rep) * single R D₂ (χ D₂.rep) : 𝕋 Δ H R) =
      (χ D₁.rep * χ D₂.rep) • (single R D₁ 1 * single R D₂ 1) := by
    rw [← smul_single_one R D₁ (χ _), ← smul_single_one R D₂ (χ _), smul_mul_smul_comm]
  rw [charTwistLinearMap_apply, charTwistLinearMap_single, charTwistLinearMap_single,
    _root_.mul_one, _root_.mul_one, hsmul, smul_apply]
  by_cases h : mul R (single R D₁ 1) (single R D₂ 1) D = 0
  · rw [mul_def, h, MulZeroClass.mul_zero, MulZeroClass.mul_zero]
  -- `D` occurs in the product, so its representative is a product of elements of `D₁` and `D₂`.
  obtain ⟨E₁, E₂, h₁, h₂, x₁, hx₁, x₂, hx₂, hx⟩ :=
    exists_mul_eq_of_mul_apply_ne_zero h D.rep_mem
  rw [single_apply] at h₁ h₂
  obtain rfl : D₁ = E₁ := (ite_ne_right_iff.1 h₁).1
  obtain rfl : D₂ = E₂ := (ite_ne_right_iff.1 h₂).1
  have hΔ {E : HeckeCoset Δ H H} {x : G} (hx : x ∈ E.toSet) : x ∈ Δ :=
    Submonoid.mem_of_mem_doubleCoset (IsHeckeTriple.left_le H) (IsHeckeTriple.left_le H)
      E.rep.property (E.toSet_eq_doubleCoset_rep ▸ hx)
  have hχ' {E : HeckeCoset Δ H H} {x : G} (hx : x ∈ E.toSet) : χ ⟨x, hΔ hx⟩ = χ E.rep :=
    HeckeCoset.monoidHom_apply_eq_of_mk_eq (IsHeckeTriple.left_le H) (IsHeckeTriple.left_le H) hχ hχ
      ((HeckeCoset.mem_toSet_iff.1 hx).trans E.mk_rep.symm)
  rw [← hχ' hx₁, ← hχ' hx₂, ← map_mul, show D.rep = ⟨x₁, hΔ hx₁⟩ * ⟨x₂, hΔ hx₂⟩ from
    Subtype.ext hx.symm]

/-- **The twist of the Hecke ring by a character** `χ` of `Δ` that is trivial on `H`: the
endomorphism `[H g H] ↦ χ(g) [H g H]` of the algebra `𝕋 Δ H R`. -/
noncomputable def charTwistAlgHom (χ : Δ →* R) (hχ : ∀ g : Δ, (g : G) ∈ H → χ g = 1) :
    𝕋 Δ H R →ₐ[R] 𝕋 Δ H R :=
  AlgHom.ofLinearMap (charTwistLinearMap χ)
    (by rw [one_def, charTwistLinearMap_single, _root_.mul_one, hχ _ HeckeCoset.rep_one_mem])
    (charTwistLinearMap_mul hχ)

section

variable {χ ψ : Δ →* R} (hχ : ∀ g : Δ, (g : G) ∈ H → χ g = 1)
  (hψ : ∀ g : Δ, (g : G) ∈ H → ψ g = 1)

/-- The twist by `χ` multiplies the coefficient of the double coset `D` by the value of `χ` at the
chosen representative of `D`. -/
theorem charTwistAlgHom_apply (f : 𝕋 Δ H R) (D : HeckeCoset Δ H H) :
    charTwistAlgHom χ hχ f D = χ D.rep * f D := by
  rw [charTwistAlgHom, AlgHom.ofLinearMap_apply, charTwistLinearMap_apply]

/-- **The twist by `χ` multiplies the coefficient of `H g H` by `χ(g)`.** -/
@[simp]
theorem charTwistAlgHom_apply_mk (f : 𝕋 Δ H R) (g : Δ) :
    charTwistAlgHom χ hχ f (HeckeCoset.mk H H g) = χ g * f (HeckeCoset.mk H H g) := by
  rw [charTwistAlgHom_apply,
    HeckeCoset.monoidHom_apply_eq_of_mk_eq (IsHeckeTriple.left_le H) (IsHeckeTriple.left_le H) hχ hχ
      (HeckeCoset.mk_rep (.mk H H g))]

/-- The twist by `χ` multiplies the basis element of the double coset `D` by the value of `χ` at the
chosen representative of `D`. -/
theorem charTwistAlgHom_single (D : HeckeCoset Δ H H) (r : R) :
    charTwistAlgHom χ hχ (single R D r) = single R D (χ D.rep * r) := by
  rw [charTwistAlgHom, AlgHom.ofLinearMap_apply, charTwistLinearMap_single]

/-- **The twist by `χ`** sends `r [H g H]` to `χ(g) r [H g H]`. -/
@[simp]
theorem charTwistAlgHom_single_mk (g : Δ) (r : R) :
    charTwistAlgHom χ hχ (single R (HeckeCoset.mk H H g) r) =
      single R (HeckeCoset.mk H H g) (χ g * r) := by
  rw [charTwistAlgHom_single,
    HeckeCoset.monoidHom_apply_eq_of_mk_eq (IsHeckeTriple.left_le H) (IsHeckeTriple.left_le H) hχ hχ
      (HeckeCoset.mk_rep (.mk H H g))]

/-- The twist by the trivial character is the identity. -/
@[simp]
theorem charTwistAlgHom_one :
    charTwistAlgHom (1 : Δ →* R) (fun _ _ ↦ rfl) = AlgHom.id R (𝕋 Δ H R) :=
  AlgHom.ext fun f ↦ DFunLike.ext _ _ fun D ↦ by simp [charTwistAlgHom_apply]

/-- The twist by `ψ`, followed by the twist by `χ`, is the twist by `χ ψ`. -/
@[simp]
theorem charTwistAlgHom_charTwistAlgHom (f : 𝕋 Δ H R) :
    charTwistAlgHom χ hχ (charTwistAlgHom ψ hψ f) =
      charTwistAlgHom (χ * ψ) (fun g hg ↦ by simp [hχ g hg, hψ g hg]) f :=
  DFunLike.ext _ _ fun D ↦ by simp [charTwistAlgHom_apply, _root_.mul_assoc]

/-- **The twist by a character with values in the units is bijective.** -/
theorem charTwistAlgHom_bijective (h : ∀ g, IsUnit (χ g)) :
    Function.Bijective (charTwistAlgHom χ hχ) := by
  rw [← AlgHom.coe_toLinearMap, charTwistAlgHom, AlgHom.toLinearMap_ofLinearMap]
  -- `charTwistLinearMap χ` is by definition the following `Finsupp.linearCombination`, since
  -- `𝕋 Δ H R` is a type synonym for the finitely supported functions on the double cosets.
  exact ⟨Finsupp.linearCombination_single_injective fun D ↦ (h D.rep).isRegular.right,
    fun f ↦ Finsupp.mem_range_linearCombination_single_iff.2 fun D ↦ (h D.rep).dvd⟩

end

end HeckeCosetModule
