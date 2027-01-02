/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import TauCeti.NumberTheory.HeckeRing.Algebra
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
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

* `HeckeCosetModule.charTwist`: the twist by a character, as a homomorphism of algebras.

## Main results

* `HeckeCosetModule.charTwist_apply_mk`, `HeckeCosetModule.charTwist_single_mk`: the twist
  multiplies the coefficient of `H g H` by `χ(g)`.
* `HeckeCosetModule.charTwist_charTwist`: the twist by a product of characters.
* `HeckeCosetModule.charTwist_bijective`: the twist by a character with values in the units is
  bijective.
-/

public section

open DoubleCoset
open scoped HeckeCosetModule

namespace HeckeCosetModule

variable {G R : Type*} [Group G] [CommSemiring R] {Δ : Submonoid G} {H : Subgroup G}
  [IsHeckeTriple Δ H H]

omit [IsHeckeTriple Δ H H] in
/-- A character of `Δ` that is trivial on `H ≤ Δ` is constant on the double cosets of `H`. -/
theorem _root_.HeckeCoset.map_eq_of_mk_eq (hH : H.toSubmonoid ≤ Δ) {A : Type*} [MulOneClass A]
    {χ : Δ →* A} (hχ : ∀ g : Δ, (g : G) ∈ H → χ g = 1) {g g' : Δ}
    (h : HeckeCoset.mk H H g = HeckeCoset.mk H H g') : χ g = χ g' := by
  obtain ⟨k, hk, l, hl, hg⟩ := mem_doubleCoset.1
    (HeckeCoset.eq_iff.1 h ▸ mem_doubleCoset_self H H (g : G))
  rw [show g = ⟨k, hH hk⟩ * g' * ⟨l, hH hl⟩ from Subtype.ext hg, map_mul, map_mul,
    hχ ⟨k, _⟩ hk, hχ ⟨l, _⟩ hl, _root_.one_mul, _root_.mul_one]

/-- The twist by a character as a linear map. -/
private noncomputable def charTwistLinearMap (χ : Δ →* R) : 𝕋 Δ H R →ₗ[R] 𝕋 Δ H R :=
  Finsupp.linearCombination R fun D ↦ single R D (χ D.rep)

omit [IsHeckeTriple Δ H H] in
private theorem charTwistLinearMap_single (χ : Δ →* R) (D : HeckeCoset Δ H H) (r : R) :
    charTwistLinearMap χ (single R D r) = single R D (χ D.rep * r) := by
  rw [single_eq_finsuppSingle R D r]
  refine (Finsupp.linearCombination_single R (v := fun D ↦ single R D (χ D.rep)) r D).trans ?_
  rw [← smul_single_one R D (χ D.rep), smul_smul, smul_single_one, _root_.mul_comm]

omit [IsHeckeTriple Δ H H] in
private theorem charTwistLinearMap_apply (χ : Δ →* R) (f : 𝕋 Δ H R) (D : HeckeCoset Δ H H) :
    charTwistLinearMap χ f D = χ D.rep * f D := by
  classical
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd f f' hf hf' => simp [hf, hf', _root_.mul_add]
  | hsingle E r => simp +contextual [charTwistLinearMap_single, single_apply]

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
    HeckeCoset.map_eq_of_mk_eq (IsHeckeTriple.left_le H) hχ
      ((HeckeCoset.mem_toSet_iff.1 hx).trans E.mk_rep.symm)
  rw [← hχ' hx₁, ← hχ' hx₂, ← map_mul, show D.rep = ⟨x₁, hΔ hx₁⟩ * ⟨x₂, hΔ hx₂⟩ from
    Subtype.ext hx.symm]

/-- **The twist of the Hecke ring by a character** `χ` of `Δ` that is trivial on `H`: the
endomorphism `[H g H] ↦ χ(g) [H g H]` of the algebra `𝕋 Δ H R`. -/
noncomputable def charTwist (χ : Δ →* R) (hχ : ∀ g : Δ, (g : G) ∈ H → χ g = 1) :
    𝕋 Δ H R →ₐ[R] 𝕋 Δ H R :=
  AlgHom.ofLinearMap (charTwistLinearMap χ)
    (by rw [one_def, charTwistLinearMap_single, _root_.mul_one, hχ _ HeckeCoset.rep_one_mem])
    (charTwistLinearMap_mul hχ)

section

variable {χ ψ : Δ →* R} (hχ : ∀ g : Δ, (g : G) ∈ H → χ g = 1)
  (hψ : ∀ g : Δ, (g : G) ∈ H → ψ g = 1)

/-- The twist by `χ` multiplies the coefficient of the double coset `D` by the value of `χ` at the
chosen representative of `D`. -/
theorem charTwist_apply (f : 𝕋 Δ H R) (D : HeckeCoset Δ H H) :
    charTwist χ hχ f D = χ D.rep * f D := by
  rw [charTwist, AlgHom.ofLinearMap_apply, charTwistLinearMap_apply]

/-- **The twist by `χ` multiplies the coefficient of `H g H` by `χ(g)`.** -/
@[simp]
theorem charTwist_apply_mk (f : 𝕋 Δ H R) (g : Δ) :
    charTwist χ hχ f (HeckeCoset.mk H H g) = χ g * f (HeckeCoset.mk H H g) := by
  rw [charTwist_apply,
    HeckeCoset.map_eq_of_mk_eq (IsHeckeTriple.left_le H) hχ (HeckeCoset.mk_rep (.mk H H g))]

/-- The twist by `χ` multiplies the basis element of the double coset `D` by the value of `χ` at the
chosen representative of `D`. -/
theorem charTwist_single (D : HeckeCoset Δ H H) (r : R) :
    charTwist χ hχ (single R D r) = single R D (χ D.rep * r) := by
  rw [charTwist, AlgHom.ofLinearMap_apply, charTwistLinearMap_single]

/-- **The twist by `χ`** sends `r [H g H]` to `χ(g) r [H g H]`. -/
@[simp]
theorem charTwist_single_mk (g : Δ) (r : R) :
    charTwist χ hχ (single R (HeckeCoset.mk H H g) r) =
      single R (HeckeCoset.mk H H g) (χ g * r) := by
  rw [charTwist_single,
    HeckeCoset.map_eq_of_mk_eq (IsHeckeTriple.left_le H) hχ (HeckeCoset.mk_rep (.mk H H g))]

/-- The twist by the trivial character is the identity. -/
@[simp]
theorem charTwist_one : charTwist (1 : Δ →* R) (fun _ _ ↦ rfl) = AlgHom.id R (𝕋 Δ H R) :=
  AlgHom.ext fun f ↦ DFunLike.ext _ _ fun D ↦ by simp [charTwist_apply]

/-- The twist by `ψ`, followed by the twist by `χ`, is the twist by `χ ψ`. -/
theorem charTwist_charTwist (f : 𝕋 Δ H R) :
    charTwist χ hχ (charTwist ψ hψ f) =
      charTwist (χ * ψ) (fun g hg ↦ by simp [hχ g hg, hψ g hg]) f :=
  DFunLike.ext _ _ fun D ↦ by simp [charTwist_apply, _root_.mul_assoc]

/-- **The twist by a character with values in the units is bijective.** -/
theorem charTwist_bijective (h : ∀ g, IsUnit (χ g)) : Function.Bijective (charTwist χ hχ) := by
  -- the twist by the inverse character is an inverse
  let ψ : Δ →* R := (Units.coeHom R).comp (IsUnit.liftRight χ h)⁻¹
  have h₁ : χ * ψ = 1 := MonoidHom.ext fun g ↦ by simp [ψ]
  have h₂ : ψ * χ = 1 := MonoidHom.ext fun g ↦ by simp [ψ]
  have hψ (g : Δ) (hg : (g : G) ∈ H) : ψ g = 1 := by simpa [hχ g hg] using DFunLike.congr_fun h₁ g
  refine Function.bijective_iff_has_inverse.2 ⟨charTwist ψ hψ, fun f ↦ ?_, fun f ↦ ?_⟩ <;>
    simp [charTwist_charTwist, h₁, h₂]

end

end HeckeCosetModule
