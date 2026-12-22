/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArtinRepresentation.FiniteLevel
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
public import TauCeti.RepresentationTheory.Continuous.Determinant.Basic
public import TauCeti.RepresentationTheory.Continuous.LinHom

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.NumberTheory.ArtinRepresentation.Semisimple
import TauCeti.RepresentationTheory.Continuous.Determinant.Operations
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Quotient

/-!
# Operations on Artin representations

This file equips Artin representations of a field `F` with direct sums, contragredients, twists
and determinant characters, and computes their characters and determinants:

* the **direct sum** `TauCeti.ArtinRep.prod ρ τ` on `V × W`, with character `χ_ρ + χ_τ`;
* the **contragredient** `TauCeti.ArtinRep.dual ρ` on the continuous dual `StrongDual ℂ V`, in
  which `g` sends a functional `f` to `f ∘ ρ(g⁻¹)`, with character `g ↦ χ_ρ(g⁻¹)`, the complex
  conjugate of `χ_ρ(g)`;
* the **twist** `TauCeti.ArtinRep.twist ρ ψ` by a continuous character `ψ : G_F →ₜ* ℂˣ`, in which
  `g` acts by `ψ(g) ρ(g)`, with character `ψ · χ_ρ`;
* the **determinant character** `TauCeti.ArtinRep.det ρ : G_F →ₜ* ℂˣ`, `g ↦ det ρ(g)`.

The determinant is multiplicative on direct sums, inverts under duality, is multiplied by
`ψ ^ dim V` under the twist by `ψ`, and is trivial on the kernel of `ρ`, so it factors through the
Galois group of the Artin field. The kernel of a direct sum is the intersection of the kernels, so
its Artin field is the compositum of the Artin fields; the contragredient has the same kernel and
the same Artin field as `ρ`. Up to equivalence the contragredient is an involution and commutes
with direct sums, and it turns the twist by `ψ` into the twist by `ψ⁻¹`. Inflation from a finite
normal subextension commutes with direct sums (`TauCeti.ArtinRep.ofFinite_prod`).

This file does not cover tensor products, symmetric squares or exterior squares of Artin
representations.

The direct sum, twist and determinant are those of the underlying jointly continuous
representations (`TauCeti.ContinuousRep.prod`, `TauCeti.ContinuousRep.twist`,
`TauCeti.ContinuousRep.det`). The contragredient is the Hom representation
`ContRepresentation.linHom` into the trivial line: it acts on the continuous dual, which carries
the operator norm, rather than on the algebraic dual `Module.Dual ℂ V`, which carries none; in
finite dimension the two duals agree (`LinearMap.toContinuousLinearMap`).

## Main definitions

* `TauCeti.ArtinRep.prod`: the direct sum of two Artin representations.
* `TauCeti.ArtinRep.dual`: the contragredient of an Artin representation.
* `TauCeti.ArtinRep.twist`: the twist of an Artin representation by a continuous character.
* `TauCeti.ArtinRep.det`: the determinant character of an Artin representation.

## Main results

* `TauCeti.ArtinRep.character_prod`, `TauCeti.ArtinRep.character_dual_apply`,
  `TauCeti.ArtinRep.character_dual_apply_eq_conj`, `TauCeti.ArtinRep.character_twist_apply`: the
  characters of the operations.
* `TauCeti.ArtinRep.ker_prod`, `TauCeti.ArtinRep.artinField_prod`: the kernel of a direct sum is
  the intersection of the kernels, and its Artin field is the compositum of the Artin fields.
* `TauCeti.ArtinRep.ker_dual`, `TauCeti.ArtinRep.artinField_dual`: the contragredient has the same
  kernel and Artin field.
* `TauCeti.ArtinRep.dual_apply_apply_self`: evaluation `V∨ × V → ℂ` is invariant under the
  contragredient.
* `TauCeti.ArtinRep.nonempty_equiv_dual_dual`, `TauCeti.ArtinRep.nonempty_equiv_dual_prod`,
  `TauCeti.ArtinRep.dual_twist`: the contragredient of a contragredient, of a direct sum and of a
  twist.
* `TauCeti.ArtinRep.det_prod`, `TauCeti.ArtinRep.det_dual`, `TauCeti.ArtinRep.det_twist`: the
  determinant of a direct sum, a contragredient and a twist.
* `TauCeti.ArtinRep.det_eq_of_equiv`, `TauCeti.ArtinRep.ker_le_ker_det`: the determinant is an
  invariant of the equivalence class, and the kernel of `ρ` acts trivially on it.
* `TauCeti.ArtinRep.ofFinite_prod`: inflation commutes with direct sums.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §§1.3, 2.1 (direct sums, duals and
  their characters).
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §10.
-/

public section

noncomputable section

namespace TauCeti

namespace ArtinRep

variable {F : Type*} [Field F] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-! ### Direct sums -/

section prod

/-- The **direct sum** of two Artin representations of `F`: `g` acts on `V × W` componentwise, by
`(v, w) ↦ (ρ g v, τ g w)`. -/
def prod (ρ : ArtinRep F V) (τ : ArtinRep F W) : ArtinRep F (V × W) :=
  ofContinuousRep (ρ.toContinuousRep.prod τ.toContinuousRep)

variable (ρ : ArtinRep F V) (τ : ArtinRep F W)

/-- The direct sum acts componentwise. -/
@[simp]
theorem prod_apply (g : Field.absoluteGaloisGroup F) (x : V × W) :
    ρ.prod τ g x = (ρ g x.1, τ g x.2) := by
  simp [prod]

/-- Each operator of a direct sum is the product of the operators of the summands. -/
theorem prod_apply_eq_prodMap (g : Field.absoluteGaloisGroup F) :
    ρ.prod τ g = (ρ g).prodMap (τ g) :=
  ContinuousLinearMap.ext fun x ↦ prod_apply ρ τ g x

/-- The direct sum is the direct sum of the underlying jointly continuous representations. -/
@[simp]
theorem toContinuousRep_prod :
    (ρ.prod τ).toContinuousRep = ρ.toContinuousRep.prod τ.toContinuousRep :=
  toContinuousRep_ofContinuousRep _

/-- The underlying linear representation of a direct sum is Mathlib's direct sum
`Representation.prod`. -/
@[simp]
theorem toRepresentation_prod :
    (ρ.prod τ).toRepresentation = ρ.toRepresentation.prod τ.toRepresentation := by
  rw [prod, toRepresentation_ofContinuousRep, ContinuousRep.toRepresentation_prod,
    toRepresentation_toContinuousRep, toRepresentation_toContinuousRep]

/-- **The kernel of a direct sum is the intersection of the kernels.** -/
@[simp]
theorem ker_prod : (ρ.prod τ).ker = ρ.ker ⊓ τ.ker := by
  rw [← ker_toRepresentation, toRepresentation_prod, Representation.ker_prod,
    ker_toRepresentation, ker_toRepresentation]

/-- **The Artin field of a direct sum is the compositum of the Artin fields.** -/
@[simp]
theorem artinField_prod : (ρ.prod τ).artinField = ρ.artinField ⊔ τ.artinField :=
  eq_of_forall_ge_iff fun L ↦ by
    rw [sup_le_iff, artinField_le_iff, artinField_le_iff, artinField_le_iff, ker_prod]
    exact le_inf_iff

/-- **The character of a direct sum is the sum of the characters.** -/
@[simp]
theorem character_prod : (ρ.prod τ).character = ρ.character + τ.character := by
  ext g
  simp only [ContRepresentation.coe_character, add_apply]
  exact (congrArg (fun σ ↦ Representation.character σ g) (toRepresentation_prod ρ τ)).trans
    (Representation.char_prod _ _ g)

/-- **Inflation commutes with direct sums.** -/
@[simp]
theorem ofFinite_prod (L : IntermediateField F (AlgebraicClosure F)) [Normal F L]
    [FiniteDimensional F L] (σ : Representation ℂ Gal(L/F) V) (σ' : Representation ℂ Gal(L/F) W) :
    ofFinite L (σ.prod σ') = (ofFinite L σ).prod (ofFinite L σ') :=
  ext fun g ↦ ContinuousLinearMap.ext fun x ↦ by simp

end prod

/-! ### The contragredient -/

section dual

/-- The **contragredient** of an Artin representation `ρ` of `F` on `V`: the representation on
the continuous dual `StrongDual ℂ V` in which `g` sends a functional `f` to `f ∘ ρ(g⁻¹)`. It is the
Hom representation `ContRepresentation.linHom` from `ρ` into the trivial line. -/
def dual (ρ : ArtinRep F V) : ArtinRep F (StrongDual ℂ V) where
  toContRepresentation :=
    ρ.toContRepresentation.linHom (ContRepresentation.trivial ℂ (Field.absoluteGaloisGroup F) ℂ)
  continuous_toFun := ContRepresentation.continuous_linHom _ _ ρ.continuous continuous_const

variable (ρ : ArtinRep F V)

/-- The contragredient is the Hom representation from `ρ` into the trivial line. -/
theorem toContRepresentation_dual :
    ρ.dual.toContRepresentation =
      ρ.toContRepresentation.linHom
        (ContRepresentation.trivial ℂ (Field.absoluteGaloisGroup F) ℂ) :=
  (rfl)

/-- In the contragredient, `g` sends a functional `f` to `f ∘ ρ(g⁻¹)`. -/
@[simp]
theorem dual_apply (g : Field.absoluteGaloisGroup F) (f : StrongDual ℂ V) :
    ρ.dual g f = f.comp (ρ g⁻¹) :=
  ContinuousLinearMap.ext fun v ↦ by
    rw [← coe_toContRepresentation, toContRepresentation_dual,
      ContRepresentation.linHom_apply_apply, ContRepresentation.trivial_apply,
      ContinuousLinearMap.comp_apply, coe_toContRepresentation]

/-- The contragredient, evaluated at a functional and a vector. -/
theorem dual_apply_apply (g : Field.absoluteGaloisGroup F) (f : StrongDual ℂ V) (v : V) :
    ρ.dual g f v = f (ρ g⁻¹ v) := by
  simp

/-- **The contragredient has the same kernel.** -/
@[simp]
theorem ker_dual : ρ.dual.ker = ρ.ker := by
  ext g
  -- Continuous functionals separate the points of `V`.
  rw [← inv_mem_iff (x := g) (H := ρ.ker)]
  simp only [mem_ker, ContinuousLinearMap.ext_iff, dual_apply, ContinuousLinearMap.comp_apply,
    one_apply_eq_self]
  exact ⟨fun h v ↦ (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun f ↦ h f v,
    fun h f v ↦ by rw [h v]⟩

/-- **Evaluation is invariant under the contragredient**: `(g • f)(g • v) = f(v)`. -/
theorem dual_apply_apply_self (g : Field.absoluteGaloisGroup F) (f : StrongDual ℂ V) (v : V) :
    ρ.dual g f (ρ g v) = f v := by
  rw [dual_apply_apply, ← ContinuousLinearMap.comp_apply (ρ g⁻¹), ← ContinuousLinearMap.mul_def,
    ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

/-- **The contragredient has the same Artin field.** -/
@[simp]
theorem artinField_dual : ρ.dual.artinField = ρ.artinField :=
  eq_of_forall_ge_iff fun L ↦ by simp only [artinField_le_iff, ker_dual]

/-- **The character of the contragredient** at `g` is the character at `g⁻¹`. -/
theorem character_dual_apply (g : Field.absoluteGaloisGroup F) :
    ρ.dual.character g = ρ.character g⁻¹ := by
  have h := ContRepresentation.character_linHom ρ.toContRepresentation
    (ContRepresentation.trivial ℂ (Field.absoluteGaloisGroup F) ℂ) ρ.continuous continuous_const g
  rw [ContRepresentation.character_trivial, ContinuousMap.const_apply, Module.finrank_self,
    Nat.cast_one, mul_one] at h
  -- `ρ.dual.character` is the character of the Hom representation, up to the proof of
  -- continuity, which cannot be rewritten separately from the representation it depends on.
  exact h

/-- **The character of the contragredient is the complex conjugate of the character.** -/
theorem character_dual_apply_eq_conj (g : Field.absoluteGaloisGroup F) :
    ρ.dual.character g = starRingEnd ℂ (ρ.character g) := by
  rw [character_dual_apply, character_apply_inv]

/-- The contragredient of a trivial representation is trivial. -/
@[simp]
theorem dual_trivial : (trivial F V).dual = trivial F (StrongDual ℂ V) :=
  ext fun g ↦ ContinuousLinearMap.ext fun f ↦ by simp [ContinuousLinearMap.one_def]

/-- **The double contragredient is equivalent to the representation.** -/
theorem nonempty_equiv_dual_dual :
    Nonempty (ρ.dual.dual.toRepresentation.Equiv ρ.toRepresentation) :=
  (nonempty_equiv_iff_character_eq _ _).mpr <| ContinuousMap.ext fun g ↦ by
    rw [character_dual_apply, character_dual_apply, inv_inv]

/-- **The contragredient of a direct sum is equivalent to the direct sum of the
contragredients.** -/
theorem nonempty_equiv_dual_prod (τ : ArtinRep F W) :
    Nonempty ((ρ.prod τ).dual.toRepresentation.Equiv (ρ.dual.prod τ.dual).toRepresentation) :=
  (nonempty_equiv_iff_character_eq _ _).mpr <| ContinuousMap.ext fun g ↦ by
    simp only [character_dual_apply, character_prod, add_apply]

end dual

/-! ### Twists by continuous characters -/

section twist

/-- The **twist** of an Artin representation `ρ` by a continuous character `ψ : G_F →ₜ* ℂˣ`: the
Artin representation on the same space in which `g` acts by `ψ(g) ρ(g)`. It is the twist
`TauCeti.ContinuousRep.twist` of the underlying jointly continuous representation. -/
def twist (ρ : ArtinRep F V) (ψ : Field.absoluteGaloisGroup F →ₜ* ℂˣ) : ArtinRep F V :=
  ofContinuousRep (ρ.toContinuousRep.twist ψ)

variable (ρ : ArtinRep F V) (ψ : Field.absoluteGaloisGroup F →ₜ* ℂˣ)

/-- In the twist by `ψ`, `g` acts by `ψ(g) ρ(g)`. -/
@[simp]
theorem twist_apply (g : Field.absoluteGaloisGroup F) : ρ.twist ψ g = (ψ g : ℂ) • ρ g :=
  ContinuousLinearMap.ext fun v ↦ by simp [twist]

/-- The twist is the twist of the underlying jointly continuous representation. -/
@[simp]
theorem toContinuousRep_twist : (ρ.twist ψ).toContinuousRep = ρ.toContinuousRep.twist ψ :=
  toContinuousRep_ofContinuousRep _

/-- The underlying linear representation of a twist is `Representation.charTwist`. -/
@[simp]
theorem toRepresentation_twist :
    (ρ.twist ψ).toRepresentation =
      Representation.charTwist (ψ : Field.absoluteGaloisGroup F →* ℂˣ) ρ.toRepresentation := by
  rw [twist, toRepresentation_ofContinuousRep, ContinuousRep.toRepresentation_twist,
    toRepresentation_toContinuousRep]

/-- **The character of a twist** is the product of the twisting character and the character. -/
theorem character_twist_apply (g : Field.absoluteGaloisGroup F) :
    (ρ.twist ψ).character g = ψ g * ρ.character g := by
  simp only [ContRepresentation.coe_character]
  exact (congrArg (fun σ ↦ Representation.character σ g) (toRepresentation_twist ρ ψ)).trans
    (Representation.char_charTwist _ _ g)

/-- Twisting by the trivial character changes nothing. -/
@[simp]
theorem twist_one : ρ.twist 1 = ρ :=
  ext fun g ↦ by simp

/-- Twisting twice twists by the product of the characters. -/
@[simp]
theorem twist_twist (ψ' : Field.absoluteGaloisGroup F →ₜ* ℂˣ) :
    (ρ.twist ψ).twist ψ' = ρ.twist (ψ' * ψ) :=
  ext fun g ↦ by simp [mul_smul]

/-- **The contragredient of a twist by `ψ` is the twist of the contragredient by `ψ⁻¹`.** -/
@[simp]
theorem dual_twist : (ρ.twist ψ).dual = ρ.dual.twist ψ⁻¹ :=
  ext fun g ↦ ContinuousLinearMap.ext fun f ↦ ContinuousLinearMap.ext fun v ↦ by simp

/-- The twist of the trivial line by `ψ` is the one-dimensional representation of `ψ`. -/
@[simp]
theorem trivial_twist : (trivial F ℂ).twist ψ = ofLinearCharacter ψ :=
  ext fun g ↦ ContinuousLinearMap.ext fun z ↦ by simp

/-- Twisting the one-dimensional representation of `χ` by `ψ` gives that of `ψ * χ`. -/
@[simp]
theorem twist_ofLinearCharacter (χ : Field.absoluteGaloisGroup F →ₜ* ℂˣ) :
    (ofLinearCharacter χ).twist ψ = ofLinearCharacter (ψ * χ) :=
  ext fun g ↦ ContinuousLinearMap.ext fun z ↦ by simp [mul_assoc]

end twist

/-! ### The determinant character -/

section det

/-- The **determinant character** of an Artin representation: the continuous character
`g ↦ det ρ(g)` of the absolute Galois group, the continuous determinant character
`TauCeti.ContinuousRep.continuousDet` of the underlying jointly continuous representation. -/
def det (ρ : ArtinRep F V) : Field.absoluteGaloisGroup F →ₜ* ℂˣ :=
  -- A finite-dimensional normed space carries the module topology.
  have : IsModuleTopology ℂ V := isModuleTopologyOfFiniteDimensional
  ρ.toContinuousRep.continuousDet

variable (ρ : ArtinRep F V) (τ : ArtinRep F W)

/-- The determinant character of `ρ` is that of the underlying jointly continuous
representation. -/
theorem det_apply (g : Field.absoluteGaloisGroup F) : ρ.det g = ρ.toContinuousRep.det g :=
  have : IsModuleTopology ℂ V := isModuleTopologyOfFiniteDimensional
  congrFun ρ.toContinuousRep.coe_continuousDet g

/-- The determinant character at `g` is the determinant of `ρ g`. -/
@[simp]
theorem coe_det_apply (g : Field.absoluteGaloisGroup F) :
    (ρ.det g : ℂ) = LinearMap.det (ρ g : V →ₗ[ℂ] V) :=
  (congrArg Units.val (det_apply ρ g)).trans <|
    (ContinuousRep.coe_det_apply_eq_linearMap_det ρ.toContinuousRep g).trans
      (congrArg _ (LinearMap.ext (toContinuousRep_apply ρ g)))

/-- **Equivalent Artin representations have the same determinant.** -/
theorem det_eq_of_equiv (e : ρ.toRepresentation.Equiv τ.toRepresentation) : ρ.det = τ.det := by
  ext g
  rw [coe_det_apply, coe_det_apply, ← toRepresentation_apply_eq_coe,
    ← toRepresentation_apply_eq_coe, e.det_apply_eq g]

/-- **The kernel of an Artin representation acts trivially on its determinant**, so the
determinant character factors through the Galois group of the Artin field. -/
theorem ker_le_ker_det : ρ.ker ≤ ρ.det.ker := fun g hg ↦ by
  have h : (ρ.det g : ℂ) = 1 := by
    rw [coe_det_apply, mem_ker.mp hg, ContinuousLinearMap.toLinearMap_one, map_one]
  exact MonoidHom.mem_ker.mpr (Units.ext h)

/-- The Artin field of the determinant lies in the Artin field of the representation. -/
theorem artinField_ofLinearCharacter_det_le : (ofLinearCharacter ρ.det).artinField ≤ ρ.artinField :=
  artinField_le_iff.mpr <| (fixingSubgroup_artinField ρ).le.trans <|
    ρ.ker_le_ker_det.trans (ker_ofLinearCharacter ρ.det).ge

/-- The trivial representation has trivial determinant. -/
@[simp]
theorem det_trivial : (trivial F V).det = 1 := by
  ext g
  rw [det_apply, toContinuousRep_trivial, ContinuousRep.det_trivial]
  simp only [one_apply]

/-- The determinant of the one-dimensional representation of a character is the character. -/
@[simp]
theorem det_ofLinearCharacter (χ : Field.absoluteGaloisGroup F →ₜ* ℂˣ) :
    (ofLinearCharacter χ).det = χ := by
  ext g
  rw [det_apply, toContinuousRep_ofLinearCharacter, ContinuousRep.det_ofCharacter]
  simp only [MonoidHom.coe_ofClass]

/-- **The determinant of a direct sum is the product of the determinants.** -/
@[simp]
theorem det_prod : (ρ.prod τ).det = ρ.det * τ.det := by
  ext g
  rw [det_apply, toContinuousRep_prod, ContinuousRep.det_prod]
  simp only [mul_apply, det_apply]

/-- **The determinant of the contragredient is the inverse of the determinant.** -/
@[simp]
theorem det_dual : ρ.dual.det = ρ.det⁻¹ := by
  ext g
  -- The contragredient operator is the transpose of `ρ g⁻¹`, read on the continuous dual through
  -- the identification `e` of the algebraic and continuous duals.
  let e : Module.Dual ℂ V ≃ₗ[ℂ] StrongDual ℂ V := LinearMap.toContinuousLinearMap
  have h : ((ρ.dual g : StrongDual ℂ V →L[ℂ] StrongDual ℂ V) : StrongDual ℂ V →ₗ[ℂ] _) =
      (e : Module.Dual ℂ V →ₗ[ℂ] StrongDual ℂ V) ∘ₗ (ρ g⁻¹ : V →ₗ[ℂ] V).dualMap ∘ₗ
        (e.symm : StrongDual ℂ V →ₗ[ℂ] Module.Dual ℂ V) := by
    ext f v
    simp [e]
  rw [coe_det_apply, h, LinearMap.det_conj, LinearMap.det_dualMap, ← coe_det_apply]
  simp

/-- **The determinant of a twist**: twisting by `ψ` multiplies the determinant by `ψ ^ dim V`. -/
@[simp]
theorem det_twist (ψ : Field.absoluteGaloisGroup F →ₜ* ℂˣ) :
    (ρ.twist ψ).det = ρ.det * ψ ^ Module.finrank ℂ V := by
  ext g
  rw [det_apply, toContinuousRep_twist,
    ContinuousRep.det_twist (d := Module.finrank ℂ V)
      (fun p ↦ congrFun Module.rankAtStalk_eq_finrank_of_free p)]
  simp only [mul_apply, pow_apply, det_apply, MonoidHom.coe_ofClass]

end det

end ArtinRep

end TauCeti
