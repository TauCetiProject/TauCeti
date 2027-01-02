/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
public import TauCeti.RepresentationTheory.Admissible
public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.Order.CompactlyGenerated
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Twisting a representation by a linear character

Tensoring a representation `ρ` with a one-dimensional representation does not change its carrier:
the line can be absorbed by `TensorProduct.lid`, leaving the same module with the action rescaled
by the character.  This file records that rescaled action directly as
`Representation.charTwist χ ρ`, `g ↦ χ g • ρ g` for a linear character `χ : G →* kˣ`, and proves
that it is the tensor product with `Representation.ofLinearCharacter χ`
(`Representation.tprodEquivCharTwist`).

Working with the twist rather than with the tensor product is what makes its basic theory
transparent.  Because every value of `χ` is a *unit*, a submodule is stable under `χ g • ρ g`
exactly when it is stable under `ρ g`, so the twist has literally the same subrepresentations
(`Representation.subrepresentationCharTwistOrderIso`) and is irreducible exactly when `ρ` is
(`Representation.isIrreducible_charTwist_iff`).  Neither statement is visible through the tensor
product without transporting along `TensorProduct.lid` first.

The twists form an action of the character group: twisting by `1` changes nothing and twisting
twice multiplies the characters.  The main consumer is the determinant twist of the general linear
group, where `χ = det ^ m` turns a polynomial representation into a rational one.

This is a module of its own rather than a section of
`TauCeti/RepresentationTheory/LinearCharacter/Basic.lean`, which it extends: the twist needs the
tensor product and the subrepresentation lattice. Consumers of the bare one-dimensional
representation need neither.

## Main definitions

* `Representation.charTwist`: the representation `g ↦ χ g • ρ g`.
* `Representation.subrepresentationCharTwistOrderIso`: the twist has the same lattice of
  subrepresentations as `ρ`, by the identity on carriers.
* `Representation.tprodEquivCharTwist` and
  `Representation.tprodOfLinearCharacterEquivCharTwist`: the tensor product of `ρ` with
  `ofLinearCharacter χ` **is** the twist, on either side, along `TensorProduct.lid` and
  `TensorProduct.rid`.
* `Representation.ofLinearCharacterTprodEquiv`: the tensor product of the lines of `χ₁` and `χ₂`
  is the line of `χ₁ χ₂`, along `TensorProduct.lid k k`.
* `Representation.IntertwiningMap.charTwistLinearEquiv`: the intertwining maps between two
  representations are the intertwining maps between their twists by a common linear character.

## Main results

* `Representation.charTwist_one` and `Representation.charTwist_charTwist`: twisting is an action of
  the character group `G →* kˣ`.
* `Representation.charTwist_inv_apply_eq_iff`: the twist by `χ⁻¹` maps `v` to `w` exactly when
  `ρ g v = χ g • w`.
* `Representation.isTrivial_charTwist_inv_iff`: the twist by `χ⁻¹` is trivial exactly when every `g`
  acts by the scalar `χ g`.
* `Representation.nonempty_equiv_charTwist_iff`: `ρ` is equivalent to the twist of `σ` by `χ`
  exactly when its twist by `χ⁻¹` is equivalent to `σ`.
* `Representation.charTwist_trivial`: twisting the trivial representation of the line gives the
  one-dimensional representation of the character.
* `Representation.lid_ofLinearCharacter_tprod_apply` and
  `Representation.rid_tprod_ofLinearCharacter_apply`: `TensorProduct.lid` and `TensorProduct.rid`
  carry the action of `(ofLinearCharacter χ) ⊗ ρ` and of `ρ ⊗ (ofLinearCharacter χ)` to the action
  of `ρ` rescaled by `χ`.
* `Representation.lid_ofLinearCharacter_tprod_ofLinearCharacter_apply`: `TensorProduct.lid k k`
  carries the action of the tensor product of the lines of `χ₁` and `χ₂` to that of `χ₁ χ₂`.
* `Representation.comp_charTwist_eq_charTwist_comp_iff`: a linear map intertwines two
  representations exactly when it intertwines their twists by a common character.
* `Representation.algebraMap_intertwiningMap_charTwist_bijective_iff`: the twist has scalar
  endomorphisms exactly when the representation does.
* `Representation.isGFinite_charTwist_iff`: twisting preserves the vectors whose orbit spans a
  finite-dimensional subspace.
* `Representation.isIrreducible_charTwist_iff`: **the twist of an irreducible representation is
  irreducible**, and conversely.
* `Representation.hasFiniteMultiplicities_charTwist_iff`: the twist has finite multiplicities
  exactly when the representation does.
* `Representation.char_charTwist`: the trace character of the twist is `χ` times the character
  of `ρ`.
* `Representation.trace_nondegenerate_charTwist_iff`: twisting preserves and reflects
  nondegeneracy of the trace pairing tested on the spanning operators.
* `Representation.invariants_charTwist_trivial_eq_bot`: if `χ g - 1` acts injectively on `V` for
  some `g`, then `G` acting on `V` through `χ` has no nonzero invariant vector.
* `Representation.isEmpty_equiv_charTwist_trivial`: under the same hypothesis on a nonzero `V`,
  `G` acting on `V` through `χ` is not equivalent to the trivial representation.
* `Representation.ker_inf_stabilizer_le_stabilizer_charTwist`: the kernel of `χ` meets the
  stabilizer of `v` for `ρ` inside the stabilizer of `v` for the twist, and
  `Representation.ker_inf_ker_le_ker_charTwist` does the same for kernels.
* `Representation.charTwist_comp`: restricting a twist along a homomorphism `f` twists the
  restriction by `χ.comp f`.
* `Representation.dual_charTwist`: the dual of the twist by `χ` is the twist of the dual by `χ⁻¹`.
* `Representation.charTwist_comp_subtype_of_le_ker`: on a subgroup inside the kernel of `χ`, the
  twist restricts to `ρ`.
* `Representation.asAlgebraHom_charTwist`: on the group algebra, the twist acts through the
  algebra automorphism `MonoidAlgebra.charTwist χ` of `k[G]`.
* `Representation.finite_asModule_charTwist_iff`: twisting preserves and reflects finite generation
  over the group algebra.
* `Representation.span_range_charTwist`: twisting does not change the linear span of the operators.
* `Representation.lsmul_equivariant_of_smul_twist`: scalar multiplication `Algebra.lsmul F F V`
  is `G`-equivariant from `(ρ_μ, ρ)` to a character twist `ρ'` (`ρ' g v = μ g • ρ g v`).

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 15, where the
  rational representations of `GL n` are the determinant twists of the polynomial ones.
* The trace-pairing assertion is the basis-free form of `New.IsTraceNondeg.twist` in
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (`72fead1`,
  `grh/src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean`).
* `Representation.lsmul_equivariant_of_smul_twist` is adapted from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), `src/Lib/PadicHodge/Characters.lean`
  (`New.GaloisRep.twistPairing_decompRep`).
-/

public section

open scoped MonoidAlgebra TensorProduct

namespace Representation

universe u v w

variable {k : Type u} {G : Type v} {V : Type w}

section CommSemiring

variable [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- **The twist of a representation by a linear character**: the same carrier, with `ρ g` rescaled
by the unit `χ g`.  It is the tensor product with the one-dimensional representation of `χ`
(`Representation.tprodEquivCharTwist`), with the line absorbed. -/
def charTwist (χ : G →* kˣ) (ρ : Representation k G V) : Representation k G V where
  toFun g := (χ g : k) • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp only [map_mul, Units.val_mul, mul_apply_eq_comp, LinearMap.smul_apply, map_smul,
      smul_smul, mul_comm]

@[simp]
theorem charTwist_apply (χ : G →* kˣ) (ρ : Representation k G V) (g : G) :
    charTwist χ ρ g = (χ g : k) • ρ g :=
  (rfl)

theorem charTwist_apply_apply (χ : G →* kˣ) (ρ : Representation k G V) (g : G) (v : V) :
    charTwist χ ρ g v = (χ g : k) • ρ g v :=
  (rfl)

/-- The twist of `ρ` by `χ⁻¹` maps `v` to `w` exactly when `ρ g` maps `v` to `χ g • w`. -/
theorem charTwist_inv_apply_eq_iff {χ : G →* kˣ} {ρ : Representation k G V} {g : G} {v w : V} :
    charTwist χ⁻¹ ρ g v = w ↔ ρ g v = (χ g : k) • w := by
  rw [charTwist_apply_apply, inv_apply, ← Units.smul_def, inv_smul_eq_iff,
    Units.smul_def]

/-- The twist of `ρ` by `χ⁻¹` is trivial exactly when every `g` acts on `ρ` by the scalar `χ g`. -/
theorem isTrivial_charTwist_inv_iff {χ : G →* kˣ} {ρ : Representation k G V} :
    (charTwist χ⁻¹ ρ).IsTrivial ↔ ∀ g, ρ g = (χ g : k) • (1 : Module.End k V) :=
  ⟨fun _ g ↦ LinearMap.ext fun v ↦ charTwist_inv_apply_eq_iff.1 (isTrivial_apply _ g v),
    fun h ↦ ⟨fun g ↦ LinearMap.ext fun v ↦ charTwist_inv_apply_eq_iff.2 congr($(h g) v)⟩⟩

/-- Twisting by the trivial character changes nothing. -/
@[simp]
theorem charTwist_one (ρ : Representation k G V) : charTwist (1 : G →* kˣ) ρ = ρ :=
  MonoidHom.ext fun _ => by simp

/-- Twisting twice multiplies the characters: the twists are an action of `G →* kˣ`. -/
theorem charTwist_charTwist (χ ψ : G →* kˣ) (ρ : Representation k G V) :
    charTwist χ (charTwist ψ ρ) = charTwist (χ * ψ) ρ :=
  MonoidHom.ext fun g => LinearMap.ext fun v => by
    simp [mul_smul]

/-- Twisting by `χ⁻¹` and then by `χ` gives back the representation. -/
@[simp]
theorem charTwist_charTwist_inv (χ : G →* kˣ) (ρ : Representation k G V) :
    charTwist χ (charTwist χ⁻¹ ρ) = ρ := by
  rw [charTwist_charTwist, (mul_inv_cancel χ : χ * χ⁻¹ = 1), charTwist_one]

/-- Twisting by `χ` and then by `χ⁻¹` gives back the representation. -/
@[simp]
theorem charTwist_inv_charTwist (χ : G →* kˣ) (ρ : Representation k G V) :
    charTwist χ⁻¹ (charTwist χ ρ) = ρ := by
  rw [charTwist_charTwist, (inv_mul_cancel χ : χ⁻¹ * χ = 1), charTwist_one]

/-- Restricting a twist along a monoid homomorphism `f` gives the twist of the restriction by
`χ.comp f`. -/
theorem charTwist_comp {H : Type*} [Monoid H] (χ : G →* kˣ) (ρ : Representation k G V)
    (f : H →* G) : (charTwist χ ρ).comp f = charTwist (χ.comp f) (ρ.comp f) :=
  MonoidHom.ext fun _ => by simp

/-- **The dual of a twist** by `χ` is the twist of the dual by `χ⁻¹`. -/
@[simp]
theorem dual_charTwist {H : Type*} [Group H] (χ : H →* kˣ) (ρ : Representation k H V) :
    (charTwist χ ρ).dual = charTwist χ⁻¹ ρ.dual :=
  MonoidHom.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp

/-- Twisting the trivial representation of the coefficient line by `χ` gives the one-dimensional
representation of `χ`.  So the one-dimensional representations are the twists of the trivial one,
and `Representation.charTwist` extends `Representation.ofLinearCharacter`. -/
@[simp]
theorem charTwist_trivial (χ : G →* kˣ) :
    charTwist χ (trivial k G k) = ofLinearCharacter χ :=
  MonoidHom.ext fun _ => LinearMap.ext fun x => by
    simp [ofLinearCharacter_apply, smul_eq_mul]

/-- On the group algebra, the twist of `ρ` by `χ` acts through the twist of `k[G]` by `χ`: an
element `x : k[G]` acts on `charTwist χ ρ` as `MonoidAlgebra.charTwist χ x` acts on `ρ`. -/
theorem asAlgebraHom_charTwist (χ : G →* kˣ) (ρ : Representation k G V) :
    (charTwist χ ρ).asAlgebraHom = ρ.asAlgebraHom.comp (MonoidAlgebra.charTwist χ).toAlgHom :=
  MonoidAlgebra.algHom_ext (fun g ↦ by simp) (AlgHom.ext fun a ↦ by simp)

/-- Twisting by a unit-valued character does not change the linear span of the operators. -/
@[simp]
theorem span_range_charTwist (χ : G →* kˣ) (ρ : Representation k G V) :
    Submodule.span k (Set.range (charTwist χ ρ)) = Submodule.span k (Set.range ρ) := by
  rw [← toSubmodule_range_asAlgebraHom, ← toSubmodule_range_asAlgebraHom,
    asAlgebraHom_charTwist, AlgHom.range_comp,
    (AlgHom.range_eq_top _).mpr (MonoidAlgebra.charTwist χ).surjective, Algebra.map_top]

/-- Nondegeneracy of the trace pairing on the span of a representation, tested against the
spanning family of operators, is unchanged by a linear character twist. -/
theorem trace_nondegenerate_charTwist_iff (χ : G →* kˣ) (ρ : Representation k G V) :
    (∀ x ∈ Submodule.span k (Set.range (charTwist χ ρ)),
      (∀ g, LinearMap.trace k V (x * charTwist χ ρ g) = 0) → x = 0) ↔
    (∀ x ∈ Submodule.span k (Set.range ρ),
      (∀ g, LinearMap.trace k V (x * ρ g) = 0) → x = 0) := by
  simp only [span_range_charTwist, charTwist_apply, mul_smul_comm, map_smul, smul_eq_mul,
    Units.mul_right_eq_zero]

/-- A submodule stable under `ρ` is stable under any twist of `ρ`. -/
theorem charTwist_apply_mem_of_apply_mem {χ : G →* kˣ} {ρ : Representation k G V}
    {p : Submodule k V} (hp : ∀ (g : G) ⦃v : V⦄, v ∈ p → ρ g v ∈ p) (g : G) ⦃v : V⦄ (hv : v ∈ p) :
    charTwist χ ρ g v ∈ p :=
  p.smul_mem _ (hp g hv)

/-- Conversely a submodule stable under a twist of `ρ` is stable under `ρ`, the character values
being units. -/
theorem apply_mem_of_charTwist_apply_mem {χ : G →* kˣ} {ρ : Representation k G V}
    {p : Submodule k V} (hp : ∀ (g : G) ⦃v : V⦄, v ∈ p → charTwist χ ρ g v ∈ p) (g : G) ⦃v : V⦄
    (hv : v ∈ p) : ρ g v ∈ p := by
  have h := p.smul_mem ((χ g)⁻¹ : kˣ) (hp g hv)
  rwa [charTwist_apply_apply, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul] at h

variable (χ : G →* kˣ) (ρ : Representation k G V)

/-- **A twist has the same subrepresentations as the representation it twists**, by the identity on
carriers: the character values are units, so they scale a stable submodule into itself and back. -/
def subrepresentationCharTwistOrderIso : Subrepresentation (charTwist χ ρ) ≃o Subrepresentation ρ
    where
  toFun p := ⟨p.toSubmodule, apply_mem_of_charTwist_apply_mem p.apply_mem_toSubmodule⟩
  invFun p := ⟨p.toSubmodule, charTwist_apply_mem_of_apply_mem p.apply_mem_toSubmodule⟩
  left_inv _ := Subrepresentation.toSubmodule_injective rfl
  right_inv _ := Subrepresentation.toSubmodule_injective rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem toSubmodule_subrepresentationCharTwistOrderIso (p : Subrepresentation (charTwist χ ρ)) :
    (subrepresentationCharTwistOrderIso χ ρ p).toSubmodule = p.toSubmodule :=
  (rfl)

@[simp]
theorem toSubmodule_subrepresentationCharTwistOrderIso_symm (p : Subrepresentation ρ) :
    ((subrepresentationCharTwistOrderIso χ ρ).symm p).toSubmodule = p.toSubmodule :=
  (rfl)

/-- Twisting a representation by a character preserves and reflects finite generation over the group
algebra: the submodules of the two modules over the group algebra form isomorphic lattices. -/
@[simp]
theorem finite_asModule_charTwist_iff :
    Module.Finite k[G] (charTwist χ ρ).asModule ↔ Module.Finite k[G] ρ.asModule := by
  let e := (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := charTwist χ ρ)).symm.trans
    ((subrepresentationCharTwistOrderIso χ ρ).trans
      Subrepresentation.subrepresentationSubmoduleOrderIso)
  rw [Module.finite_def, Module.finite_def, Submodule.fg_iff_compact, Submodule.fg_iff_compact,
    ← e.map_top, e.isCompactElement_iff]

/-- **`TensorProduct.lid` carries the action of `(ofLinearCharacter χ) ⊗ ρ` to the action of `ρ`
rescaled by `χ`.**  This is the equivariance datum behind
`Representation.tprodEquivCharTwist`, recorded on elements so that it can be used without
unfolding that equivalence. -/
theorem lid_ofLinearCharacter_tprod_apply (g : G) (x : k ⊗[k] V) :
    _root_.TensorProduct.lid k V (((ofLinearCharacter χ).tprod ρ) g x)
      = (χ g : k) • ρ g (_root_.TensorProduct.lid k V x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul c v =>
    simp only [tprod_apply, _root_.TensorProduct.map_tmul, ofLinearCharacter_apply,
      _root_.TensorProduct.lid_tmul, map_smul, smul_smul]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- **The tensor product with the one-dimensional representation of a character is the twist by
that character**, along `TensorProduct.lid`.  This is the identification that lets the twist be
read as the usual tensor product `χ ⊗ ρ`, and conversely lets a tensor product with a line be
computed on the original carrier. -/
noncomputable def tprodEquivCharTwist :
    ((ofLinearCharacter χ).tprod ρ).Equiv (charTwist χ ρ) :=
  .mk (_root_.TensorProduct.lid k V) fun g =>
    LinearMap.ext fun x => lid_ofLinearCharacter_tprod_apply χ ρ g x

@[simp]
theorem toLinearMap_tprodEquivCharTwist :
    (tprodEquivCharTwist χ ρ).toLinearMap = (_root_.TensorProduct.lid k V).toLinearMap :=
  (rfl)

@[simp]
theorem tprodEquivCharTwist_tmul (x : k) (v : V) :
    tprodEquivCharTwist χ ρ (x ⊗ₜ[k] v) = x • v :=
  (rfl)

/-- The inverse of `Representation.tprodEquivCharTwist` puts the line `1` in front. -/
@[simp]
theorem tprodEquivCharTwist_symm_apply (v : V) :
    (tprodEquivCharTwist χ ρ).symm v = (1 : k) ⊗ₜ[k] v :=
  (rfl)

/-- **The multiplication `TensorProduct.lid k k` carries the action of the tensor product of the
lines of `χ₁` and `χ₂` to the action on the line of `χ₁ χ₂`.**  This is the equivariance datum
behind `Representation.ofLinearCharacterTprodEquiv`, recorded on elements so that it can be used
without unfolding that equivalence. -/
theorem lid_ofLinearCharacter_tprod_ofLinearCharacter_apply (χ₁ χ₂ : G →* kˣ) (g : G)
    (x : k ⊗[k] k) :
    _root_.TensorProduct.lid k k (((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂)) g x)
      = ofLinearCharacter (χ₁ * χ₂) g (_root_.TensorProduct.lid k k x) := by
  simpa [mul_assoc] using lid_ofLinearCharacter_tprod_apply χ₁ (ofLinearCharacter χ₂) g x

/-- **The tensor product of two lines is the line of the product character**, along the
multiplication `TensorProduct.lid k k : k ⊗ k ≃ k`. This is the unbundled form of
`FDRep.ofTensorOfIso`, over any commutative semiring. -/
noncomputable def ofLinearCharacterTprodEquiv (χ₁ χ₂ : G →* kˣ) :
    ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂)).Equiv (ofLinearCharacter (χ₁ * χ₂)) :=
  .mk (_root_.TensorProduct.lid k k) fun g ↦
    LinearMap.ext (lid_ofLinearCharacter_tprod_ofLinearCharacter_apply χ₁ χ₂ g)

/-- The linear equivalence underlying `Representation.ofLinearCharacterTprodEquiv` is the
multiplication `TensorProduct.lid k k`. -/
@[simp]
theorem toLinearEquiv_ofLinearCharacterTprodEquiv (χ₁ χ₂ : G →* kˣ) :
    (ofLinearCharacterTprodEquiv χ₁ χ₂).toLinearEquiv = _root_.TensorProduct.lid k k :=
  (rfl)

@[simp]
theorem ofLinearCharacterTprodEquiv_tmul (χ₁ χ₂ : G →* kˣ) (x y : k) :
    ofLinearCharacterTprodEquiv χ₁ χ₂ (x ⊗ₜ y) = x * y := by
  simp [ofLinearCharacterTprodEquiv]

@[simp]
theorem ofLinearCharacterTprodEquiv_symm_apply (χ₁ χ₂ : G →* kˣ) (x : k) :
    (ofLinearCharacterTprodEquiv χ₁ χ₂).symm x = 1 ⊗ₜ x := by
  simp [ofLinearCharacterTprodEquiv]

/-- **`TensorProduct.rid` carries the action of `ρ ⊗ (ofLinearCharacter χ)` to the action of `ρ`
rescaled by `χ`.**  This is the mirror of `Representation.lid_ofLinearCharacter_tprod_apply` for a
line on the right, and the equivariance datum behind
`Representation.tprodOfLinearCharacterEquivCharTwist`. -/
theorem rid_tprod_ofLinearCharacter_apply (g : G) (x : V ⊗[k] k) :
    _root_.TensorProduct.rid k V ((ρ.tprod (ofLinearCharacter χ)) g x)
      = (χ g : k) • ρ g (_root_.TensorProduct.rid k V x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul v c =>
    simp only [tprod_apply, _root_.TensorProduct.map_tmul, ofLinearCharacter_apply,
      _root_.TensorProduct.rid_tmul, map_smul, smul_smul]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- **The tensor product with the one-dimensional representation of a character on the right is
also the twist by that character**, along `TensorProduct.rid`: the mirror of
`Representation.tprodEquivCharTwist`, so that a consumer holding `ρ ⊗ χ` reaches the twist theory
without flipping the factors first. -/
noncomputable def tprodOfLinearCharacterEquivCharTwist :
    (ρ.tprod (ofLinearCharacter χ)).Equiv (charTwist χ ρ) :=
  .mk (_root_.TensorProduct.rid k V) fun g =>
    LinearMap.ext fun x => rid_tprod_ofLinearCharacter_apply χ ρ g x

@[simp]
theorem toLinearMap_tprodOfLinearCharacterEquivCharTwist :
    (tprodOfLinearCharacterEquivCharTwist χ ρ).toLinearMap
      = (_root_.TensorProduct.rid k V).toLinearMap :=
  (rfl)

@[simp]
theorem tprodOfLinearCharacterEquivCharTwist_tmul (v : V) (x : k) :
    tprodOfLinearCharacterEquivCharTwist χ ρ (v ⊗ₜ[k] x) = x • v :=
  (rfl)

/-- The inverse of `Representation.tprodOfLinearCharacterEquivCharTwist` tensors with `1` on the
right. -/
@[simp]
theorem tprodOfLinearCharacterEquivCharTwist_symm_apply (v : V) :
    (tprodOfLinearCharacterEquivCharTwist χ ρ).symm v = v ⊗ₜ[k] (1 : k) :=
  (rfl)

variable {W : Type*} [AddCommMonoid W] [Module k W] {ρ} {σ : Representation k G W}

/-- **A common twist does not change which linear maps intertwine**: a linear map intertwines
`charTwist χ ρ g` with `charTwist χ σ g` exactly when it intertwines `ρ g` with `σ g`, the unit
`χ g` occurring on both sides. -/
theorem comp_charTwist_eq_charTwist_comp_iff (f : V →ₗ[k] W) (g : G) :
    f ∘ₗ charTwist χ ρ g = charTwist χ σ g ∘ₗ f ↔ f ∘ₗ ρ g = σ g ∘ₗ f := by
  refine ⟨fun hf => LinearMap.ext fun v => ?_, fun hf => LinearMap.ext fun v => ?_⟩
  · have h := congr(((χ g)⁻¹ : kˣ) • $hf v)
    simpa [charTwist_apply_apply, ← Units.smul_def] using h
  · simpa [charTwist_apply_apply] using congr((χ g : k) • $hf v)

namespace IntertwiningMap

/-- **Intertwining maps are unchanged by a common twist**: a linear map intertwines `ρ` and `σ`
exactly when it intertwines `charTwist χ ρ` and `charTwist χ σ`
(`Representation.comp_charTwist_eq_charTwist_comp_iff`), so the two spaces of intertwining maps
are identified, keeping the underlying linear map. -/
def charTwistLinearEquiv :
    IntertwiningMap ρ σ ≃ₗ[k] IntertwiningMap (charTwist χ ρ) (charTwist χ σ) where
  toFun f := ⟨f.toLinearMap, fun g => (comp_charTwist_eq_charTwist_comp_iff χ _ g).mpr
      (f.isIntertwining' g)⟩
  invFun f := ⟨f.toLinearMap, fun g => (comp_charTwist_eq_charTwist_comp_iff χ _ g).mp
      (f.isIntertwining' g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_charTwistLinearEquiv (f : IntertwiningMap ρ σ) :
    ⇑(charTwistLinearEquiv χ f) = ⇑f :=
  (rfl)

@[simp]
theorem coe_charTwistLinearEquiv_symm (f : IntertwiningMap (charTwist χ ρ) (charTwist χ σ)) :
    ⇑((charTwistLinearEquiv χ).symm f) = ⇑f :=
  (rfl)

end IntertwiningMap

/-- The twist of a representation with scalar endomorphisms by a character has scalar
endomorphisms. -/
theorem algebraMap_intertwiningMap_charTwist_bijective_iff :
    Function.Bijective (algebraMap k (IntertwiningMap (charTwist χ ρ) (charTwist χ ρ))) ↔
      Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  rw [← (IntertwiningMap.charTwistLinearEquiv χ (ρ := ρ) (σ := ρ)).bijective.of_comp_iff']
  refine iff_of_eq (congrArg _ (funext fun c ↦ IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)))
  simp

namespace Equiv

/-- Twist both representations in an equivariant equivalence by a common character,
keeping the underlying linear equivalence. -/
def charTwist (e : ρ.Equiv σ) (χ : G →* kˣ) :
    (Representation.charTwist χ ρ).Equiv (Representation.charTwist χ σ) :=
  .mk e.toLinearEquiv fun g ↦
    (comp_charTwist_eq_charTwist_comp_iff χ _ g).mpr (e.toIntertwiningMap.isIntertwining' g)

/-- Forgetting invertibility commutes with a common character twist. -/
@[simp]
theorem toIntertwiningMap_charTwist (e : ρ.Equiv σ) (χ : G →* kˣ) :
    (e.charTwist χ).toIntertwiningMap =
      IntertwiningMap.charTwistLinearEquiv χ e.toIntertwiningMap :=
  (rfl)

/-- A common character twist preserves the underlying linear equivalence. -/
@[simp]
theorem toLinearEquiv_charTwist (e : ρ.Equiv σ) (χ : G →* kˣ) :
    (e.charTwist χ).toLinearEquiv = e.toLinearEquiv :=
  (rfl)

/-- A common character twist preserves evaluation of an equivariant equivalence. -/
@[simp]
theorem charTwist_apply (e : ρ.Equiv σ) (χ : G →* kˣ) (v : V) :
    e.charTwist χ v = e v :=
  (rfl)

/-- A common character twist preserves inverse evaluation of an equivariant equivalence. -/
@[simp]
theorem charTwist_symm_apply (e : ρ.Equiv σ) (χ : G →* kˣ) (w : W) :
    (e.charTwist χ).symm w = e.symm w :=
  (rfl)

end Equiv

variable {χ} in
/-- A representation `ρ` is equivalent to the twist of `σ` by `χ` exactly when the twist of `ρ` by
`χ⁻¹` is equivalent to `σ`. -/
theorem nonempty_equiv_charTwist_iff :
    Nonempty (ρ.Equiv (charTwist χ σ)) ↔ Nonempty ((charTwist χ⁻¹ ρ).Equiv σ) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · rw [← charTwist_inv_charTwist χ σ]
    exact ⟨e.charTwist χ⁻¹⟩
  · rw [← charTwist_charTwist_inv χ ρ]
    exact ⟨e.charTwist χ⟩

end CommSemiring

section Group

variable [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V] (χ : G →* kˣ)
  (ρ : Representation k G V)

variable {χ ρ} in
/-- If a subgroup `Z` acts on `ρ` through a character `ω`, then it acts on the twist of `ρ` by `χ`
through `ω χ|_Z`. The latter character is a variable `ω'`, with the equation `ω' = ω χ|_Z` as a
hypothesis. -/
theorem charTwist_apply_eq_smul {Z : Subgroup G} {ω ω' : Z →* kˣ}
    (hρ : ∀ (z : Z) v, ρ z v = ω z • v) (h : ∀ z : Z, ω' z = ω z * χ z) (z : Z) (v : V) :
    charTwist χ ρ z v = ω' z • v := by
  simp [hρ, h, mul_comm, mul_smul, Units.smul_def]

/-- A vector fixed by `ρ g` is fixed by the twist `χ g • ρ g` when `g` is in the kernel of `χ`. -/
theorem ker_inf_stabilizer_le_stabilizer_charTwist (v : V) :
    χ.ker ⊓ ρ.stabilizer v ≤ (charTwist χ ρ).stabilizer v := fun g hg ↦ by
  rw [Subgroup.mem_inf, MonoidHom.mem_ker, mem_stabilizer] at hg
  simp [mem_stabilizer, hg.1, hg.2]

/-- An element in the kernels of `χ` and of `ρ` is in the kernel of the twist. -/
theorem ker_inf_ker_le_ker_charTwist : χ.ker ⊓ ρ.ker ≤ (charTwist χ ρ).ker := fun g hg ↦ by
  simp [MonoidHom.mem_ker.mp hg.1, MonoidHom.mem_ker.mp hg.2]

/-- On a subgroup inside the kernel of `χ`, the twist by `χ` restricts to `ρ`. -/
@[simp]
theorem charTwist_comp_subtype_of_le_ker {U : Subgroup G} (hU : U ≤ χ.ker) :
    (charTwist χ ρ).comp U.subtype = ρ.comp U.subtype := by
  have hχU : χ.comp U.subtype = 1 := MonoidHom.ext fun g ↦ MonoidHom.mem_ker.1 (hU g.property)
  rw [charTwist_comp, hχU, charTwist_one]

end Group

section Invariants

variable [CommRing k] [Group G] [AddCommGroup V] [Module k V] (χ : G →* kˣ)

/-- **A character moving every vector fixes none.** Let `G` act on a module `V` through the
character `χ`, `g` acting as multiplication by `χ g`. If `χ g - 1` acts injectively on `V` for some
`g`, the invariants are zero, since an invariant `v` has `(χ g - 1) • v = 0`. For a sign character
this applies as soon as `χ g = -1` and multiplication by `2` is injective on `V`. For the trivial
character the twist is the trivial representation, whose invariants are all of `V`. -/
theorem invariants_charTwist_trivial_eq_bot {g : G} (hg : IsSMulRegular V ((χ g : k) - 1)) :
    (charTwist χ (trivial k G V)).invariants = ⊥ := by
  refine eq_bot_iff.2 fun v hv ↦ (Submodule.mem_bot k).2 <| hg ?_
  have hv' : (χ g : k) • v = v := by simpa [charTwist_apply_apply] using hv g
  simp only [smul_zero, sub_smul, one_smul, hv', sub_self]

end Invariants

section CommRing

variable [CommRing k] [Monoid G] [AddCommGroup V] [Module k V] (χ : G →* kˣ)

/-- **The character of a twist is the pointwise product** of the twisting character with the
character of the representation. This uses only linearity of the trace, with no freeness or
finiteness assumption on `V`. -/
@[simp]
theorem char_charTwist (ρ : Representation k G V) (g : G) :
    (charTwist χ ρ).character g = (χ g : k) * ρ.character g := by
  rw [character, character, charTwist_apply, map_smul, smul_eq_mul]

/-- **A character moving every vector is not the trivial action.** If `χ g - 1` acts injectively
on a nonzero module `V` for some `g`, then `G` acting on `V` through `χ` is not equivalent to the
trivial representation: an equivalence `φ` would give `φ ((χ g - 1) • v) = 0` for every `v`. Over
a field the hypothesis is just `χ g ≠ 1`. -/
theorem isEmpty_equiv_charTwist_trivial [Nontrivial V] {g : G}
    (hg : IsSMulRegular V ((χ g : k) - 1)) :
    IsEmpty ((charTwist χ (trivial k G V)).Equiv (trivial k G V)) := by
  refine ⟨fun φ ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h := IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v
  rw [trivial_apply, Equiv.coe_toIntertwiningMap, charTwist_apply_apply, trivial_apply] at h
  refine hv (hg (?_ : ((χ g : k) - 1) • v = ((χ g : k) - 1) • 0))
  rw [smul_zero, sub_smul, one_smul, sub_eq_zero]
  exact φ.toLinearEquiv.injective (by simpa using h)

end CommRing

section Field

variable [Field k] [Monoid G] [AddCommGroup V] [Module k V] (χ : G →* kˣ)
  (ρ : Representation k G V)

/-- A vector is `G`-finite for a character twist if and only if it is `G`-finite for the
original representation. The acting monoid need not be a group. -/
@[simp]
theorem isGFinite_charTwist_iff (v : V) : (charTwist χ ρ).IsGFinite v ↔ ρ.IsGFinite v := by
  rw [isGFinite_iff, isGFinite_iff]
  suffices h : Submodule.span k (Set.range fun g ↦ charTwist χ ρ g v) =
      Submodule.span k (Set.range fun g ↦ ρ g v) by rw [h]
  simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def,
    LinearMap.applyₗ_apply_apply] using
    congrArg (Submodule.map (LinearMap.applyₗ (R := k) v)) (span_range_charTwist χ ρ)

/-- **A twist of an irreducible representation is irreducible**, and only a twist of an irreducible
one is: twisting by a character does not change the lattice of subrepresentations. -/
@[simp]
theorem isIrreducible_charTwist_iff : (charTwist χ ρ).IsIrreducible ↔ ρ.IsIrreducible :=
  OrderIso.isSimpleOrder_iff (subrepresentationCharTwistOrderIso χ ρ)

/-- The instance form of `Representation.isIrreducible_charTwist_iff`: a twist of an irreducible
representation is irreducible. -/
instance isIrreducible_charTwist [ρ.IsIrreducible] : (charTwist χ ρ).IsIrreducible :=
  (isIrreducible_charTwist_iff χ ρ).mpr ‹_›

variable {χ ρ} in
/-- **A twist of a representation with finite multiplicities has finite multiplicities**: the
intertwining maps from an irreducible `σ` to the twist of `ρ` by `χ` are those from the irreducible
twist of `σ` by `χ⁻¹` to `ρ`. -/
theorem HasFiniteMultiplicities.charTwist (hρ : ρ.HasFiniteMultiplicities) :
    (charTwist χ ρ).HasFiniteMultiplicities := by
  rw [hasFiniteMultiplicities_iff]
  intro U hU
  have : (Representation.charTwist χ⁻¹ U.toRepresentation).IsIrreducible :=
    (isIrreducible_charTwist_iff _ _).2 hU
  have := hρ.finiteDimensional (Representation.charTwist χ⁻¹ U.toRepresentation)
  have := (IntertwiningMap.charTwistLinearEquiv χ
    (ρ := Representation.charTwist χ⁻¹ U.toRepresentation) (σ := ρ)).finiteDimensional
  rwa [charTwist_charTwist_inv] at this

/-- **A twist has finite multiplicities exactly when the representation does.** -/
@[simp]
theorem hasFiniteMultiplicities_charTwist_iff :
    (charTwist χ ρ).HasFiniteMultiplicities ↔ ρ.HasFiniteMultiplicities := by
  refine ⟨fun h ↦ ?_, HasFiniteMultiplicities.charTwist⟩
  have := h.charTwist (χ := χ⁻¹)
  rwa [charTwist_inv_charTwist] at this

end Field

section ScalarTwist

variable {F G R V : Type*} [CommSemiring F] [Monoid G] [Semiring R] [Algebra F R]
  [AddCommMonoid V] [Module F V] [Module R V] [IsScalarTower F R V]

/-- Scalar multiplication `(a, v) ↦ a • v` is `G`-equivariant from `(ρ_μ, ρ)` to the character
twist `ρ'` (`ρ' g v = μ g • ρ g v`). -/
theorem lsmul_equivariant_of_smul_twist {ρ_μ : Representation F G R}
    {ρ ρ' : Representation F G V} {μ : G → R} (hμ : ∀ g a, ρ_μ g a = μ g * a)
    (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v) (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (g : G) (a : R) (v : V) :
    Algebra.lsmul F F V (ρ_μ g a) (ρ g v) = ρ' g (Algebra.lsmul F F V a v) := by
  simp [hμ, hρ', hρR]

end ScalarTwist

section Generator

variable [Monoid G] [AddCommGroup V]

/-- Removing the unit factor from the twisted difference preserves its image. -/
theorem range_charTwist_sub_one [CommSemiring k] [Module k V]
    (χ : G →* kˣ) (ρ : Representation k G V) (g : G) :
    LinearMap.range (charTwist χ ρ g - 1) =
      LinearMap.range (ρ g - (↑(χ g)⁻¹ : k) • 1) := by
  rw [← LinearMap.range_smul_of_isUnit (ρ g - (↑(χ g)⁻¹ : k) • 1) (χ g).isUnit,
    smul_sub, smul_smul, Units.mul_inv, one_smul, charTwist_apply]

end Generator

end Representation
