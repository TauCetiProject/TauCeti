/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Pi
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import TauCeti.GroupTheory.QuotientGroup.LiftPeriodic
public import TauCeti.RepresentationTheory.Automorphic.CentralCharacter

/-!
# Functions with a central character on the quotient by the subgroup `Z`

Let `Z` be a subgroup of a group `G` and let `χ : Z →* kˣ` be a character. A function on `G` with
trivial central character is a function on `G ⧸ Z`. A function with a nontrivial central character
need not be, but the following are functions on `G ⧸ Z`:

* the absolute value `‖f‖` of a function `f` with central character `χ`, if `χ` has norm one, that
  is `‖χ z‖ = 1` for all `z ∈ Z`: then `‖f (g * z)‖ = ‖χ z * f g‖ = ‖f g‖`;
* the product `star f * f'`, for `f` and `f'` with the same central character `χ`, if `χ` is
  unitary, that is `χ z ∈ unitary k` for all `z ∈ Z`.

So the norm and the inner product of functions with such a central character can be defined as
integrals over `G ⧸ Z` instead of `G`: on each coset `g Z` the integrands `‖f‖ ^ 2` and
`star f * f'` are constant. This file constructs the integrands; it defines no measure or integral.
The subgroup `Z` is arbitrary; that it is central is assumed only for the compatibility with right
translation.

## Main definitions

* `TauCeti.centralCharacterSubmoduleOneEquiv k Z`: the functions with trivial central character are
  the functions on `G ⧸ Z`.
* `TauCeti.HasCentralCharacter.normQuotient`: the function on `G ⧸ Z` induced by `‖f‖`, for a
  function `f` with central character of norm one.
* `TauCeti.centralCharacterPairing`: for a unitary character `χ`, the pairing
  `(f, f') ↦ star f * f'` of functions with central character `χ`, with values in the functions on
  `G ⧸ Z`.

## Main statements

* `TauCeti.HasCentralCharacter.star`: `star f` has central character `star χ`.
* `TauCeti.HasCentralCharacter.star_mul`: if `χ` is unitary, then `star f * f'` has trivial central
  character.
* `TauCeti.HasCentralCharacter.norm`: if the norm of `k` is multiplicative, then `‖f‖` has central
  character `‖χ‖`.
* `TauCeti.HasCentralCharacter.norm_of_norm_eq_one`: if `χ` has norm one, then `‖f‖` has trivial
  central character.
-/

public section

namespace TauCeti

variable {G k : Type*} [Group G]

section CommSemiring

variable [CommSemiring k] {Z : Subgroup G} {χ : Z →* kˣ} {f f' : G → k}

variable (k Z) in
/-- **Functions with trivial central character are functions on `G ⧸ Z`.** -/
def centralCharacterSubmoduleOneEquiv :
    centralCharacterSubmodule Z (1 : Z →* kˣ) ≃ₗ[k] (G ⧸ Z → k) where
  toFun f := QuotientGroup.liftPeriodic Z (f : G → k) fun a v hv ↦
    hasCentralCharacter_one_iff.1 (mem_centralCharacterSubmodule.1 f.property) ⟨v, hv⟩ a
  map_add' _ _ := by ext x; induction x using QuotientGroup.induction_on; simp
  map_smul' _ _ := by ext x; induction x using QuotientGroup.induction_on; simp
  invFun F := ⟨fun g ↦ F g, mem_centralCharacterSubmodule.2 <|
    hasCentralCharacter_one_iff.2 fun z g ↦ by rw [QuotientGroup.mk_mul_of_mem g z.property]⟩
  left_inv _ := by ext g; simp
  right_inv _ := ((QuotientGroup.eq_liftPeriodic_iff _ _).2 rfl).symm

@[simp]
theorem centralCharacterSubmoduleOneEquiv_apply_mk
    (f : centralCharacterSubmodule Z (1 : Z →* kˣ)) (g : G) :
    centralCharacterSubmoduleOneEquiv k Z f (g : G ⧸ Z) = (f : G → k) g :=
  QuotientGroup.liftPeriodic_mk ..

@[simp]
theorem coe_centralCharacterSubmoduleOneEquiv_symm_apply (F : G ⧸ Z → k) (g : G) :
    ((centralCharacterSubmoduleOneEquiv k Z).symm F : G → k) g = F g :=
  (rfl)

variable [StarRing k]

/-- If `f` has central character `χ`, then `star f` has central character `star χ`. -/
protected theorem HasCentralCharacter.star (hf : HasCentralCharacter Z χ f) :
    HasCentralCharacter Z ((Units.map (starRingEnd k : k →* k)).comp χ) (star f) := by
  simpa [Function.comp_def, starRingEnd_apply, Pi.star_def] using
    hf.map (starRingEnd k : k →* k)

/-- **The integrand of the inner product.** If `f` and `f'` have the same unitary central character,
then `star f * f'` has trivial central character. -/
theorem HasCentralCharacter.star_mul (hf : HasCentralCharacter Z χ f)
    (hf' : HasCentralCharacter Z χ f') (hχ : ∀ z, (χ z : k) ∈ unitary k) :
    HasCentralCharacter Z 1 (star f * f') := by
  convert hf.star.mul hf'
  ext z
  simp [starRingEnd_apply, Unitary.star_mul_self_of_mem (hχ z)]

/-- **The pairing of functions with a unitary central character.** For `f` and `f'` with unitary
central character `χ`, the function `star f * f'` as a function on `G ⧸ Z`. It is the integrand
whose integral over `G ⧸ Z`, not constructed here, defines the inner product of `f` and `f'`. -/
def centralCharacterPairing (hχ : ∀ z, (χ z : k) ∈ unitary k) :
    centralCharacterSubmodule Z χ →ₗ⋆[k] centralCharacterSubmodule Z χ →ₗ[k] (G ⧸ Z → k) :=
  LinearMap.mk₂'ₛₗ (starRingEnd k) (RingHom.id k)
    (fun f f' ↦ centralCharacterSubmoduleOneEquiv k Z ⟨star (f : G → k) * f',
      mem_centralCharacterSubmodule.2 <| (mem_centralCharacterSubmodule.1 f.property).star_mul
        (mem_centralCharacterSubmodule.1 f'.property) hχ⟩)
    (fun _ _ _ ↦ by ext x; induction x using QuotientGroup.induction_on; simp [add_mul])
    (fun _ _ _ ↦ by ext x; induction x using QuotientGroup.induction_on; simp [starRingEnd_apply])
    (fun _ _ _ ↦ by ext x; induction x using QuotientGroup.induction_on; simp [mul_add])
    (fun _ _ _ ↦ by ext x; induction x using QuotientGroup.induction_on; simp)

@[simp]
theorem centralCharacterPairing_apply_mk (hχ : ∀ z, (χ z : k) ∈ unitary k)
    (f f' : centralCharacterSubmodule Z χ) (g : G) :
    centralCharacterPairing hχ f f' (g : G ⧸ Z) = star ((f : G → k) g) * (f' : G → k) g :=
  centralCharacterSubmoduleOneEquiv_apply_mk ..

/-- For central `Z`, right translation by `y ∈ G` carries the pairing to its right translate, which
is well defined on `G ⧸ Z`. -/
theorem centralCharacterPairing_centralCharacterRepresentation (hZ : Z ≤ Subgroup.center G)
    (hχ : ∀ z, (χ z : k) ∈ unitary k) (y : G) (f f' : centralCharacterSubmodule Z χ) (g : G) :
    centralCharacterPairing hχ (centralCharacterRepresentation χ hZ y f)
        (centralCharacterRepresentation χ hZ y f') (g : G ⧸ Z) =
      centralCharacterPairing hχ f f' ((g * y : G) : G ⧸ Z) := by
  simp

end CommSemiring

namespace HasCentralCharacter

variable [SeminormedCommRing k] {Z : Subgroup G} {χ : Z →* kˣ} {f : G → k}

/-- If `f` has central character `χ` and the norm is multiplicative, then `‖f‖` has central
character `‖χ‖`. -/
protected theorem norm [NormOneClass k] [NormMulClass k] (hf : HasCentralCharacter Z χ f) :
    HasCentralCharacter Z ((Units.map (normHom : k →*₀ ℝ).toMonoidHom).comp χ) fun g ↦ ‖f g‖ := by
  simpa [Function.comp_def] using hf.map (normHom : k →*₀ ℝ).toMonoidHom

/-- If `f` has central character `χ` of norm one, that is `‖χ z‖ = 1` for all `z ∈ Z`, then `‖f‖`
has trivial central character. The norm of `k` need not be multiplicative: multiplication by a unit
`u` with `‖u‖ = ‖u⁻¹‖ = 1` preserves it. -/
theorem norm_of_norm_eq_one (hf : HasCentralCharacter Z χ f) (hχ : ∀ z, ‖(χ z : k)‖ = 1) :
    HasCentralCharacter Z (1 : Z →* ℝˣ) fun g ↦ ‖f g‖ := by
  refine hasCentralCharacter_one_iff.2 fun z g ↦ ?_
  have hinv : ‖((χ z)⁻¹ : kˣ).val‖ = 1 := by simpa using hχ z⁻¹
  rw [hf.apply_mul z g]
  apply le_antisymm
  · simpa [hχ z] using norm_mul_le (χ z : k) (f g)
  · simpa [hinv] using norm_mul_le ((χ z)⁻¹ : kˣ).val (χ z * f g)

/-- **The absolute value of a function with central character of norm one** is a function on
`G ⧸ Z`. -/
def normQuotient (hf : HasCentralCharacter Z χ f) (hχ : ∀ z, ‖(χ z : k)‖ = 1) : G ⧸ Z → ℝ :=
  centralCharacterSubmoduleOneEquiv ℝ Z
    ⟨fun g ↦ ‖f g‖, mem_centralCharacterSubmodule.2 (hf.norm_of_norm_eq_one hχ)⟩

@[simp]
theorem normQuotient_mk (hf : HasCentralCharacter Z χ f) (hχ : ∀ z, ‖(χ z : k)‖ = 1) (g : G) :
    hf.normQuotient hχ (g : G ⧸ Z) = ‖f g‖ :=
  centralCharacterSubmoduleOneEquiv_apply_mk ..

end HasCentralCharacter

end TauCeti
