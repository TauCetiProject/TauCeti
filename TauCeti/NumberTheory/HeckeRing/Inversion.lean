/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Group.Submonoid.Pointwise
public import TauCeti.NumberTheory.HeckeRing.Algebra

import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv

/-!
# Inversion of Hecke coset modules

Let `Δ` be a submonoid of a group `G` and `(H₁, Δ, H₂)` a Hecke triple. Inversion `g ↦ g⁻¹` is an
anti-automorphism of `G`: it carries the double coset `H₁ g H₂` to `H₂ g⁻¹ H₁`, and `Δ` to the
pointwise inverse submonoid `Δ⁻¹`, so `(H₂, Δ⁻¹, H₁)` is again a Hecke triple
(`IsHeckeTriple.inv`). The induced bijection of double cosets `H₁\Δ/H₂ ≃ H₂\Δ⁻¹/H₁`
(`HeckeCoset.invEquiv`) extends linearly to `HeckeCosetModule Δ H₁ H₂ R ≃ₗ[R]
HeckeCosetModule Δ⁻¹ H₂ H₁ R` (`HeckeCosetModule.invLinearEquiv`), and this reverses the
convolution product at mixed levels: `ι(f * g) = ι(g) * ι(f)`
(`HeckeCosetModule.invLinearEquiv_mul`). On the diagonal it is an anti-isomorphism of algebras
`𝕋 Δ H R ≃ₐ[R] (𝕋 Δ⁻¹ H R)ᵐᵒᵖ` (`HeckeCosetModule.invAlgEquiv`).

The combinatorial input is the transport of Shimura's multiplicity under inversion,
`m_{H₁H₂H₃}(g, h; d) = m_{H₃H₂H₁}(h⁻¹, g⁻¹; d⁻¹)` (`DoubleCoset.multiplicity_inv`). Both sides
count left cosets of `H₂`: the right side those `y H₂ ⊆ H₃ h⁻¹ H₂` with `y⁻¹ d⁻¹ ∈ H₂ g⁻¹ H₁`, the
left side those `x H₂ ⊆ H₁ g H₂` with `x⁻¹ d ∈ H₂ h H₃`, and left multiplication by `d⁻¹`
matches the two. No finiteness is needed.

Unlike `HeckeAntiInvolution`, which is data on a single submonoid `Δ` mapped to itself, inversion
changes the ambient submonoid; the inverse submonoid is what makes it available for every Hecke
triple, for instance for `Δ` the integral matrices of nonzero determinant in `GL₂(ℚ)`, which is
not closed under inversion. Through it a left action of `𝕋 Δ⁻¹ H R` is a right action of
`𝕋 Δ H R`, which is how the Hecke operators defined by right-coset sums are organized.

## Main definitions

* `HeckeCoset.invEquiv`: the bijection `H₁ g H₂ ↦ H₂ g⁻¹ H₁` of double cosets.
* `HeckeCosetModule.invLinearEquiv`: its linear extension to Hecke coset modules.
* `HeckeCosetModule.invAlgEquiv`: the anti-isomorphism of Hecke algebras
  `𝕋 Δ H R ≃ₐ[R] (𝕋 Δ⁻¹ H R)ᵐᵒᵖ`.

## Main results

* `IsHeckeTriple.inv`: `(H₂, Δ⁻¹, H₁)` is a Hecke triple.
* `DoubleCoset.multiplicity_inv`: inversion transports Shimura's multiplicity.
* `HeckeCosetModule.invLinearEquiv_structureConstants`: inversion carries the structure
  constants of `(D₁, D₂)` to those of `(D₂⁻¹, D₁⁻¹)`.
* `HeckeCosetModule.invLinearEquiv_mul`: inversion reverses the convolution product.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1 and §3.4.
-/

public section

open DoubleCoset Subgroup
open scoped Pointwise HeckeCosetModule

variable {G : Type*} [Group G]

namespace IsHeckeTriple

/-- **Inversion of a Hecke triple.** If `(H₁, Δ, H₂)` is a Hecke triple, so is
`(H₂, Δ⁻¹, H₁)`. -/
instance inv {Δ : Submonoid G} {H₁ H₂ : Subgroup G} [IsHeckeTriple Δ H₁ H₂] :
    IsHeckeTriple Δ⁻¹ H₂ H₁ where
  left_le _ hx := Submonoid.mem_inv.mpr (mem_of_mem_right H₁ (H₂.inv_mem hx))
  right_le _ hx := Submonoid.mem_inv.mpr (mem_of_mem_left H₂ (H₁.inv_mem hx))
  commensurable := (commensurable (Δ := Δ) (H₁ := H₁) (H₂ := H₂)).symm
  le_commensurator_right _ hx := by
    simpa using (Commensurable.commensurator H₁).inv_mem
      (le_commensurator_left (Δ := Δ) (H₁ := H₁) H₂ (Submonoid.mem_inv.mp hx))

end IsHeckeTriple

namespace DoubleCoset

/-- **Inversion transports Shimura's multiplicity**, exchanging the two factors and the outer
subgroups: `m_{Γ₃Γ₂Γ₁}(h⁻¹, g⁻¹; d⁻¹) = m_{Γ₁Γ₂Γ₃}(g, h; d)`. No finiteness hypothesis is needed:
the two count sets are matched by an explicit bijection. -/
theorem multiplicity_inv (Γ₁ Γ₂ Γ₃ : Subgroup G) (g h d : G) :
    multiplicity Γ₃ Γ₂ Γ₁ h⁻¹ g⁻¹ d⁻¹ = multiplicity Γ₁ Γ₂ Γ₃ g h d := by
  -- Both multiplicities count left cosets of `Γ₂`, in `Γ₁gΓ₂ ∩ S` and `Γ₃h⁻¹Γ₂ ∩ T`.
  set S : Set G := {x | x⁻¹ * d ∈ doubleCoset h (Γ₂ : Set G) Γ₃}
  set T : Set G := {y | y⁻¹ * d⁻¹ ∈ doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁}
  have hS : ∀ x ∈ S, ∀ k ∈ Γ₂, x * k ∈ S := fun x hx k hk ↦ by
    simpa [S, mul_assoc] using (mul_mem_doubleCoset_iff (inv_mem hk)).mpr hx
  have hT : ∀ y ∈ T, ∀ k ∈ Γ₂, y * k ∈ T := fun y hy k hk ↦ by
    simpa [T, mul_assoc] using (mul_mem_doubleCoset_iff (inv_mem hk)).mpr hy
  -- left multiplication by `d⁻¹` carries the first set onto the second
  have hset : (d⁻¹ * ·) '' (doubleCoset g (Γ₁ : Set G) Γ₂ ∩ S) =
      doubleCoset h⁻¹ (Γ₃ : Set G) Γ₂ ∩ T := by
    rw [Set.image_mul_left, inv_inv]
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, S, T, Set.mem_ofPred_eq, mul_inv_rev,
      inv_mul_cancel_right]
    rw [← inv_mem_doubleCoset_inv_iff (x := d * y), mul_inv_rev, and_comm,
      ← inv_mem_doubleCoset_inv_iff (g := h⁻¹) (x := y), inv_inv]
  have hcard := Nat.card_image_of_injective (MulAction.injective d⁻¹ : Function.Injective
    fun q : G ⧸ Γ₂ ↦ d⁻¹ • q) (QuotientGroup.mk '' (doubleCoset g (Γ₁ : Set G) Γ₂ ∩ S))
  simp only [Set.image_image, MulAction.Quotient.smul_mk, smul_eq_mul] at hcard
  rw [← Set.image_image QuotientGroup.mk (d⁻¹ * ·), hset] at hcard
  rw [multiplicity_eq_card_filter, multiplicity_eq_card_filter]
  exact ((isCosetSystem_out_mul Γ₃ Γ₂ h⁻¹).natCard_setOf_mem hT).trans <| hcard.trans
    ((isCosetSystem_out_mul Γ₁ Γ₂ g).natCard_setOf_mem hS).symm

end DoubleCoset

namespace HeckeCoset

variable {Δ : Submonoid G} {H₁ H₂ : Subgroup G}

/-- **Inversion of double cosets**: `H₁ g H₂ ↦ H₂ g⁻¹ H₁`, a bijection from the double cosets
`H₁\Δ/H₂` to the double cosets `H₂\Δ⁻¹/H₁`. -/
def invEquiv : HeckeCoset Δ H₁ H₂ ≃ HeckeCoset Δ⁻¹ H₂ H₁ :=
  Quotient.congr ((Equiv.inv G).subtypeEquiv fun _ ↦ by simp [Submonoid.mem_inv])
    fun a b ↦ by
      -- both relations are equalities of double cosets, which inversion exchanges
      simp only [Setoid.comap_rel, Setoid.ker_def, Equiv.subtypeEquiv_apply,
        Equiv.inv_apply, ← doubleCoset_inv, inv_inj]

/-- `invEquiv` sends the double coset of `g` to the double coset of `g⁻¹`. -/
@[simp]
theorem invEquiv_mk (g : Δ) :
    invEquiv (mk H₁ H₂ g) = mk H₂ H₁ ⟨(g : G)⁻¹, by simp [Submonoid.mem_inv]⟩ :=
  (rfl)

/-- The inverse of `invEquiv` sends the double coset of `g ∈ Δ⁻¹` to the double coset of `g⁻¹`. -/
@[simp]
theorem invEquiv_symm_mk (g : ↥(Δ⁻¹)) :
    invEquiv.symm (mk H₂ H₁ g) = mk H₁ H₂ ⟨(g : G)⁻¹, Submonoid.mem_inv.mp g.property⟩ :=
  (rfl)

/-- The underlying set of the inverted double coset is the pointwise inverse. -/
@[simp]
theorem toSet_invEquiv (D : HeckeCoset Δ H₁ H₂) : (invEquiv D).toSet = D.toSet⁻¹ := by
  induction D using HeckeCoset.induction with
  | h g => rw [invEquiv_mk, toSet_mk, toSet_mk, doubleCoset_inv]

/-- The chosen representative of the inverted double coset lies in the double coset of the inverse
of the chosen representative. -/
theorem rep_invEquiv_mem_doubleCoset (D : HeckeCoset Δ H₁ H₂) :
    ((invEquiv D).rep : G) ∈ doubleCoset (D.rep : G)⁻¹ (H₂ : Set G) H₁ := by
  rw [← doubleCoset_inv, ← toSet_eq_doubleCoset_rep, ← toSet_invEquiv]
  exact rep_mem _

/-- Inversion fixes the identity double coset. -/
@[simp]
theorem invEquiv_one {H : Subgroup G} : invEquiv (1 : HeckeCoset Δ H H) = 1 := by
  rw [one_def, one_def, invEquiv_mk]
  exact mk_congr_val inv_one

end HeckeCoset

namespace HeckeCosetModule

open HeckeCoset

variable {Δ : Submonoid G} {H₁ H₂ H₃ : Subgroup G} (R : Type*)

section Semiring

variable [Semiring R]

/-- **Inversion of Hecke coset modules**: the `R`-linear equivalence
`[H₁ g H₂] ↦ [H₂ g⁻¹ H₁]` from `HeckeCosetModule Δ H₁ H₂ R` to `HeckeCosetModule Δ⁻¹ H₂ H₁ R`. It
reverses the convolution product (`invLinearEquiv_mul`). -/
noncomputable def invLinearEquiv : HeckeCosetModule Δ H₁ H₂ R ≃ₗ[R] HeckeCosetModule Δ⁻¹ H₂ H₁ R :=
  Finsupp.domLCongr invEquiv

/-- The coefficient of `E` in the inversion of `f` is the coefficient of `E⁻¹` in `f`. -/
@[simp]
theorem invLinearEquiv_apply (f : HeckeCosetModule Δ H₁ H₂ R) (E : HeckeCoset Δ⁻¹ H₂ H₁) :
    invLinearEquiv R f E = f (invEquiv.symm E) :=
  -- `HeckeCosetModule` is a type synonym of `Finsupp`; the evaluation is that of `domLCongr`.
  Finsupp.equivMapDomain_apply _ _ _

/-- The coefficient of `D` in the inverse inversion of `f` is the coefficient of `D⁻¹` in `f`. -/
@[simp]
theorem invLinearEquiv_symm_apply (f : HeckeCosetModule Δ⁻¹ H₂ H₁ R) (D : HeckeCoset Δ H₁ H₂) :
    (invLinearEquiv R).symm f D = f (invEquiv D) := by
  conv_rhs => rw [← (invLinearEquiv R).apply_symm_apply f]
  rw [invLinearEquiv_apply, Equiv.symm_apply_apply]

/-- Inversion sends the basis element `b [D]` to `b [D⁻¹]`. -/
@[simp]
theorem invLinearEquiv_single (D : HeckeCoset Δ H₁ H₂) (b : R) :
    invLinearEquiv R (single R D b) = single R (invEquiv D) b := by
  classical
  ext E
  rw [invLinearEquiv_apply, single_apply, single_apply, Equiv.eq_symm_apply]

/-- The inverse of the inversion sends the basis element `b [E]` to `b [E⁻¹]`. -/
@[simp]
theorem invLinearEquiv_symm_single (E : HeckeCoset Δ⁻¹ H₂ H₁) (b : R) :
    (invLinearEquiv R).symm (single R E b) = single R (invEquiv.symm E) b := by
  rw [LinearEquiv.symm_apply_eq, invLinearEquiv_single, Equiv.apply_symm_apply]

/-- Summing over the inversion of `f` is summing over `f` at the inverted double cosets. -/
theorem sum_invLinearEquiv {N : Type*} [AddCommMonoid N] (f : HeckeCosetModule Δ H₁ H₂ R)
    (F : HeckeCoset Δ⁻¹ H₂ H₁ → R → N) :
    (invLinearEquiv R f).sum F = f.sum fun D c ↦ F (invEquiv D) c :=
  Finsupp.sum_equivMapDomain _ _ _

/-- **Inversion of the structure constants**: inversion carries the structure constants of
`(D₁, D₂)` to those of `(D₂⁻¹, D₁⁻¹)`, read at the chosen representatives. -/
theorem invLinearEquiv_structureConstants [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (D₁ : HeckeCoset Δ H₁ H₂) (D₂ : HeckeCoset Δ H₂ H₃) :
    invLinearEquiv R (structureConstants R H₁ H₂ H₃ D₁.rep D₂.rep) =
      structureConstants R H₃ H₂ H₁ (invEquiv D₂).rep (invEquiv D₁).rep := by
  ext E
  have hE := rep_invEquiv_mem_doubleCoset (invEquiv.symm E)
  rw [Equiv.apply_symm_apply] at hE
  rw [invLinearEquiv_apply, structureConstants_apply, structureConstants_apply,
    multiplicity_doubleCoset_congr_first H₃ H₂ H₁ _ _ (rep_invEquiv_mem_doubleCoset D₂),
    multiplicity_doubleCoset_congr_second H₃ H₂ H₁ _ _ (rep_invEquiv_mem_doubleCoset D₁),
    multiplicity_doubleCoset_congr _ _ hE, multiplicity_inv]

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- **Inversion reverses the convolution product** of Hecke coset modules:
`ι(f * g) = ι(g) * ι(f)`, at mixed levels and over any commutative semiring of coefficients. -/
theorem invLinearEquiv_mul [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (f : HeckeCosetModule Δ H₁ H₂ R) (g : HeckeCosetModule Δ H₂ H₃ R) :
    invLinearEquiv R (mul R f g) = mul R (invLinearEquiv R g) (invLinearEquiv R f) := by
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp only [zero_mul, map_zero, mul_zero]
  | hadd f₁ f₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, mul_add]
  | hsingle D₁ a =>
    induction g using HeckeCosetModule.induction_linear with
    | h0 => simp only [mul_zero, map_zero, zero_mul]
    | hadd g₁ g₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, add_mul]
    | hsingle D₂ b =>
      rw [mul_single_single, invLinearEquiv_single, invLinearEquiv_single, mul_single_single,
        map_smul, map_smul, invLinearEquiv_structureConstants, smul_comm]

/-- Inversion fixes the identity of the Hecke ring. -/
@[simp]
theorem invLinearEquiv_one {H : Subgroup G} : invLinearEquiv R (1 : 𝕋 Δ H R) = 1 := by
  rw [one_def, one_def, invLinearEquiv_single, invEquiv_one]

/-- **Inversion is an anti-isomorphism of Hecke algebras**: `[H g H] ↦ [H g⁻¹ H]` is an
`R`-algebra isomorphism from `𝕋 Δ H R` to the opposite of `𝕋 Δ⁻¹ H R`. -/
noncomputable def invAlgEquiv {H : Subgroup G} [IsHeckeTriple Δ H H] :
    𝕋 Δ H R ≃ₐ[R] (𝕋 Δ⁻¹ H R)ᵐᵒᵖ where
  toFun f := MulOpposite.op (invLinearEquiv R f)
  invFun f := (invLinearEquiv R).symm f.unop
  left_inv f := by simp
  right_inv f := by simp
  map_mul' f g := by rw [mul_def, invLinearEquiv_mul, ← mul_def, MulOpposite.op_mul]
  map_add' f g := by simp
  map_smul' a f := by simp

/-- `invAlgEquiv` is `invLinearEquiv` followed by `MulOpposite.op`. -/
@[simp]
theorem invAlgEquiv_apply {H : Subgroup G} [IsHeckeTriple Δ H H] (f : 𝕋 Δ H R) :
    invAlgEquiv R f = MulOpposite.op (invLinearEquiv R f) :=
  (rfl)

/-- The inverse of `invAlgEquiv` is `MulOpposite.unop` followed by the inverse of
`invLinearEquiv`. -/
@[simp]
theorem invAlgEquiv_symm_apply {H : Subgroup G} [IsHeckeTriple Δ H H] (f : (𝕋 Δ⁻¹ H R)ᵐᵒᵖ) :
    (invAlgEquiv R).symm f = (invLinearEquiv R).symm f.unop :=
  (rfl)

end CommSemiring

end HeckeCosetModule
