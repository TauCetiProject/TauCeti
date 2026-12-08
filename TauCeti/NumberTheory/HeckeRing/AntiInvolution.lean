/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.Opposite
public import TauCeti.NumberTheory.HeckeRing.Algebra
public import TauCeti.NumberTheory.HeckeRing.Commutativity
public import TauCeti.NumberTheory.HeckeRing.LinearExtension

import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv

/-!
# The anti-automorphism of a Hecke ring induced by an anti-involution

An anti-involution `ι` of a Hecke datum `(Δ, H)` (`HeckeAntiInvolution`) acts on the double
cosets by `[HgH] ↦ [H ι(g) H]` (`HeckeAntiInvolution.onHeckeCoset`). Extending this linearly
gives an involution of the Hecke ring `𝕋 Δ H R` which reverses products: it is a ring
isomorphism `𝕋 Δ H R ≃+* (𝕋 Δ H R)ᵐᵒᵖ`, and a ring automorphism of order two when the Hecke ring
is commutative. Multiplicativity in the reversed order is Shimura's change of variables, the
transport law `m(g₁, g₂; d) = m(ι g₂, ι g₁; ι d)` for the multiplicities
(`HeckeAntiInvolution.multiplicity_bar`); unlike Shimura's commutativity criterion it needs no
assumption on how `ι` acts on double cosets.

The main instance is inversion `g ↦ g⁻¹` on a group containing `Δ` (for a spherical Hecke ring,
`Δ` is the whole group), which induces the involution `[KgK] ↦ [Kg⁻¹K]` of a spherical Hecke
algebra. Through it a maximal ideal `𝔪` of a Hecke algebra has a dual `ι(𝔪)`, whose Hecke
eigenvalues are those of the contragredient, and Poincaré duality on a Shimura variety
interchanges the localizations at `𝔪` and at `ι(𝔪)`.

## Main definitions

* `HeckeAntiInvolution.heckeLinearEquiv ι R`: the `R`-linear involution `[HgH] ↦ [H ι(g) H]` of
  `𝕋 Δ H R`.
* `HeckeAntiInvolution.heckeRingEquiv ι R`: the same map as a ring isomorphism
  `𝕋 Δ H R ≃+* (𝕋 Δ H R)ᵐᵒᵖ`, for a commutative coefficient semiring `R`.
* `HeckeAntiInvolution.heckeRingEquivOfMulComm ι R`: the same map as a ring automorphism of a
  commutative Hecke ring.

## Main results

* `HeckeAntiInvolution.onHeckeCoset_one`: `ι` fixes the identity double coset.
* `HeckeAntiInvolution.rep_onHeckeCoset_mem_doubleCoset`: the chosen representative of
  `ι.onHeckeCoset D` lies in the double coset of `ι` applied to the representative of `D`.
* `HeckeAntiInvolution.heckeLinearEquiv_single`, `HeckeAntiInvolution.heckeLinearEquiv_apply`
  and `HeckeAntiInvolution.heckeLinearEquiv_heckeLinearEquiv`: the action on basis elements and
  on coefficients, and the involution law.
* `HeckeAntiInvolution.heckeLinearEquiv_mul`: the map reverses products.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1 and Proposition 3.8.
-/

public section

open DoubleCoset HeckeCosetModule
open scoped HeckeCosetModule

variable {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G}

namespace HeckeAntiInvolution

variable (ι : HeckeAntiInvolution Δ H) [IsHeckeTriple Δ H H]

/-- The action of an anti-involution on double cosets is involutive. -/
theorem onHeckeCoset_involutive : Function.Involutive ι.onHeckeCoset :=
  ι.onHeckeCoset_onHeckeCoset

/-- An anti-involution fixes the identity double coset `H`. -/
@[simp]
theorem onHeckeCoset_one : ι.onHeckeCoset 1 = 1 := by
  rw [HeckeCoset.one_def, ι.onHeckeCoset_mk]
  exact HeckeCoset.mk_congr_val (ι.bar_one _)

/-- The chosen representative of `ι.onHeckeCoset D` lies in the double coset of `ι` applied to
the chosen representative of `D`. -/
theorem rep_onHeckeCoset_mem_doubleCoset (D : HeckeCoset Δ H H) :
    ((ι.onHeckeCoset D).rep : G) ∈
      doubleCoset (ι.bar (D.rep : G) D.rep.property) (H : Set G) H := by
  have h := HeckeCoset.rep_mk_mem_doubleCoset (H₁ := H) (H₂ := H)
    (⟨ι.bar (D.rep : G) D.rep.property, ι.bar_mem_Δ _ D.rep.property⟩ : Δ)
  rwa [← ι.onHeckeCoset_mk, HeckeCoset.mk_rep] at h

/-- `ι` applied to the chosen representative of `ι.onHeckeCoset D` lies in the double coset of the
chosen representative of `D`. -/
theorem bar_rep_onHeckeCoset_mem_doubleCoset (D : HeckeCoset Δ H H) :
    ι.bar ((ι.onHeckeCoset D).rep : G) (ι.onHeckeCoset D).rep.property ∈
      doubleCoset (D.rep : G) (H : Set G) H := by
  have h := ι.bar_mem_doubleCoset (ι.bar_mem_Δ _ D.rep.property)
    (ι.onHeckeCoset D).rep.property (ι.rep_onHeckeCoset_mem_doubleCoset D)
  rwa [ι.bar_bar] at h

variable (R : Type*)

section Semiring

variable [Semiring R]

/-- The `R`-linear involution `[HgH] ↦ [H ι(g) H]` of the Hecke ring induced by an
anti-involution `ι` of the Hecke datum. It reverses products (`heckeLinearEquiv_mul`); for
inversion on a group containing `Δ` it is the involution `[HgH] ↦ [Hg⁻¹H]`. -/
noncomputable def heckeLinearEquiv : 𝕋 Δ H R ≃ₗ[R] 𝕋 Δ H R :=
  Finsupp.domLCongr (ι.onHeckeCoset_involutive.toPerm _)

/-- The coefficient of `D` in the image of `f` is the coefficient of `ι D` in `f`. -/
@[simp]
theorem heckeLinearEquiv_apply (f : 𝕋 Δ H R) (D : HeckeCoset Δ H H) :
    ι.heckeLinearEquiv R f D = f (ι.onHeckeCoset D) :=
  Finsupp.equivMapDomain_apply _ f D

/-- The anti-involution sends the basis element `b • [D]` to `b • [ι D]`. -/
@[simp]
theorem heckeLinearEquiv_single (D : HeckeCoset Δ H H) (b : R) :
    ι.heckeLinearEquiv R (single R D b) = single R (ι.onHeckeCoset D) b := by
  classical
  ext E
  rw [heckeLinearEquiv_apply, single_apply, single_apply, ι.onHeckeCoset_involutive.eq_iff]

/-- The anti-involution of the Hecke ring is an involution. -/
@[simp]
theorem heckeLinearEquiv_heckeLinearEquiv (f : 𝕋 Δ H R) :
    ι.heckeLinearEquiv R (ι.heckeLinearEquiv R f) = f := by
  ext D
  rw [heckeLinearEquiv_apply, heckeLinearEquiv_apply, ι.onHeckeCoset_onHeckeCoset]

/-- The anti-involution of the Hecke ring is its own inverse. -/
@[simp]
theorem symm_heckeLinearEquiv : (ι.heckeLinearEquiv R).symm = ι.heckeLinearEquiv R :=
  LinearEquiv.ext fun f ↦ (ι.heckeLinearEquiv R).symm_apply_eq.mpr
    (ι.heckeLinearEquiv_heckeLinearEquiv R f).symm

/-- The anti-involution of the Hecke ring fixes the identity. -/
@[simp]
theorem heckeLinearEquiv_one : ι.heckeLinearEquiv R (1 : 𝕋 Δ H R) = 1 := by
  rw [one_def, heckeLinearEquiv_single, onHeckeCoset_one]

/-- The anti-involution carries the structure constants of `(g₁, g₂)` to those of
`(ι g₂, ι g₁)`, read at the chosen representatives of the barred double cosets. -/
theorem heckeLinearEquiv_structureConstants (D₁ D₂ : HeckeCoset Δ H H) :
    ι.heckeLinearEquiv R (structureConstants R H H H D₁.rep D₂.rep) =
      structureConstants R H H H (ι.onHeckeCoset D₂).rep (ι.onHeckeCoset D₁).rep := by
  ext E
  rw [heckeLinearEquiv_apply, structureConstants_apply, structureConstants_apply,
    ← ι.multiplicity_bar,
    multiplicity_doubleCoset_congr_first H H H _ _ (ι.rep_onHeckeCoset_mem_doubleCoset D₂),
    multiplicity_doubleCoset_congr_second H H H _ _ (ι.rep_onHeckeCoset_mem_doubleCoset D₁),
    multiplicity_doubleCoset_congr _ _ (ι.bar_rep_onHeckeCoset_mem_doubleCoset E)]

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- **The anti-involution of the Hecke ring reverses products**:
`ι(f * g) = ι(g) * ι(f)` over any commutative coefficient semiring. -/
theorem heckeLinearEquiv_mul (f g : 𝕋 Δ H R) :
    ι.heckeLinearEquiv R (f * g) = ι.heckeLinearEquiv R g * ι.heckeLinearEquiv R f := by
  refine (ι.heckeLinearEquiv R).toLinearMap.map_mul_reverse_of_basis (fun D₁ D₂ ↦ ?_) f g
  simp only [LinearEquiv.coe_toLinearMap, single_mul_single, one_smul, heckeLinearEquiv_single,
    heckeLinearEquiv_structureConstants]

/-- The anti-involution of the Hecke ring as a ring isomorphism onto the opposite ring. -/
noncomputable def heckeRingEquiv : 𝕋 Δ H R ≃+* (𝕋 Δ H R)ᵐᵒᵖ where
  toFun f := MulOpposite.op (ι.heckeLinearEquiv R f)
  invFun f := ι.heckeLinearEquiv R f.unop
  left_inv f := ι.heckeLinearEquiv_heckeLinearEquiv R f
  right_inv f := by simp
  map_mul' f g := by simp [heckeLinearEquiv_mul]
  map_add' f g := by simp

/-- `heckeRingEquiv` is `heckeLinearEquiv` followed by `MulOpposite.op`. -/
@[simp]
theorem heckeRingEquiv_apply (f : 𝕋 Δ H R) :
    ι.heckeRingEquiv R f = MulOpposite.op (ι.heckeLinearEquiv R f) :=
  (rfl)

/-- The inverse of `heckeRingEquiv` is `MulOpposite.unop` followed by `heckeLinearEquiv`. -/
@[simp]
theorem heckeRingEquiv_symm_apply (f : (𝕋 Δ H R)ᵐᵒᵖ) :
    (ι.heckeRingEquiv R).symm f = ι.heckeLinearEquiv R f.unop :=
  (rfl)

/-- When the Hecke ring is commutative, the anti-involution is a ring automorphism of it (of
order two, by `heckeLinearEquiv_heckeLinearEquiv`). -/
noncomputable def heckeRingEquivOfMulComm (hcomm : ∀ f g : 𝕋 Δ H R, f * g = g * f) :
    𝕋 Δ H R ≃+* 𝕋 Δ H R :=
  { ι.heckeLinearEquiv R with
    map_mul' f g := by
      rw [LinearEquiv.toFun_eq_coe, heckeLinearEquiv_mul, hcomm] }

/-- `heckeRingEquivOfMulComm` acts as `heckeLinearEquiv`. -/
@[simp]
theorem heckeRingEquivOfMulComm_apply (hcomm : ∀ f g : 𝕋 Δ H R, f * g = g * f)
    (f : 𝕋 Δ H R) : ι.heckeRingEquivOfMulComm R hcomm f = ι.heckeLinearEquiv R f :=
  (rfl)

/-- The ring automorphism `heckeRingEquivOfMulComm` is its own inverse. -/
@[simp]
theorem symm_heckeRingEquivOfMulComm (hcomm : ∀ f g : 𝕋 Δ H R, f * g = g * f) :
    (ι.heckeRingEquivOfMulComm R hcomm).symm = ι.heckeRingEquivOfMulComm R hcomm :=
  RingEquiv.ext fun f ↦ (ι.heckeRingEquivOfMulComm R hcomm).symm_apply_eq.mpr (by simp)

end CommSemiring

end HeckeAntiInvolution
