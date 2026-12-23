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
gives an involution of the Hecke ring `𝕋 Δ H R`. For a commutative coefficient semiring `R` it
reverses products: it is a ring isomorphism `𝕋 Δ H R ≃+* (𝕋 Δ H R)ᵐᵒᵖ`, and an involutive ring
automorphism when the Hecke ring is commutative. Multiplicativity in the reversed order is
Shimura's change of variables, the transport law `m(g₁, g₂; d) = m(ι g₂, ι g₁; ι d)` for the
multiplicities (`HeckeAntiInvolution.multiplicity_bar`); unlike Shimura's commutativity
criterion it needs no assumption on how `ι` acts on double cosets.

The main instance is inversion `g ↦ g⁻¹` with `Δ` the whole group, as for a spherical Hecke ring
(`HeckeAntiInvolution.inv`), which induces the involution `[KgK] ↦ [Kg⁻¹K]` of a spherical Hecke
algebra. Through it a maximal ideal `𝔪` of a Hecke algebra has a dual `ι(𝔪)`, whose Hecke
eigenvalues are those of the contragredient, and Poincaré duality on a Shimura variety
interchanges the localizations at `𝔪` and at `ι(𝔪)`.

## Main definitions

* `HeckeAntiInvolution.inv H`: inversion as an anti-involution of the Hecke datum `(G, H)`.
* `HeckeAntiInvolution.heckeLinearEquiv ι R`: the `R`-linear involution `[HgH] ↦ [H ι(g) H]` of
  `𝕋 Δ H R`.
* `HeckeAntiInvolution.heckeRingEquiv ι R`: the same map as a ring isomorphism
  `𝕋 Δ H R ≃+* (𝕋 Δ H R)ᵐᵒᵖ`, for a commutative coefficient semiring `R`.
* `HeckeAntiInvolution.heckeRingEquivOfMulComm ι R`: the same map as a ring automorphism of a
  commutative Hecke ring.

## Main results

* `HeckeAntiInvolution.heckeLinearEquiv_single`, `HeckeAntiInvolution.heckeLinearEquiv_apply`
  and `HeckeAntiInvolution.heckeLinearEquiv_heckeLinearEquiv`: the action on basis elements and
  on coefficients, and the involution law.
* `HeckeAntiInvolution.heckeLinearEquiv_mul`: the map reverses products when `R` is
  commutative.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1 and Proposition 3.8.
-/

public section

open DoubleCoset HeckeCosetModule
open scoped HeckeCosetModule

variable {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G}

namespace HeckeAntiInvolution

/-- Inversion `g ↦ g⁻¹` as an anti-involution of the Hecke datum `(G, H)`, with `Δ` the whole
group. The involution of the Hecke ring it induces (`heckeLinearEquiv`) is
`[HgH] ↦ [Hg⁻¹H]`. -/
def inv (H : Subgroup G) : HeckeAntiInvolution (⊤ : Submonoid G) H :=
  ofAmbient (MulEquiv.inv' G).toMonoidHom (fun g ↦ inv_inv g) (fun _ hg ↦ inv_mem hg)
    (fun _ _ ↦ Submonoid.mem_top _)

/-- The inversion anti-involution acts as inversion. -/
@[simp]
theorem inv_bar (H : Subgroup G) {x : G} (hx : x ∈ (⊤ : Submonoid G)) :
    (inv H).bar x hx = x⁻¹ :=
  ofAmbient_bar _ _ _ _ x hx

variable (ι : HeckeAntiInvolution Δ H) [IsHeckeTriple Δ H H] (R : Type*)

section Semiring

variable [Semiring R]

/-- The `R`-linear involution `[HgH] ↦ [H ι(g) H]` of the Hecke ring induced by an
anti-involution `ι` of the Hecke datum. It reverses products when `R` is commutative
(`heckeLinearEquiv_mul`); for inversion (`HeckeAntiInvolution.inv`) it is the involution
`[HgH] ↦ [Hg⁻¹H]`. -/
noncomputable def heckeLinearEquiv : 𝕋 Δ H R ≃ₗ[R] 𝕋 Δ H R :=
  Finsupp.domLCongr (ι.onHeckeCoset_involutive.toPerm _)

/-- The coefficient of `D` in the image of `f` is the coefficient of `ι D` in `f`. -/
@[simp]
theorem heckeLinearEquiv_apply (f : 𝕋 Δ H R) (D : HeckeCoset Δ H H) :
    ι.heckeLinearEquiv R f D = f (ι.onHeckeCoset D) := by
  -- `𝕋 Δ H R` is a type synonym of `HeckeCoset Δ H H →₀ R`: compute at that type, then unfold
  -- `heckeLinearEquiv`
  have h (v : HeckeCoset Δ H H →₀ R) :
      Finsupp.domLCongr (R := R) (ι.onHeckeCoset_involutive.toPerm _) v D =
        v (ι.onHeckeCoset D) := by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      Function.Involutive.toPerm_symm, Function.Involutive.coe_toPerm]
  rw [heckeLinearEquiv]
  exact h f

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

/-- When the Hecke ring is commutative, the anti-involution is an involutive ring automorphism of
it (its own inverse, by `heckeLinearEquiv_heckeLinearEquiv`). -/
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
