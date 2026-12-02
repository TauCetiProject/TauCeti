/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.NumberTheory.LocalField.Norm.Limit
public import TauCeti.NumberTheory.LocalField.UnitFiltration.GaloisAction
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.Padics.Module

/-!
# The Galois action on norm-compatible principal units

Let `L/F` be an extension of nonarchimedean local fields of residue characteristic `p`. Every
automorphism `σ` of `L` over `F` preserves the valuation, hence the group `U¹(L)` of principal
units, and its restriction is continuous. Written additively it is therefore a continuous
`ℤ_[p]`-linear map, and these maps form a continuous representation
`TauCeti.principalUnitGaloisRep F L p` of `L ≃ₐ[F] L` on `U¹(L)`.

The field norm `N_{M/L}` intertwines these actions: if `τ` is an automorphism of `M` over `F`
restricting to `σ` on `L`, then `N_{M/L}(τ y) = σ (N_{M/L} y)`
(`TauCeti.principalUnitNormLinear_principalUnitGaloisRep_apply`). Consequently, for a tower
`K 0 → K 1 → ⋯` of local fields over `F` and a compatible family of homomorphisms
`ρ n : G →* (K n ≃ₐ[F] K n)`, for instance the restrictions of the Galois group of the union of
the tower, the group `G` acts coordinatewise on the module of norm-compatible principal-unit
families (`TauCeti.PrincipalUnitNormLimit.galoisRep`). Each element acts by a continuous
`ℤ_[p]`-linear map, and when every `ρ n` is locally constant (each finite level factors through
an open subgroup) the action map `G × lim U¹(K n) → lim U¹(K n)` is jointly continuous
(`TauCeti.PrincipalUnitNormLimit.continuous_galoisRep`). This is the Galois action that
Iwasawa theory extends to the completed group algebra of `G` and decomposes along the characters
of the tame part of `G`.

## Main definitions

* `TauCeti.principalUnitGaloisRep F L p`: the continuous `ℤ_[p]`-representation of
  `L ≃ₐ[F] L` on the additive group of principal units of `L`.
* `TauCeti.PrincipalUnitNormLimit.galoisRep K p ρ hρ`: the induced continuous representation of
  `G` on the norm-compatible principal-unit families of the tower `K`.

## Main results

* `TauCeti.principalUnitNormLinear_principalUnitGaloisRep_apply`: the norm is equivariant for
  compatible automorphisms.
* `TauCeti.PrincipalUnitNormLimit.val_galoisRep_apply`: the action is computed coordinatewise.
* `TauCeti.PrincipalUnitNormLimit.continuous_galoisRep`: joint continuity of the action.

## References

* A. A. Burungale, S. Kobayashi and K. Ota, *Rubin's conjecture on local units in the
  anticyclotomic tower at inert primes*, Annals of Mathematics 194 (2021), §2.
* J.-P. Serre, *Local Fields*, Chapter II, §2 and Chapter V, §2.
-/

public section

noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace TauCeti

section Field

variable (F L : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]

variable {F L} in
/-- An automorphism of `L` over `F` restricted to the principal units, as a continuous monoid
endomorphism. -/
private def principalUnitAut (σ : L ≃ₐ[F] L) : unitFiltration L 1 →ₜ* unitFiltration L 1 :=
  have := finite_of_valuativeExtension F L
  { toMonoidHom := ((Units.map (σ : L →* L)).comp (unitFiltration L 1).subtype).codRestrict
      (unitFiltration L 1) fun x ↦ (AlgEquiv.unitsMap_mem_unitFiltration_iff σ).2 x.property
    continuous_toFun := ((Continuous.units_map _ σ.continuous_of_valuativeExtension).comp
      continuous_subtypeVal).subtype_mk _ }

variable {F L} in
private theorem coe_principalUnitAut_apply (σ : L ≃ₐ[F] L) (x : unitFiltration L 1) :
    (principalUnitAut σ x : Lˣ) = Units.map (σ : L →* L) x :=
  (rfl)

variable (p : ℕ) [Fact p.Prime] [CharP 𝓀[L] p]

/-- The Galois action on principal units. An automorphism `σ` of `L` over `F` acts on the
additive group of principal units of `L` by the continuous `ℤ_[p]`-linear map `x ↦ σ x`. -/
def principalUnitGaloisRep :
    ContRepresentation ℤ_[p] (L ≃ₐ[F] L) (Additive (unitFiltration L 1)) :=
  .ofMonoidHom
    { toFun σ := (principalUnitAut σ).toMonoidHom.toAdditive.toPadicIntLinearMap p
        (principalUnitAut σ).continuous
      map_one' := ContinuousLinearMap.ext fun x ↦ Additive.toMul.injective <| Subtype.ext <|
        Units.ext <| by simp [coe_principalUnitAut_apply]
      map_mul' σ τ := ContinuousLinearMap.ext fun x ↦ Additive.toMul.injective <| Subtype.ext <|
        Units.ext <| by simp [coe_principalUnitAut_apply] }

variable {F L p}

/-- In multiplicative notation, the Galois action on a principal unit is `Units.map σ`. -/
@[simp]
theorem coe_toMul_principalUnitGaloisRep_apply (σ : L ≃ₐ[F] L)
    (x : Additive (unitFiltration L 1)) :
    ((principalUnitGaloisRep F L p σ x).toMul : Lˣ) = Units.map (σ : L →* L) x.toMul := by
  simp [principalUnitGaloisRep, ← ContRepresentation.toMonoidHom_apply,
    coe_principalUnitAut_apply]

/-- The value in `L` of the Galois action on a principal unit is obtained by applying the
automorphism. -/
theorem val_coe_toMul_principalUnitGaloisRep_apply (σ : L ≃ₐ[F] L)
    (x : Additive (unitFiltration L 1)) :
    (((principalUnitGaloisRep F L p σ x).toMul : Lˣ) : L) = σ ((x.toMul : Lˣ) : L) := by
  simp

/-- The Galois action on principal units is the restriction of the action of `L ≃ₐ[F] L` on the
unit filtration, written additively. -/
theorem toMul_principalUnitGaloisRep_apply [Module.Finite F L] (σ : L ≃ₐ[F] L)
    (x : Additive (unitFiltration L 1)) :
    (principalUnitGaloisRep F L p σ x).toMul = σ • x.toMul :=
  Subtype.ext (by simp [AlgEquiv.smul_units_def])

section Norm

variable {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra L M] [ValuativeExtension L M]
  [Algebra F M] [ValuativeExtension F M] [CharP 𝓀[M] p]

/-- **The norm is Galois equivariant.** If `τ` is an automorphism of `M` over `F` that restricts
to `σ` on `L`, then the norm of `τ y` from `M` to `L` is `σ` applied to the norm of `y`. -/
theorem principalUnitNormLinear_principalUnitGaloisRep_apply (σ : L ≃ₐ[F] L) (τ : M ≃ₐ[F] M)
    (h : ∀ x, τ (algebraMap L M x) = algebraMap L M (σ x)) (y : Additive (unitFiltration M 1)) :
    principalUnitNormLinear L M p (principalUnitGaloisRep F M p τ y) =
      principalUnitGaloisRep F L p σ (principalUnitNormLinear L M p y) := by
  apply Additive.toMul.injective
  ext
  have hστ : (algebraMap L M).comp (σ : L ≃+* L) = (τ : M ≃+* M).toRingHom.comp (algebraMap L M) :=
    RingHom.ext fun x ↦ (h x).symm
  simp only [toMul_principalUnitNormLinear_apply, coe_principalUnitNorm_apply,
    Algebra.coe_normUnits, val_coe_toMul_principalUnitGaloisRep_apply]
  rw [Algebra.norm_eq_of_equiv_equiv (σ : L ≃+* L) (τ : M ≃+* M) hστ ((y.toMul : Mˣ) : M)]
  simp

/-- The norm intertwines the Galois actions of compatible automorphisms, as an identity of
continuous linear maps. -/
theorem principalUnitNormLinear_comp_principalUnitGaloisRep (σ : L ≃ₐ[F] L) (τ : M ≃ₐ[F] M)
    (h : ∀ x, τ (algebraMap L M x) = algebraMap L M (σ x)) :
    (principalUnitNormLinear L M p).comp (principalUnitGaloisRep F M p τ) =
      (principalUnitGaloisRep F L p σ).comp (principalUnitNormLinear L M p) :=
  ContinuousLinearMap.ext (principalUnitNormLinear_principalUnitGaloisRep_apply σ τ h)

end Norm

end Field

section Limit

variable (K : ℕ → Type*) [∀ n, Field (K n)] [∀ n, ValuativeRel (K n)]
  [∀ n, TopologicalSpace (K n)] [∀ n, IsNonarchimedeanLocalField (K n)]
  [∀ n, Algebra (K n) (K (n + 1))] [∀ n, ValuativeExtension (K n) (K (n + 1))]
  (p : ℕ) [Fact p.Prime] [∀ n, CharP 𝓀[K n] p]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [∀ n, Algebra F (K n)] [∀ n, ValuativeExtension F (K n)]
  {G : Type*} [Monoid G] (ρ : ∀ n, G →* (K n ≃ₐ[F] K n))
  (hρ : ∀ n g x, ρ (n + 1) g (algebraMap (K n) (K (n + 1)) x) =
    algebraMap (K n) (K (n + 1)) (ρ n g x))

namespace PrincipalUnitNormLimit

/-- **The Galois action on norm-compatible principal units.** For a compatible family of
homomorphisms `ρ n : G →* (K n ≃ₐ[F] K n)`, the element `g` acts on a norm-compatible family
`(u n)` coordinatewise, by `ρ n g` at level `n`. Each element acts by a continuous
`ℤ_[p]`-linear map. -/
def galoisRep : ContRepresentation ℤ_[p] G (principalUnitNormLimit K p) :=
  .ofMonoidHom
    { toFun g := lift K p (fun n ↦ (principalUnitGaloisRep F (K n) p (ρ n g)).comp (proj K p n))
        fun n ↦ by
          rw [← ContinuousLinearMap.comp_assoc,
            principalUnitNormLinear_comp_principalUnitGaloisRep (ρ n g) (ρ (n + 1) g) (hρ n g),
            ContinuousLinearMap.comp_assoc]
          congr 1
          exact ContinuousLinearMap.ext (principalUnitNormLinear_proj_succ K p n)
      map_one' := by
        ext u n
        simp
      map_mul' g h := by
        ext u n
        simp }

/-- **The Galois action is coordinatewise.** The level-`n` coordinate of `g • u` is `ρ n g`
applied to the level-`n` coordinate of `u`. -/
@[simp]
theorem val_galoisRep_apply (g : G) (u : principalUnitNormLimit K p) (n : ℕ) :
    (galoisRep K p ρ hρ g u).val n = principalUnitGaloisRep F (K n) p (ρ n g) (u.val n) := by
  simp [galoisRep, ← ContRepresentation.toMonoidHom_apply]

/-- The level-`n` projection of `g • u` is `ρ n g` applied to the level-`n` projection of `u`. -/
theorem proj_galoisRep_apply (g : G) (u : principalUnitNormLimit K p) (n : ℕ) :
    proj K p n (galoisRep K p ρ hρ g u) =
      principalUnitGaloisRep F (K n) p (ρ n g) (proj K p n u) := by
  simp

/-- The level projections intertwine the Galois action on the norm limit with the Galois action
on the principal units of each level. -/
theorem proj_comp_galoisRep (g : G) (n : ℕ) :
    (proj K p n).comp (galoisRep K p ρ hρ g) =
      (principalUnitGaloisRep F (K n) p (ρ n g)).comp (proj K p n) :=
  ContinuousLinearMap.ext fun u ↦ proj_galoisRep_apply K p ρ hρ g u n

/-- **The Galois action is jointly continuous.** If each `ρ n` is locally constant, as is the
restriction of a profinite Galois group to a finite level, then the action map
`G × lim U¹(K n) → lim U¹(K n)` is continuous. -/
theorem continuous_galoisRep [TopologicalSpace G] (hc : ∀ n, IsLocallyConstant (ρ n)) :
    Continuous fun x : G × principalUnitNormLimit K p ↦ galoisRep K p ρ hρ x.1 x.2 := by
  rw [continuous_iff]
  intro n
  simp only [proj_galoisRep_apply]
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  -- Near `x`, the automorphism `ρ n y.1` is constant, so the coordinate is a fixed continuous
  -- linear map applied to the projection of `y.2`.
  have hx : {y : G × principalUnitNormLimit K p | ρ n y.1 = ρ n x.1} ∈ nhds x :=
    (((hc n).isOpen_fiber (ρ n x.1)).preimage continuous_fst).mem_nhds rfl
  refine ContinuousAt.congr
    (f := fun y ↦ principalUnitGaloisRep F (K n) p (ρ n x.1) (proj K p n y.2)) ?_
    (Filter.eventuallyEq_of_mem hx fun y hy ↦ ?_)
  · exact ((principalUnitGaloisRep F (K n) p (ρ n x.1)).continuous.comp
      ((proj K p n).continuous.comp continuous_snd)).continuousAt
  · rw [Set.mem_ofPred_eq] at hy
    rw [hy]

end PrincipalUnitNormLimit

end Limit

end TauCeti
