/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Realization

import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Homomorphisms out of the Kac--Moody algebra of a Cartan datum

Let `D` be a Cartan datum whose coweight lattice `Y` has a finite `ℤ`-basis `b`. Its rational
realization `D.realization b` has the Cartan space `ℚ^κ`, in which `Y` is the lattice of integral
vectors. A homomorphism from the Lie algebra which this realization presents to a Lie algebra `L`
over `ℚ` is given by an additive map `θ : Y → L` and elements `Eᵢ`, `Fᵢ` of `L`, where the relations
have to be checked on `Y` only: the values of `θ` commute, `Eᵢ` and `Fᵢ` have weights `αᵢ` and `-αᵢ`
for `θ`, and `θ hᵢ`, `Eᵢ`, `Fᵢ` satisfy Serre's relations.

## Main definitions

* `Module.Basis.ratExtend`: the `ℚ`-linear extension `ℚ^κ → V` of an additive map on `Y`.
* `TauCeti.CartanDatum.coweightElement`: the Cartan element of a coweight in the presented algebra.

## Main results

* `TauCeti.CartanDatum.satisfiesRelations_ratExtend`: the criterion above.
* `TauCeti.CartanDatum.presented_hom_ext`: a homomorphism is determined by its values on the Cartan
  elements of the coweights and on the raising and lowering generators.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§1.1--1.3.
-/

public section

open Module TauCeti

namespace Module.Basis

variable {κ Y V : Type*} [Finite κ] [AddCommGroup Y] [AddCommGroup V] [Module ℚ V]
  (b : Basis κ ℤ Y)

/-- The `ℚ`-linear extension to `ℚ^κ` of an additive map on a lattice with basis `b`, where the
lattice is embedded in `ℚ^κ` by its coordinates. -/
noncomputable def ratExtend (θ : Y →+ V) : (κ → ℚ) →ₗ[ℚ] V :=
  (Pi.basisFun ℚ κ).constr ℚ fun k ↦ θ (b k)

theorem ratExtend_apply [Fintype κ] (θ : Y →+ V) (x : κ → ℚ) :
    b.ratExtend θ x = ∑ k, x k • θ (b k) := by
  simp [ratExtend, Basis.constr_apply_fintype]

/-- The extension takes the value `θ y` at the coordinate vector of `y`. -/
@[simp]
theorem ratExtend_repr (θ : Y →+ V) (y : Y) :
    b.ratExtend θ (fun k ↦ (b.repr y k : ℚ)) = θ y := by
  have := Fintype.ofFinite κ
  rw [ratExtend_apply, b.apply_eq_sum_repr_zsmul θ y]
  simp only [Int.cast_smul_eq_zsmul]

/-- Two linear maps on `ℚ^κ` are equal if they agree on the coordinate vectors of the lattice. -/
theorem ratLinearMap_ext {f g : (κ → ℚ) →ₗ[ℚ] V}
    (h : ∀ y, f (fun k ↦ (b.repr y k : ℚ)) = g (fun k ↦ (b.repr y k : ℚ))) : f = g := by
  classical
  refine (Pi.basisFun ℚ κ).ext fun k ↦ ?_
  have hk : (fun j ↦ (b.repr (b k) j : ℚ)) = Pi.basisFun ℚ κ k := by
    ext j
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  simpa only [hk] using h (b k)

end Module.Basis

namespace TauCeti.CartanDatum

variable {ι X Y κ : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite κ] (D : CartanDatum ι X Y)
  (b : Basis κ ℤ Y)

/-- The Cartan element of a coweight in the Lie algebra presented by the rational realization of a
Cartan datum. -/
noncomputable def coweightElement : Y →+ KacMoody.PresentedLieAlgebra (D.realization b) where
  toFun y := KacMoody.cartanElement (D.realization b) fun k ↦ (b.repr y k : ℚ)
  map_zero' := by
    rw [← map_zero (KacMoody.cartanElement (D.realization b))]
    congr 1
    ext
    simp
  map_add' y z := by
    rw [← map_add]
    congr 1
    ext
    simp

theorem coweightElement_apply (y : Y) : D.coweightElement b y =
    KacMoody.cartanElement (D.realization b) fun k ↦ (b.repr y k : ℚ) := (rfl)

@[simp]
theorem lie_coweightElement_coweightElement (y z : Y) :
    ⁅D.coweightElement b y, D.coweightElement b z⁆ = 0 :=
  KacMoody.lie_cartanElement_cartanElement ..

/-- The raising generator `eᵢ` has weight `αᵢ`. -/
@[simp]
theorem lie_coweightElement_positiveGenerator (y : Y) (i : ι) :
    ⁅D.coweightElement b y, KacMoody.positiveGenerator (D.realization b) i⁆ =
      D.pairing (D.root i) y • KacMoody.positiveGenerator (D.realization b) i := by
  rw [coweightElement_apply, KacMoody.lie_cartanElement_positiveGenerator,
    realization_root_apply_repr, Int.cast_smul_eq_zsmul]

/-- The lowering generator `fᵢ` has weight `-αᵢ`. -/
@[simp]
theorem lie_coweightElement_negativeGenerator (y : Y) (i : ι) :
    ⁅D.coweightElement b y, KacMoody.negativeGenerator (D.realization b) i⁆ =
      -(D.pairing (D.root i) y • KacMoody.negativeGenerator (D.realization b) i) := by
  rw [coweightElement_apply, KacMoody.lie_cartanElement_negativeGenerator,
    realization_root_apply_repr, Int.cast_smul_eq_zsmul]

variable {D} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/-- A homomorphism out of the Lie algebra presented by the realization of a Cartan datum is
determined by its values on the Cartan elements of the coweights and on the raising and lowering
generators. -/
theorem presented_hom_ext {f g : KacMoody.PresentedLieAlgebra (D.realization b) →ₗ⁅ℚ⁆ L}
    (hH : ∀ y, f (D.coweightElement b y) = g (D.coweightElement b y))
    (hE : ∀ i, f (KacMoody.positiveGenerator (D.realization b) i) =
      g (KacMoody.positiveGenerator (D.realization b) i))
    (hF : ∀ i, f (KacMoody.negativeGenerator (D.realization b) i) =
      g (KacMoody.negativeGenerator (D.realization b) i)) : f = g := by
  refine KacMoody.hom_ext (fun x ↦ ?_) hE hF
  exact LinearMap.congr_fun (b.ratLinearMap_ext
    (f := (f : _ →ₗ[ℚ] L) ∘ₗ KacMoody.cartanElement (D.realization b))
    (g := (g : _ →ₗ[ℚ] L) ∘ₗ KacMoody.cartanElement (D.realization b)) hH) x

variable {θ : Y →+ L} {E F : ι → L}

/-- If the values `θ y` act on `w` through a linear form on `ℚ^κ`, so does the extension of `θ`. -/
private theorem lie_ratExtend {w : L} (α : (κ → ℚ) →ₗ[ℚ] ℚ)
    (h : ∀ y, ⁅θ y, w⁆ = α (fun k ↦ (b.repr y k : ℚ)) • w) (x : κ → ℚ) :
    ⁅b.ratExtend θ x, w⁆ = α x • w := by
  have h := b.ratLinearMap_ext (f := (LieAlgebra.ad ℚ L : L →ₗ[ℚ] Module.End ℚ L).flip w ∘ₗ
    b.ratExtend θ) (g := α.smulRight w) fun y ↦ by simpa using h y
  simpa using LinearMap.congr_fun h x

/-- **Relations for the realization of a Cartan datum, checked on the coweight lattice.** Let the
values of an additive map `θ` on the coweights commute, let `Eᵢ` and `Fᵢ` have weights `αᵢ` and
`-αᵢ` for `θ`, and let `θ hᵢ`, `Eᵢ`, `Fᵢ` satisfy Serre's relations. Then the `ℚ`-linear extension
of `θ` and the `Eᵢ`, `Fᵢ` satisfy the relations of the realization. -/
theorem satisfiesRelations_ratExtend (hθ : ∀ y z, ⁅θ y, θ z⁆ = 0)
    (hS : IsSerreSystem ℚ D.cartan (fun i ↦ θ (D.coroot i)) E F)
    (hE : ∀ y i, ⁅θ y, E i⁆ = D.pairing (D.root i) y • E i)
    (hF : ∀ y i, ⁅θ y, F i⁆ = -(D.pairing (D.root i) y • F i)) :
    KacMoody.SatisfiesRelations (D.realization b) (b.ratExtend θ) E F where
  lie_cartan_cartan x z := by
    have h (y : Y) : ⁅b.ratExtend θ z, θ y⁆ = 0 := by
      simpa using lie_ratExtend b (w := θ y) 0 (fun y' ↦ by simpa using hθ y' y) z
    simpa using lie_ratExtend b (w := b.ratExtend θ z) 0
      (fun y ↦ by rw [← lie_skew, h]; simp) x
  lie_cartan_positive x j := lie_ratExtend b ((D.realization b).root j) (fun y ↦ by
    rw [hE, realization_root_apply_repr, Int.cast_smul_eq_zsmul]) x
  lie_cartan_negative x j := by
    simpa using lie_ratExtend b (-(D.realization b).root j) (fun y ↦ by
      rw [hF, LinearMap.neg_apply, realization_root_apply_repr, neg_smul,
        Int.cast_smul_eq_zsmul]) x
  lie_positive_negative_self i := by
    rw [hS.lie_E_F_self, realization_coroot, b.ratExtend_repr]
  lie_positive_negative_of_ne := hS.lie_E_F_of_ne
  serre_positive := hS.ad_pow_lie_E_E
  serre_negative := hS.ad_pow_lie_F_F

end TauCeti.CartanDatum
