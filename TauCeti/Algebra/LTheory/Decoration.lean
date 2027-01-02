/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.WhiteheadGroup.Involution

/-!
# Decorations of L-groups

The algebraic L-groups of a ring with involution `R` come in versions which differ in the bases
they allow. A **decoration** is a subgroup `X ⊆ K₁(R)` which contains the class of `-1` and is
closed under the involution `[A] ↦ [Aᴴ]`; the based modules of the corresponding L-group change
bases by matrices whose class lies in `X`.

The two basic decorations are `h`, all of `K₁(R)`, and, for the twisted group ring `ℤ[π]`, the
decoration `s` formed by the classes of the units `±g`. The quotient `K₁(ℤ[π]) / s` is the
Whitehead group `Wh(π)`, and the involution of `K₁(ℤ[π]) / s` corresponds to the involution
`TauCeti.WhiteheadGroup.involution` of `Wh(π)`, which depends on the orientation character.

## Main definitions

* `TauCeti.Decoration`: a decoration of a ring with involution.
* `TauCeti.Decoration.h`, `TauCeti.Decoration.s`: the two basic decorations.
* `TauCeti.Decoration.quotientInvolution`: the involution of `K₁(R) / X` for a decoration `X`.
* `TauCeti.Decoration.quotientSEquivWhiteheadGroup`: the isomorphism `K₁(ℤ[π]) / s ≃* Wh(π)`.

## Main results

* `TauCeti.Decoration.ofUnits_intUnit_mem`: the class of a sign `±1` lies in every decoration.
* `TauCeti.WhiteheadGroup.involution_quotientSEquivWhiteheadGroup`: the isomorphism
  `K₁(ℤ[π]) / s ≃* Wh(π)` intertwines the involutions.
* `TauCeti.Decoration.map_mem_carrier_s`: orientation-preserving homomorphisms preserve the
  simple decoration.
* `TauCeti.Decoration.s_eq_h_iff`: the decorations `s` and `h` agree exactly when `Wh(π)` is
  trivial. In particular they agree for the trivial group.

## References

* C. T. C. Wall, *Surgery on compact manifolds*, second edition (1999), §17D.
* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), 358–426, §6.
-/

public section

noncomputable section

open MonoidAlgebra

namespace TauCeti

open TwistedGroupRing (toMonoidAlgebra)

/-- A **decoration** of a ring with involution `R`: a subgroup of `K₁(R)` which contains the class
of `-1` and is closed under the involution. -/
@[ext]
structure Decoration (R : Type*) [Ring R] [StarRing R] where
  /-- The subgroup of `K₁(R)` of allowed changes of basis. -/
  carrier : Subgroup (AlgebraicK1 R)
  /-- The class of `-1` is allowed. -/
  ofUnits_neg_one_mem : AlgebraicK1.ofUnits R (-1) ∈ carrier
  /-- The allowed classes are closed under the involution. -/
  star_mem {x : AlgebraicK1 R} : x ∈ carrier → star x ∈ carrier

namespace Decoration

section

variable {R : Type*} [Ring R] [StarRing R] (X : Decoration R)

@[simp]
theorem star_mem_carrier_iff {x : AlgebraicK1 R} :
    star x ∈ X.carrier ↔ x ∈ X.carrier :=
  ⟨fun h ↦ star_star x ▸ X.star_mem h, X.star_mem⟩

/-- The class of a sign `ε = ±1`, as a unit of `R`, lies in every decoration. -/
@[simp]
theorem ofUnits_intUnit_mem (ε : ℤˣ) :
    AlgebraicK1.ofUnits R (Units.map (Int.castRingHom R : ℤ →* R) ε) ∈ X.carrier := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [map_one, map_one]
    exact one_mem _
  · have h : Units.map (Int.castRingHom R : ℤ →* R) (-1) = -1 := Units.ext (by simp)
    rw [h]
    exact X.ofUnits_neg_one_mem

private theorem map_carrier_starMulAut :
    X.carrier.map ((starMulAut : MulAut (AlgebraicK1 R)) : AlgebraicK1 R →* AlgebraicK1 R) =
      X.carrier := by
  ext x
  have hx : (starMulAut : MulAut (AlgebraicK1 R)).symm x = star x :=
    (MulEquiv.symm_apply_eq _).2 (by rw [starMulAut_apply, star_star])
  refine Subgroup.mem_map_equiv.trans ?_
  rw [hx]
  exact X.star_mem_carrier_iff

/-- The involution of `K₁(R) / X` induced by the involution of `K₁(R)`, for a decoration `X`. -/
def quotientInvolution : MulAut (AlgebraicK1 R ⧸ X.carrier) :=
  QuotientGroup.congr X.carrier X.carrier starMulAut X.map_carrier_starMulAut

@[simp]
theorem quotientInvolution_mk (x : AlgebraicK1 R) :
    X.quotientInvolution (QuotientGroup.mk x) = QuotientGroup.mk (star x) := by
  rw [quotientInvolution, QuotientGroup.congr_mk, starMulAut_apply]

@[simp]
theorem quotientInvolution_quotientInvolution (x : AlgebraicK1 R ⧸ X.carrier) :
    X.quotientInvolution (X.quotientInvolution x) = x := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  rw [quotientInvolution_mk, quotientInvolution_mk, star_star]

@[simp]
theorem quotientInvolution_symm : X.quotientInvolution.symm = X.quotientInvolution :=
  MulEquiv.ext fun x ↦ X.quotientInvolution.injective <| by
    rw [MulEquiv.apply_symm_apply, quotientInvolution_quotientInvolution]

end

variable (R : Type*) [Ring R] [StarRing R]

/-- The decoration `h`: every class of `K₁(R)` is allowed. -/
def h : Decoration R where
  carrier := ⊤
  ofUnits_neg_one_mem := Subgroup.mem_top _
  star_mem _ := Subgroup.mem_top _

@[simp]
theorem carrier_h : (h R).carrier = ⊤ :=
  (rfl)

variable {π : Type*} [Group π] (w : π →* ℤˣ)

private theorem mem_comap_trivialUnitsSubgroup_iff {x : AlgebraicK1 (TwistedGroupRing π w)} :
    x ∈ (trivialUnitsSubgroup π).comap (AlgebraicK1.mapEquiv (toMonoidAlgebra w)).toMonoidHom ↔
      ∃ p : ℤˣ × π,
      AlgebraicK1.ofUnits (TwistedGroupRing π w) (TwistedGroupRing.trivialUnit w p) = x := by
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, mem_trivialUnitsSubgroup_iff, Prod.exists]
  refine exists₂_congr fun ε g ↦ ?_
  rw [← AlgebraicK1.mapEquiv_toMonoidAlgebra_ofUnits_trivialUnit w (ε, g),
    (AlgebraicK1.mapEquiv (toMonoidAlgebra w)).injective.eq_iff]

/-- The decoration `s` of the twisted group ring `ℤ[π]`: the classes of the units `±g`. -/
def s : Decoration (TwistedGroupRing π w) where
  carrier := (trivialUnitsSubgroup π).comap (AlgebraicK1.mapEquiv (toMonoidAlgebra w)).toMonoidHom
  ofUnits_neg_one_mem := by
    refine (mem_comap_trivialUnitsSubgroup_iff w).2 ⟨(-1, 1), congrArg _ (Units.ext ?_)⟩
    apply (TwistedGroupRing.toMonoidAlgebra w).injective
    simp [one_def]
  star_mem hx := by
    obtain ⟨p, rfl⟩ := (mem_comap_trivialUnitsSubgroup_iff w).1 hx
    exact (mem_comap_trivialUnitsSubgroup_iff w).2 ⟨(w p.2 * p.1, p.2⁻¹), by simp⟩

/-- A class lies in the decoration `s` exactly when it is the class of a unit `±g`. -/
theorem mem_carrier_s_iff {x : AlgebraicK1 (TwistedGroupRing π w)} :
    x ∈ (s w).carrier ↔ ∃ p : ℤˣ × π,
      AlgebraicK1.ofUnits (TwistedGroupRing π w) (TwistedGroupRing.trivialUnit w p) = x :=
  mem_comap_trivialUnitsSubgroup_iff w

/-- The class of a unit `±g` lies in the decoration `s`. -/
@[simp]
theorem ofUnits_trivialUnit_mem_carrier_s (p : ℤˣ × π) :
    AlgebraicK1.ofUnits (TwistedGroupRing π w) (TwistedGroupRing.trivialUnit w p) ∈
      (s w).carrier :=
  (mem_carrier_s_iff w).2 ⟨p, rfl⟩

/-- An orientation-preserving homomorphism preserves the simple decoration. -/
theorem map_mem_carrier_s {π' : Type*} [Group π'] {w : π →* ℤˣ} {w' : π' →* ℤˣ}
    (α : π →* π') (hα : w'.comp α = w) {x : AlgebraicK1 (TwistedGroupRing π w)}
    (hx : x ∈ (s w).carrier) :
    AlgebraicK1.map (TwistedGroupRing.map α hα : _ →+* _) x ∈ (s w').carrier := by
  obtain ⟨p, rfl⟩ := (mem_carrier_s_iff w).1 hx
  rw [AlgebraicK1.map_ofUnits, TwistedGroupRing.map_trivialUnit]
  exact ofUnits_trivialUnit_mem_carrier_s _ _

private theorem map_carrier_s :
    (s w).carrier.map (AlgebraicK1.mapEquiv (toMonoidAlgebra w) :
      AlgebraicK1 (TwistedGroupRing π w) →*
      AlgebraicK1 (MonoidAlgebra ℤ π)) = trivialUnitsSubgroup π :=
  Subgroup.map_comap_eq_self_of_surjective (AlgebraicK1.mapEquiv (toMonoidAlgebra w)).surjective _

/-- **The quotient of `K₁(ℤ[π])` by the decoration `s` is the Whitehead group** `Wh(π)`. -/
def quotientSEquivWhiteheadGroup :
    AlgebraicK1 (TwistedGroupRing π w) ⧸ (s w).carrier ≃* WhiteheadGroup π :=
  QuotientGroup.congr (s w).carrier (trivialUnitsSubgroup π)
    (AlgebraicK1.mapEquiv (toMonoidAlgebra w)) (map_carrier_s w)

@[simp]
theorem quotientSEquivWhiteheadGroup_mk (x : AlgebraicK1 (TwistedGroupRing π w)) :
    quotientSEquivWhiteheadGroup w (QuotientGroup.mk x) =
      WhiteheadGroup.mk π (AlgebraicK1.map (TwistedGroupRing.toMonoidAlgebra w :
        TwistedGroupRing π w →+* MonoidAlgebra ℤ π) x) := by
  rw [quotientSEquivWhiteheadGroup, QuotientGroup.congr_mk, AlgebraicK1.mapEquiv_apply,
    WhiteheadGroup.mk_apply]

@[simp]
theorem quotientSEquivWhiteheadGroup_symm_mk (x : AlgebraicK1 (MonoidAlgebra ℤ π)) :
    (quotientSEquivWhiteheadGroup w).symm (WhiteheadGroup.mk π x) =
      QuotientGroup.mk (AlgebraicK1.map ((toMonoidAlgebra w).symm :
        MonoidAlgebra ℤ π →+* TwistedGroupRing π w) x) := by
  apply (quotientSEquivWhiteheadGroup w).injective
  rw [MulEquiv.apply_symm_apply, quotientSEquivWhiteheadGroup_mk,
    ← AlgebraicK1.mapEquiv_apply, ← AlgebraicK1.mapEquiv_apply,
    ← AlgebraicK1.mapEquiv_symm, MulEquiv.apply_symm_apply]

/-- The decorations `s` and `h` of `ℤ[π]` agree exactly when the Whitehead group of `π` is
trivial. -/
theorem s_eq_h_iff : s w = h (TwistedGroupRing π w) ↔ Subsingleton (WhiteheadGroup π) := by
  rw [Decoration.ext_iff, carrier_h, ← QuotientGroup.subsingleton_iff,
    (quotientSEquivWhiteheadGroup w).toEquiv.subsingleton_congr]

end Decoration

namespace WhiteheadGroup

variable {π : Type*} [Group π] (w : π →* ℤˣ)

/-- The isomorphism from the decorated quotient to `Wh(π)` intertwines the involutions. -/
@[simp]
theorem involution_quotientSEquivWhiteheadGroup
    (x : AlgebraicK1 (TwistedGroupRing π w) ⧸ (Decoration.s w).carrier) :
    involution w (Decoration.quotientSEquivWhiteheadGroup w x) =
      Decoration.quotientSEquivWhiteheadGroup w ((Decoration.s w).quotientInvolution x) := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  rw [Decoration.quotientSEquivWhiteheadGroup_mk, Decoration.quotientInvolution_mk,
    Decoration.quotientSEquivWhiteheadGroup_mk, involution_mk_map]

end WhiteheadGroup

end TauCeti
