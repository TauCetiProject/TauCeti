/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.OrientationCharacter
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Star
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.WhiteheadGroup.Basic

/-!
# The involution of the Whitehead group

An orientation character `w : π →* ℤˣ` makes the integral group ring a ring with involution
`∑ n_g g ↦ ∑ n_g w(g) g⁻¹` (`TauCeti.TwistedGroupRing π w`), so the involution `[A] ↦ [Aᴴ]` of its
algebraic `K₁` is defined. In the coordinates of `ℤ[π]` it sends `x` to the twist by `w` of the
conjugate transpose of `x`. It preserves the classes of the units `±g`, and therefore induces an
involution of the Whitehead group `Wh(π)`.

## Main definitions

* `TauCeti.WhiteheadGroup.involution`: the involution of `Wh(π)` given by an orientation character.

## Main results

* `TauCeti.AlgebraicK1.map_toMonoidAlgebra_star`: the twisted involution on `K₁` in ordinary
  group-ring coordinates.
* `TauCeti.WhiteheadGroup.involution_mk`: the involution of `Wh(π)` sends the class of `x` to the
  class of the twist by `w` of the conjugate transpose of `x`.
* `TauCeti.WhiteheadGroup.map_involution`: orientation-preserving homomorphisms intertwine the
  involutions.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), 358–426, §6.
* C. T. C. Wall, *Surgery on compact manifolds*, second edition (1999), §17D.
-/

public section

noncomputable section

open MonoidAlgebra

namespace TauCeti

open TwistedGroupRing (toMonoidAlgebra)

variable {π : Type*} [Group π] (w : π →* ℤˣ)

namespace AlgebraicK1

/-- Under the identification of `ℤ[π]^w` with `ℤ[π]`, the involution of `K₁` becomes the usual
involution followed by the map induced by the twist by `w`. -/
@[simp]
theorem map_toMonoidAlgebra_star (x : AlgebraicK1 (TwistedGroupRing π w)) :
    map (TwistedGroupRing.toMonoidAlgebra w :
        TwistedGroupRing π w →+* MonoidAlgebra ℤ π) (star x) =
      map (charTwist w : MonoidAlgebra ℤ π →+* MonoidAlgebra ℤ π)
        (star (map (TwistedGroupRing.toMonoidAlgebra w :
          TwistedGroupRing π w →+* MonoidAlgebra ℤ π) x)) :=
  map_star_of_twist _ _ (fun a ↦ TwistedGroupRing.toMonoidAlgebra_star a) x

/-- The identification of `ℤ[π]^w` with `ℤ[π]` sends the class of the unit `ε g` of the twisted
group ring to the class of the unit `ε g` of the group ring. -/
theorem mapEquiv_toMonoidAlgebra_ofUnits_trivialUnit (p : ℤˣ × π) :
    mapEquiv (toMonoidAlgebra w)
        (ofUnits (TwistedGroupRing π w) (TwistedGroupRing.trivialUnit w p)) =
      ofUnits (MonoidAlgebra ℤ π) (unitsSingle (p.1, toUnits p.2)) := by
  rw [mapEquiv_apply, map_ofUnits, TwistedGroupRing.unitsMap_toMonoidAlgebra_trivialUnit]

end AlgebraicK1

namespace WhiteheadGroup

/-- The involution of `K₁(ℤ[π])` transported from that of `K₁` of the twisted group ring. -/
private def twistStar : MulAut (AlgebraicK1 (MonoidAlgebra ℤ π)) :=
  (AlgebraicK1.mapEquiv (toMonoidAlgebra w)).symm.trans
    ((starMulAut : MulAut (AlgebraicK1 (TwistedGroupRing π w))).trans
      (AlgebraicK1.mapEquiv (toMonoidAlgebra w)))

private theorem twistStar_mapEquiv (x : AlgebraicK1 (TwistedGroupRing π w)) :
    twistStar w (AlgebraicK1.mapEquiv (toMonoidAlgebra w) x) =
      AlgebraicK1.mapEquiv (toMonoidAlgebra w) (star x) := by
  rw [twistStar, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.trans_apply,
    starMulAut_apply]

private theorem twistStar_twistStar (x : AlgebraicK1 (MonoidAlgebra ℤ π)) :
    twistStar w (twistStar w x) = x := by
  obtain ⟨y, rfl⟩ := (AlgebraicK1.mapEquiv (toMonoidAlgebra w)).surjective x
  rw [twistStar_mapEquiv, twistStar_mapEquiv, star_star]

private theorem twistStar_mem {x : AlgebraicK1 (MonoidAlgebra ℤ π)}
    (hx : x ∈ trivialUnitsSubgroup π) : twistStar w x ∈ trivialUnitsSubgroup π := by
  obtain ⟨ε, g, rfl⟩ := mem_trivialUnitsSubgroup_iff.1 hx
  rw [← AlgebraicK1.mapEquiv_toMonoidAlgebra_ofUnits_trivialUnit w (ε, g), twistStar_mapEquiv,
    AlgebraicK1.star_ofUnits, TwistedGroupRing.star_trivialUnit,
    AlgebraicK1.mapEquiv_toMonoidAlgebra_ofUnits_trivialUnit]
  exact ofUnits_unitsSingle_mem_trivialUnitsSubgroup _

private theorem map_trivialUnitsSubgroup_twistStar :
    (trivialUnitsSubgroup π).map
        (twistStar w : AlgebraicK1 (MonoidAlgebra ℤ π) →* AlgebraicK1 (MonoidAlgebra ℤ π)) =
      trivialUnitsSubgroup π :=
  le_antisymm (Subgroup.map_le_iff_le_comap.2 fun _ hx ↦ twistStar_mem w hx)
    fun x hx ↦ ⟨twistStar w x, twistStar_mem w hx, twistStar_twistStar w x⟩

/-- **The involution of the Whitehead group** given by an orientation character `w`: it sends the
class of an invertible matrix `A` over `ℤ[π]` to the class of its `w`-twisted conjugate
transpose. -/
def involution : MulAut (WhiteheadGroup π) :=
  QuotientGroup.congr (trivialUnitsSubgroup π) (trivialUnitsSubgroup π) (twistStar w)
    (map_trivialUnitsSubgroup_twistStar w)

private theorem involution_mk_twistStar (x : AlgebraicK1 (MonoidAlgebra ℤ π)) :
    involution w (mk π x) = mk π (twistStar w x) := by
  rw [mk_apply, mk_apply, involution, QuotientGroup.congr_mk]

/-- The involution of `Wh(π)` is induced by the involution of `K₁` of the twisted group ring. -/
theorem involution_mk_map (x : AlgebraicK1 (TwistedGroupRing π w)) :
    involution w (mk π (AlgebraicK1.map (TwistedGroupRing.toMonoidAlgebra w :
        TwistedGroupRing π w →+* MonoidAlgebra ℤ π) x)) =
      mk π (AlgebraicK1.map (TwistedGroupRing.toMonoidAlgebra w :
        TwistedGroupRing π w →+* MonoidAlgebra ℤ π) (star x)) := by
  rw [← AlgebraicK1.mapEquiv_apply, ← AlgebraicK1.mapEquiv_apply, involution_mk_twistStar,
    twistStar_mapEquiv]

/-- The involution of `Wh(π)` sends the class of `x ∈ K₁(ℤ[π])` to the class of the twist by `w`
of the conjugate transpose of `x`. -/
@[simp]
theorem involution_mk (x : AlgebraicK1 (MonoidAlgebra ℤ π)) :
    involution w (mk π x) =
      mk π (AlgebraicK1.map (charTwist w : MonoidAlgebra ℤ π →+* MonoidAlgebra ℤ π) (star x)) := by
  obtain ⟨y, rfl⟩ := (AlgebraicK1.mapEquiv (toMonoidAlgebra w)).surjective x
  rw [AlgebraicK1.mapEquiv_apply, involution_mk_map, AlgebraicK1.map_toMonoidAlgebra_star]

/-- Orientation-preserving homomorphisms intertwine the Whitehead involutions. -/
theorem map_involution {π' : Type*} [Group π'] {w : π →* ℤˣ} {w' : π' →* ℤˣ}
    (α : π →* π') (hα : w'.comp α = w) (x : WhiteheadGroup π) :
    map α (involution w x) = involution w' (map α x) := by
  obtain ⟨y, rfl⟩ := mk_surjective x
  obtain ⟨z, rfl⟩ := (AlgebraicK1.mapEquiv (toMonoidAlgebra w)).surjective y
  have h (t : AlgebraicK1 (TwistedGroupRing π w)) :
      map α (mk π (AlgebraicK1.map (toMonoidAlgebra w : _ →+* _) t)) =
        mk π' (AlgebraicK1.map (toMonoidAlgebra w' : _ →+* _)
          (AlgebraicK1.map (TwistedGroupRing.map α hα :
            TwistedGroupRing π w →+* TwistedGroupRing π' w') t)) := by
    rw [map_mk, AlgebraicK1.map_map, AlgebraicK1.map_map]
    exact congrArg (fun f ↦ mk π' (AlgebraicK1.map f t))
      (RingHom.ext fun a ↦ (TwistedGroupRing.toMonoidAlgebra_map α hα a).symm)
  rw [AlgebraicK1.mapEquiv_apply, involution_mk_map, h, h, involution_mk_map,
    AlgebraicK1.star_map (TwistedGroupRing.map α hα)]

@[simp]
theorem involution_involution (x : WhiteheadGroup π) : involution w (involution w x) = x := by
  obtain ⟨y, rfl⟩ := mk_surjective x
  rw [involution_mk_twistStar, involution_mk_twistStar, twistStar_twistStar]

@[simp]
theorem involution_symm : (involution w).symm = involution w :=
  MulEquiv.ext fun x ↦ (involution w).injective <| by
    rw [MulEquiv.apply_symm_apply, involution_involution]

end WhiteheadGroup

end TauCeti
