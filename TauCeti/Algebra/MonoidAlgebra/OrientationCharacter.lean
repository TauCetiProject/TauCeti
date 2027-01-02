/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Order.Units
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
public import TauCeti.Algebra.MonoidAlgebra.Star
public import TauCeti.Algebra.MonoidAlgebra.Units
import TauCeti.Algebra.Ring.Int.Units.MonoidHom

/-!
# The twisted group ring of a group with an orientation character

An **orientation character** of a group `π` is a homomorphism `w : π →* ℤˣ`. The integral group
ring `ℤ[π]` then carries the `w`-twisted involution

  `∑ n_g g ↦ ∑ n_g w(g) g⁻¹`,

the composite of the usual involution `g ↦ g⁻¹` of a group algebra with the twist by `w`. This is
the ring with involution of surgery theory: for a manifold, `π` is its fundamental group and `w` is
its first Stiefel–Whitney class. The type synonym `TauCeti.TwistedGroupRing π w` of `ℤ[π]` carries
it as a `StarRing` structure, so that different characters give different involutions on different
types.

A homomorphism `α : π →* π'` with `w' ∘ α = w` induces a homomorphism of rings with involution.

## Main definitions

* `TauCeti.TwistedGroupRing`: the ring `ℤ[π]` with the `w`-twisted involution.
* `TauCeti.TwistedGroupRing.toMonoidAlgebra`: its identification with `ℤ[π]` as a ring.
* `TauCeti.TwistedGroupRing.trivialUnit`: the units `±g`.
* `TauCeti.TwistedGroupRing.map`: functoriality in `(π, w)`.

## Main results

* `MonoidAlgebra.star_charTwist`: the involution of a group algebra commutes with the twist by a
  character `χ` with `(χ g⁻¹)⋆ = χ g`.
* `TauCeti.TwistedGroupRing.star_toMonoidAlgebra_symm`: formula on arbitrary group-ring elements.
* `TauCeti.TwistedGroupRing.star_toMonoidAlgebra_symm_single`: `(n g)⋆ = w(g) n g⁻¹`.
* `TauCeti.TwistedGroupRing.star_trivialUnit`: the involution sends `±g` to `±w(g) g⁻¹`.

## References

* A. Ranicki, *Algebraic L-theory and topological manifolds*, Cambridge Tracts in Mathematics 102
  (1992), Example 1.4.
* C. T. C. Wall, *Surgery on compact manifolds*, second edition (1999), §5.

## Provenance

`TauCeti.TwistedGroupRing` and `TauCeti.TwistedGroupRing.toMonoidAlgebra` correspond to
`Novikov.Wall.OrientedGroupRing` and `Novikov.Wall.OrientedGroupRing.toGroupRing` in
`novikov-conjecture` (https://github.com/FireflySentinel/novikov-conjecture, Apache 2.0), file
`Novikov/WallSurgery/LGroup/Basic.lean`: the group ring `ℤ[π]` with the involution
`g ↦ w(g) g⁻¹`, as a `StarRing` on a type synonym.
-/

public section

noncomputable section

open MonoidAlgebra

namespace MonoidAlgebra

/-- The involution of a group algebra commutes with the twist by a character `χ` whose values
satisfy `(χ g⁻¹)⋆ = χ g`, such as a sign character. -/
theorem star_charTwist {k G : Type*} [CommSemiring k] [StarRing k] [Group G] (χ : G →* kˣ)
    (hχ : ∀ g, star (χ g⁻¹ : k) = χ g) (x : MonoidAlgebra k G) :
    star (charTwist χ x) = charTwist χ (star x) := by
  ext g
  rw [coeff_star, coeff_charTwist, coeff_charTwist, coeff_star, star_mul', hχ]

end MonoidAlgebra

namespace TauCeti

universe u

variable {π π' π'' : Type*} [Group π] [Group π'] [Group π''] {w : π →* ℤˣ} {w' : π' →* ℤˣ}
  {w'' : π'' →* ℤˣ}

/-- The integral group ring `ℤ[π]`, regarded as a ring with the involution twisted by the
orientation character `w`. -/
def TwistedGroupRing (π : Type u) [Group π] (_w : π →* ℤˣ) : Type u :=
  MonoidAlgebra ℤ π
deriving Ring

namespace TwistedGroupRing

variable (w) in
/-- The identification of the twisted group ring with the group ring `ℤ[π]`, as rings. -/
def toMonoidAlgebra : TwistedGroupRing π w ≃+* MonoidAlgebra ℤ π :=
  RingEquiv.refl (MonoidAlgebra ℤ π)

private theorem star_coe_orientation_inv (g : π) : star (w g⁻¹ : ℤ) = w g := by
  simp [Int.units_inv_eq_self]

/-- The `w`-twisted involution `∑ n_g g ↦ ∑ n_g w(g) g⁻¹` makes `ℤ[π]` a ring with involution. -/
instance instStarRing : StarRing (TwistedGroupRing π w) where
  star x := (toMonoidAlgebra w).symm (charTwist w (star (toMonoidAlgebra w x)))
  star_involutive x := by
    simp only [RingEquiv.apply_symm_apply, star_charTwist w star_coe_orientation_inv, star_star,
      charTwist_charTwist, MonoidHom.intUnits_mul_self, charTwist_one, AlgEquiv.coe_refl, id_eq,
      RingEquiv.symm_apply_apply]
  star_mul x y := by simp only [map_mul, star_mul]
  star_add x y := by simp only [map_add, star_add]

/-- In the group ring, the twisted involution is the usual involution followed by the twist by
`w`. -/
@[simp]
theorem toMonoidAlgebra_star (x : TwistedGroupRing π w) :
    toMonoidAlgebra w (star x) = charTwist w (star (toMonoidAlgebra w x)) :=
  (toMonoidAlgebra w).apply_symm_apply _

/-- Transporting a group-ring element to the twisted ring changes its involution by `w`. -/
@[simp]
theorem star_toMonoidAlgebra_symm (y : MonoidAlgebra ℤ π) :
    star ((toMonoidAlgebra w).symm y) = (toMonoidAlgebra w).symm (charTwist w (star y)) :=
  (toMonoidAlgebra w).injective (by
    rw [toMonoidAlgebra_star, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply])

/-- The twisted involution sends `n g` to `w(g) n g⁻¹`. -/
theorem star_toMonoidAlgebra_symm_single (g : π) (n : ℤ) :
    star ((toMonoidAlgebra w).symm (single g n)) =
      (toMonoidAlgebra w).symm (single g⁻¹ ((w g : ℤ) * n)) := by
  rw [star_toMonoidAlgebra_symm]
  simp [Int.units_inv_eq_self]

/-! ### The units `±g` -/

variable (w) in
/-- The unit `ε g` of the twisted group ring, for a sign `ε` and `g : π`. -/
def trivialUnit : ℤˣ × π →* (TwistedGroupRing π w)ˣ :=
  (Units.map ((toMonoidAlgebra w).symm : MonoidAlgebra ℤ π →* TwistedGroupRing π w)).comp
    (unitsSingle.comp ((MonoidHom.id ℤˣ).prodMap (toUnits : π ≃* πˣ).toMonoidHom))

@[simp]
theorem val_trivialUnit (p : ℤˣ × π) :
    (trivialUnit w p : TwistedGroupRing π w) =
      (toMonoidAlgebra w).symm (single p.2 (p.1 : ℤ)) := by
  simp [trivialUnit]

@[simp]
theorem unitsMap_toMonoidAlgebra_trivialUnit (p : ℤˣ × π) :
    Units.map ((toMonoidAlgebra w : TwistedGroupRing π w →+* MonoidAlgebra ℤ π) :
      TwistedGroupRing π w →* MonoidAlgebra ℤ π)
        (trivialUnit w p) = unitsSingle (p.1, toUnits p.2) :=
  Units.ext (by simp)

/-- The twisted involution sends the unit `ε g` to the unit `w(g) ε g⁻¹`. -/
@[simp]
theorem star_trivialUnit (p : ℤˣ × π) :
    star (trivialUnit w p) = trivialUnit w (w p.2 * p.1, p.2⁻¹) :=
  Units.ext (by simp)

/-! ### Functoriality -/

/-- The homomorphism of rings with involution `ℤ[π] → ℤ[π']` induced by a group homomorphism `α`
compatible with the orientation characters. -/
def map (α : π →* π') (hα : w'.comp α = w) :
    TwistedGroupRing π w →⋆ₐ[ℤ] TwistedGroupRing π' w' where
  toAlgHom := (((toMonoidAlgebra w').symm.toRingHom.comp (mapDomainRingHom ℤ α)).comp
    (toMonoidAlgebra w).toRingHom).toIntAlgHom
  map_star' x := by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.toFun_eq_coe, RingHom.coe_coe,
      RingHom.toIntAlgHom_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
    obtain ⟨y, rfl⟩ := (toMonoidAlgebra w).symm.surjective x
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, star_add, ha, hb]
    | single g n =>
      have hg : w' (α g) = w g := DFunLike.congr_fun hα g
      simp [hg]

/-- In the group rings, the induced homomorphism applies `α` to the group elements. -/
@[simp]
theorem toMonoidAlgebra_map (α : π →* π') (hα : w'.comp α = w) (x : TwistedGroupRing π w) :
    toMonoidAlgebra w' (map α hα x) = mapDomainRingHom ℤ α (toMonoidAlgebra w x) := by
  have h : map α hα x =
      (toMonoidAlgebra w').symm (mapDomainRingHom ℤ α (toMonoidAlgebra w x)) :=
    (rfl)
  rw [h, RingEquiv.apply_symm_apply]

@[simp]
theorem map_toMonoidAlgebra_symm (α : π →* π') (hα : w'.comp α = w)
    (y : MonoidAlgebra ℤ π) :
    map α hα ((toMonoidAlgebra w).symm y) =
      (toMonoidAlgebra w').symm (mapDomainRingHom ℤ α y) := by
  apply (toMonoidAlgebra w').injective
  rw [toMonoidAlgebra_map, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- The induced homomorphism sends the unit `ε g` to the unit `ε α(g)`. -/
@[simp]
theorem map_trivialUnit (α : π →* π') (hα : w'.comp α = w) (p : ℤˣ × π) :
    Units.map ((map α hα : TwistedGroupRing π w →+* TwistedGroupRing π' w') :
      TwistedGroupRing π w →* TwistedGroupRing π' w') (trivialUnit w p) =
      trivialUnit w' (p.1, α p.2) := by
  refine Units.ext ((toMonoidAlgebra w').injective ?_)
  simp

@[simp]
theorem map_id : map (MonoidHom.id π) (MonoidHom.comp_id w) = StarAlgHom.id ℤ _ := by
  refine StarAlgHom.ext fun x ↦ (toMonoidAlgebra w).injective ?_
  simp

/-- The twisted group ring is functorial. -/
theorem map_comp (β : π' →* π'') (hβ : w''.comp β = w') (α : π →* π') (hα : w'.comp α = w) :
    map (β.comp α) (by rw [← MonoidHom.comp_assoc, hβ, hα]) = (map β hβ).comp (map α hα) := by
  refine StarAlgHom.ext fun x ↦ (toMonoidAlgebra w'').injective ?_
  simp [mapDomainRingHom_comp]

end TwistedGroupRing

end TauCeti
