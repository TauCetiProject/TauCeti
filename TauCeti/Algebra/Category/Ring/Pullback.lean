/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
public import TauCeti.RingTheory.Pullback

import TauCeti.RingTheory.FiberProduct.Basic
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Pullbacks in the category of rings

The fibre product `RingHom.pullback f g` of ring homomorphisms `f : A →+* C` and `g : B →+* C`,
the subring of pairs of `A × B` that agree in `C`, is the pullback of `f` and `g` in `RingCat`.
The rings need not be commutative. This compares the explicit fibre product, on which Milnor
squares are built, with the categorical pullback, so that limit arguments in `RingCat` apply
to it. Mathlib's `CommRingCat.pullbackConeIsLimit` is the commutative counterpart.

For commutative rings, a pullback square

```
  A  ──f──▶  B
  │          │
  g          p
  ▼          ▼
  A' ──q──▶  C
```

with `p` surjective is also a pushout square: the natural map `B ⊗_A A' → C` is an
isomorphism. Such squares are Ferrand's affine pinchings and the Milnor squares of algebraic
K-theory. For the fibre product `RingHom.pullback p q` itself this is `RingHom.isPushout_pullback`
in `TauCeti.RingTheory.FiberProduct.Basic`; here it is transported along the isomorphism of
pullback squares to an arbitrary pullback square, such as a conductor square.

## Main definitions

* `RingCat.pullbackCone f g`: the pullback cone on `RingHom.pullback f.hom g.hom`, with the two
  projections.
* `RingCat.pullbackConeIsLimit f g`: this cone is a limit cone.

## Main results

* `RingHom.isPullback_pullback`: the fibre product `B ×_C A'` with its projections is a pullback
  square in `CommRingCat`.
* `CommRingCat.isPushout_of_isPullback_of_surjective`: a pullback square of commutative rings with a
  surjective leg is a pushout square.

## References

* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France 131 (2003),
  553–585, §1.1.
* J. Milnor, *Introduction to algebraic K-theory*, Annals of Mathematics Studies 72 (1971),
  §2.
-/

public section

universe u

open CategoryTheory Limits

namespace RingCat

variable {A B C : RingCat.{u}} (f : A ⟶ C) (g : B ⟶ C)

/-- The pullback cone in `RingCat` on the fibre product `RingHom.pullback f.hom g.hom`, with the
projections `RingHom.pullbackFst` and `RingHom.pullbackSnd`.

The body is exposed because the statements of `pullbackCone_fst` and `pullbackCone_snd` compare
morphisms out of `(pullbackCone f g).pt` with morphisms out of `of (f.hom.pullback g.hom)`, and
these sources agree only after unfolding the cone. -/
@[expose]
def pullbackCone : PullbackCone f g :=
  PullbackCone.mk (ofHom (f.hom.pullbackFst g.hom)) (ofHom (f.hom.pullbackSnd g.hom))
    (hom_ext (f.hom.pullback_comm_sq g.hom))

@[simp]
theorem pullbackCone_pt : (pullbackCone f g).pt = of (f.hom.pullback g.hom) :=
  (rfl)

@[simp]
theorem pullbackCone_fst : (pullbackCone f g).fst = ofHom (f.hom.pullbackFst g.hom) :=
  (rfl)

@[simp]
theorem pullbackCone_snd : (pullbackCone f g).snd = ofHom (f.hom.pullbackSnd g.hom) :=
  (rfl)

/-- The fibre product of rings is the pullback in `RingCat`: the cone `RingCat.pullbackCone f g`
is a limit cone, with lift given by `RingHom.pullbackLift`. -/
def pullbackConeIsLimit : IsLimit (pullbackCone f g) :=
  PullbackCone.IsLimit.mk _
    (fun s ↦ ofHom (f.hom.pullbackLift g.hom s.fst.hom s.snd.hom congr(($s.condition).hom)))
    (fun _ ↦ hom_ext (RingHom.pullbackFst_comp_pullbackLift ..))
    (fun _ ↦ hom_ext (RingHom.pullbackSnd_comp_pullbackLift ..))
    (fun _ _ h₁ h₂ ↦ hom_ext (RingHom.eq_pullbackLift _ congr(($h₁).hom) congr(($h₂).hom)))

end RingCat

namespace RingHom

variable {B C A' : Type u} [CommRing B] [CommRing C] [CommRing A'] (p : B →+* C) (q : A' →+* C)

/-- The fibre product `B ×_C A'` of commutative rings, with its two projections, is a pullback
square in `CommRingCat`. -/
theorem isPullback_pullback :
    IsPullback (CommRingCat.ofHom (p.pullbackFst q)) (CommRingCat.ofHom (p.pullbackSnd q))
      (CommRingCat.ofHom p) (CommRingCat.ofHom q) :=
  .of_isLimit (CommRingCat.pullbackConeIsLimit (CommRingCat.ofHom p) (CommRingCat.ofHom q))

end RingHom

namespace CommRingCat

/-- **A pullback square of commutative rings along a surjection is a pushout square.** If
`A` is the fibre product of `B` and `A'` over `C` and `p : B ⟶ C` is surjective, then the
natural map `B ⊗_A A' → C` is an isomorphism. -/
theorem isPushout_of_isPullback_of_surjective {A B A' C : CommRingCat.{u}} {f : A ⟶ B}
    {g : A ⟶ A'} {p : B ⟶ C} {q : A' ⟶ C} (h : IsPullback f g p q)
    (hp : Function.Surjective p) :
    IsPushout f g p q :=
  have h' := RingHom.isPullback_pullback p.hom q.hom
  (RingHom.isPushout_pullback p.hom q.hom hp).of_iso (h'.isoIsPullback _ _ h) (Iso.refl _)
    (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.comp_id, h'.isoIsPullback_hom_fst])
    (by simp only [Iso.refl_hom, Category.comp_id, h'.isoIsPullback_hom_snd]) (by simp) (by simp)

end CommRingCat

namespace CategoryTheory.IsPullback

/-- Extracting the unique unit of a pullback square of commutative rings. -/
theorem existsUnique_unit {A B C D : CommRingCat.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {p : B ⟶ D} {q : C ⟶ D} (hp : IsPullback f g p q)
    (x : Bˣ) (y : Cˣ) (hxy : p x.val = q y.val) :
    ∃! r : Aˣ, f r.val = x.val ∧ g r.val = y.val := by
  let F := forget₂ CommRingCat.{u} CommMonCat ⋙ CommMonCat.units ⋙ forget CommGrpCat
  have H := F.map_isPullback hp
  -- The composite forgetful functor acts on units by applying the ring map to their values.
  obtain ⟨r, hr, hs⟩ := Types.exists_of_isPullback H x y (Units.ext hxy)
  refine ⟨r, ⟨congrArg Units.val hr, congrArg Units.val hs⟩, fun s h ↦ ?_⟩
  exact Types.ext_of_isPullback H ((Units.ext h.1).trans hr.symm) ((Units.ext h.2).trans hs.symm)

end CategoryTheory.IsPullback

section Units

variable {A B C D : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

namespace CommRingCat

/-- The map `u ↦ (f u, g u)` on units. -/
def unitsPullbackProdHom (f : A ⟶ B) (g : A ⟶ C) : Aˣ →* Bˣ × Cˣ :=
  MonoidHom.prod (Units.map f.hom.toMonoidHom) (Units.map g.hom.toMonoidHom)

/-- The quotient map `(x, y) ↦ i x / j y` on units. -/
def unitsDivHom (i : B ⟶ D) (j : C ⟶ D) : Bˣ × Cˣ →* Dˣ :=
  (Units.map i.hom.toMonoidHom).coprod (Units.map j.hom.toMonoidHom)⁻¹

@[simp]
theorem unitsPullbackProdHom_apply (f : A ⟶ B) (g : A ⟶ C) (u : Aˣ) :
    unitsPullbackProdHom f g u =
      (Units.map f.hom.toMonoidHom u, Units.map g.hom.toMonoidHom u) := (rfl)

@[simp]
theorem unitsDivHom_apply (i : B ⟶ D) (j : C ⟶ D) (p : Bˣ × Cˣ) :
    unitsDivHom i j p =
      Units.map i.hom.toMonoidHom p.1 / Units.map j.hom.toMonoidHom p.2 := by
  rw [div_eq_mul_inv]; rfl

end CommRingCat

open CommRingCat

/-- Agreement of the two composites on ring maps makes the unit quotient trivial. -/
theorem CategoryTheory.CommSq.unitsDivHom_unitsPullbackProdHom
    (h : CommSq f g i j) (u : Aˣ) :
    unitsDivHom i j (unitsPullbackProdHom f g u) = 1 := by
  simp only [unitsPullbackProdHom_apply, unitsDivHom_apply, div_eq_one]
  exact Units.ext (ConcreteCategory.congr_hom h.w u.val)

namespace CategoryTheory.IsPullback

/-- The pullback map `Aˣ → Bˣ × Cˣ` is injective. -/
theorem unitsPullbackProdHom_injective
    (h : IsPullback f g i j) :
    Function.Injective (unitsPullbackProdHom f g) := fun _ _ hu ↦
  Units.ext (Types.ext_of_isPullback ((forget CommRingCat).map_isPullback h)
    (congrArg (fun p ↦ p.1.val) hu) (congrArg (fun p ↦ p.2.val) hu))

/-- A pair of units in `B` and `C` descends to `A` if and only if they have equal images in `D`. -/
theorem mem_range_unitsPullbackProdHom_iff
    (h : IsPullback f g i j)
    (p : Bˣ × Cˣ) :
    p ∈ Set.range (unitsPullbackProdHom f g) ↔ unitsDivHom i j p = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact h.toCommSq.unitsDivHom_unitsPullbackProdHom u
  · intro hp
    rw [unitsDivHom_apply, div_eq_one] at hp
    obtain ⟨u, ⟨huX, huY⟩, -⟩ :=
      h.existsUnique_unit p.1 p.2 (congrArg Units.val hp)
    exact ⟨u, Prod.ext (Units.ext huX) (Units.ext huY)⟩

/-- The units sequence of a pullback of commutative rings is exact at the middle term. -/
theorem mulExact_unitsPullbackProdHom_unitsDivHom (h : IsPullback f g i j) :
    Function.MulExact (unitsPullbackProdHom f g) (unitsDivHom i j) :=
  fun p ↦ (h.mem_range_unitsPullbackProdHom_iff p).symm

end CategoryTheory.IsPullback

end Units
