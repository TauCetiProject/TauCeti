/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Stabilizer.Basic
import Mathlib.Tactic.Group

/-!
# The twisted inertia of an action

Let a group object `G` act on an object `X`, and let `φ : X ⟶ X` be an equivariant morphism. The
**twisted inertia** is the object of pairs `(g, x)` with `g • x = φ x`. For the identity of `X` it
is the inertia, the object of pairs of an element and a point that it fixes. For the conjugation
action of `G` on itself and the power map `φ x = x ^ q` it is the object of pairs `(g, x)` with
`g * x * g⁻¹ = x ^ q`, that is, of homomorphisms to `G` from the group with generators `F` and `τ`
and the relation `F * τ * F⁻¹ = τ ^ q`.

Let `x` be a global point of `X`, and let `T` be the fiber of its orbit morphism over `φ x`, the
object of elements `u` with `u • x = φ x`. The pullback of the projection `(g, y) ↦ y` along the
orbit morphism `h ↦ h • x` is the product `G ⊗ T`, with the map `(h, u) ↦ (h * u * h⁻¹, h • x)`.

## Main declarations

* `TauCeti.twistedInertia`: the twisted inertia of an endomorphism.
* `TauCeti.twistedInertia.lift`: its points are the pairs `(g, x)` with `g • x = φ x`.
* `TauCeti.twistedInertia.isoEqualizer`: the twisted inertia as an equalizer.
* `TauCeti.twistedInertia.isPullback_orbitMap`: for an equivariant endomorphism, the twisted inertia
  over an orbit is a product.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ModObj

namespace TauCeti

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (G : C) {X : C}

section Monoid

variable [MonObj G] [ModObj G X] (φ : X ⟶ X) [HasEqualizer γ[G,X] (snd G X ≫ φ)]

/-- The **twisted inertia** of an endomorphism `φ` of an object with an action of `G`: the object of
pairs `(g, x)` with `g • x = φ x`. -/
noncomputable def twistedInertia : C :=
  equalizer γ[G,X] (snd G X ≫ φ)

namespace twistedInertia

/-- The inclusion of the twisted inertia into the product. -/
noncomputable def incl : twistedInertia G φ ⟶ G ⊗ X :=
  equalizer.ι γ[G,X] (snd G X ≫ φ)

/-- The projection of the twisted inertia to the group, `(g, x) ↦ g`. -/
noncomputable def toGroup : twistedInertia G φ ⟶ G :=
  incl G φ ≫ fst G X

/-- The projection of the twisted inertia to the space, `(g, x) ↦ x`. -/
noncomputable def toSpace : twistedInertia G φ ⟶ X :=
  incl G φ ≫ snd G X

instance : Mono (incl G φ) :=
  inferInstanceAs (Mono (equalizer.ι γ[G,X] (snd G X ≫ φ)))

@[reassoc (attr := simp)]
theorem incl_fst : incl G φ ≫ fst G X = toGroup G φ :=
  (rfl)

@[reassoc (attr := simp)]
theorem incl_snd : incl G φ ≫ snd G X = toSpace G φ :=
  (rfl)

/-- On the twisted inertia the action is `(g, x) ↦ φ x`. -/
@[reassoc (attr := simp)]
theorem incl_smul : incl G φ ≫ γ[G,X] = toSpace G φ ≫ φ := by
  rw [← incl_snd, Category.assoc]
  exact equalizer.condition γ[G,X] (snd G X ≫ φ)

/-- The equation of the twisted inertia, at its universal point. -/
theorem toGroup_smul_toSpace : toGroup G φ • toSpace G φ = toSpace G φ ≫ φ := by
  rw [Hom.smul_def, ← incl_fst, ← incl_snd, ← comp_lift, lift_fst_snd, Category.comp_id, incl_smul,
    incl_snd]

/-- Morphisms to the twisted inertia are equal if their two components are equal. -/
@[ext]
theorem hom_ext {T : C} {a b : T ⟶ twistedInertia G φ} (h₁ : a ≫ toGroup G φ = b ≫ toGroup G φ)
    (h₂ : a ≫ toSpace G φ = b ≫ toSpace G φ) : a = b := by
  rw [← cancel_mono (incl G φ)]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁) (by simpa using h₂)

/-- A pair `(g, x)` of points with `g • x = φ x` is a point of the twisted inertia. -/
noncomputable def lift {T : C} (g : T ⟶ G) (x : T ⟶ X) (h : g • x = x ≫ φ) :
    T ⟶ twistedInertia G φ :=
  equalizer.lift (CartesianMonoidalCategory.lift g x) (by
    rw [lift_snd_assoc, ← h, Hom.smul_def])

@[reassoc (attr := simp)]
theorem lift_incl {T : C} (g : T ⟶ G) (x : T ⟶ X) (h : g • x = x ≫ φ) :
    lift G φ g x h ≫ incl G φ = CartesianMonoidalCategory.lift g x :=
  equalizer.lift_ι _ _

@[reassoc (attr := simp)]
theorem lift_toGroup {T : C} (g : T ⟶ G) (x : T ⟶ X) (h : g • x = x ≫ φ) :
    lift G φ g x h ≫ toGroup G φ = g := by
  rw [← incl_fst, lift_incl_assoc, lift_fst]

@[reassoc (attr := simp)]
theorem lift_toSpace {T : C} (g : T ⟶ G) (x : T ⟶ X) (h : g • x = x ≫ φ) :
    lift G φ g x h ≫ toSpace G φ = x := by
  rw [← incl_snd, lift_incl_assoc, lift_snd]

/-- The equation `g • x = φ x` for the two components of a point of the twisted inertia. -/
theorem comp_toGroup_smul {T : C} (a : T ⟶ twistedInertia G φ) :
    (a ≫ toGroup G φ) • (a ≫ toSpace G φ) = (a ≫ toSpace G φ) ≫ φ := by
  rw [← comp_smul, toGroup_smul_toSpace, Category.assoc]

/-- The twisted inertia is the equalizer of the action map and `(g, x) ↦ φ x`. -/
noncomputable def isoEqualizer : twistedInertia G φ ≅ equalizer γ[G,X] (snd G X ≫ φ) :=
  Iso.refl _

@[reassoc (attr := simp)]
theorem isoEqualizer_hom_ι :
    (isoEqualizer G φ).hom ≫ equalizer.ι γ[G,X] (snd G X ≫ φ) = incl G φ :=
  Category.id_comp _

@[reassoc (attr := simp)]
theorem isoEqualizer_inv_incl :
    (isoEqualizer G φ).inv ≫ incl G φ = equalizer.ι γ[G,X] (snd G X ≫ φ) :=
  Category.id_comp _

end twistedInertia

end Monoid

namespace twistedInertia

variable [GrpObj G] [ModObj G X] (φ : X ⟶ X) [IsModHom G φ]
  [HasEqualizer γ[G,X] (snd G X ≫ φ)] (x : 𝟙_ C ⟶ X) [HasPullback (orbitMap G x) (x ≫ φ)]

/-- The map `(h, u) ↦ (h * u * h⁻¹, h • x)` from the product of `G` with the fiber of the orbit
morphism of `x` over `φ x` to the twisted inertia. -/
noncomputable def ofOrbit : G ⊗ orbitFiber G x (x ≫ φ) ⟶ twistedInertia G φ :=
  lift G φ (fst _ _ * (snd _ _ ≫ orbitFiber.incl G x (x ≫ φ)) * (fst _ _)⁻¹)
    (fst _ _ ≫ orbitMap G x) (by
      have h := congrArg (snd G (orbitFiber G x (x ≫ φ)) ≫ ·) (orbitFiber.incl_smul G x (x ≫ φ))
      simp only [comp_smul, ← Category.assoc, toUnit_unique (snd _ _ ≫ toUnit _) (toUnit _)] at h
      rw [Category.assoc] at h
      rw [comp_orbitMap, IsModHom.map_smul, Category.assoc, ← h,
        ← SemigroupAction.mul_smul, ← SemigroupAction.mul_smul, inv_mul_cancel_right])

@[reassoc (attr := simp)]
theorem ofOrbit_toGroup : ofOrbit G φ x ≫ toGroup G φ =
    fst _ _ * (snd _ _ ≫ orbitFiber.incl G x (x ≫ φ)) * (fst _ _)⁻¹ :=
  lift_toGroup _ _ _ _ _

@[reassoc (attr := simp)]
theorem ofOrbit_toSpace : ofOrbit G φ x ≫ toSpace G φ = fst _ _ ≫ orbitMap G x :=
  lift_toSpace _ _ _ _ _

/-- **The twisted inertia over an orbit is a product.** The pullback of the projection `(g, y) ↦ y`
along the orbit morphism `h ↦ h • x` is the product of `G` with the object of elements `u` with
`u • x = φ x`. -/
theorem isPullback_orbitMap :
    IsPullback (ofOrbit G φ x) (fst G (orbitFiber G x (x ≫ φ))) (toSpace G φ) (orbitMap G x) := by
  have key {T : C} (a : T ⟶ twistedInertia G φ) (b : T ⟶ G)
      (h : a ≫ toSpace G φ = b ≫ orbitMap G x) :
      (b⁻¹ * (a ≫ toGroup G φ) * b) ≫ orbitMap G x = toUnit T ≫ x ≫ φ := by
    have ha := comp_toGroup_smul G φ a
    rw [h, comp_orbitMap, IsModHom.map_smul, Category.assoc] at ha
    rw [comp_orbitMap, SemigroupAction.mul_smul, SemigroupAction.mul_smul, ha, inv_smul_smul]
  refine ⟨⟨ofOrbit_toSpace G φ x⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ CartesianMonoidalCategory.lift s.snd
      (orbitFiber.lift G x (x ≫ φ) _ (key s.fst s.snd s.condition)))
    (fun s ↦ ?_) (fun s ↦ lift_fst _ _) fun s m h₁ h₂ ↦ ?_⟩⟩
  · refine hom_ext G φ ?_ ?_
    · rw [Category.assoc, ofOrbit_toGroup, comp_mul, comp_mul, GrpObj.comp_inv, lift_fst,
        lift_snd_assoc, orbitFiber.lift_incl]
      group
    · rw [Category.assoc, ofOrbit_toSpace, lift_fst_assoc, s.condition]
  · refine CartesianMonoidalCategory.hom_ext _ _ (by rw [h₂, lift_fst]) ?_
    rw [lift_snd]
    refine orbitFiber.hom_ext G x (x ≫ φ) ?_
    rw [orbitFiber.lift_incl, ← h₁, ← h₂, Category.assoc, Category.assoc, ofOrbit_toGroup,
      comp_mul, comp_mul, GrpObj.comp_inv]
    group

end twistedInertia

end TauCeti
