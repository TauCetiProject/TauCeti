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

Let a group object `G` act on an object `X`, and let `φ : X ⟶ X` be an endomorphism. The
**twisted inertia** is the object of pairs `(g, x)` with `g • x = φ x`. For the identity of `X` it
is the inertia, the object of pairs of an element and a point that it fixes. For the conjugation
action of `G` on itself and the power map `φ x = x ^ q` it is the object of pairs `(g, x)` with
`g * x * g⁻¹ = x ^ q`, that is, of homomorphisms to `G` from the group with generators `F` and `τ`
and the relation `F * τ * F⁻¹ = τ ^ q`.

Let `x` be a global point of `X`. The pullback of the projection `(g, y) ↦ y` along the orbit
morphism `h ↦ h • x` is the object of pairs `(u, h)` with `u • x = φ (h • x)`, by the map
`(u, h) ↦ (u * h⁻¹, h • x)`. If `φ` is equivariant, then it is also a product: let `T` be the fiber
of the orbit morphism over `φ x`, the object of elements `u` with `u • x = φ x`. Then the pullback
is `G ⊗ T`, with the map `(h, u) ↦ (h * u * h⁻¹, h • x)`.

## Main declarations

* `TauCeti.twistedInertia`: the twisted inertia of an endomorphism.
* `TauCeti.twistedInertia.lift`: its points are the pairs `(g, x)` with `g • x = φ x`.
* `TauCeti.twistedInertia.isoEqualizer`: the twisted inertia as an equalizer.
* `TauCeti.twistedInertia.isPullback_ofOrbitPair`: the twisted inertia after pullback along the
  orbit morphism, for an arbitrary endomorphism.
* `TauCeti.twistedInertia.isPullback_orbitMap`: for an equivariant endomorphism, the twisted inertia
  becomes a product after pullback along the orbit morphism.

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
@[simp]
theorem toGroup_smul_toSpace : toGroup G φ • toSpace G φ = toSpace G φ ≫ φ := by
  rw [Hom.smul_def, ← incl_fst, ← incl_snd, lift_comp_fst_snd, incl_smul, incl_snd]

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
@[simp]
theorem comp_toGroup_smul {T : C} (a : T ⟶ twistedInertia G φ) :
    (a ≫ toGroup G φ) • (a ≫ toSpace G φ) = (a ≫ toSpace G φ) ≫ φ := by
  rw [← comp_smul, toGroup_smul_toSpace, Category.assoc]

/-- The twisted inertia is the equalizer of the action map and of `(g, x) ↦ φ x`. Importing files do
not see the definitions of `twistedInertia` and `incl`, so they use this isomorphism for properties
of equalizers. -/
noncomputable def isoEqualizer : twistedInertia G φ ≅ equalizer γ[G,X] (snd G X ≫ φ) where
  hom := equalizer.lift (incl G φ) (by rw [incl_smul, incl_snd_assoc])
  inv := lift G φ (equalizer.ι _ _ ≫ fst G X) (equalizer.ι _ _ ≫ snd G X) (by
    rw [Hom.smul_def, lift_comp_fst_snd, equalizer.condition, Category.assoc])
  hom_inv_id := by
    rw [← cancel_mono (incl G φ), Category.assoc, lift_incl, lift_comp_fst_snd, equalizer.lift_ι,
      Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (equalizer.ι γ[G,X] (snd G X ≫ φ)), Category.assoc, equalizer.lift_ι,
      lift_incl, lift_comp_fst_snd, Category.id_comp]

@[reassoc (attr := simp)]
theorem isoEqualizer_hom_ι :
    (isoEqualizer G φ).hom ≫ equalizer.ι γ[G,X] (snd G X ≫ φ) = incl G φ :=
  equalizer.lift_ι _ _

end twistedInertia

end Monoid

namespace twistedInertia

section OrbitPair

variable [GrpObj G] [ModObj G X] (φ : X ⟶ X) [HasEqualizer γ[G,X] (snd G X ≫ φ)] (x : 𝟙_ C ⟶ X)
  [HasPullback (orbitMap G x) (orbitMap G x ≫ φ)]

/-- The map `(u, h) ↦ (u * h⁻¹, h • x)` to the twisted inertia from the object of pairs `(u, h)`
with `u • x = φ (h • x)`. -/
noncomputable def ofOrbitPair :
    pullback (orbitMap G x) (orbitMap G x ≫ φ) ⟶ twistedInertia G φ :=
  lift G φ (pullback.fst _ _ * (pullback.snd _ _)⁻¹) (pullback.snd _ _ ≫ orbitMap G x) (by
    rw [Category.assoc, ← pullback.condition, comp_orbitMap, comp_orbitMap,
      ← SemigroupAction.mul_smul, inv_mul_cancel_right])

@[reassoc (attr := simp)]
theorem ofOrbitPair_toGroup :
    ofOrbitPair G φ x ≫ toGroup G φ = pullback.fst _ _ * (pullback.snd _ _)⁻¹ :=
  lift_toGroup _ _ _ _ _

@[reassoc (attr := simp)]
theorem ofOrbitPair_toSpace :
    ofOrbitPair G φ x ≫ toSpace G φ = pullback.snd _ _ ≫ orbitMap G x :=
  lift_toSpace _ _ _ _ _

/-- **The twisted inertia over an orbit.** For an arbitrary endomorphism `φ`, the pullback of the
projection `(g, y) ↦ y` along the orbit morphism `h ↦ h • x` is the object of pairs `(u, h)` with
`u • x = φ (h • x)`. The comparison sends `(g, h)` to `(g * h, h)`. -/
theorem isPullback_ofOrbitPair :
    IsPullback (ofOrbitPair G φ x) (pullback.snd (orbitMap G x) (orbitMap G x ≫ φ)) (toSpace G φ)
      (orbitMap G x) := by
  have key {T : C} (a : T ⟶ twistedInertia G φ) (b : T ⟶ G)
      (h : a ≫ toSpace G φ = b ≫ orbitMap G x) :
      (a ≫ toGroup G φ * b) ≫ orbitMap G x = b ≫ orbitMap G x ≫ φ := by
    rw [comp_orbitMap, SemigroupAction.mul_smul, ← comp_orbitMap, ← h, comp_toGroup_smul, h,
      Category.assoc]
  refine ⟨⟨ofOrbitPair_toSpace G φ x⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ pullback.lift _ _ (key s.fst s.snd s.condition))
    (fun s ↦ ?_) (fun s ↦ pullback.lift_snd _ _ _) fun s m h₁ h₂ ↦ ?_⟩⟩
  · refine hom_ext G φ ?_ ?_
    · simp only [Category.assoc, ofOrbitPair_toGroup, comp_mul, GrpObj.comp_inv,
        pullback.lift_fst, pullback.lift_snd, mul_inv_cancel_right]
    · rw [Category.assoc, ofOrbitPair_toSpace, pullback.lift_snd_assoc, s.condition]
  · refine pullback.hom_ext ?_ (by rw [h₂, pullback.lift_snd])
    rw [pullback.lift_fst, ← h₁, ← h₂]
    simp only [Category.assoc, ofOrbitPair_toGroup, comp_mul, GrpObj.comp_inv,
      inv_mul_cancel_right]

end OrbitPair

variable [GrpObj G] [ModObj G X] (φ : X ⟶ X) [IsModHom G φ]
  [HasEqualizer γ[G,X] (snd G X ≫ φ)] (x : 𝟙_ C ⟶ X) [HasPullback (orbitMap G x) (x ≫ φ)]

/-- The map `(h, u) ↦ (h * u * h⁻¹, h • x)` from the product of `G` with the fiber of the orbit
morphism of `x` over `φ x` to the twisted inertia. -/
noncomputable def ofOrbit : G ⊗ orbitFiber G x (x ≫ φ) ⟶ twistedInertia G φ :=
  lift G φ (fst _ _ * (snd _ _ ≫ orbitFiber.incl G x (x ≫ φ)) * (fst _ _)⁻¹)
    (fst _ _ ≫ orbitMap G x) (by
      have h := congrArg (snd G (orbitFiber G x (x ≫ φ)) ≫ ·) (orbitFiber.incl_smul G x (x ≫ φ))
      simp only [comp_smul, comp_toUnit_assoc] at h
      rw [comp_orbitMap, IsModHom.map_smul, Category.assoc, ← h,
        ← SemigroupAction.mul_smul, ← SemigroupAction.mul_smul, inv_mul_cancel_right])

@[reassoc (attr := simp)]
theorem ofOrbit_toGroup : ofOrbit G φ x ≫ toGroup G φ =
    fst _ _ * (snd _ _ ≫ orbitFiber.incl G x (x ≫ φ)) * (fst _ _)⁻¹ :=
  lift_toGroup _ _ _ _ _

@[reassoc (attr := simp)]
theorem ofOrbit_toSpace : ofOrbit G φ x ≫ toSpace G φ = fst _ _ ≫ orbitMap G x :=
  lift_toSpace _ _ _ _ _

/-- **The twisted inertia becomes a product after pullback along the orbit morphism.** The pullback
of the projection `(g, y) ↦ y` along the orbit morphism `h ↦ h • x` is the product of `G` with the
object of elements `u` with `u • x = φ x`. -/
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
    · simp only [Category.assoc, ofOrbit_toGroup, comp_mul, GrpObj.comp_inv, lift_fst,
        lift_snd_assoc, orbitFiber.lift_incl]
      group
    · rw [Category.assoc, ofOrbit_toSpace, lift_fst_assoc, s.condition]
  · refine CartesianMonoidalCategory.hom_ext _ _ (by rw [h₂, lift_fst]) ?_
    rw [lift_snd]
    refine orbitFiber.hom_ext G x (x ≫ φ) ?_
    rw [orbitFiber.lift_incl, ← h₁, ← h₂]
    simp only [Category.assoc, ofOrbit_toGroup, comp_mul, GrpObj.comp_inv]
    group

end twistedInertia

end TauCeti
