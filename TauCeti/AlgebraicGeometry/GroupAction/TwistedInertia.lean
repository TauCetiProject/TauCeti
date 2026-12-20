/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Dimension
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Stabilizer.Basic
import Mathlib.Tactic.Group
import TauCeti.AlgebraicGeometry.Fibers.TotalDimension
import TauCeti.Topology.KrullDimension.Local

/-!
# The twisted inertia of an action and its dimension

Let a group object `G` act on an object `X`, and let `φ : X ⟶ X` be an equivariant morphism. The
**twisted inertia** is the object of pairs `(g, x)` with `g • x = φ x`. For the identity of `X` it
is the inertia, the object of pairs of an element and a point that it fixes. For the conjugation
action of `G` on itself and the power map `φ x = x ^ q` it is the object of pairs `(g, x)` with
`g * x * g⁻¹ = x ^ q`, that is, of homomorphisms to `G` from the group with generators `F` and `τ`
and the relation `F * τ * F⁻¹ = τ ^ q`.

This file computes the twisted inertia over an orbit. Let `x` be a global point of `X`, and let `T`
be the fiber of its orbit morphism over `φ x`, the object of elements `u` with `u • x = φ x`. The
pullback of the projection `(g, y) ↦ y` along the orbit morphism `h ↦ h • x` is the product `G ⊗ T`,
with the map `(h, u) ↦ (h * u * h⁻¹, h • x)`.

For an algebraic group over a field this gives a bound for the dimension. Over the orbit of `x`
each fiber of the projection has the dimension of `T`. The scheme `T` is empty or a translate of the
stabilizer of `x`, and the dimensions of the orbit and of the stabilizer add up to the dimension of
`G`. So the twisted inertia has dimension at most `dim G` if the orbits of rational points cover the
image of its projection. For the scheme of pairs with `g * x * g⁻¹ = x ^ q` this is the argument of
Fargues and Scholze, and the orbits are the unipotent conjugacy classes.

## Main declarations

* `TauCeti.twistedInertia`: the twisted inertia of an equivariant endomorphism.
* `TauCeti.twistedInertia.lift`: its points are the pairs `(g, x)` with `g • x = φ x`.
* `TauCeti.twistedInertia.isPullback_orbitMap`: the twisted inertia over an orbit is a product.
* `TauCeti.topologicalKrullDim_twistedInertia_le`: its dimension is at most the dimension of `G` if
  orbits of rational points cover the image of the projection.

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

/-- Two points of the twisted inertia are equal if their two components are equal. -/
@[ext]
theorem point_ext {T : C} {a b : T ⟶ twistedInertia G φ} (h₁ : a ≫ toGroup G φ = b ≫ toGroup G φ)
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

/-- The twisted inertia is the pullback of the diagonal of `X` along `(g, x) ↦ (g • x, φ x)`. -/
theorem isPullback_diag :
    IsPullback (incl G φ) (toSpace G φ ≫ φ) (CartesianMonoidalCategory.lift γ[G,X] (snd G X ≫ φ))
      (CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X)) := by
  have h₁ (s : PullbackCone (CartesianMonoidalCategory.lift γ[G,X] (snd G X ≫ φ))
      (CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X))) : s.fst ≫ γ[G,X] = s.snd := by
    simpa using s.condition =≫ fst X X
  have h₂ (s : PullbackCone (CartesianMonoidalCategory.lift γ[G,X] (snd G X ≫ φ))
      (CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X))) : s.fst ≫ snd G X ≫ φ = s.snd := by
    simpa using s.condition =≫ snd X X
  refine ⟨⟨CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift G φ (s.fst ≫ fst G X) (s.fst ≫ snd G X) (by
      rw [Hom.smul_def, ← comp_lift, lift_fst_snd, Category.comp_id, h₁, Category.assoc, h₂]))
    (fun s ↦ ?_) (fun s ↦ ?_) fun s m hm _ ↦ ?_⟩⟩
  · rw [lift_incl, ← comp_lift, lift_fst_snd, Category.comp_id]
  · rw [lift_toSpace_assoc, Category.assoc, h₂]
  · rw [← cancel_mono (incl G φ), hm, lift_incl, ← comp_lift, lift_fst_snd, Category.comp_id]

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
  · refine point_ext G φ ?_ ?_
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

section Dimension

open _root_.AlgebraicGeometry SchemeAction

universe w

variable {k : Type w} [Field k] (G : Over (Spec (.of k))) {X : Over (Spec (.of k))}

instance locallyOfFiniteType_twistedInertia [MonObj G] [ModObj G X] (φ : X ⟶ X)
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom] :
    LocallyOfFiniteType (twistedInertia G φ).hom := by
  have hd : LocallyOfFiniteType (CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X)).left := by
    have : LocallyOfFiniteType ((CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X)).left ≫
        (fst X X).left) := by
      rw [← Over.comp_left, lift_fst]
      infer_instance
    exact locallyOfFiniteType_of_comp _ (fst X X).left
  have hi : LocallyOfFiniteType (twistedInertia.incl G φ).left :=
    MorphismProperty.of_isPullback
      ((twistedInertia.isPullback_diag G φ).map (Over.forget _)).flip hd
  have : LocallyOfFiniteType (G ⊗ X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  rw [← Over.w (twistedInertia.incl G φ)]
  infer_instance

variable [GrpObj G] [ModObj G X] [LocallyOfFiniteType G.hom] [CompactSpace G.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left]

omit [LocallyOfFiniteType X.hom] [CompactSpace G.left] [CompactSpace X.left] in
private theorem locallyOfFiniteType_orbitMap (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    LocallyOfFiniteType (orbitMap G x).left := by
  have : LocallyOfFiniteType ((orbitMap G x).left ≫ X.hom) := by
    rw [Over.w]
    infer_instance
  exact locallyOfFiniteType_of_comp _ X.hom

/-- An orbit fiber over a rational point is empty or has the dimension of the stabilizer. -/
theorem topologicalKrullDim_orbitFiber_le (x y : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    topologicalKrullDim (orbitFiber G x y).left ≤ topologicalKrullDim (stabilizer G x).left := by
  rcases isEmpty_or_nonempty (orbitFiber G x y).left with h | ⟨⟨f⟩⟩
  · rw [topologicalKrullDim_eq_bot_iff.mpr h]
    exact bot_le
  have h := (orbitFiber.isPullback G x y).map (Over.forget _)
  let p := (toUnit (orbitFiber G x y)).left f
  have hy : y.left p ∈ orbit G x :=
    (mem_orbit G x _).mpr ⟨(orbitFiber.incl G x y).left f, congrArg (fun a ↦ a.base f) h.w⟩
  have hp : (toUnit (orbitFiber G x y)).left ⁻¹' {p} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim (α := Spec (.of k)) _ _
  have : LocallyOfFiniteType ((Over.forget _).map (orbitMap G x)) :=
    locallyOfFiniteType_orbitMap G x
  rw [← topologicalKrullDim_fiber_orbitMap_of_mem G x hy]
  refine le_of_eq (Eq.trans ?_
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_isPullback h p))
  change _ = topologicalKrullDim ((toUnit (orbitFiber G x y)).left.fiber p)
  rw [((toUnit (orbitFiber G x y)).left.fiberHomeo _).isHomeomorph.topologicalKrullDim_eq, hp,
    (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq]

omit [GrpObj G] [LocallyOfFiniteType G.hom] [CompactSpace G.left] in
/-- The fibers of the first projection of a product over a field have the dimension of the second
factor. -/
private theorem topologicalKrullDim_fiber_fst (F : Over (Spec (.of k)))
    [LocallyOfFiniteType F.hom] (g : G.left) :
    topologicalKrullDim ((fst G F).left.fiber g) = topologicalKrullDim F.left := by
  have hp : F.hom ⁻¹' {G.hom g} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
  calc
    _ = topologicalKrullDim (F.hom.fiber (G.hom g)) :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_isPullback
        (IsPullback.of_hasPullback G.hom F.hom).flip g
    _ = topologicalKrullDim F.left := by
      rw [(F.hom.fiberHomeo _).isHomeomorph.topologicalKrullDim_eq, hp,
        (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq]

/-- **The dimension of the twisted inertia.** Let an algebraic group `G` over a field act on a
scheme `X` of finite type, and let `φ` be an equivariant endomorphism of `X`. If the orbits of some
rational points of `X` contain each point `p` such that some `g` sends `p` to `φ p`, then the scheme
of pairs `(g, p)` with `g • p = φ p` has dimension at most the dimension of `G`. -/
theorem topologicalKrullDim_twistedInertia_le (φ : X ⟶ X) [IsModHom G φ] {I : Type*}
    (x : I → (𝟙_ (Over (Spec (.of k))) ⟶ X))
    (hx : ∀ p ∈ Set.range (twistedInertia.toSpace G φ).left, ∃ i, p ∈ orbit G (x i)) :
    topologicalKrullDim (twistedInertia G φ).left ≤ topologicalKrullDim G.left := by
  let : G.left.Over (Spec (.of k)) := ⟨G.hom⟩
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  let : (twistedInertia G φ).left.Over (Spec (.of k)) := ⟨(twistedInertia G φ).hom⟩
  have : LocallyOfFiniteType (G.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType G.hom›
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : LocallyOfFiniteType ((twistedInertia G φ).left ↘ Spec (.of k)) :=
    locallyOfFiniteType_twistedInertia G φ
  have : (twistedInertia.toSpace G φ).left.IsOver (Spec (.of k)) := ⟨Over.w _⟩
  rw [(twistedInertia.toSpace G φ).left.topologicalKrullDim_eq_iSup_height_add_fiber k]
  refine iSup_le fun p ↦ ?_
  by_cases hp : p ∈ Set.range (twistedInertia.toSpace G φ).left
  · obtain ⟨i, hi⟩ := hx p hp
    have : (orbitMap G (x i)).left.IsOver (Spec (.of k)) := ⟨Over.w _⟩
    rw [(orbitMap G (x i)).left.topologicalKrullDim_eq_iSup_height_add_fiber k]
    refine le_trans ?_ (le_iSup (fun p : X.left ↦ (Order.height p : WithBot ℕ∞) +
      topologicalKrullDim ((orbitMap G (x i)).left.fiber p)) p)
    refine add_le_add_right ?_ _
    rw [topologicalKrullDim_fiber_orbitMap_of_mem G (x i) hi]
    obtain ⟨g, rfl⟩ := (mem_orbit G (x i) p).mp hi
    have hs := (twistedInertia.isPullback_orbitMap G φ (x i)).map (Over.forget _)
    have ht : LocallyOfFiniteType (twistedInertia.toSpace G φ).left := by
      have : LocallyOfFiniteType ((twistedInertia.toSpace G φ).left ≫ X.hom) := by
        rw [Over.w]
        infer_instance
      exact locallyOfFiniteType_of_comp _ X.hom
    have : LocallyOfFiniteType (orbitFiber G (x i) (x i ≫ φ)).hom := by
      have := locallyOfFiniteType_orbitMap G (x i)
      have h : LocallyOfFiniteType (toUnit (orbitFiber G (x i) (x i ≫ φ))).left :=
        MorphismProperty.of_isPullback
          ((orbitFiber.isPullback G (x i) (x i ≫ φ)).map (Over.forget _)) this
      rw [← Over.w (toUnit (orbitFiber G (x i) (x i ≫ φ)))]
      exact MorphismProperty.comp_mem _ _ _ h (inferInstanceAs (LocallyOfFiniteType (𝟙 _)))
    have : LocallyOfFiniteType ((Over.forget _).map (twistedInertia.toSpace G φ)) := ht
    exact (TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_isPullback hs g).symm.trans_le
      ((topologicalKrullDim_fiber_fst G _ g).trans_le (topologicalKrullDim_orbitFiber_le G _ _))
  · have : IsEmpty ((twistedInertia.toSpace G φ).left.fiber p) := by
      refine ((twistedInertia.toSpace G φ).left.fiberHomeo p).toEquiv.isEmpty_congr.mpr ?_
      exact ⟨fun y ↦ hp ⟨y.val, y.property⟩⟩
    rw [topologicalKrullDim_eq_bot_iff.mpr this, WithBot.add_bot]
    exact bot_le

end Dimension

end TauCeti
