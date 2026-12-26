/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.RingTheory.Flat.Fiber.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-!
# The fibrewise criterion for flatness of finite morphisms

Let `f : X ⟶ Y` and `g : Y ⟶ S` be morphisms of schemes, with `f` finite and locally of finite
presentation and `X` flat over `S`. If for every point `s` of `S` the base change of `f` to the
fibre `Y_s = g.fiber s`, that is `X ×_Y Y_s ⟶ Y_s`, is flat, then `f` is flat
(`AlgebraicGeometry.Scheme.Hom.flat_of_flat_pullback_fiberι`). No Noetherian hypothesis is
needed.

This turns flatness over fields into flatness over an arbitrary base: for a finite morphism
between two families over `S` (for instance multiplication by a nonzero integer on an elliptic
curve over `S`), flatness of `f` reduces to flatness of its restrictions to the fibres, which are
morphisms of schemes over fields.

The proof works over the local rings at `y` and `g y`. Finiteness makes the source affine
after this base change. The local criterion `Module.Free.of_flat_fiber` then gives freeness
over the target local ring from flatness on the fibre through `y`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.flat_pullback_fromSpecStalk_of_flat_pullback_fiberι`:
  flatness on the fibre through a point gives flatness over its local ring.
* `AlgebraicGeometry.Scheme.Hom.flat_of_specializes_flat_pullback_fiberι`: it suffices
  to test fibres through specializations of points in the image.
* `AlgebraicGeometry.Scheme.Hom.flat_of_flat_pullback_fiberι`: the fibrewise criterion for
  flatness of a finite, locally finitely presented morphism.
* `AlgebraicGeometry.Scheme.Hom.flat_of_flat_pullback_closedFiber`: over a local ring with
  universally closed source family, flatness on the closed fibre suffices. Each source point
  specializes to a point over the closed point of the base.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, troisième partie, Théorème 11.3.10,
  the *critère de platitude par fibres*.
-/

public section

open CategoryTheory Limits

open scoped TensorProduct

namespace AlgebraicGeometry

universe u

variable {X Y S : Scheme.{u}}

/-- Precomposition with an isomorphism keeps a morphism flat. Inside the main proof below, instance
search for this times out, so it is stated separately. -/
private lemma flat_iso_hom_comp {X' Z : Scheme.{u}} (e : X' ≅ X) (k : X ⟶ Z) (_ : Flat k) :
    Flat (e.hom ≫ k) :=
  inferInstance

/-- Translate flatness of a base change on spectra into flatness of the tensor product. -/
private lemma flat_tensor_of_flat_pullback {R B A : CommRingCat.{u}}
    [Algebra R B] [Algebra B A] (κ : Type u) [CommRing κ] [Algebra R κ]
    (h₁ : Flat (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap B A)))
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R B)))
        (Spec.map (CommRingCat.ofHom (algebraMap R κ)))))) :
    Module.Flat (B ⊗[R] κ) ((B ⊗[R] κ) ⊗[B] A) := by
  set F := B ⊗[R] κ
  -- The base change of `Spec A ⟶ Spec B` to the fibre `Spec F` is `Spec` of `F ⟶ A ⊗[B] F`.
  rw [← pullbackSpecIso_hom_fst' R B κ] at h₁
  have h₂ := MorphismProperty.pullback_snd_of_comp_eq (P := @Flat) _ _ _
    (Iso.inv_hom_id_assoc (pullbackSpecIso R B κ) _) h₁
  rw [← pullbackSpecIso_hom_snd B A F] at h₂
  have h₃ := flat_iso_hom_comp (pullbackSpecIso B A F).symm _ h₂
  rw [Iso.symm_hom, Iso.inv_hom_id_assoc, Flat.SpecMap_iff] at h₃
  rw [← RingHom.flat_algebraMap_iff]
  have : algebraMap F (F ⊗[B] A) =
      (Algebra.TensorProduct.comm B A F).toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := B) (A := A) (B := F)).toRingHom := by
    ext x <;> simp [F]
  rw [this]
  exact .comp h₃ (.of_bijective (Algebra.TensorProduct.comm B A F).bijective)

/-- Over a local target it suffices to test the fibre over the image of its closed point. -/
private lemma flat_specMap_of_flat_closedFiber {R B A : CommRingCat.{u}} [IsLocalRing B]
    (φ : B ⟶ A) (ψ : R ⟶ B) [IsFinite (Spec.map φ)]
    [LocallyOfFinitePresentation (Spec.map φ)] [Flat (Spec.map φ ≫ Spec.map ψ)]
    (h : Flat (pullback.snd (Spec.map φ)
      ((Spec.map ψ).fiberι (Spec.map ψ (IsLocalRing.closedPoint B))))) : Flat (Spec.map φ) := by
  have hfin : φ.hom.Finite := (IsFinite.SpecMap_iff _).mp ‹_›
  have hfp : φ.hom.FinitePresentation := HasRingHomProperty.Spec_iff.mp ‹_›
  have hflat : (φ.hom.comp ψ.hom).Flat := by
    rwa [← CommRingCat.hom_comp, ← Flat.SpecMap_iff, Spec.map_comp]
  rw [Flat.SpecMap_iff]
  algebraize [ψ.hom, φ.hom, φ.hom.comp ψ.hom]
  have : Module.FinitePresentation B A := .of_finite_of_finitePresentation _ _
  let p : PrimeSpectrum R := Spec.map ψ (IsLocalRing.closedPoint B)
  let K := p.asIdeal.ResidueField
  let s := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hf : Flat (pullback.snd (Spec.map φ) (pullback.fst (Spec.map ψ) s)) := by
    have he : Spec.map (Scheme.Spec.residueFieldIso R p).hom ≫
        (Spec R).fromSpecResidueField p = s := by
      rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Category.assoc,
        ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
    rw [← he]
    exact MorphismProperty.pullback_snd_pullback_fst_comp (P := @Flat) _ _ _ _ h
  have : Module.Free B A := Module.Free.of_flat_fiber (R := R)
    (flat_tensor_of_flat_pullback (R := R) (B := B) (A := A) K hf)
  exact inferInstanceAs (Module.Flat B A)

private lemma flat_of_flat_closedFiber_local {B R : CommRingCat.{u}} [IsLocalRing B]
    (f : X ⟶ Spec B) (g : Spec B ⟶ Spec R) [IsFinite f] [LocallyOfFinitePresentation f]
    [Flat (f ≫ g)] (h : Flat (pullback.snd f (g.fiberι (g (IsLocalRing.closedPoint B))))) :
    Flat f := by
  have : IsAffine X := isAffine_of_isAffineHom f
  have hf : Flat ((X.isoSpec.inv ≫ f) ≫ g) := by rw [Category.assoc]; infer_instance
  have hp := MorphismProperty.pullback_snd_comp_left (P := @Flat) f _ X.isoSpec.inv
    inferInstance h
  have : Flat (X.isoSpec.inv ≫ f) := by
    obtain ⟨φ, he⟩ := Spec.map_surjective (X.isoSpec.inv ≫ f)
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective g
    have hfin : IsFinite (Spec.map φ) := he ▸ inferInstance
    have hfp : LocallyOfFinitePresentation (Spec.map φ) := he ▸ inferInstance
    rw [← he] at hf hp ⊢
    exact flat_specMap_of_flat_closedFiber φ ψ hp
  rw [← X.isoSpec.hom_inv_id_assoc f]
  infer_instance

/-- For a finite locally finitely presented morphism from a flat family, flatness on the
fibre through `y` implies flatness after base change to the local ring at `y`. -/
theorem Scheme.Hom.flat_pullback_fromSpecStalk_of_flat_pullback_fiberι
    (f : X ⟶ Y) (g : Y ⟶ S) [IsFinite f] [LocallyOfFinitePresentation f] [Flat (f ≫ g)]
    (y : Y) (h : Flat (pullback.snd f (g.fiberι (g y)))) :
    Flat (pullback.snd f (Y.fromSpecStalk y)) := by
  -- Restrict the target and base to their local rings.
  let v := Y.fromSpecStalk y
  let t := S.fromSpecStalk (g y)
  let p := Spec.map (g.stalkMap y)
  have he : p ≫ t = v ≫ g := Scheme.SpecMap_stalkMap_fromSpecStalk g
  have hf : Flat (pullback.snd f v ≫ p) := by
    have hc : Flat ((pullback.snd f v ≫ p) ≫ t) := by
      rw [Category.assoc, he, ← Category.assoc, ← pullback.condition, Category.assoc]
      exact Flat.comp _ _
    exact (MorphismProperty.IsStableUnderBaseChange.hasOfPostcompProperty_monomorphisms
      (P := @Flat)).of_postcomp _ t (inferInstanceAs (Mono t)) hc
  apply flat_of_flat_closedFiber_local _ p
  -- The fibre over the local base maps to the original fibre through y.
  let c : Spec (Y.presheaf.stalk y) := IsLocalRing.closedPoint (Y.presheaf.stalk y)
  have hz : t (p c) = g y := by
    rw [← Scheme.Hom.comp_apply p t, he, Scheme.Hom.comp_apply v g]
    exact congrArg g (Scheme.fromSpecStalk_closedPoint (x := y))
  have ht : Flat (pullback.snd f (g.fiberι (t (p c)))) := by rw [hz]; exact h
  unfold Scheme.Hom.fiberι at ht ⊢
  have hb := MorphismProperty.pullback_snd_pullback_fst_of_baseChange
    (P := @Flat) f g v _ ht
  rw [← he] at hb
  refine MorphismProperty.pullback_snd_of_comp_eq (P := @Flat) _ _ (pullback.lift
    (pullback.fst p ((Spec _).fromSpecResidueField (p c)))
    (pullback.snd _ _ ≫ Spec.map (t.residueFieldMap (p c))) ?_) (pullback.lift_fst _ _ _) hb
  rw [Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Category.assoc, pullback.condition, Category.assoc]

/-- It suffices for each point in the image of `f` to specialize to a target point
where the restriction of `f` to the corresponding base fibre is flat. -/
theorem Scheme.Hom.flat_of_specializes_flat_pullback_fiberι (f : X ⟶ Y) (g : Y ⟶ S)
    [IsFinite f] [LocallyOfFinitePresentation f] [Flat (f ≫ g)]
    (h : ∀ x : X, ∃ y : Y, f x ⤳ y ∧ Flat (pullback.snd f (g.fiberι (g y)))) :
    Flat f := by
  apply Flat.of_stalkMap
  intro x
  obtain ⟨y, hxy, hy⟩ := h x
  let v := Y.fromSpecStalk y
  have hx : x ∈ Set.range (pullback.fst f v) := by
    rw [Scheme.Pullback.range_fst, Set.mem_preimage, Scheme.range_fromSpecStalk]
    exact hxy
  obtain ⟨z, rfl⟩ := hx
  have : Flat (pullback.snd f v) := f.flat_pullback_fromSpecStalk_of_flat_pullback_fiberι g y hy
  have : Flat (pullback.fst f v ≫ f) := by rw [pullback.condition]; infer_instance
  exact (pullback.fst f v).flat_stalkMap_of_comp f z (Flat.stalkMap _ _) (Flat.stalkMap _ _)

/-- **The fibrewise criterion for flatness of a finite morphism.** Let `f : X ⟶ Y` be finite and
locally of finite presentation, and `g : Y ⟶ S` such that `X` is flat over `S`. If for every
point `s` of `S` the base change `X ×_Y Y_s ⟶ Y_s` of `f` to the fibre `Y_s` of `g` is flat, then
`f` is flat. -/
theorem Scheme.Hom.flat_of_flat_pullback_fiberι (f : X ⟶ Y) (g : Y ⟶ S) [IsFinite f]
    [LocallyOfFinitePresentation f] [Flat (f ≫ g)]
    (h : ∀ s : S, Flat (pullback.snd f (g.fiberι s))) : Flat f := by
  exact f.flat_of_specializes_flat_pullback_fiberι g fun x ↦ ⟨f x, specializes_refl _, h _⟩

/-- A finite, locally finitely presented map from a flat, universally closed family over
a local ring is flat if its restriction to the closed fibre is flat. -/
theorem Scheme.Hom.flat_of_flat_pullback_closedFiber {R : Type u} [CommRing R] [IsLocalRing R]
    (f : X ⟶ Y) (g : Y ⟶ Spec (.of R)) [IsFinite f] [LocallyOfFinitePresentation f]
    [Flat (f ≫ g)] [UniversallyClosed (f ≫ g)]
    (h : Flat (pullback.snd f (g.fiberι (IsLocalRing.closedPoint R)))) : Flat f := by
  refine f.flat_of_specializes_flat_pullback_fiberι g fun x ↦ ?_
  obtain ⟨x', hxx', hx'⟩ :=
    (f ≫ g).isClosedMap.specializingMap (IsLocalRing.specializes_closedPoint ((f ≫ g) x))
  have hy : g (f x') = IsLocalRing.closedPoint R :=
    (Scheme.Hom.comp_apply f g x').symm.trans hx'
  exact ⟨f x', hxx'.map f.continuous, hy ▸ h⟩

end AlgebraicGeometry
