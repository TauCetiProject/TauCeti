/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
public import Mathlib.CategoryTheory.Adhesive.Basic
import TauCeti.CategoryTheory.Limits.Types.Pushouts
import TauCeti.CategoryTheory.Monoidal.Mono
import TauCeti.Logic.Equiv.Set

/-!
# Mapping cylinders of simplicial sets

The mapping cylinder of `f : X ⟶ Y` attaches `X ⊗ Δ[1]` to `Y` at its final end via `f`.
Both end inclusions are monomorphisms. Its target inclusion is anodyne, and its source
inclusion is a weak homotopy equivalence whenever `f` is. A map of arrows induces a map of
mapping cylinders. The two end squares are pullbacks, and the induced map is monic when
both components are monic. These properties allow extension of families of maps with fixed
boundary values.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty
open scoped Simplicial

namespace SSet

variable {X Y X' Y' : SSet.{u}}

/-- The simplicial mapping cylinder of `f`, with its final end attached to `Y` by `f`. -/
noncomputable abbrev mappingCylinder (f : X ⟶ Y) : SSet.{u} :=
  pushout (ι₁ : X ⟶ X ⊗ Δ[1]) f

namespace mappingCylinder

variable (f : X ⟶ Y)

/-- The inclusion of the initial end of the cylinder. -/
noncomputable def source : X ⟶ mappingCylinder f := ι₀ ≫ pushout.inl _ _

lemma source_eq : source f = ι₀ ≫ pushout.inl (ι₁ : X ⟶ X ⊗ Δ[1]) f := (rfl)

/-- The inclusion of the target of the map. -/
noncomputable abbrev target : Y ⟶ mappingCylinder f := pushout.inr _ _

/-- The retraction of the mapping cylinder to the target. -/
noncomputable def retraction : mappingCylinder f ⟶ Y :=
  pushout.desc (fst X Δ[1] ≫ f) (𝟙 Y) (by simp)

@[reassoc (attr := simp)]
lemma inl_retraction : pushout.inl (ι₁ : X ⟶ X ⊗ Δ[1]) f ≫ retraction f =
    fst X Δ[1] ≫ f := by simp [retraction]

@[reassoc (attr := simp)]
lemma target_retraction : target f ≫ retraction f = 𝟙 Y := by simp [retraction]

@[reassoc (attr := simp)]
lemma source_retraction : source f ≫ retraction f = f := by simp [source, retraction]

/-- The target inclusion is anodyne, as a cobase change of the final endpoint inclusion. -/
lemma anodyneExtensions_target : anodyneExtensions (target f) :=
  anodyneExtensions.of_isPushout (IsPushout.of_hasPushout _ _).flip (anodyneExtensions_ι₁ X)

instance : IsWeakHomotopyEquivalence (target f) :=
  (anodyneExtensions_target f).isWeakHomotopyEquivalence

instance : IsWeakHomotopyEquivalence (retraction f) := by
  have : IsWeakHomotopyEquivalence (target f ≫ retraction f) := by
    rw [target_retraction]
    infer_instance
  exact IsWeakHomotopyEquivalence.of_precomp (target f) _

instance [IsWeakHomotopyEquivalence f] : IsWeakHomotopyEquivalence (source f) := by
  have : IsWeakHomotopyEquivalence (source f ≫ retraction f) := by simpa
  exact IsWeakHomotopyEquivalence.of_postcomp _ (retraction f)

instance : Mono (target f) := by
  have : Mono (ι₁ : X ⟶ X ⊗ Δ[1]) := mono_of_mono_fac (ι₁_fst X)
  exact Adhesive.mono_of_isPushout_of_mono_left (IsPushout.of_hasPushout _ _)

/-- The map of mapping cylinders induced by a commutative square. -/
noncomputable def map {g : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ g) :
    mappingCylinder f ⟶ mappingCylinder g :=
  pushout.map _ _ _ _ (a ▷ Δ[1]) b a (ι₁_comp a).symm w.symm

@[reassoc (attr := simp)]
lemma inl_map {g : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ g) :
    pushout.inl _ _ ≫ map f a b w = a ▷ Δ[1] ≫ pushout.inl _ _ := by simp [map]

@[reassoc (attr := simp)]
lemma target_map {g : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ g) :
    target f ≫ map f a b w = b ≫ target g := by simp [map]

@[reassoc (attr := simp)]
lemma source_map {g : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ g) :
    source f ≫ map f a b w = a ≫ source g := by
  simp [source, ι₀_comp_assoc]

@[reassoc (attr := simp)]
lemma map_retraction {g : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ g) :
    map f a b w ≫ retraction g = retraction f ≫ b := by
  apply pushout.hom_ext <;> simp [retraction, w]

@[simp]
lemma map_id : map f (𝟙 X) (𝟙 Y) (by simp) = 𝟙 _ := by
  apply pushout.hom_ext <;> simp

@[reassoc]
lemma map_comp {X'' Y'' : SSet.{u}} {g : X' ⟶ Y'} {k : X'' ⟶ Y''}
    (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ g)
    (c : X' ⟶ X'') (d : Y' ⟶ Y'') (w' : g ≫ d = c ≫ k) :
    map f a b w ≫ map g c d w' =
      map f (a ≫ c) (b ≫ d) (by simp only [Category.assoc, reassoc_of% w, w']) := by
  apply pushout.hom_ext <;> simp

/-- In each degree, a simplex of the mapping cylinder is either a simplex of the target or
an unglued simplex of the cylinder of the source. -/
noncomputable def objEquiv (n : SimplexCategoryᵒᵖ) :
    ({x : (X ⊗ Δ[1]).obj n // x ∉ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n)} ⊕ Y.obj n) ≃
      (mappingCylinder f).obj n :=
  have sq := ((IsPushout.of_hasPushout (ι₁ : X ⟶ X ⊗ Δ[1]) f).app n).flip
  (Equiv.sumComm _ _).trans <|
    ((Equiv.refl _).sumCongr <| Set.BijOn.equiv _ <|
      TauCeti.Types.image_compl_range_of_isPushout sq ▸
        (TauCeti.Types.injOn_compl_range_of_isPushout sq).bijOn_image).trans <|
    Equiv.ofInjectiveSumCompl ((target f).app n) ((mono_iff_injective _).1 inferInstance)

@[simp]
lemma objEquiv_inl (n : SimplexCategoryᵒᵖ)
    (x : {x : (X ⊗ Δ[1]).obj n // x ∉ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n)}) :
    (dsimp% only [Monoidal.tensorObj_obj] objEquiv f n (Sum.inl x)) =
      (pushout.inl (ι₁ : X ⟶ X ⊗ Δ[1]) f).app n x.val := by
  simp only [objEquiv, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.ofInjectiveSumCompl_apply_inr,
    Set.BijOn.equiv, Equiv.ofBijective_apply, Set.MapsTo.val_restrict_apply]

@[simp]
lemma objEquiv_inr (n : SimplexCategoryᵒᵖ) (y : Y.obj n) :
    (dsimp% only [Monoidal.tensorObj_obj] objEquiv f n (Sum.inr y)) = (target f).app n y := by
  simp only [objEquiv, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, Equiv.ofInjectiveSumCompl_apply_inl]

private lemma source_app (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
    ∃ h, (source f).app n x = objEquiv f n (Sum.inl ⟨ι₀.app n x, h⟩) :=
  -- The two ends of the cylinder are disjoint.
  ⟨fun h ↦ by simpa using range_ι₀_inf_range_ι₁.le n ⟨⟨x, rfl⟩, h⟩, by
    rw [objEquiv_inl, source_eq, NatTrans.comp_app, ConcreteCategory.comp_apply]⟩

instance : Mono (source f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y h
  obtain ⟨_, hx⟩ := source_app f n x
  obtain ⟨_, hy⟩ := source_app f n y
  rw [hx, hy] at h
  simpa using congrArg (fun z : {z : (X ⊗ Δ[1]).obj n //
    z ∉ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n)} ↦ z.val.1)
    (Sum.inl.inj ((objEquiv f n).injective h))

/-- The map induced by `a : X ⟶ X'` on the unglued simplices of the cylinder, that is, on those
which are not at its final end. -/
def ungluedMap (a : X ⟶ X') (n : SimplexCategoryᵒᵖ) :
    {x : (X ⊗ Δ[1]).obj n // x ∉ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n)} →
      {x : (X' ⊗ Δ[1]).obj n // x ∉ Set.range ((ι₁ : X' ⟶ X' ⊗ Δ[1]).app n)} :=
  Subtype.map ((a ▷ Δ[1]).app n) (by
    rintro x hx ⟨y, hy⟩
    refine hx ⟨x.1, Prod.ext (by simp) ?_⟩
    obtain ⟨⟨m⟩⟩ := n
    ext k
    simpa using congrArg (fun z : (X' ⊗ Δ[1]) _⦋m⦌ ↦ (z.2 k : ℕ)) hy)

@[simp]
lemma ungluedMap_coe (a : X ⟶ X') (n : SimplexCategoryᵒᵖ)
    (x : {x : (X ⊗ Δ[1]).obj n // x ∉ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n)}) :
    (dsimp% only [Monoidal.tensorObj_obj] (ungluedMap a n x).val) = (a ▷ Δ[1]).app n x.val :=
  (rfl)

/-- On unglued simplices the induced map of mapping cylinders is `a ▷ Δ[1]`. -/
lemma map_app_objEquiv_inl {g : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (w : f ≫ b = a ≫ g) (n : SimplexCategoryᵒᵖ)
    (x : {x : (X ⊗ Δ[1]).obj n // x ∉ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n)}) :
    (dsimp% only [Monoidal.tensorObj_obj] (map f a b w).app n (objEquiv f n (Sum.inl x))) =
      objEquiv g n (Sum.inl (ungluedMap a n x)) := by
  rw [objEquiv_inl, objEquiv_inl, ungluedMap_coe, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, inl_map, NatTrans.comp_app, ConcreteCategory.comp_apply]

/-- On simplices of the target the induced map of mapping cylinders is `b`. -/
lemma map_app_objEquiv_inr {g : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (w : f ≫ b = a ≫ g) (n : SimplexCategoryᵒᵖ) (y : Y.obj n) :
    (dsimp% only [Monoidal.tensorObj_obj] (map f a b w).app n (objEquiv f n (Sum.inr y))) =
      objEquiv g n (Sum.inr (b.app n y)) := by
  simp only [Monoidal.tensorObj_obj, objEquiv_inr, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, target_map]

instance {g : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ g)
    [Mono a] [Mono b] : Mono (map f a b w) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  -- In the normal form of simplices the map acts separately on the two summands.
  have hsum : (map f a b w).app n ∘ objEquiv f n = objEquiv g n ∘
      Sum.map (ungluedMap a n) (b.app n) := by
    funext x
    rcases x with x | y
    · rw [Function.comp_apply, Function.comp_apply, Sum.map_inl, map_app_objEquiv_inl]
    · rw [Function.comp_apply, Function.comp_apply, Sum.map_inr, map_app_objEquiv_inr]
  rw [← Function.Injective.of_comp_iff' _ (objEquiv f n).bijective, hsum]
  exact (objEquiv g n).injective.comp <| Function.Injective.sumMap
    (fun x y h ↦ Subtype.ext ((mono_iff_injective ((a ▷ Δ[1]).app n)).1 inferInstance
      (by rw [← ungluedMap_coe, h, ungluedMap_coe])))
    ((mono_iff_injective (b.app n)).1 inferInstance)

/-- The initial ends of mapping cylinders form a pullback square for any map of arrows. -/
lemma isPullback_source_map {g : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (w : f ≫ b = a ≫ g) : IsPullback (source f) a (map f a b w) (source g) := by
  rw [IsPullback.iff_app]
  intro n
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun k ↦ k.app n) (source_map f a b w), fun x y h ↦
    (mono_iff_injective ((source f).app n)).1 inferInstance h.1, ?_⟩
  intro z x h
  obtain ⟨z, rfl⟩ := (objEquiv f n).surjective z
  obtain ⟨_, hx⟩ := source_app g n x
  rw [hx] at h
  rcases z with z | y
  · rw [map_app_objEquiv_inl, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Subtype.ext_iff,
      ungluedMap_coe] at h
    refine ⟨z.val.1, ?_, by simpa using congrArg Prod.fst h⟩
    have he : (ι₀ : X ⟶ X ⊗ Δ[1]).app n z.val.1 = z.val := by
      refine Prod.ext (by simp) ?_
      obtain ⟨⟨m⟩⟩ := n
      ext k
      simpa using congrArg (fun t : (X' ⊗ Δ[1]) _⦋m⦌ ↦ (t.2 k : ℕ)) h.symm
    rw [objEquiv_inl, source_eq, NatTrans.comp_app, ConcreteCategory.comp_apply, he]
  · rw [map_app_objEquiv_inr, EmbeddingLike.apply_eq_iff_eq] at h
    cases h

/-- The final ends of mapping cylinders form a pullback square. -/
lemma isPullback_target_map {g : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (w : f ≫ b = a ≫ g) : IsPullback (target f) b (map f a b w) (target g) := by
  rw [IsPullback.iff_app]
  intro n
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun k ↦ k.app n) (target_map f a b w), fun x y h ↦
    (mono_iff_injective ((target f).app n)).1 inferInstance h.1, ?_⟩
  intro z y h
  obtain ⟨z, rfl⟩ := (objEquiv f n).surjective z
  rw [← objEquiv_inr g n] at h
  rcases z with x | y'
  · rw [map_app_objEquiv_inl, EmbeddingLike.apply_eq_iff_eq] at h
    cases h
  · rw [map_app_objEquiv_inr, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq] at h
    exact ⟨y', (objEquiv_inr f n y').symm, h⟩

end mappingCylinder

end SSet
