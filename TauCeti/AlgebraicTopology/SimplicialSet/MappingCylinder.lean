/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
public import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Types.Pushouts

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
      (mappingCylinder f).obj n := by
  classical
  let sq := (IsPushout.of_hasPushout (ι₁ : X ⟶ X ⊗ Δ[1]) f).app n
  let S := {x : (X ⊗ Δ[1]).obj n // x ∉ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n)} ⊕ Y.obj n
  let l : (X ⊗ Δ[1]).obj n ⟶ S := ↾fun x ↦
    if h : x ∈ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n) then Sum.inr (f.app n x.1)
    else Sum.inl ⟨x, h⟩
  let r : Y.obj n ⟶ S := ↾Sum.inr
  have w : (ι₁ : X ⟶ X ⊗ Δ[1]).app n ≫ l = f.app n ≫ r := by
    ext x
    simp [l, r]
  let d := sq.desc l r w
  let e : S → (mappingCylinder f).obj n :=
    Sum.elim (fun x ↦ (pushout.inl (ι₁ : X ⟶ X ⊗ Δ[1]) f).app n x.val) ((target f).app n)
  have he : Function.LeftInverse d e := by
    intro x
    rcases x with x | y
    · dsimp only [e, Sum.elim_inl, d]
      rw [← ConcreteCategory.comp_apply, sq.inl_desc]
      -- Evaluate the cocone map on the unglued summand.
      change (if h : x.val ∈ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n) then
        Sum.inr (f.app n x.val.1) else Sum.inl ⟨x.val, h⟩) = Sum.inl x
      rw [dite_eq_right x.property]
    · exact ConcreteCategory.congr_hom (sq.inr_desc l r w) y
  refine Equiv.ofBijective e ⟨he.injective, fun z ↦ ?_⟩
  obtain ⟨y, rfl⟩ | ⟨x, rfl, hx⟩ := Types.eq_or_eq_of_isPushout' sq.flip z
  · exact ⟨Sum.inr y, rfl⟩
  · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩

@[simp]
lemma objEquiv_inl (n : SimplexCategoryᵒᵖ)
    (x : {x : (X ⊗ Δ[1]).obj n // x ∉ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n)}) :
    (dsimp% only [Monoidal.tensorObj_obj] objEquiv f n (Sum.inl x)) =
      (pushout.inl (ι₁ : X ⟶ X ⊗ Δ[1]) f).app n x.val := by
  rfl

@[simp]
lemma objEquiv_inr (n : SimplexCategoryᵒᵖ) (y : Y.obj n) :
    (dsimp% only [Monoidal.tensorObj_obj] objEquiv f n (Sum.inr y)) = (target f).app n y := by
  rfl

private lemma notMem_range_ι₁_ι₀ {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    (ι₀ : X ⟶ X ⊗ Δ[1]).app n x ∉ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n) := by
  intro h
  have h' : (ι₀ : X ⟶ X ⊗ Δ[1]).app n x ∈
      ((Subcomplex.range (ι₀ : X ⟶ X ⊗ Δ[1])) ⊓ Subcomplex.range ι₁).obj n :=
    ⟨⟨x, rfl⟩, h⟩
  rw [range_ι₀_inf_range_ι₁] at h'
  exact h'

instance : Mono (source f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y h
  have h' : objEquiv f n (Sum.inl ⟨ι₀.app n x, notMem_range_ι₁_ι₀ x⟩) =
      objEquiv f n (Sum.inl ⟨ι₀.app n y, notMem_range_ι₁_ι₀ y⟩) := by
    rw [objEquiv_inl, objEquiv_inl]
    exact h
  exact congrArg (fun z : {z : (X ⊗ Δ[1]).obj n //
    z ∉ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n)} ↦ z.val.1)
    (Sum.inl.inj ((objEquiv f n).injective h'))

/-- A simplex is at the final end of a cylinder exactly when its image under the cylinder
map induced by `a` is at the final end. -/
lemma whiskerRight_mem_range_ι₁_iff (a : X ⟶ X') {n : SimplexCategoryᵒᵖ}
    (x : (X ⊗ Δ[1]).obj n) :
    (a ▷ Δ[1]).app n x ∈ Set.range ((ι₁ : X' ⟶ X' ⊗ Δ[1]).app n) ↔
      x ∈ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨x.1, Prod.ext (by simp) ?_⟩
    obtain ⟨⟨m⟩⟩ := n
    ext k
    simpa using congrArg (fun z : (X' ⊗ Δ[1]) _⦋m⦌ ↦ (z.2 k : ℕ)) hy
  · rintro ⟨y, rfl⟩
    exact ⟨a.app n y, (congr($(ι₁_comp a).app n y)).symm⟩

lemma map_app_objEquiv_inl {g : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (w : f ≫ b = a ≫ g) (n : SimplexCategoryᵒᵖ)
    (x : {x : (X ⊗ Δ[1]).obj n // x ∉ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n)}) :
    (dsimp% only [Monoidal.tensorObj_obj] (map f a b w).app n (objEquiv f n (Sum.inl x))) =
      objEquiv g n (Sum.inl ⟨(a ▷ Δ[1]).app n x.val,
        fun h ↦ x.property ((whiskerRight_mem_range_ι₁_iff a x.val).1 h)⟩) := by
  simp only [Monoidal.tensorObj_obj, objEquiv_inl, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, inl_map]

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
  intro x y h
  obtain ⟨x, rfl⟩ := (objEquiv f n).surjective x
  obtain ⟨y, rfl⟩ := (objEquiv f n).surjective y
  apply congrArg (objEquiv f n)
  -- The two summands have disjoint images, and the arrow is injective within either summand.
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [Monoidal.tensorObj_obj, map_app_objEquiv_inl, map_app_objEquiv_inr,
      EmbeddingLike.apply_eq_iff_eq,
      Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, Subtype.mk.injEq] at h ⊢
  · exact Subtype.ext (Prod.ext
      ((mono_iff_injective (a.app n)).1 inferInstance (congrArg Prod.fst h))
      (congrArg (fun z : (X' ⊗ Δ[1]).obj n ↦ z.2) h))
  · exact (mono_iff_injective (b.app n)).1 inferInstance h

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
  have hx : (source g).app n x = objEquiv g n (Sum.inl ⟨ι₀.app n x, notMem_range_ι₁_ι₀ x⟩) := by
    rw [objEquiv_inl]
    rfl
  rw [hx] at h
  rcases z with z | y
  · rw [map_app_objEquiv_inl, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Subtype.mk.injEq] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    refine ⟨z.val.1, ?_, by simpa using h₁⟩
    have he : (ι₀ : X ⟶ X ⊗ Δ[1]).app n z.val.1 = z.val :=
      Prod.ext (by simp) h₂.symm
    rw [objEquiv_inl, source, NatTrans.comp_app, ConcreteCategory.comp_apply, he]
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
