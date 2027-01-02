/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.CategoryTheory.Exact.QConstruction.SpanOver.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.CategoryTheory.ObjectProperty.KernelMap
public import TauCeti.CategoryTheory.ObjectProperty.Kernels
import TauCeti.CategoryTheory.Limits.Shapes.Kernels

/-!
# The kernel functor on morphisms to a fixed object

Let `P` be a Serre class of an abelian category `A`, and `W` a class of morphisms whose kernels lie
in `P`. For an object `N` of `A`, we construct the functor

`SpanOver.kernelFunctor P hW : SpanOver (abelian A) W N ⥤ Q(P)`

which sends a morphism `h : X ⟶ N` in `W` to its kernel. A Q-morphism `X ↞ M ↣ Y` over `N` induces
an epimorphism and a monomorphism on the kernels of the three morphisms to `N`, and so a Q-morphism
of kernels: a morphism `M ↠ X ⟶ N` has kernel the preimage of that of `X ⟶ N`.

This is the functor `k_N` of Quillen's proof of the localization theorem.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.kernelHom`: the Q-morphism of kernels of a Q-morphism
  over `N`.
* `TauCeti.ExactStructure.QConstruction.SpanOver.kernelFunctor`: the kernel functor.
* `TauCeti.ExactStructure.QConstruction.SpanOver.kernelFunctorToMap`: for `g : N ⟶ N'`, the
  inflations `kernel h ↣ kernel (h ≫ g)` as a natural transformation.
* `TauCeti.ExactStructure.QConstruction.SpanOver.kernelFunctorToForget`: the inflations
  `kernel h ↣ X` as a natural transformation from the kernel functor to the forgetful functor.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §5, proof of Theorem 5.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V,
  Section 5, proof of the Abelian Localization Theorem 5.1.
-/

public section

open CategoryTheory Limits
open ObjectProperty (kernelMap kernelMap_id kernelMap_comp kernelMap_hom_ι mono_kernelMap
  epi_kernelMap isPullback_kernelMap)

universe v u

namespace TauCeti.ExactStructure.QConstruction

variable {A : Type u} [Category.{v} A] [Abelian A] {P : ObjectProperty A} {N N' : A}

/-! ### Q-morphisms of kernels -/

section KernelHom

variable [P.IsSerreClass] {X Y Z M : A} {h : X ⟶ N} {k : Y ⟶ N} {l : Z ⟶ N}

/-- Let the span `X ↞ M ↣ Y` lie over `N`, with common composite `z : M ⟶ N`. Then the Q-morphism
of the span `kernel h ↞ kernel z ↣ kernel k` depends only on the Q-morphism of `X ↞ M ↣ Y`. -/
private theorem homMk_kernelMap_congr {M' : A} {p : M ⟶ X} [Epi p] {i : M ⟶ Y} [Mono i]
    {p' : M' ⟶ X} [Epi p'] {i' : M' ⟶ Y} [Mono i'] {z : M ⟶ N} {z' : M' ⟶ N}
    (H : homMk p ((abelian_isDeflation_iff p).2 ‹_›) i ((abelian_isInflation_iff i).2 ‹_›) =
      homMk p' ((abelian_isDeflation_iff p').2 ‹_›) i' ((abelian_isInflation_iff i').2 ‹_›))
    (hh : P (kernel h)) (hk : P (kernel k)) (hz : P (kernel z)) (hz' : P (kernel z'))
    (wp : p ≫ h = z) (wi : i ≫ k = z) (wp' : p' ≫ h = z') (wi' : i' ≫ k = z') :
    homMk (E := abelian P.FullSubcategory) (kernelMap hz hh p (by simp [wp]))
        ((abelian_isDeflation_iff _).2 (epi_kernelMap hz hh p wp))
        (kernelMap hz hk i (by simp [wi])) ((abelian_isInflation_iff _).2 inferInstance) =
      homMk (kernelMap hz' hh p' (by simp [wp']))
        ((abelian_isDeflation_iff _).2 (epi_kernelMap hz' hh p' wp'))
        (kernelMap hz' hk i' (by simp [wi'])) ((abelian_isInflation_iff _).2 inferInstance) := by
  obtain ⟨e, h₁, h₂⟩ := homMk_eq_homMk_iff.1 H
  have w : e.hom ≫ z' = z := by rw [← wp', reassoc_of% h₁, wp]
  have w' : e.inv ≫ z = z' := by rw [← w, e.inv_hom_id_assoc]
  exact homMk_eq_homMk_iff.2 ⟨⟨kernelMap hz hz' e.hom (by simp [w]),
    kernelMap hz' hz e.inv (by simp [w']), by simp, by simp⟩, by simp [h₁], by simp [h₂]⟩

/-- The Q-morphism of kernels exists: see `kernelHom`. -/
private theorem exists_kernelHom (hh : P (kernel h)) (hk : P (kernel k))
    {f : mk (abelian A) X ⟶ mk (abelian A) Y} (hf : IsOver f h k) :
    ∃ φ : mk (abelian P.FullSubcategory) ⟨kernel h, hh⟩ ⟶ mk _ ⟨kernel k, hk⟩,
      ∀ ⦃M : A⦄ (p : M ⟶ X) [Epi p] (i : M ⟶ Y) [Mono i] (z : M ⟶ N) (hz : P (kernel z))
        (wp : p ≫ h = z) (wi : i ≫ k = z),
        homMk p ((abelian_isDeflation_iff p).2 ‹_›) i ((abelian_isInflation_iff i).2 ‹_›) = f →
          φ = homMk (kernelMap hz hh p (by simp [wp]))
            ((abelian_isDeflation_iff _).2 (epi_kernelMap hz hh p wp))
            (kernelMap hz hk i (by simp [wi])) ((abelian_isInflation_iff _).2 inferInstance) := by
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
  have := (abelian_isDeflation_iff p).1 hp
  have := (abelian_isInflation_iff i).1 hi
  have w := isOver_homMk_iff.1 hf
  exact ⟨_, fun M' p' _ i' _ z' hz' wp' wi' H ↦ homMk_kernelMap_congr H.symm hh hk
    (P.prop_kernel_of_mono_comp hk i w.symm) hz' rfl w.symm wp' wi'⟩

/-- Let `h : X ⟶ N` and `k : Y ⟶ N` have kernels in the Serre class `P`. A Q-morphism `X ⟶ Y` over
`N`, given by a span `X ↞ M ↣ Y`, induces a Q-morphism of kernels in the full subcategory on `P`,
given by the kernels of the three morphisms to `N`. -/
noncomputable def kernelHom (hh : P (kernel h)) (hk : P (kernel k))
    (f : mk (abelian A) X ⟶ mk (abelian A) Y) (hf : IsOver f h k) :
    mk (abelian P.FullSubcategory) ⟨kernel h, hh⟩ ⟶ mk _ ⟨kernel k, hk⟩ :=
  (exists_kernelHom hh hk hf).choose

variable (hh : P (kernel h)) (hk : P (kernel k)) (hl : P (kernel l))

/-- The Q-morphism of kernels of a span `X ↞ M ↣ Y` over `N`, in terms of the kernel of the common
composite `z : M ⟶ N`. -/
theorem kernelHom_homMk {p : M ⟶ X} (hp : (abelian A).IsDeflation p) {i : M ⟶ Y}
    (hi : (abelian A).IsInflation i) {z : M ⟶ N} (hz : P (kernel z)) (wp : p ≫ h = z)
    (wi : i ≫ k = z) :
    kernelHom hh hk (homMk p hp i hi) (isOver_homMk_iff.2 (wp.trans wi.symm)) =
      homMk (kernelMap hz hh p (by simp [wp]))
        ((abelian_isDeflation_iff _).2
          (have := (abelian_isDeflation_iff p).1 hp; epi_kernelMap hz hh p wp))
        (kernelMap hz hk i (by simp [wi]))
        ((abelian_isInflation_iff _).2
          (have := (abelian_isInflation_iff i).1 hi; inferInstance)) :=
  have := (abelian_isDeflation_iff p).1 hp
  have := (abelian_isInflation_iff i).1 hi
  (exists_kernelHom hh hk (isOver_homMk_iff.2 (wp.trans wi.symm))).choose_spec p i z hz wp wi rfl

/-- The Q-morphism of kernels of an inflation over `N` is an inflation. -/
@[simp]
theorem kernelHom_ofInflation {i : X ⟶ Y} (hi : (abelian A).IsInflation i) (w : i ≫ k = h) :
    kernelHom hh hk (ofInflation i hi) (isOver_ofInflation_iff.2 w) =
      ofInflation (kernelMap hh hk i (by simp [w]))
        ((abelian_isInflation_iff _).2
          (have := (abelian_isInflation_iff i).1 hi; inferInstance)) := by
  have H := kernelHom_homMk hh hk ((abelian A).isDeflation_id X) hi hh (Category.id_comp h) w
  simp only [homMk_id_left, kernelMap_id] at H
  exact H

/-- The Q-morphism of kernels of a reversed deflation over `N` is a reversed deflation. -/
@[simp]
theorem kernelHom_ofDeflation {p : Y ⟶ X} (hp : (abelian A).IsDeflation p) (w : p ≫ h = k) :
    kernelHom hh hk (ofDeflation p hp) (isOver_ofDeflation_iff.2 w) =
      ofDeflation (kernelMap hk hh p (by simp [w]))
        ((abelian_isDeflation_iff _).2
          (have := (abelian_isDeflation_iff p).1 hp; epi_kernelMap hk hh p w)) := by
  have H := kernelHom_homMk hh hk hp ((abelian A).isInflation_id Y) hk w (Category.id_comp k)
  simp only [homMk_id_right, kernelMap_id] at H
  exact H

/-- The identity induces the identity on kernels. -/
@[simp]
theorem kernelHom_id : kernelHom hh hh (𝟙 _) (isOver_id h) = 𝟙 _ := by
  have H := kernelHom_ofInflation hh hh ((abelian A).isInflation_id X) (Category.id_comp h)
  simp only [ofInflation_id, kernelMap_id] at H
  exact H

/-- Q-morphisms of kernels compose. -/
theorem kernelHom_comp {f : mk (abelian A) X ⟶ mk _ Y} (hf : IsOver f h k)
    {g : mk (abelian A) Y ⟶ mk _ Z} (hg : IsOver g k l) :
    kernelHom hh hl (f ≫ g) (hf.comp hg) = kernelHom hh hk f hf ≫ kernelHom hk hl g hg := by
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
  obtain ⟨M', q, hq, j, hj, rfl⟩ := homMk_surjective g
  have hf' := isOver_homMk_iff.1 hf
  have hg' := isOver_homMk_iff.1 hg
  have := (abelian_isInflation_iff i).1 hi
  have := (abelian_isInflation_iff j).1 hj
  have sq := IsPullback.of_hasPullback i q
  have hz := P.prop_kernel_of_mono_comp hk i hf'.symm
  have hz' := P.prop_kernel_of_mono_comp hl j hg'.symm
  have w : pullback.fst i q ≫ p ≫ h = pullback.snd i q ≫ q ≫ k := by
    rw [hf', pullback.condition_assoc]
  have hy : P (kernel (pullback.fst i q ≫ p ≫ h)) :=
    have : Mono (pullback.snd i q) := inferInstance
    P.prop_kernel_of_mono_comp hz' (pullback.snd i q) w.symm
  rw [kernelHom_homMk hh hk hp hi hz rfl hf'.symm, kernelHom_homMk hk hl hq hj hz' rfl hg'.symm,
    homMk_comp_homMk _ _ _ _ (isPullback_kernelMap sq hy hz hz' hk (kernel.condition _)
      (by rw [← w, kernel.condition]) _ _ fun T t ht _ ↦ ht)]
  simp only [homMk_comp_homMk hp hi hq hj sq]
  rw [kernelHom_homMk hh hl _ _ hy (Category.assoc _ _ _)
    (by rw [Category.assoc, ← hg', w])]
  simp only [kernelMap_comp]

/-- The Q-morphism of kernels of a cospan `X ↣ F ↞ Y` over `N`, in terms of the kernel of the common
extension `l : F ⟶ N`. -/
theorem kernelHom_ofInflation_comp_ofDeflation {F : A} {i : X ⟶ F}
    (hi : (abelian A).IsInflation i) {p : Y ⟶ F} (hp : (abelian A).IsDeflation p) {l : F ⟶ N}
    (hl : P (kernel l)) (wi : i ≫ l = h) (wp : p ≫ l = k) :
    kernelHom hh hk (ofInflation i hi ≫ ofDeflation p hp)
        (isOver_ofInflation_comp_ofDeflation_iff.2 ⟨l, wi, wp⟩) =
      ofInflation (kernelMap hh hl i (by simp [wi]))
          ((abelian_isInflation_iff _).2
            (have := (abelian_isInflation_iff i).1 hi; inferInstance)) ≫
        ofDeflation (kernelMap hk hl p (by simp [wp]))
          ((abelian_isDeflation_iff _).2
            (have := (abelian_isDeflation_iff p).1 hp; epi_kernelMap hk hl p wp)) := by
  rw [kernelHom_comp hh hl hk (isOver_ofInflation_iff.2 wi) (isOver_ofDeflation_iff.2 wp),
    kernelHom_ofInflation hh hl hi wi, kernelHom_ofDeflation hl hk hp wp]

/-- After composition with a morphism `g : N ⟶ N'`, the kernels of the morphisms to `N` include in
those of the morphisms to `N'`, compatibly with the Q-morphisms of kernels. -/
theorem kernelHom_comp_ofInflation {f : mk (abelian A) X ⟶ mk _ Y} (hf : IsOver f h k)
    (g : N ⟶ N') (hh' : P (kernel (h ≫ g))) (hk' : P (kernel (k ≫ g))) :
    kernelHom hh hk f hf ≫ ofInflation (kernelMap hk hk' (𝟙 Y) (by simp))
        ((abelian_isInflation_iff _).2 inferInstance) =
      ofInflation (kernelMap hh hh' (𝟙 X) (by simp))
        ((abelian_isInflation_iff _).2 inferInstance) ≫ kernelHom hh' hk' f (hf.comp_right g) := by
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
  have w := isOver_homMk_iff.1 hf
  have := (abelian_isInflation_iff i).1 hi
  have hz := P.prop_kernel_of_mono_comp hk i w.symm
  have w' : i ≫ k ≫ g = (p ≫ h) ≫ g := by rw [w, Category.assoc]
  have hz' := P.prop_kernel_of_mono_comp hk' i w'
  have sq : IsPullback p (𝟙 M) (𝟙 X) p := IsPullback.of_vert_isIso ⟨by simp⟩
  rw [kernelHom_homMk hh hk hp hi hz rfl w.symm, homMk_comp_ofInflation,
    kernelHom_homMk hh' hk' hp hi hz' (Category.assoc _ _ _).symm w',
    ← homMk_id_left ((abelian P.FullSubcategory).isDeflation_id _),
    homMk_comp_homMk _ _ _ _ (isPullback_kernelMap sq hz hh hz' hh' (kernel.condition _)
      (by rw [Category.id_comp, kernel.condition_assoc, zero_comp]) _ _ fun T t ht _ ↦ ht)]
  simp only [kernelMap_comp, Category.comp_id, Category.id_comp]

end KernelHom

namespace SpanOver

variable (P) [P.IsSerreClass] {W W' : MorphismProperty A}

/-- The kernels of the morphisms in `W` lie in `P` if `W` consists of monomorphisms modulo `P`. -/
theorem prop_kernel (hW : W ≤ P.monoModSerre) (X : SpanOver (abelian A) W N) :
    P (kernel X.hom) :=
  (P.monoModSerre_iff _).1 (hW _ X.prop)

/-- **The kernel functor.** For a class `W` of morphisms with kernels in the Serre class `P`, it
sends a morphism `X ⟶ N` in `W` to its kernel, and a Q-morphism over `N` to the Q-morphism of
kernels. -/
@[expose, simps obj]
noncomputable def kernelFunctor (hW : W ≤ P.monoModSerre) :
    SpanOver (abelian A) W N ⥤ (abelian P.FullSubcategory).QConstruction where
  obj X := QConstruction.mk _ ⟨kernel X.hom, prop_kernel P hW X⟩
  map {X Y} f := kernelHom (prop_kernel P hW X) (prop_kernel P hW Y) f.hom f.isOver
  map_id _ := kernelHom_id _
  map_comp f g := kernelHom_comp _ _ _ f.isOver g.isOver

/-- The kernel functor sends a Q-morphism over `N` to the Q-morphism of kernels. -/
theorem kernelFunctor_map (hW : W ≤ P.monoModSerre) {X Y : SpanOver (abelian A) W N} (f : X ⟶ Y) :
    (kernelFunctor P hW).map f =
      kernelHom (prop_kernel P hW X) (prop_kernel P hW Y) f.hom f.isOver :=
  rfl

/-- The kernel functor sends the morphism of an inflation over `N` to that of the inflation of
kernels. -/
@[simp]
theorem kernelFunctor_map_homOfInflation (hW : W ≤ P.monoModSerre) {X Y : SpanOver (abelian A) W N}
    {i : X.left ⟶ Y.left} (hi : (abelian A).IsInflation i) (w : i ≫ Y.hom = X.hom) :
    (kernelFunctor P hW).map (homOfInflation i hi w) =
      ofInflation (kernelMap (prop_kernel P hW X) (prop_kernel P hW Y) i (by simp [w]))
        ((abelian_isInflation_iff _).2
          (have := (abelian_isInflation_iff i).1 hi; inferInstance)) := by
  simp only [kernelFunctor_map, homOfInflation_hom]
  exact kernelHom_ofInflation _ _ hi w

/-- The kernel functor sends the reversed morphism of a deflation over `N` to that of the deflation
of kernels. -/
@[simp]
theorem kernelFunctor_map_homOfDeflation (hW : W ≤ P.monoModSerre) {X Y : SpanOver (abelian A) W N}
    {p : Y.left ⟶ X.left} (hp : (abelian A).IsDeflation p) (w : p ≫ X.hom = Y.hom) :
    (kernelFunctor P hW).map (homOfDeflation p hp w) =
      ofDeflation (kernelMap (prop_kernel P hW Y) (prop_kernel P hW X) p (by simp [w]))
        ((abelian_isDeflation_iff _).2
          (have := (abelian_isDeflation_iff p).1 hp; epi_kernelMap _ _ p w)) := by
  simp only [kernelFunctor_map, homOfDeflation_hom]
  exact kernelHom_ofDeflation _ _ hp w

/-- The kernel functor is compatible with the inclusions between classes of morphisms. -/
theorem mapOfLE_comp_kernelFunctor (h : W ≤ W') (hW : W' ≤ P.monoModSerre) :
    mapOfLE (N := N) h ⋙ kernelFunctor P hW = kernelFunctor P (h.trans hW) :=
  rfl

section Map

variable (hW : W ≤ P.monoModSerre) (hW' : W' ≤ P.monoModSerre) (g : N ⟶ N')
  (hg : ∀ ⦃X : A⦄ (h : X ⟶ N), W h → W' (h ≫ g))

/-- Let `g : N ⟶ N'` be a morphism such that composition with `g` carries `W` to `W'`. The
inflations `kernel h ↣ kernel (h ≫ g)` form a natural transformation between the kernel functors. -/
noncomputable def kernelFunctorToMap :
    kernelFunctor P hW ⟶ map g hg ⋙ kernelFunctor P hW' where
  app X :=
    have h : P (kernel (X.hom ≫ g)) := prop_kernel P hW' ((map g hg).obj X)
    ofInflation (kernelMap (prop_kernel P hW X) h (𝟙 X.left) (by simp))
      ((abelian_isInflation_iff _).2 (mono_kernelMap _ _ _ _))
  naturality X Y f := by
    rw [Functor.comp_map, kernelFunctor_map, kernelFunctor_map]
    exact kernelHom_comp_ofInflation (prop_kernel P hW X) (prop_kernel P hW Y) f.isOver g
      (prop_kernel P hW' ((map g hg).obj X)) (prop_kernel P hW' ((map g hg).obj Y))

/-- The component of `kernelFunctorToMap` at `h` is the inclusion of the kernel of `h` in that of
`h ≫ g`. -/
@[simp]
theorem kernelFunctorToMap_app (X : SpanOver (abelian A) W N) :
    (kernelFunctorToMap P hW hW' g hg).app X =
      ofInflation (kernelMap (h := X.hom) (k := X.hom ≫ g) (prop_kernel P hW X)
          (prop_kernel P hW' ((map g hg).obj X)) (𝟙 X.left) (by simp))
        ((abelian_isInflation_iff _).2 (mono_kernelMap _ _ _ _)) :=
  (rfl)

end Map

/-- **The kernel functor and the forgetful functor.** The inflations `kernel h ↣ X`, for the
morphisms `h : X ⟶ N` in `W`, form a natural transformation from the kernel functor, followed by the
inclusion of `Q(P)` in `Q(A)`, to the forgetful functor. -/
noncomputable def kernelFunctorToForget (hW : W ≤ P.monoModSerre) :
    kernelFunctor P hW ⋙ QConstruction.map (isConflationExact_abelian P.ι) ⟶
      forget (abelian A) N W where
  app X := ofInflation (X := kernel X.hom) (Y := X.left) (kernel.ι X.hom)
    ((abelian_isInflation_iff _).2 inferInstance)
  naturality X Y f := by
    obtain ⟨f, hf⟩ := f
    obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
    have := (abelian_isDeflation_iff p).1 hp
    have := (abelian_isInflation_iff i).1 hi
    have w := isOver_homMk_iff.1 hf
    have hz := P.prop_kernel_of_mono_comp (prop_kernel P hW Y) i w.symm
    have sq : IsPullback (kernelMap hz (prop_kernel P hW X) p (by simp)).hom (kernel.ι (p ≫ X.hom))
        (kernel.ι X.hom) p :=
      IsPullback.of_isLimit_kernelFork_comp (hig := kernel.condition X.hom)
        (hk := kernel.condition (p ≫ X.hom)) (kernelIsKernel _) (kernelIsKernel _)
        (kernelMap_hom_ι _ _ _ _)
    rw [Functor.comp_map, kernelFunctor_map, kernelHom_homMk _ _ hp hi hz rfl w.symm]
    have hι {Z : A} (h : Z ⟶ N) : (abelian A).IsInflation (kernel.ι h) :=
      (abelian_isInflation_iff _).2 inferInstance
    -- The sources and targets are values of `kernelFunctor`, `P.ι` and `forget` on objects, and
    -- agree with the kernels and the objects `X.left` only by unfolding these functors. So `rw`
    -- does not find the composites, and the lemmas on them are applied as terms.
    refine (congrArg (· ≫ ofInflation (kernel.ι Y.hom) (hι Y.hom)) (map_map_homMk _ _ _ _ _)).trans
      ((homMk_comp_ofInflation _ _ (hι Y.hom)).trans (Eq.symm ?_))
    refine (congrArg (· ≫ homMk p hp i hi)
      (homMk_id_left ((abelian A).isDeflation_id _) _ (hι X.hom)).symm).trans
        ((homMk_comp_homMk _ (hι X.hom) hp hi sq).trans ?_)
    exact homMk_eq_homMk_iff.2 ⟨Iso.refl _, by simp, by simp⟩

/-- The component of `kernelFunctorToForget` at `h : X ⟶ N` is the inclusion of the kernel of `h`
in `X`. -/
@[simp]
theorem kernelFunctorToForget_app (hW : W ≤ P.monoModSerre) (X : SpanOver (abelian A) W N) :
    (kernelFunctorToForget P hW).app X = ofInflation (X := kernel X.hom) (Y := X.left)
      (kernel.ι X.hom) ((abelian_isInflation_iff _).2 inferInstance) :=
  (rfl)

end SpanOver

end TauCeti.ExactStructure.QConstruction
