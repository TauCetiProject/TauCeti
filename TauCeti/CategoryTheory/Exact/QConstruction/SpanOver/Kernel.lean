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

* `TauCeti.ExactStructure.QConstruction.kernelMap`: the morphism of kernels, in the full subcategory
  on `P`.
* `TauCeti.ExactStructure.QConstruction.kernelHom`: the Q-morphism of kernels of a Q-morphism
  over `N`.
* `TauCeti.ExactStructure.QConstruction.SpanOver.kernelFunctor`: the kernel functor.
* `TauCeti.ExactStructure.QConstruction.SpanOver.kernelFunctorToMap`: for `g : N ⟶ N'`, the
  inflations `kernel h ↣ kernel (h ≫ g)` as a natural transformation.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §5, proof of Theorem 5.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V,
  Section 5, proof of the Abelian Localization Theorem 5.1.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti.ExactStructure.QConstruction

variable {A : Type u} [Category.{v} A] [Abelian A] {P : ObjectProperty A} {N N' : A}

/-! ### Morphisms of kernels -/

section KernelMap

variable {X Y Z N₁ N₂ N₃ : A} {h : X ⟶ N₁} {k : Y ⟶ N₂} {l : Z ⟶ N₃}

/-- Let `h : X ⟶ N₁` and `k : Y ⟶ N₂` have kernels in `P`. A morphism `f : X ⟶ Y` which carries the
kernel of `h` into that of `k` induces a morphism of the full subcategory on `P`. -/
noncomputable def kernelMap (hh : P (kernel h)) (hk : P (kernel k)) (f : X ⟶ Y)
    (w : kernel.ι h ≫ f ≫ k = 0) :
    (⟨kernel h, hh⟩ : P.FullSubcategory) ⟶ ⟨kernel k, hk⟩ :=
  P.homMk (kernel.lift k (kernel.ι h ≫ f) (by rw [Category.assoc, w]))

/-- The morphism of kernels is the restriction of the given morphism. -/
@[reassoc (attr := simp)]
theorem kernelMap_hom_ι (hh : P (kernel h)) (hk : P (kernel k)) (f : X ⟶ Y)
    (w : kernel.ι h ≫ f ≫ k = 0) :
    (kernelMap hh hk f w).hom ≫ kernel.ι k = kernel.ι h ≫ f :=
  kernel.lift_ι _ _ _

/-- Morphisms to a kernel, in the full subcategory on `P`, agree when they do so after the inclusion
of the kernel. -/
theorem hom_kernel_ext {K : P.FullSubcategory} {hk : P (kernel k)}
    {a b : K ⟶ ⟨kernel k, hk⟩} (h : a.hom ≫ kernel.ι k = b.hom ≫ kernel.ι k) : a = b :=
  ObjectProperty.hom_ext _ ((cancel_mono (kernel.ι k)).1 h)

/-- The identity induces the identity of the kernel. -/
@[simp]
theorem kernelMap_id (hh : P (kernel h)) :
    kernelMap hh hh (𝟙 X) (by simp) = 𝟙 _ :=
  hom_kernel_ext (by simp)

/-- Morphisms of kernels compose. -/
@[reassoc (attr := simp)]
theorem kernelMap_comp (hh : P (kernel h)) (hk : P (kernel k)) (hl : P (kernel l)) (f : X ⟶ Y)
    (w : kernel.ι h ≫ f ≫ k = 0) (g : Y ⟶ Z) (w' : kernel.ι k ≫ g ≫ l = 0) :
    kernelMap hh hk f w ≫ kernelMap hk hl g w' = kernelMap hh hl (f ≫ g)
      (by rw [Category.assoc, ← kernelMap_hom_ι_assoc hh hk f w, w', comp_zero]) :=
  hom_kernel_ext (by simp)

/-- A monomorphism induces a monomorphism of kernels. -/
instance mono_kernelMap (hh : P (kernel h)) (hk : P (kernel k)) (f : X ⟶ Y)
    (w : kernel.ι h ≫ f ≫ k = 0) [Mono f] : Mono (kernelMap hh hk f w) where
  right_cancellation a b hab := hom_kernel_ext <| (cancel_mono f).1 <| by
    simpa using congr($(hab).hom ≫ kernel.ι k)

/-- The kernel of `f ≫ k` is the preimage of the kernel of `k`, so an epimorphism `f` induces an
epimorphism from the first kernel to the second. -/
theorem epi_kernelMap {h : X ⟶ N} {k : Y ⟶ N} (hh : P (kernel h)) (hk : P (kernel k)) (f : X ⟶ Y)
    [Epi f] (w : f ≫ k = h) : Epi (kernelMap hh hk f (by rw [w, kernel.condition])) := by
  subst w
  have sq := IsPullback.of_isLimit_kernelFork_comp (hig := kernel.condition k)
    (hk := kernel.condition (f ≫ k)) (kernelIsKernel k) (kernelIsKernel (f ≫ k))
    (kernelMap_hom_ι hh hk f (kernel.condition _))
  exact P.ι.epi_of_epi_map (Abelian.epi_fst_of_isLimit _ _ sq.isLimit)

/-- The kernels of the morphisms out of the corners of a pullback square form a pullback square, if
the kernel at the upper left corner consists of what the two projections carry to the other
kernels. -/
theorem isPullback_kernelMap {Q N₄ : A} {q : Q ⟶ N₄} {a : Q ⟶ X} {b : Q ⟶ Y} {i : X ⟶ Z}
    {p : Y ⟶ Z} (sq : IsPullback a b i p) (hq : P (kernel q)) (hh : P (kernel h))
    (hk : P (kernel k)) (hl : P (kernel l)) (wa : kernel.ι q ≫ a ≫ h = 0)
    (wb : kernel.ι q ≫ b ≫ k = 0) (wi : kernel.ι h ≫ i ≫ l = 0) (wp : kernel.ι k ≫ p ≫ l = 0)
    (H : ∀ ⦃T : A⦄ (t : T ⟶ Q), t ≫ a ≫ h = 0 → t ≫ b ≫ k = 0 → t ≫ q = 0) :
    IsPullback (kernelMap hq hh a wa) (kernelMap hq hk b wb) (kernelMap hh hl i wi)
      (kernelMap hk hl p wp) := by
  have w {T : P.FullSubcategory} {s : T ⟶ ⟨kernel h, hh⟩} {t : T ⟶ ⟨kernel k, hk⟩}
      (hst : s ≫ kernelMap hh hl i wi = t ≫ kernelMap hk hl p wp) :
      (s.hom ≫ kernel.ι h) ≫ i = (t.hom ≫ kernel.ι k) ≫ p := by
    simpa using congr($(hst).hom ≫ kernel.ι l)
  refine ⟨⟨by simp [sq.w]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ P.homMk (kernel.lift q (sq.lift _ _ (w s.condition)) (H _ (by simp) (by simp))))
    (fun s ↦ hom_kernel_ext (by simp)) (fun s ↦ hom_kernel_ext (by simp))
    fun s m h₁ h₂ ↦ hom_kernel_ext (sq.hom_ext ?_ ?_)⟩⟩
  · simpa using congr($(h₁).hom ≫ kernel.ι h)
  · simpa using congr($(h₂).hom ≫ kernel.ι k)

end KernelMap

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

/-- The kernel of a morphism `z` lies in `P` if `z` is the restriction to a subobject of a morphism
with kernel in `P`. -/
private theorem prop_kernel_of_mono (hk : P (kernel k)) (i : M ⟶ Y) [Mono i] {z : M ⟶ N}
    (w : i ≫ k = z) : P (kernel z) :=
  P.prop_of_mono (kernel.map z k i (𝟙 N) (by simp [w])) hk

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
    (prop_kernel_of_mono hk i w.symm) hz' rfl w.symm wp' wi'⟩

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
  have hz := prop_kernel_of_mono hk i hf'.symm
  have hz' := prop_kernel_of_mono hl j hg'.symm
  have w : pullback.fst i q ≫ p ≫ h = pullback.snd i q ≫ q ≫ k := by
    rw [hf', pullback.condition_assoc]
  have hy : P (kernel (pullback.fst i q ≫ p ≫ h)) :=
    have : Mono (pullback.snd i q) := inferInstance
    prop_kernel_of_mono hz' (pullback.snd i q) w.symm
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
  have hz := prop_kernel_of_mono hk i w.symm
  have w' : i ≫ k ≫ g = (p ≫ h) ≫ g := by rw [w, Category.assoc]
  have hz' := prop_kernel_of_mono hk' i w'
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
@[expose, simps]
noncomputable def kernelFunctor (hW : W ≤ P.monoModSerre) :
    SpanOver (abelian A) W N ⥤ (abelian P.FullSubcategory).QConstruction where
  obj X := QConstruction.mk _ ⟨kernel X.hom, prop_kernel P hW X⟩
  map {X Y} f := kernelHom (prop_kernel P hW X) (prop_kernel P hW Y) f.hom f.isOver
  map_id _ := kernelHom_id _
  map_comp f g := kernelHom_comp _ _ _ f.isOver g.isOver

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
  naturality X Y f := kernelHom_comp_ofInflation (prop_kernel P hW X) (prop_kernel P hW Y)
    f.isOver g (prop_kernel P hW' ((map g hg).obj X)) (prop_kernel P hW' ((map g hg).obj Y))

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

end SpanOver

end TauCeti.ExactStructure.QConstruction
