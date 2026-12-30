/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.Order.Interval.Basic
public import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# The layers of an object of an abelian category

Let `P` be a property of objects of an abelian category. A *layer* of an object `X` with respect to
`P` is a pair of subobjects `X₀ ≤ X₁` of `X` whose quotient `X₁ / X₀` has `P`. Layers are ordered as
intervals of subobjects: `(X₀, X₁) ≤ (X₀', X₁')` means `X₀' ≤ X₀` and `X₁ ≤ X₁'`.

If `P` is closed under subobjects, a morphism `f : X ⟶ Y` pulls layers of `Y` back to layers of `X`,
since `f⁻¹ Y₁ / f⁻¹ Y₀` embeds in `Y₁ / Y₀`. If `f` is a monomorphism, it also maps layers of `X` to
layers of `Y`, with the same quotient. If moreover `P` is closed under binary products and
`g : X ⟶ Z` is a morphism to an object with `P`, then `(X₀ ⊓ ker g, X₁)` is a layer for every layer
`(X₀, X₁)`, since its quotient embeds in `X₁ / X₀ ⊞ Z`.

For a monomorphism `f : X ⟶ Y` with image `ker g`, where `g : Y ⟶ Z` and `Z` has `P`, these
operations are related by the inequalities

`(Y₀, Y₁) ≤ (Y₀ ⊓ ker g, Y₁) ≥ (Y₀ ⊓ ker g, Y₁ ⊓ ker g)`,

in which the last layer is the image under `f` of a layer of `X`. Quillen uses them to contract the
partially ordered set of layers of an object with a finite filtration whose factors have `P`.

## Main definitions

* `CategoryTheory.ObjectProperty.Layer`: the partially ordered set of layers of an object.
* `CategoryTheory.ObjectProperty.Layer.comap`, `CategoryTheory.ObjectProperty.Layer.map`: the
  preimage of a layer under a morphism, and the image of a layer under a monomorphism.
* `CategoryTheory.ObjectProperty.Layer.infKernel`: the layer `(X₀ ⊓ ker g, X₁)`.

## Main results

* `CategoryTheory.ObjectProperty.prop_cokernel_ofLE_iff`: whether `(X₀, X₁)` is a layer can be
  tested on any object presented as the quotient `X₁ / X₀`.
* `CategoryTheory.ObjectProperty.Layer.ext` and `CategoryTheory.ObjectProperty.Layer.le_iff`:
  equality and order of layers in terms of their two subobjects.
* `CategoryTheory.ObjectProperty.Layer.le_infKernel` and
  `CategoryTheory.ObjectProperty.Layer.map_comap_le_infKernel`: the inequalities above.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §5, proof of Theorem 4.
-/

public section

open CategoryTheory Limits TauCeti

universe v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C) {X Y N : C}

/-- The *layers* of `X` with respect to `P`: the pairs of subobjects `X₀ ≤ X₁` of `X` whose quotient
`X₁ / X₀` has `P`, with `(X₀, X₁) ≤ (X₀', X₁')` when `X₀' ≤ X₀` and `X₁ ≤ X₁'`. -/
abbrev Layer (X : C) : Type max u v :=
  {I : NonemptyInterval (Subobject X) // P (cokernel (Subobject.ofLE I.fst I.snd I.fst_le_snd))}

variable {P}

/-- The quotient `K / I` has `P` exactly when any object presented by `I ≤ K` has `P`. -/
lemma prop_cokernel_ofLE_iff [P.IsClosedUnderIsomorphisms] (S : SubquotientPresentation X Y)
    {I K : Subobject X} (h : I ≤ K) (hB : S.B = I) (hZ : S.Z = K) :
    P (cokernel (Subobject.ofLE I K h)) ↔ P Y := by
  subst hB hZ
  exact P.prop_iff_of_iso S.iso

/-- Let `P` be closed under subobjects, `I ≤ K`, and `g : K ⟶ Y` a morphism such that `t ≫ g = 0`
exactly when `t` lands in `I`. If `Y` has `P`, then so has `K / I`, which embeds in `Y`. -/
lemma prop_cokernel_ofLE_of_factors_iff_comp_eq_zero [P.IsClosedUnderSubobjects]
    {I K : Subobject X} (h : I ≤ K) (g : (K : C) ⟶ Y)
    (hg : ∀ ⦃T : C⦄ (t : T ⟶ K), t ≫ g = 0 ↔ I.Factors (t ≫ K.arrow)) (hY : P Y) :
    P (cokernel (Subobject.ofLE I K h)) := by
  refine (prop_cokernel_ofLE_iff (.ofEpi h (factorThruImage g) ?_) h rfl rfl).2
    (P.prop_of_mono (image.ι g) hY)
  refine le_antisymm (Subobject.le_of_factors ?_) (le_kernelSubobject _ _ ?_)
  · rw [pullback_factors_iff, ← hg]
    have h₀ : (kernelSubobject (factorThruImage g)).arrow ≫ factorThruImage g ≫ image.ι g = 0 := by
      rw [kernelSubobject_arrow_comp_assoc, zero_comp]
    rwa [image.fac] at h₀
  · rw [← cancel_mono (image.ι g), Category.assoc, image.fac, zero_comp, hg,
      ← pullback_factors_iff]
    exact Subobject.factors_self _

/-- Let `P` be closed under subobjects, and let `N` be presented as a subquotient `K / I` of `Y`. If
`N` has `P`, then `f⁻¹ K / f⁻¹ I` has `P`. -/
lemma prop_cokernel_ofLE_pullback [P.IsClosedUnderSubobjects] (f : X ⟶ Y)
    (S : SubquotientPresentation Y N) (hN : P N)
    (h : (Subobject.pullback f).obj S.B ≤ (Subobject.pullback f).obj S.Z) :
    P (cokernel (Subobject.ofLE _ _ h)) :=
  prop_cokernel_ofLE_of_factors_iff_comp_eq_zero h (Subobject.pullbackπ f S.Z ≫ S.π) (fun T t ↦ by
    rw [← Category.assoc, ← S.factors_B_iff, pullback_factors_iff, Category.assoc, Category.assoc,
      (Subobject.isPullback f S.Z).w]) hN

/-- Let `P` be closed under isomorphisms, `f` a monomorphism, and `N` presented as a subquotient
`K / I` of `X`. If `N` has `P`, then `f K / f I` has `P`. -/
lemma prop_cokernel_ofLE_map [P.IsClosedUnderIsomorphisms] (f : X ⟶ Y) [Mono f]
    (S : SubquotientPresentation X N) (hN : P N)
    (h : (Subobject.map f).obj S.B ≤ (Subobject.map f).obj S.Z) :
    P (cokernel (Subobject.ofLE _ _ h)) :=
  (prop_cokernel_ofLE_iff ((SubquotientPresentation.ofMono f).trans S) h
    (by simp) (by simp)).2 hN

/-- Let `P` be closed under subobjects and binary products, and let `N` be presented as a
subquotient `K / I` of `X`. If `N` has `P`, and `g` is a morphism to an object with `P`, then
`K / (I ⊓ ker g)` has `P`. -/
lemma prop_cokernel_ofLE_inf_kernelSubobject [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderBinaryProducts] (S : SubquotientPresentation X N) (hN : P N) (g : X ⟶ Y)
    (hY : P Y) (h : S.B ⊓ kernelSubobject g ≤ S.Z) : P (cokernel (Subobject.ofLE _ _ h)) :=
  prop_cokernel_ofLE_of_factors_iff_comp_eq_zero h (biprod.lift S.π (S.Z.arrow ≫ g)) (fun T t ↦ by
      rw [Subobject.inf_factors, kernelSubobject_factors_iff, S.factors_B_iff, Category.assoc]
      refine ⟨fun h₀ ↦ ⟨by simpa using h₀ =≫ biprod.fst, by simpa using h₀ =≫ biprod.snd⟩,
        fun ⟨h₁, h₂⟩ ↦ ?_⟩
      apply biprod.hom_ext <;> simpa)
    (P.prop_biprod_of_isClosedUnderBinaryProducts hN hY)

namespace Layer

section Basic

/-- Two layers are equal if both their subobjects are. -/
@[ext]
lemma ext {I J : P.Layer X} (h₀ : I.val.fst = J.val.fst) (h₁ : I.val.snd = J.val.snd) : I = J :=
  Subtype.ext (NonemptyInterval.ext (Prod.ext h₀ h₁))

/-- The order on layers: `(X₀, X₁) ≤ (X₀', X₁')` exactly when `X₀' ≤ X₀` and `X₁ ≤ X₁'`. -/
lemma le_iff {I J : P.Layer X} : I ≤ J ↔ J.val.fst ≤ I.val.fst ∧ I.val.snd ≤ J.val.snd :=
  Subtype.coe_le_coe.symm.trans NonemptyInterval.le_def

/-- A zero object has at most one layer. -/
lemma subsingleton_of_isZero (hX : IsZero X) : Subsingleton (P.Layer X) := by
  have := Subobject.subsingleton_of_isZero hX
  exact ⟨fun _ _ ↦ Layer.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- If `P` contains zero, then every object has a layer, for instance `(⊥, ⊥)`. -/
instance [P.ContainsZero] [P.IsClosedUnderIsomorphisms] : Nonempty (P.Layer X) :=
  have : IsIso (Subobject.ofLE (⊥ : Subobject X) ⊥ le_rfl) := by
    rw [Subobject.ofLE_refl]
    infer_instance
  ⟨.pure ⊥, P.prop_of_isZero (isZero_cokernel_of_epi (Subobject.ofLE ⊥ ⊥ le_rfl))⟩

end Basic

section Comap

variable [P.IsClosedUnderSubobjects] (f : X ⟶ Y)

/-- The preimage `(f⁻¹ Y₀, f⁻¹ Y₁)` of a layer `(Y₀, Y₁)` of `Y` under a morphism `f : X ⟶ Y`. -/
noncomputable def comap : P.Layer Y →o P.Layer X where
  toFun I := ⟨I.val.map (Subobject.pullback f).toOrderHom,
    prop_cokernel_ofLE_pullback f (.quotient _ _ I.val.fst_le_snd) I.property _⟩
  monotone' _ _ h :=
    le_iff.2 ⟨(Subobject.pullback f).monotone (le_iff.1 h).1,
      (Subobject.pullback f).monotone (le_iff.1 h).2⟩

@[simp]
lemma comap_fst (I : P.Layer Y) :
    (comap f I).val.fst = (Subobject.pullback f).obj I.val.fst := (rfl)

@[simp]
lemma comap_snd (I : P.Layer Y) :
    (comap f I).val.snd = (Subobject.pullback f).obj I.val.snd := (rfl)

end Comap

section Map

variable [P.IsClosedUnderIsomorphisms] (f : X ⟶ Y) [Mono f]

/-- The image `(f X₀, f X₁)` of a layer `(X₀, X₁)` of `X` under a monomorphism `f : X ⟶ Y`. -/
noncomputable def map : P.Layer X →o P.Layer Y where
  toFun I := ⟨I.val.map (Subobject.map f).toOrderHom,
    prop_cokernel_ofLE_map f (.quotient _ _ I.val.fst_le_snd) I.property _⟩
  monotone' _ _ h :=
    le_iff.2 ⟨(Subobject.map f).monotone (le_iff.1 h).1, (Subobject.map f).monotone (le_iff.1 h).2⟩

@[simp]
lemma map_fst (I : P.Layer X) : (map f I).val.fst = (Subobject.map f).obj I.val.fst := (rfl)

@[simp]
lemma map_snd (I : P.Layer X) : (map f I).val.snd = (Subobject.map f).obj I.val.snd := (rfl)

end Map

section InfKernel

variable [P.IsClosedUnderSubobjects] [P.IsClosedUnderBinaryProducts] (g : X ⟶ Y) (hY : P Y)

/-- The layer `(X₀ ⊓ ker g, X₁)` attached to a layer `(X₀, X₁)` of `X` and a morphism `g` from `X`
to an object with `P`. -/
noncomputable def infKernel : P.Layer X →o P.Layer X where
  toFun I := ⟨⟨(I.val.fst ⊓ kernelSubobject g, I.val.snd), inf_le_left.trans I.val.fst_le_snd⟩,
    prop_cokernel_ofLE_inf_kernelSubobject (.quotient _ _ I.val.fst_le_snd) I.property g hY _⟩
  monotone' _ _ h :=
    le_iff.2 ⟨inf_le_inf_right _ (le_iff.1 h).1, (le_iff.1 h).2⟩

@[simp]
lemma infKernel_fst (I : P.Layer X) :
    (infKernel g hY I).val.fst = I.val.fst ⊓ kernelSubobject g := (rfl)

@[simp]
lemma infKernel_snd (I : P.Layer X) : (infKernel g hY I).val.snd = I.val.snd := (rfl)

/-- Every layer `(X₀, X₁)` lies below `(X₀ ⊓ ker g, X₁)`. -/
lemma le_infKernel (I : P.Layer X) : I ≤ infKernel g hY I :=
  le_iff.2 ⟨by simp, by simp⟩

/-- If the monomorphism `f` has image `ker g`, then the layer `(X₀ ⊓ ker g, X₁ ⊓ ker g)`, which is
the image under `f` of the preimage of `(X₀, X₁)`, lies below `(X₀ ⊓ ker g, X₁)`. -/
lemma map_comap_le_infKernel {W : C} (f : W ⟶ X) [Mono f]
    (hfg : Subobject.mk f = kernelSubobject g) (I : P.Layer X) :
    map f (comap f I) ≤ infKernel g hY I := by
  have h (S : Subobject X) :
      (Subobject.map f).obj ((Subobject.pullback f).obj S) = S ⊓ kernelSubobject g := by
    rw [← hfg, ← Subobject.exists_pullback_eq_inf_of_mono, Subobject.exists_iso_map]
  exact le_iff.2 ⟨by simp [h], by simp [h]⟩

end InfKernel

end Layer

end CategoryTheory.ObjectProperty
