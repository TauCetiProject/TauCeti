/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Monomorphism.Rigidity

/-!
# Lifting representatives through monomorphisms of stacks

A point of a stack is an equivalence class under comparison over common field extensions.
For a monomorphism `f : X ⟶ Y`, membership in the image on points already detects whether
a given representative lifts over its own field. In particular every representative of the
point of a residual gerbe factors through the gerbe (Stacks Project, Lemma 100.11.11).

* `IsMonomorphism.isFiberwiseEquiv_fst_of_mem_range_pointSetMap` identifies the pullback
  of the monomorphism to such a representative with the spectrum of its field.
* `IsMonomorphism.toPoint_mem_range_pointSetMap_iff` characterizes the image on points
  by the essential image on the original fibre.
* `IsMonomorphism.exists_comp_iso_iff_mem_range_pointSetMap` gives the factorization
  for a morphism from the spectrum of a field.
-/

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsMonomorphism

open _root_.AlgebraicGeometry SchPseudofunctor

universe u

variable {X Y : StackInGroupoids.{u}} {f : Hom X Y}

/-- Over any representative of a point in the image of a monomorphism, the projection
`Spec K ×_Y X ⟶ Spec K` is an equivalence. -/
theorem isFiberwiseEquiv_fst_of_mem_range_pointSetMap (hf : f.IsMonomorphism)
    (y : Y.toSchPseudofunctor.FieldValuedObject) (hy : y.toPoint ∈ Set.range (pointSetMap f)) :
    let p := (yonedaEquiv (Spec (.of y.K)) Y).inverse.obj y.obj
    IsFiberwiseEquiv (X := twoFiberProduct p f) (Stack.twoFiberProduct.fst.{u + 1, u} p f) := by
  intro p
  obtain ⟨q, hq⟩ := hy
  obtain ⟨x, rfl⟩ := FieldValuedObject.toPoint_surjective _ q
  rw [pointSetMap_toPoint, FieldValuedObject.toPoint_eq_iff, FieldValuedObject.related_iff] at hq
  obtain ⟨L, _, i, j, ⟨e⟩⟩ := hq
  -- Over the common field, 2-Yoneda evaluates p at Spec j as the restriction of y.
  -- The fibre of the 2-product is the categorical pullback of the component functors.
  let a := (Pseudofunctor.ofPresheaf.objEquiv.{u + 1}
    (P := CategoryTheory.yoneda.obj (Spec (.of y.K)))
    (op (Spec (.of L)))).symm (Spec.map (CommRingCat.ofHom j))
  exact hf.isFiberwiseEquiv_fst p (T := Spec (.of L))
    ⟨a, x.restrict i, e.symm ≪≫
      (f.naturalityObjIso (Spec.map (CommRingCat.ofHom i)).op.toLoc x.obj).symm⟩

/-- A field-valued object represents a point in the image of a monomorphism exactly when
it lifts up to isomorphism over its original field (Stacks Project, Lemma 100.11.11 for
the inclusion of a residual gerbe). -/
theorem toPoint_mem_range_pointSetMap_iff (hf : f.IsMonomorphism)
    (y : Y.toSchPseudofunctor.FieldValuedObject) :
    y.toPoint ∈ Set.range (pointSetMap f) ↔
      (f.app (.mk (op (Spec (.of y.K))))).toFunctor.essImage y.obj := by
  constructor
  · intro hy
    let T := Spec (CommRingCat.of y.K)
    let p := (yonedaEquiv T Y).inverse.obj y.obj
    have h := hf.isFiberwiseEquiv_fst_of_mem_range_pointSetMap y hy
    -- Lift the identity of Spec K along the first projection. Its composite with p
    -- evaluates to y via the counit of 2-Yoneda.
    let a := (Pseudofunctor.ofPresheaf.objEquiv.{u + 1}
      (P := CategoryTheory.yoneda.obj T) (op T)).symm (𝟙 T)
    obtain ⟨z, ⟨e⟩⟩ := ((isFiberwiseEquiv_iff _).1 h T).essSurj.mem_essImage a
    exact ⟨z.snd, ⟨z.iso.symm ≪≫ (p.app (.mk (op T))).toFunctor.mapIso e ≪≫
      (yonedaEquiv T Y).counitIso.app y.obj⟩⟩
  · rintro ⟨x, ⟨e⟩⟩
    refine ⟨X.toSchPseudofunctor.pointOfObject y.K (X.toSchPseudofunctor.moduliClass x), ?_⟩
    rw [pointSetMap_pointOfObject, Pseudofunctor.StrongTrans.moduliFunctorMap_app_moduliClass,
      Y.toSchPseudofunctor.moduliClass_eq_iff.mpr ⟨e⟩, pointOfObject_moduliClass]

/-- A morphism from the spectrum of a field factors up to 2-isomorphism through a
monomorphism precisely when the point it represents belongs to the image. -/
theorem exists_comp_iso_iff_mem_range_pointSetMap (hf : f.IsMonomorphism)
    {K : Type u} [Field K] (p :
      (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) :
    (∃ q : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ X.toSchPseudofunctor,
      Nonempty (q ≫ f ≅ p)) ↔
      FieldValuedObject.toPoint ⟨K, (yonedaEquiv (Spec (.of K)) Y).functor.obj p⟩ ∈
        Set.range (pointSetMap f) := by
  rw [hf.toPoint_mem_range_pointSetMap_iff]
  let T := Spec (CommRingCat.of K)
  -- Evaluation at the identity takes q ≫ f to the component of f applied to the
  -- evaluation of q, since composition of strong transformations is componentwise.
  constructor
  · rintro ⟨q, ⟨e⟩⟩
    exact ⟨(yonedaEquiv T X).functor.obj q, ⟨(yonedaEquiv T Y).functor.mapIso e⟩⟩
  · rintro ⟨x, ⟨e⟩⟩
    exact ⟨(yonedaEquiv T X).inverse.obj x, ⟨(yonedaEquiv T Y).functor.preimageIso
      ((f.app (.mk (op T))).toFunctor.mapIso ((yonedaEquiv T X).counitIso.app x) ≪≫ e)⟩⟩

end TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsMonomorphism
