/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Action
public import TauCeti.CategoryTheory.Adjunction.Representable
public import TauCeti.CategoryTheory.EffectiveEpi.Representable
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Yoneda
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Finite-stage representability over algebraic extensions

The descent datum on a representative of a restricted fpqc sheaf is
effective over a finite intermediate field if the representative over
the algebraic extension is finitely presented. The representative at
that stage uses the original classifying maps after extension of scalars.
-/

public section

open CategoryTheory Limits Opposite TauCeti
open TauCeti.IntermediateField

namespace AlgebraicGeometry

universe u v

section Fields

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- A quasi-compact, locally finite-type representative of an fpqc sheaf over an algebraic
field extension descends to a finite intermediate field. The comparison identifies the
pullback representation with the original representation over the extension. -/
theorem exists_finiteSubextension_representableBy {P : (Over (Spec (.of K)))ᵒᵖ ⥤ Type v}
    (hP : ∀ E : FiniteSubextension K L, Presieve.IsSheaf
      (Scheme.fpqcTopology.over (Spec (.of E.val)))
      ((Over.map (Spec.algebraMap K E.val)).op ⋙ P))
    {X : Over (Spec (.of L))}
    (e : ((Over.map (Spec.algebraMap K L)).op ⋙ P).RepresentableBy X)
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    ∃ (F : FiniteSubextension K L) (Y : Over (Spec (.of F.val)))
      (e₀ : ((Over.map (Spec.algebraMap K F.val)).op ⋙ P).RepresentableBy Y)
      (i : X ≅ (Over.pullback (Spec.algebraMap F.val L)).obj Y),
        ((Over.mapPullbackAdj (Spec.algebraMap F.val L)).representableByComp e₀).ofIsoObj i =
          e.inTower (Spec.algebraMap_comp_algebraMap K F.val L) := by
  obtain ⟨E, Y, g, hg, _, _, a, ha⟩ := X.hom.exists_isPullback_finiteSubextension K L
  have : LocallyOfFinitePresentation g := hg
  obtain ⟨F, hEF, hact⟩ := exists_finiteSubextension_action_invariant
    e.descentDatum E g a ha.w
  let r := Spec.algebraMap F.val L
  let : Algebra E.val F.val := (_root_.IntermediateField.inclusion hEF).toRingHom.toAlgebra
  let : IsScalarTower E.val F.val L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let χ := Spec.algebraMap E.val F.val
  have hχ : r ≫ χ = Spec.algebraMap E.val L := Spec.algebraMap_comp_algebraMap E.val F.val L
  let G : Over (Spec (.of F.val)) := Over.mk (pullback.snd g χ)
  have h₀ : a ≫ g = (X.hom ≫ r) ≫ χ := by
    rw [ha.w, Category.assoc, hχ]
  let b := pullback.lift a (X.hom ≫ r) h₀
  have hb : b ≫ G.hom = X.hom ≫ r := pullback.lift_snd _ _ _
  have hb' : IsPullback b X.hom G.hom r := IsPullback.of_right
    (by rw [pullback.lift_fst, hχ]; exact ha) hb (IsPullback.of_hasPullback g χ)
  let e' := e.inTower (Spec.algebraMap_comp_algebraMap K F.val L)
  let i : X ≅ (Over.pullback r).obj G := Over.isoMk hb'.isoPullback
    (by exact hb'.isoPullback_hom_snd)
  have hi : i.hom.left ≫ pullback.fst G.hom r = b := hb'.isoPullback_hom_fst
  have hcomp : e'.descentDatum.act ≫ b = pullback.snd r (X.hom ≫ r) ≫ b := by
    apply pullback.hom_ext
    · have hf : b ≫ pullback.fst g χ = a := pullback.lift_fst _ _ _
      rw [Category.assoc, Category.assoc, hf, Functor.RepresentableBy.inTower_descentDatum_act]
      exact hact (pullback.fst r (X.hom ≫ r)) (pullback.snd r (X.hom ≫ r)) pullback.condition
    -- The second projection of the comparison target is the structure map of `G`.
    · change (e'.descentDatum.act ≫ b) ≫ G.hom =
        (pullback.snd r (X.hom ≫ r) ≫ b) ≫ G.hom
      rw [Category.assoc, Category.assoc, hb, e'.descentDatum.act_hom_assoc]
      exact pullback.condition
  have hInvariant : e'.descentDatum.act ≫ i.hom.left ≫ pullback.fst G.hom r =
      pullback.snd r (X.hom ≫ r) ≫ i.hom.left ≫ pullback.fst G.hom r := by
    rw [hi]
    exact hcomp
  let d := DescentDatum.Hom.toBaseChange (p := r) (Y := G) e'.descentDatum i.hom hInvariant
  have hd : d.hom = i.hom := DescentDatum.Hom.toBaseChange_hom _ _ _
  have : IsIso d.hom := by
    rw [hd]
    infer_instance
  have : Flat r := inferInstanceAs (Flat (Spec.algebraMap F.val L))
  have : Surjective r := inferInstanceAs (Surjective (Spec.algebraMap F.val L))
  let e₀ := e'.descend (r.isSheafFor_singleton_counit_fpqc (hP F)) d.inv
  let e₁ := (Over.mapPullbackAdj r).representableByComp e₀
  refine ⟨F, G, e₀, e'.uniqueUpToIso e₁, ?_⟩
  exact e'.ofIsoObj_uniqueUpToIso e₁

end Fields

end AlgebraicGeometry
