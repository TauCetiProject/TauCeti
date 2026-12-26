/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Retract
public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Final.Nerve
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Final

/-!
# Right Kan extensions along a retract-dense functor

Let `F : C ⥤ D` be a fully faithful functor of small categories such that every object of `D` is a
retract of an object in the image of `F`, and let `X` be a quasicategory. Every map `G` from the
nerve of `D` to `X` is a pointwise right Kan extension of its restriction to the nerve of `C`,
without any assumption on limits in `X`. So such a `G` is determined, vertex by vertex and up to
equivalence, by its restriction (`SSet.IsRightKanExtension.exists_edge_isEquivalence`). The main
example is the inclusion of `C` into its Karoubi envelope. For the walking idempotent this says that
a splitting of a homotopy-coherent idempotent is a limit of the idempotent.

The reason is that, for an object `P` of `D`, the objects under `P` that come from `C` are coinitial
among all objects under `P`: an arrow `P ⟶ Q` factors through an object of `C` of which `Q` is a
retract.

## Main results

* `CategoryTheory.Functor.isRightKanExtension_nerveMap_of_retract`: every map on the nerve of `D` is
  a right Kan extension of its restriction along `F`.
* `SSet.isRightKanExtension_nerveMap_toKaroubi`: functors on the nerve of a Karoubi envelope are
  right Kan extensions of their restrictions.

## References

* J. Lurie, *Higher Topos Theory*, §4.4.5 and §5.1.4.
-/

public section

universe u

open CategoryTheory Idempotents MonoidalCategory CartesianMonoidalCategory Opposite SSet Simplicial

namespace SSet

variable {C D : Type u} [Category.{u} C] [Category.{u} D] {X : SSet.{u}} [Quasicategory X]

/-- **Maps are right Kan extensions of their restrictions along retract-dense functors.** Let
`F : C ⥤ D` be a fully faithful functor of small categories such that every object of `D` is a
retract of some `F.obj c`. Let `G` be a map from the nerve of `D` to a quasicategory `X`, with
restriction `H` to the nerve of `C`. Then `G`, with the constant homotopy, is a pointwise right Kan
extension of `H`. -/
theorem _root_.CategoryTheory.Functor.isRightKanExtension_nerveMap_of_retract (F : C ⥤ D)
    [F.Full] [F.Faithful] (hF : ∀ d, ∃ c, Nonempty (Retract d (F.obj c)))
    {X : SSet.{u}} [Quasicategory X] {H : nerve C ⟶ X} (G : nerve D ⟶ X)
    (h : nerveMap F ≫ G = H) :
    IsRightKanExtension (nerveMap F)
      (.mk' (fst _ _ ≫ H) (by simp [h]) (by simp) : Homotopy (nerveMap F ≫ G) H) := by
  refine (isRightKanExtension_strict_iff h).2 fun b ↦ ?_
  obtain ⟨P, rfl⟩ := nerveEquiv.symm.surjective b
  refine comma.isLimit_pointwiseCone_of_isFinal_op ?_ G h
  rw [← isFinal_precomp_iff_of_rlp_monomorphisms
      (MorphismProperty.rlp_of_isIso _ (opFunctor.map (F.nerveCommaIso P).hom)),
    ← Functor.map_comp, Functor.nerveCommaIso_hom_toCoslice, Functor.map_comp,
    isFinal_postcomp_iff_of_rlp_monomorphisms (MorphismProperty.rlp_of_isIso _ _),
    Functor.isFinal_opFunctor_map_nerveMap_iff]
  exact Functor.isFinal_nerveMap_pre_op_of_retract F hF P

/-- **Functors on a Karoubi envelope are right Kan extensions of their restrictions.** Let `X` be a
quasicategory and let `G` be a map to `X` from the nerve of the Karoubi envelope of a small category
`C`, with restriction `H` to the nerve of `C`. Then `G`, with the constant homotopy, is a pointwise
right Kan extension of `H`. -/
theorem isRightKanExtension_nerveMap_toKaroubi {H : nerve C ⟶ X} (G : nerve (Karoubi C) ⟶ X)
    (h : nerveMap (toKaroubi C) ≫ G = H) :
    IsRightKanExtension (nerveMap (toKaroubi C))
      (.mk' (fst _ _ ≫ H) (by simp [h]) (by simp) : Homotopy (nerveMap (toKaroubi C) ≫ G) H) :=
  (toKaroubi C).isRightKanExtension_nerveMap_of_retract (fun P ↦ ⟨P.X, ⟨P.retract⟩⟩) G h

end SSet
