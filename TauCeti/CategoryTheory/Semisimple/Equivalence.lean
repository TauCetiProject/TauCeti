/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import TauCeti.CategoryTheory.Semisimple.Multiplicity
import TauCeti.CategoryTheory.Semisimple.EndRing

/-!
# Functors and simple objects in semisimple categories

An equivalence between finite semisimple abelian categories transports the decomposition
multiplicity function along the induced equivalence of simple isomorphism classes. Thus the
multiplicity of a simple class is intrinsic to the category and does not depend on a chosen
equivalent presentation.

## Main results

* `CategoryTheory.Functor.essSurj_of_simple_mem_essImage`: it suffices to lift simple objects
  to prove essential surjectivity when the target is finite semisimple and the functor preserves
  finite biproducts.
* `CategoryTheory.Functor.simpleClassesEmbedding`: the injection on simple classes induced by a
  fully faithful functor into a category in which monomorphisms split.
* `TauCeti.simpleMultiplicities_map_equivalence`: the whole finitely supported multiplicity
  function is transported along an equivalence.
* `TauCeti.simpleMultiplicities_map_equivalence_apply`: the corresponding pointwise formula.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

/-- A functor preserving finite biproducts into a finite semisimple category is essentially
surjective if every simple target object is in its essential image. This also covers the zero
object by preservation of the empty biproduct. -/
theorem CategoryTheory.Functor.essSurj_of_simple_mem_essImage
    {C : Type*} [Category* C] [HasZeroMorphisms C] [HasFiniteBiproducts C]
    {D : Type*} [Category* D] [Abelian D] [TauCeti.IsFiniteSemisimpleCategory D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteBiproducts F]
    (h : ∀ Y : D, Simple Y → F.essImage Y) : F.EssSurj := by
  classical
  let := Abelian.hasFiniteBiproducts (C := D)
  refine ⟨fun Y ↦ ?_⟩
  let S := TauCeti.IsFiniteSemisimpleCategory.chosenSimpleFamily Y
  choose X e using fun i ↦ h (S i) inferInstance
  exact ⟨⨁ X, ⟨F.mapBiproduct X ≪≫ biproduct.mapIso (fun i ↦ (e i).some) ≪≫
    (TauCeti.IsFiniteSemisimpleCategory.chosenSimpleIso Y).symm⟩⟩

namespace CategoryTheory.Functor

open TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [HasKernels C]
  {D : Type*} [Category* D] [HasZeroMorphisms D] [SplitMonoCategory D]
  (F : C ⥤ D) [F.Full] [F.Faithful]

/-- A fully faithful functor into a category with split monomorphisms embeds the simple
isomorphism classes of its source into those of its target. -/
def simpleClassesEmbedding : SimpleClasses C ↪ SimpleClasses D where
  toFun S :=
    have := F.simple_obj_of_splitMonoCategory S.repr
    SimpleClasses.classOf (F.obj S.repr)
  inj' := fun {S T} h ↦ by
    have := F.simple_obj_of_splitMonoCategory S.repr
    have := F.simple_obj_of_splitMonoCategory T.repr
    exact (SimpleClasses.eq_iff_nonempty_iso S T).2
      (((SimpleClasses.classOf_eq_iff_nonempty_iso _ _).1 h).map F.preimageIso)

/-- The representative of the image simple class is isomorphic to the functor's image of the
source representative. -/
def simpleClassesEmbeddingReprIso (S : SimpleClasses C) :
    (F.simpleClassesEmbedding S).repr ≅ F.obj S.repr :=
  have := F.simple_obj_of_splitMonoCategory S.repr
  SimpleClasses.classOfReprIso _

end CategoryTheory.Functor

namespace TauCeti

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- An equivalence transports the simple multiplicity function along its equivalence of simple
isomorphism classes. -/
@[simp]
theorem simpleMultiplicities_map_equivalence (e : C ≌ D) (X : C) :
    Finsupp.equivMapDomain (SimpleClasses.equiv e) (simpleMultiplicities X) =
      @simpleMultiplicities D _ _ (IsFiniteSemisimpleCategory.of_equivalence e)
        (e.functor.obj X) := by
  classical
  let _ := IsFiniteSemisimpleCategory.of_equivalence e
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp
    (IsFiniteSemisimpleCategory.isSemisimpleObject X)
  let := hι
  let := hf
  let := hbf
  let hfe : ∀ i, Simple (e.functor.obj (f i)) := fun i ↦ simple_obj e.functor (f i)
  let _ := hfe
  have := preservesBiproduct_of_preservesProduct e.functor (f := f)
  rw [simpleMultiplicities_eq_of_iso_biproduct f d,
    simpleMultiplicities_eq_of_iso_biproduct (fun i ↦ e.functor.obj (f i))
      (e.functor.mapIso d ≪≫ e.functor.mapBiproduct f)]
  rw [← Finsupp.domCongr_apply, map_sum]
  simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
    SimpleClasses.equiv_apply_classOf]

/-- The multiplicity of a simple class is unchanged after transporting both the object and the
class along an equivalence. -/
@[simp]
theorem simpleMultiplicities_map_equivalence_apply (e : C ≌ D) (X : C)
    (S : SimpleClasses C) :
    @simpleMultiplicities D _ _ (IsFiniteSemisimpleCategory.of_equivalence e)
        (e.functor.obj X) (SimpleClasses.equiv e S) =
      simpleMultiplicities X S := by
  let _ := IsFiniteSemisimpleCategory.of_equivalence e
  have h := congrArg (fun m ↦ m (SimpleClasses.equiv e S))
    (simpleMultiplicities_map_equivalence e X)
  simpa only [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] using h.symm

end TauCeti
