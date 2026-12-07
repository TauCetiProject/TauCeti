/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Complexes of functors applied to short exact sequences

A complex `K` in a functor category `T ⥤ V` gives a functor `K.asFunctor` from `T` to complexes
in `V`. When every term `K.X i` is additive, so is `K.asFunctor` (for instance when `K` is
obtained by applying a bifunctor termwise to a complex), and when every term preserves
monomorphisms and the cokernel of `S.f`, it sends a short exact sequence `S` in `T` to a short
exact sequence of complexes (`HomologicalComplex.shortExact_map_asFunctor`).

For instance, tensoring a short exact sequence of modules termwise with a complex of projective
modules gives a short exact sequence of complexes.

In an abelian category `V`, homology in the functor category is computed objectwise: the functor
`t ↦ Hⁱ(K.asFunctor.obj t)` is isomorphic to the homology `K.homology i` of the complex of functors
(`HomologicalComplex.asFunctorCompHomologyFunctorIso`).
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {T V : Type*} [Category* T] [Category* V] {ι : Type*} {c : ComplexShape ι}

/-- A complex of additive functors gives an additive functor to complexes. -/
instance [Preadditive T] [Preadditive V] (K : HomologicalComplex (T ⥤ V) c)
    [∀ i, (K.X i).Additive] : K.asFunctor.Additive where
  map_add {_ _} f g := by
    ext i : 1
    exact (K.X i).map_add

/-- Regarding complexes of functors as functors to complexes is additive. -/
instance [Preadditive V] :
    (complexOfFunctorsToFunctorToComplex : HomologicalComplex (T ⥤ V) c ⥤ _).Additive where

/-- Applying a bifunctor `B` termwise to a complex gives a complex of additive functors when each
`B.obj X` is additive. -/
instance [Preadditive T] [Preadditive V] {D : Type*} [Category* D] [HasZeroMorphisms D]
    (B : D ⥤ T ⥤ V) [B.PreservesZeroMorphisms] [∀ X, (B.obj X).Additive]
    (K : HomologicalComplex D c) (i : ι) : (((B.mapHomologicalComplex c).obj K).X i).Additive :=
  inferInstanceAs (B.obj (K.X i)).Additive

/-- Applying a complex of additive functors to a short exact sequence `S` gives a short exact
sequence of complexes, provided every term preserves monomorphisms and the cokernel of `S.f`. -/
theorem shortExact_map_asFunctor [Abelian T] [Abelian V] (K : HomologicalComplex (T ⥤ V) c)
    [∀ i, (K.X i).Additive] {S : ShortComplex T} (hS : S.ShortExact)
    (hmono : ∀ i, (K.X i).PreservesMonomorphisms)
    (hcoker : ∀ i, PreservesColimit (parallelPair S.f 0) (K.X i)) :
    (S.map K.asFunctor).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  refine shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  have := hmono i
  -- In degree `i` the image of `S` is the image under the functor `K.X i`.
  exact .mk' (hS.exact.map_of_epi_of_preservesCokernel (K.X i) hS.epi_g (hcoker i))
    ((K.X i).map_mono S.f)
    (epi_of_isColimit_cofork (CokernelCofork.mapIsColimit _ hS.exact.gIsCokernel (K.X i)))

/-- Homology of a complex of functors with abelian values is computed objectwise: the functor
`t ↦ Hⁱ(K.asFunctor.obj t)` is the homology `K.homology i` in the functor category. At `t`
it is the comparison `ShortComplex.mapHomologyIso` for evaluation at `t`. -/
noncomputable def asFunctorCompHomologyFunctorIso [Abelian V] (K : HomologicalComplex (T ⥤ V) c)
    (i : ι) : K.asFunctor ⋙ homologyFunctor V c i ≅ K.homology i :=
  NatIso.ofComponents (fun t ↦ (K.sc i).mapHomologyIso ((evaluation T V).obj t)) fun {t t'} g ↦ by
    -- the map of `K.homology i` is the evaluation transformation at its homology object
    change _ = _ ≫ ((evaluation T V).map g).app (K.sc i).homology
    rw [NatTrans.app_homology]
    exact (Iso.hom_inv_id_assoc _ _).symm

/-- At `t`, the objectwise description of the homology of a complex of functors is the
comparison `ShortComplex.mapHomologyIso` for evaluation at `t`. -/
@[simp]
lemma asFunctorCompHomologyFunctorIso_app [Abelian V] (K : HomologicalComplex (T ⥤ V) c) (i : ι)
    (t : T) : (K.asFunctorCompHomologyFunctorIso i).app t =
      (K.sc i).mapHomologyIso ((evaluation T V).obj t) :=
  NatIso.ofComponents.app _ _ t

end HomologicalComplex
