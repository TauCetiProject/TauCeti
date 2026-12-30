/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentiallySmall
public import TauCeti.CategoryTheory.Linear.DeligneProduct.Basic

/-!
# Smallness of the linear tensor product of categories

The tensor category inherits local and essential smallness from its factors. In particular,
bimodules over two essentially small preadditive categories have projective resolutions in
the same value universe as one-sided modules.
-/

public section

open CategoryTheory

namespace TauCeti.LinearTensor

universe w

variable {R : Type*} [CommSemiring R]
  {C D : Type*} [Category* C] [Preadditive C] [Linear R C]
  [Category* D] [Preadditive D] [Linear R D]

instance [LocallySmall.{w} C] [LocallySmall.{w} D] : LocallySmall.{w} (LinearTensor R C D) where
  hom_small P Q := small_map (homEquiv P Q).toEquiv

instance [EssentiallySmall.{w} C] [EssentiallySmall.{w} D] :
    EssentiallySmall.{w} (LinearTensor R C D) := by
  refine (essentiallySmall_iff _).2 ⟨?_, inferInstance⟩
  let f : SmallModel.{w} C × SmallModel.{w} D → Skeleton (LinearTensor R C D) :=
    fun p ↦ toSkeleton ⟨(equivSmallModel C).inverse.obj p.1, (equivSmallModel D).inverse.obj p.2⟩
  apply small_of_surjective (f := f)
  intro s
  let P := (fromSkeleton _).obj s
  refine ⟨((equivSmallModel C).functor.obj P.fst, (equivSmallModel D).functor.obj P.snd), ?_⟩
  exact toSkeleton_eq_iff.2 ⟨isoMk ((equivSmallModel C).unitIso.symm.app P.fst)
    ((equivSmallModel D).unitIso.symm.app P.snd)⟩

end TauCeti.LinearTensor
