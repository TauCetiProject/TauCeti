/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Reflection
public import TauCeti.CategoryTheory.Preadditive.Comma
import TauCeti.CategoryTheory.Functor.Indecomposable.Retract
import TauCeti.CategoryTheory.Retract.Basic

/-!
# Indecomposability under kernel and cokernel reflection

For an additive functor `F : A ⥤ B`, kernel reflection preserves indecomposability
at normal epimorphisms, and cokernel reflection does so at normal monomorphisms.
These are statements in the ambient comma categories.

A retract of the reflected object splits an idempotent on the unchanged vertex.
For kernel reflection, the idempotent descends across the normal epimorphism
to the other vertex, where it splits because `B` has kernels. This proof works
even when the reverse reflection functor is unavailable.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, LNM 832 (1980), §1, pp. 233–234.
-/

public section

namespace CategoryTheory.Comma

open Limits

variable {A B : Type*} [Category* A] [Category* B]

section

variable [HasZeroMorphisms B] {F : A ⥤ B} [HasKernels B]

/-- Kernel reflection is injective on morphisms out of an object with epic structure map. -/
@[to_dual (reorder := X Y)
/-- Cokernel reflection is injective on morphisms into an object with monic structure map. -/]
theorem kernelFunctor_map_injective {X Y : Comma F (𝟭 B)} [Epi X.hom] :
    Function.Injective ((kernelFunctor F).map (X := X) (Y := Y)) := by
  intro f g h
  have he : f.left = g.left := congrArg CommaMorphism.right h
  exact hom_ext _ _ he ((cancel_epi X.hom).mp (f.w.symm.trans (he ▸ g.w)))

end

section

variable [HasZeroMorphisms B] {F : A ⥤ B} [HasEqualizers B]

-- Descend the idempotent on the unchanged vertex, then combine the two splittings.
@[to_dual]
private theorem exists_retract_kernelFunctor {X : Comma F (𝟭 B)}
    (hc : IsColimit (CokernelCofork.ofπ X.hom (kernel.condition X.hom)))
    {Y : Comma (𝟭 B) F} (r : Retract Y ((kernelFunctor F).obj X)) :
    ∃ Z, ∃ s : Retract Z X, (kernelFunctor F).map (s.r ≫ s.i) = r.r ≫ r.i := by
  have : Epi X.hom := Cofork.IsColimit.epi hc
  let t : Retract Y.right X.left := r.map (snd _ _)
  obtain ⟨d, hd⟩ : { d : X.right ⟶ X.right // X.hom ≫ d = F.map (t.r ≫ t.i) ≫ X.hom } :=
    CokernelCofork.IsColimit.desc' hc _ (by
      have h : (r.r ≫ r.i).left ≫ kernel.ι X.hom =
          kernel.ι X.hom ≫ F.map (t.r ≫ t.i) := (r.r ≫ r.i).w
      rw [← Category.assoc, ← h, Category.assoc, kernel.condition, comp_zero])
  have hd' : d ≫ d = d := (cancel_epi X.hom).mp (by
    rw [← Category.assoc, hd, Category.assoc, hd, ← Category.assoc, ← F.map_comp]
    rw [t.r_comp_i_idempotent])
  -- The equalizer of the descended idempotent and the identity splits the idempotent.
  let j := splitMonoOfIdempotentEqualizer B hd'
  let s : Retract (equalizer (𝟙 _) d) X.right := ⟨equalizer.ι _ _, j.retraction, j.id⟩
  have hs : s.r ≫ s.i = d := equalizer.lift_ι d (by rw [Category.comp_id, hd'])
  let W : Comma F (𝟭 B) := ⟨Y.right, equalizer (𝟙 _) d, F.map t.i ≫ X.hom ≫ s.r⟩
  let i : W ⟶ X := ⟨t.i, s.i, by
    dsimp only [W, Functor.id_map]
    rw [Category.assoc, Category.assoc, hs, hd, ← Category.assoc, ← F.map_comp]
    rw [← Category.assoc, t.retract, Category.id_comp]⟩
  let p : X ⟶ W := ⟨t.r, s.r, by
    dsimp only [W, Functor.id_map]
    rw [← Category.assoc, ← F.map_comp, ← Category.assoc, ← hd, ← (X.hom ≫= hs)]
    rw [Category.assoc, Category.assoc, s.retract, Category.comp_id]⟩
  let u : Retract W X := ⟨i, p, hom_ext _ _ t.retract s.retract⟩
  refine ⟨W, u, hom_ext _ _ ((cancel_mono (kernel.ι X.hom)).mp ?_) rfl⟩
  exact ((kernelFunctor F).map (u.r ≫ u.i)).w.trans (r.r ≫ r.i).w.symm

end

variable [Preadditive A] [Preadditive B]

variable (F : A ⥤ B) [F.Additive]

/-- Kernel reflection is additive. -/
instance kernelFunctor_additive [HasKernels B] : (kernelFunctor F).Additive where
  map_add {X Y f g} := by
    refine hom_ext _ _ ((cancel_mono (kernel.ι Y.hom)).mp ?_) rfl
    simp

/-- Cokernel reflection is additive. -/
instance cokernelFunctor_additive [HasCokernels B] : (cokernelFunctor F).Additive where
  map_add {X Y f g} := by
    refine hom_ext _ _ rfl ((cancel_epi (cokernel.π X.hom)).mp ?_)
    simp

variable [HasBinaryProducts A] [HasBinaryProducts B]

/-- Kernel reflection preserves indecomposability when the incoming map is a normal
epimorphism. -/
theorem indecomposable_kernelFunctor_obj [HasKernels B] (X : Comma F (𝟭 B))
    [NormalEpi X.hom] (hX : Indecomposable X) : Indecomposable ((kernelFunctor F).obj X) :=
  have : HasEqualizers B := Preadditive.hasEqualizers_of_hasKernels
  (kernelFunctor F).indecomposable_obj_of_lifts_retract hX kernelFunctor_map_injective
    (exists_retract_kernelFunctor (NormalEpi.isColimitCokernelCoforkKernelι X.hom))

/-- Cokernel reflection preserves indecomposability when the outgoing map is a normal
monomorphism. -/
theorem indecomposable_cokernelFunctor_obj [HasCokernels B] (Y : Comma (𝟭 B) F)
    [NormalMono Y.hom] (hY : Indecomposable Y) :
    Indecomposable ((cokernelFunctor F).obj Y) :=
  have : HasCoequalizers B := Preadditive.hasCoequalizers_of_hasCokernels
  (cokernelFunctor F).indecomposable_obj_of_lifts_retract hY cokernelFunctor_map_injective
    (exists_retract_cokernelFunctor (NormalMono.isLimitKernelForkCokernelπ Y.hom))

end CategoryTheory.Comma
