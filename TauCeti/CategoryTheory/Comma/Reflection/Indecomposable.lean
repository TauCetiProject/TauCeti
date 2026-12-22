/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Reflection.Preadditive
public import TauCeti.CategoryTheory.Comma.Reflection.Vertex
import TauCeti.CategoryTheory.Functor.Indecomposable.Retract
import TauCeti.CategoryTheory.Retract.Basic

/-!
# Indecomposability under kernel and cokernel reflection

For an additive functor `F : A ⥤ B` between preadditive categories with binary products,
kernel reflection preserves indecomposability at normal epimorphisms, and cokernel
reflection does so at normal monomorphisms.
These are statements in the ambient comma categories. Suppose `A` has a zero
object and the identity of a nonzero `U` factors through every nonzero map in `B`.
If `B` has kernels and all epimorphisms are normal, the only exception for kernel
reflection is the sink object with value `U`. The dual statement for cokernel
reflection uses cokernels and normality of monomorphisms.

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
      simpa only [Category.assoc, kernel.condition, comp_zero] using (h =≫ X.hom).symm)
  have hd' : d ≫ d = d := (cancel_epi X.hom).mp (by
    rw [reassoc_of% hd, hd, ← F.map_comp_assoc, t.r_comp_i_idempotent])
  -- Use the splitting's retraction formula to identify the idempotent it realizes.
  let c : Fork (𝟙 X.right) d := Fork.ofι (equalizer.ι _ _) (equalizer.condition _ _)
  let j := splitMonoOfIdempotentOfIsLimitFork B hd' (c := c) (equalizerIsEqualizer _ _)
  let s : Retract (equalizer (𝟙 _) d) X.right := ⟨c.ι, j.retraction, j.id⟩
  have hs : s.r ≫ s.i = d := by
    simp only [s, j, splitMonoOfIdempotentOfIsLimitFork_retraction, Fork.IsLimit.lift_ι,
      Fork.ι_ofι]
  have hcomm : F.map (t.r ≫ t.i) ≫ X.hom = X.hom ≫ s.r ≫ s.i := by rw [hs, hd]
  let W : Comma F (𝟭 B) := ⟨Y.right, equalizer (𝟙 _) d, F.map t.i ≫ X.hom ≫ s.r⟩
  let i : W ⟶ X := ⟨t.i, s.i, by
    simpa only [W, Functor.id_map, Category.assoc, ← F.map_comp_assoc, reassoc_of% t.retract]
      using F.map t.i ≫= hcomm⟩
  let p : X ⟶ W := ⟨t.r, s.r, by
    simpa only [W, Functor.id_map, Category.assoc, F.map_comp_assoc, s.retract, Category.comp_id]
      using hcomm =≫ s.r⟩
  let u : Retract W X := ⟨i, p, hom_ext _ _ t.retract s.retract⟩
  refine ⟨W, u, hom_ext _ _ ((cancel_mono (kernel.ι X.hom)).mp ?_) rfl⟩
  exact ((kernelFunctor F).map (u.r ≫ u.i)).w.trans (r.r ≫ r.i).w.symm

end

variable [Preadditive A] [Preadditive B]

variable (F : A ⥤ B) [F.Additive]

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

variable [HasZeroObject A] (U : B) (hU : ¬ IsZero U)
  (h : ∀ {Y Z : B} (g : Y ⟶ Z), g ≠ 0 → ∃ (i : U ⟶ Y) (p : Z ⟶ U), i ≫ g ≫ p = 𝟙 U)

include hU h

/-- Kernel reflection preserves an indecomposable object unless it is isomorphic to
`atSink F U`, in which case the reflection is zero. -/
theorem indecomposable_kernelFunctor_obj_iff [HasKernels B] [IsNormalEpiCategory B]
    {X : Comma F (𝟭 B)} (hX : Indecomposable X) :
    Indecomposable ((kernelFunctor F).obj X) ↔ ¬ Nonempty (X ≅ atSink F U) := by
  constructor
  · rintro hi ⟨e⟩
    exact hi.1 ((isZero_kernelFunctor_obj_iff _ _).mpr
      ((isZero_zero A).of_iso ((Comma.fst _ _).mapIso e)))
  · intro hn
    have := (epi_iff_not_iso_atSink F U hU h hX).mpr hn
    let := normalEpiOfEpi X.hom
    exact indecomposable_kernelFunctor_obj F X hX

/-- Cokernel reflection preserves an indecomposable object unless it is isomorphic to
`atSource F U`, in which case the reflection is zero. -/
theorem indecomposable_cokernelFunctor_obj_iff [HasCokernels B] [IsNormalMonoCategory B]
    {X : Comma (𝟭 B) F} (hX : Indecomposable X) :
    Indecomposable ((cokernelFunctor F).obj X) ↔ ¬ Nonempty (X ≅ atSource F U) := by
  constructor
  · rintro hi ⟨e⟩
    exact hi.1 ((isZero_cokernelFunctor_obj_iff _ _).mpr
      ((isZero_zero A).of_iso ((Comma.snd _ _).mapIso e)))
  · intro hn
    have := (mono_iff_not_iso_atSource F U hU h hX).mpr hn
    let := normalMonoOfMono X.hom
    exact indecomposable_cokernelFunctor_obj F X hX

end CategoryTheory.Comma
