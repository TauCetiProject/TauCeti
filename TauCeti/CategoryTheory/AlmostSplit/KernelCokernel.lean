/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.AlmostSplit.Basic
import Mathlib.Algebra.Homology.ShortComplex.Pullback
import Mathlib.Algebra.Homology.ShortComplex.Pushout
import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Kernels and cokernels of relative almost split morphisms

In an extension-closed and retract-closed full subcategory of an abelian category, a
right almost split morphism ending at a non-Ext-projective object is an epimorphism
whose kernel belongs to the subcategory. To see this, pull a nonsplit extension back
along the almost split morphism. The factorization of the last map of the extension
makes the kernel a retract of the pullback. The dual statement uses a pushout.

## References

* M. Auslander and S. O. Smalø, *Almost split sequences in subcategories*,
  Journal of Algebra 69 (1981), 426–454, §2.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {P : ObjectProperty C}
  [P.IsClosedUnderExtensions] [P.IsStableUnderRetracts] {X Y : P.FullSubcategory}
  {f : X ⟶ Y} {S : ShortComplex C}

/-- If a nonsplit extension in the subcategory ends at the target of a right almost split
morphism, the morphism is epic in the ambient category and its kernel lies in the subcategory. -/
theorem IsRightAlmostSplit.epi_and_prop_kernel (hf : IsRightAlmostSplit f)
    (hS : S.ShortExact) (hL : P S.X₁) (e : S.X₃ ≅ Y.obj) (hn : ¬ IsSplitEpi S.g) :
    Epi f.hom ∧ P (kernel f.hom) := by
  let Z : P.FullSubcategory := ⟨S.X₂, P.prop_X₂_of_shortExact hS hL
    (P.prop_of_iso e.symm Y.property)⟩
  let p : Z ⟶ Y := ObjectProperty.homMk (S.g ≫ e.hom)
  have hp : ¬ IsSplitEpi p := fun h ↦
    hn ((isSplitEpi_comp_iff_of_isIso S.g e.hom).1 ((P.ι.isSplitEpi_iff p).2 h))
  obtain ⟨t, ht⟩ := hf.factors Z p hp
  have ht' : t.hom ≫ f.hom = S.g ≫ e.hom := congrArg P.ι.map ht
  have := hS.epi_g
  refine ⟨epi_of_epi_fac ht', ?_⟩
  let a := f.hom ≫ e.inv
  have hB : P (pullback a S.g) := P.prop_X₂_of_shortExact (hS.pull a) hL X.property
  have hz : (pullback.fst a S.g - pullback.snd a S.g ≫ t.hom) ≫ f.hom = 0 := by
    rw [sub_comp, Category.assoc, ht', ← Category.assoc, ← pullback.condition]
    simp [a]
  refine P.prop_of_retract ⟨pullback.lift (kernel.ι f.hom) 0 (by simp [a]),
    kernel.lift f.hom _ hz, ?_⟩ hB
  apply (cancel_mono (kernel.ι f.hom)).mp
  simp [comp_sub]

/-- If a nonsplit extension in the subcategory starts at the source of a left almost split
morphism, the morphism is monic in the ambient category and its cokernel lies in the
subcategory. -/
theorem IsLeftAlmostSplit.mono_and_prop_cokernel (hf : IsLeftAlmostSplit f)
    (hS : S.ShortExact) (hN : P S.X₃) (e : S.X₁ ≅ X.obj) (hn : ¬ IsSplitMono S.f) :
    Mono f.hom ∧ P (cokernel f.hom) := by
  let Z : P.FullSubcategory := ⟨S.X₂, P.prop_X₂_of_shortExact hS
    (P.prop_of_iso e.symm X.property) hN⟩
  let i : X ⟶ Z := ObjectProperty.homMk (e.inv ≫ S.f)
  have hi : ¬ IsSplitMono i := fun h ↦
    hn ((isSplitMono_comp_iff_of_isIso e.inv S.f).1 ((P.ι.isSplitMono_iff i).2 h))
  obtain ⟨t, ht⟩ := hf.factors Z i hi
  have ht' : f.hom ≫ t.hom = e.inv ≫ S.f := congrArg P.ι.map ht
  have := hS.mono_f
  refine ⟨mono_of_mono_fac ht', ?_⟩
  let a := e.hom ≫ f.hom
  have hB : P (pushout S.f a) := P.prop_X₂_of_shortExact (hS.push a) Y.property hN
  have hz : f.hom ≫ (pushout.inr S.f a - t.hom ≫ pushout.inl S.f a) = 0 := by
    rw [comp_sub, ← Category.assoc, ht', Category.assoc, pushout.condition]
    simp [a]
  refine P.prop_of_retract ⟨cokernel.desc f.hom _ hz,
    pushout.desc 0 (cokernel.π f.hom) (by simp [a]), ?_⟩ hB
  apply (cancel_epi (cokernel.π f.hom)).mp
  simp [sub_comp]

end TauCeti
