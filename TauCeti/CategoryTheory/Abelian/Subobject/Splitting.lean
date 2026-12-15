/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Subobject

import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Complements of subobjects in abelian categories

A complement of a subobject yields a section of its quotient map, so the subobject
inclusion splits.
-/

public section

namespace CategoryTheory.Subobject

open Limits

variable {C : Type*} [Category* C] [Abelian C] {X Y : C}

/-- A monomorphism splits if its subobject class has a complement. -/
theorem _root_.Quiver.Hom.isSplitMono_of_isCompl_subobject (i : Y ⟶ X) [Mono i]
    {T : Subobject X} (hT : IsCompl (Subobject.mk i) T) : IsSplitMono i := by
  let p := cokernel.π i
  let g := T.arrow ≫ p
  have hker : kernelSubobject p = Subobject.mk i :=
    kernelSubobject_cokernel_π_of_isNormalMonoCategory i
  have : Epi g := (epi_comp_iff_kernelSubobject_sup_imageSubobject_eq_top T.arrow p).2 (by
    rw [hker, imageSubobject_mono, mk_arrow, hT.sup_eq_top])
  have : Mono g := Preadditive.mono_of_cancel_zero g fun a ha ↦ by
    have h := kernelSubobject_factors p (a ≫ T.arrow) (by simpa only [Category.assoc] using ha)
    rw [hker] at h
    apply zero_of_comp_mono T.arrow
    apply (bot_factors_iff_zero _).1
    rw [← hT.disjoint.eq_bot, inf_factors]
    exact ⟨h, factors_comp_arrow a⟩
  have : IsIso g := isIso_of_mono_of_epi g
  let s : cokernel i ⟶ X := inv g ≫ T.arrow
  have hs : s ≫ p = 𝟙 _ := by
    simpa only [s, Category.assoc] using IsIso.inv_hom_id g
  exact (TauCeti.cokernelSequence_shortExact i).isSplitMono_f_iff_isSplitEpi_g.2
    (IsSplitEpi.mk' ⟨s, hs⟩)

end CategoryTheory.Subobject
