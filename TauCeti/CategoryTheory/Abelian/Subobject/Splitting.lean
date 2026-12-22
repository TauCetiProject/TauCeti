/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Subobject.Basic

import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.IrreducibleMorphism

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
  -- The kernel of `g` is the preimage in `T` of `Subobject.mk i`, so its image in `X` is
  -- `T ⊓ Subobject.mk i = ⊥`.
  have hbot : kernelSubobject g = ⊥ := Subobject.map_obj_injective T.arrow <| by
    rw [← pullback_kernelSubobject, hker, ← inf_eq_map_pullback, hT.symm.inf_eq_bot, map_bot]
  have : Mono g := Abelian.mono_of_kernel_ι_eq_zero _ (mk_eq_bot_iff_zero.1 hbot)
  have : IsIso g := isIso_of_mono_of_epi g
  exact (TauCeti.cokernelSequence_shortExact i).isSplitMono_f_iff_isSplitEpi_g.2
    (TauCeti.isSplitEpi_of_isSplitEpi_comp T.arrow p)

end CategoryTheory.Subobject
