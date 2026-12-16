/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Abelian.ShortExact
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.CategoryTheory.Exact.KernelCokernelPair

/-!
# Quotient sequences in finitely generated modules

The inclusion and projection for a finitely generated submodule give a short exact
sequence in `FGModuleCat` over any ring. The fully faithful inclusion into all modules
reflects kernel-cokernel pairs.
-/

public section

namespace FGModuleCat

open CategoryTheory

universe u v

variable {A : Type u} [Ring A] (M : FGModuleCat.{v} A)

/-- The inclusion of a finitely generated submodule followed by the canonical projection. -/
abbrev quotientShortComplex (N : Submodule A M) [Module.Finite A N] :
    ShortComplex (FGModuleCat.{v} A) :=
  ShortComplex.mk (ofHom N.subtype : of A N ⟶ M) (ofHom N.mkQ)
    (hom_ext (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero)

/-- The submodule and quotient sequence is short exact in finitely generated modules. -/
theorem shortExact_quotientShortComplex (N : Submodule A M) [Module.Finite A N] :
    (quotientShortComplex M N).ShortExact := by
  have h : TauCeti.IsKernelCokernelPair (quotientShortComplex M N) :=
    TauCeti.IsKernelCokernelPair.of_map
      (forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A))
      (.of_shortExact N.shortExact_quotientShortComplex)
  have := h.hasHomology
  exact h.shortExact

end FGModuleCat
