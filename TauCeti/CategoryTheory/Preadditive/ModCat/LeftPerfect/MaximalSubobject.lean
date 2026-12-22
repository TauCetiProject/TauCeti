/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.LeftPerfect
public import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Basic

import TauCeti.CategoryTheory.Abelian.Subobject.Coatom
import TauCeti.CategoryTheory.Preadditive.ModCat.CompactSubobjects
import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Nakayama
import TauCeti.CategoryTheory.Preadditive.ModCat.Semisimple
import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.TNilpotent
import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule

/-!
# Maximal subobjects and left perfect categories

The radical `J(C)` of a preadditive category acts inside every maximal subobject of a module.
Hence, if every nonzero module `M : ModCat.{v} C` has a maximal subobject, then `J(C) · M ≠ M` for
every nonzero `M`, and Nakayama's lemma for all modules makes `J(C)` T-nilpotent. A semilocal
category all of whose nonzero modules have maximal subobjects is therefore left perfect.

Conversely, over a semilocal category the quotient `M ⧸ J(C) · M` of a module `M` is semisimple, so
it has a simple quotient as soon as it is nonzero, and the kernel of `M ⟶ M ⧸ J(C) · M ⟶ S` onto
such a simple quotient `S` is a maximal subobject of `M`. Over a left perfect category,
`J(C) · M ≠ M` for every nonzero module `M` by Nakayama's lemma for all modules, so every nonzero
module has a maximal subobject.

## Main results

* `TauCeti.isTNilpotent_jacobsonRadicalIdeal_of_forall_exists_isCoatom`: if every nonzero module
  `M : ModCat.{v} C` has a maximal subobject, then `J(C)` is T-nilpotent.
* `TauCeti.IsLeftPerfectCategory.of_forall_exists_isCoatom`: a semilocal category all of whose
  nonzero modules have maximal subobjects is left perfect.
* `TauCeti.ModCat.exists_isCoatom_of_jacobson_smul_ne_top`: over a semilocal category, a module
  `M` with `J(C) · M ≠ M` has a maximal subobject.
* `TauCeti.IsLeftPerfectCategory.exists_isCoatom`: over a left perfect category, every nonzero
  module has a maximal subobject.

## References

* F. W. Anderson, K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., GTM 13, Springer
  (1992), Theorem 28.4, (b) and (c), and the proof of (c) implies (b), p. 316, for rings, using
  Lemma 28.3.
* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), Theorem P.
* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), Theorem 5.4, for covariant functors, applied here to `Cᵒᵖ`.
-/

public section

universe v u

open CategoryTheory Limits

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Maximal subobjects force T-nilpotence of the radical.** If every nonzero module
`M : ModCat.{v} C` has a maximal subobject, where `v` is the universe of the morphisms of `C`,
then the radical `J(C)` is T-nilpotent. -/
theorem isTNilpotent_jacobsonRadicalIdeal_of_forall_exists_isCoatom
    (h : ∀ M : ModCat.{v} C, ¬ IsZero M → ∃ N : Subobject M, IsCoatom N) :
    (jacobsonRadicalIdeal C).toLeftMorphismIdeal.IsTNilpotent := by
  refine ((LeftMorphismIdeal.isTNilpotent_tfae _).out 1 3).2 fun M hM ↦ ?_
  by_contra hM0
  obtain ⟨N, hN⟩ := h M hM0
  let e := ModCat.Submodule.orderIsoSubobject M
  have hN' : IsCoatom (e.symm N) := (e.symm.isCoatom_iff N).2 hN
  -- `J(C) · M` lies in the maximal submodule `e.symm N`, but it is all of `M`.
  exact hN'.ne_top (top_le_iff.1 (hM ▸ hN'.jacobson_smul_le))

/-- **A semilocal category whose nonzero modules have maximal subobjects is left perfect.** If
`C` is semilocal and every nonzero module `M : ModCat.{v} C` has a maximal subobject, where `v`
is the universe of the morphisms of `C`, then `C` is left perfect. -/
theorem IsLeftPerfectCategory.of_forall_exists_isCoatom [IsSemilocalCategory C]
    (h : ∀ M : ModCat.{v} C, ¬ IsZero M → ∃ N : Subobject M, IsCoatom N) :
    IsLeftPerfectCategory C where
  isTNilpotent := isTNilpotent_jacobsonRadicalIdeal_of_forall_exists_isCoatom h

/-- **Maximal subobjects over a semilocal category.** Over a semilocal category `C`, a module
`M : ModCat.{v} C` with `J(C) · M ≠ M` has a maximal subobject. -/
theorem ModCat.exists_isCoatom_of_jacobson_smul_ne_top [IsSemilocalCategory C] {M : ModCat.{v} C}
    (hM : (jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul M ≠ ⊤) :
    ∃ N : Subobject M, IsCoatom N := by
  let K := (jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul M
  -- The quotient `M ⧸ J(C) · M` is nonzero and semisimple, so it has a maximal submodule `T`.
  have hQ : ¬ IsZero (cokernel K.ι) := mt Submodule.isZero_cokernel_ι_iff.1 hM
  have : ComplementedLattice (Submodule (cokernel K.ι)) :=
    (isSemisimple_iff_complementedLattice_submodule _).1 (isSemisimple_cokernel_jacobson_smul M)
  have : IsCoatomic (Submodule (cokernel K.ι)) :=
    isCoatomic_of_isAtomic_of_complementedLattice_of_isModular
  have : Nontrivial (Submodule (cokernel K.ι)) :=
    (Submodule.orderIsoSubobject _).toEquiv.nontrivial_congr.2
      (Subobject.nontrivial_of_not_isZero hQ)
  obtain ⟨T, hT, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule (cokernel K.ι))).resolve_left
    bot_ne_top
  -- The kernel of `M ⟶ M ⧸ J(C) · M ⟶ (M ⧸ J(C) · M) ⧸ T`, an epimorphism onto a simple module,
  -- is a maximal subobject of `M`.
  have := Submodule.simple_cokernel_ι_of_isCoatom hT
  exact ⟨_, isCoatom_kernelSubobject (cokernel.π K.ι ≫ cokernel.π T.ι)⟩

/-- **Maximal subobjects over a left perfect category.** Over a left perfect category `C`, every
nonzero module `M : ModCat.{v} C` has a maximal subobject. -/
theorem IsLeftPerfectCategory.exists_isCoatom [IsLeftPerfectCategory C] {M : ModCat.{v} C}
    (hM : ¬ IsZero M) : ∃ N : Subobject M, IsCoatom N :=
  ModCat.exists_isCoatom_of_jacobson_smul_ne_top fun h ↦
    hM (IsLeftPerfectCategory.isTNilpotent.isZero_of_smul_eq_top h)

end TauCeti
