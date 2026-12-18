/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.EssImage
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Surjective
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Range

/-!
# The image of corestriction on finite comodules

For a coalgebra map `f : C →ₗc[k] D`, factor corestriction through the finite comodules
over the image coalgebra. The first functor is surjective up to subquotients by
`CoalgHom.exists_mono_epi_of_surjective`, and the second is fully faithful.

Consequently the image in the sense of Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*,
Definition 1.8.18, consists exactly of finite comodules with coefficients in the range of
`f`. For this image one takes subquotients, even when the essential image of corestriction
itself is smaller.
-/

public section

open CategoryTheory TauCeti TauCeti.FGComoduleCat

universe u v w x

namespace CoalgHom

variable {k : Type u} [Field k] {C : Type v} {D : Type w}
  [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup D] [Module k D] [Coalgebra k D]

attribute [local instance] Subcoalgebra.coalgebra

/-- A finite comodule is a subquotient of a corestricted comodule exactly when it
comes by corestriction from the image coalgebra. -/
theorem exists_mono_epi_iff_essImage_corestrict (f : C →ₗc[k] D)
    (M : FGComoduleCat.{u, w, max u x} k D) :
    (∃ (X : FGComoduleCat.{u, v, max u x} k C) (Y : FGComoduleCat.{u, w, max u x} k D)
      (i : Y ⟶ (corestrict f).obj X) (p : Y ⟶ M), Mono i ∧ Epi p) ↔
        (corestrict ((⊤ : Subcoalgebra k C).map f).subtypeCoalgHom).essImage M := by
  let B := (⊤ : Subcoalgebra k C).map f
  let I := corestrict.{u, w, w, max u x} B.subtypeCoalgHom
  have e : corestrict f ≅ corestrict f.rangeRestrict ⋙ I :=
    eqToIso (congrArg corestrict f.subtypeCoalgHom_comp_rangeRestrict.symm) ≪≫
      corestrictCompIso f.rangeRestrict B.subtypeCoalgHom
  constructor
  · rintro ⟨X, Y, i, p, _, _⟩
    apply I.essImage.prop_of_epi p
    exact I.essImage.prop_of_mono (i ≫ e.hom.app X)
      (I.obj_mem_essImage ((corestrict f.rangeRestrict).obj X))
  · rintro ⟨N, ⟨a⟩⟩
    obtain ⟨X, Y, i, p, _, _⟩ :=
      f.rangeRestrict.exists_mono_epi_of_surjective f.rangeRestrict_surjective N
    exact ⟨X, I.obj Y, I.map i ≫ e.inv.app X, I.map p ≫ a.hom,
      inferInstance, inferInstance⟩

/-- The subquotients of corestricted finite comodules are precisely the finite comodules
with all matrix coefficients in the range of the coalgebra map. -/
theorem exists_mono_epi_iff_matrixCoefficientSubmodule_le_range (f : C →ₗc[k] D)
    (M : FGComoduleCat.{u, w, max u x} k D) :
    (∃ (X : FGComoduleCat.{u, v, max u x} k C) (Y : FGComoduleCat.{u, w, max u x} k D)
      (i : Y ⟶ (corestrict f).obj X) (p : Y ⟶ M), Mono i ∧ Epi p) ↔
        Comodule.matrixCoefficientSubmodule (R := k) (C := D) (M := M) ≤
          LinearMap.range f.toLinearMap := by
  rw [exists_mono_epi_iff_essImage_corestrict,
    Subcoalgebra.essImage_corestrict_subtypeCoalgHom_iff,
    ← Subcoalgebra.toSubmodule_le_toSubmodule, Subcoalgebra.map_top_toSubmodule,
    Comodule.matrixCoefficientSubcoalgebra_toSubmodule]

end CoalgHom
