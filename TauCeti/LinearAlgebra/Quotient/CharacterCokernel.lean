/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Cokernels of character restriction

Passing from multiplicative characters to integer-linear maps identifies the two cokernels of
restriction to a submodule through `Submodule.monoidHomCokernelAddEquiv`.
-/

public section

open Submodule

universe u

variable {N : Type u} [AddCommGroup N] {G : Type*} [CommGroup G]

/-- Linearizing characters commutes with restriction to the submodule. -/
private theorem toIntLinearMapAddEquiv_comp_restrict (S : Submodule ℤ N) (G : Type*) [CommGroup G] :
    (MonoidHom.toIntLinearMapAddEquiv S G).toAddMonoidHom.comp
      ((MonoidHom.compHom' S.subtype.toAddMonoidHom.toMultiplicative :
        (Multiplicative N →* G) →* Multiplicative S →* G).toAdditive) =
      (S.subtype.lcomp ℤ (Additive G)).toAddMonoidHom.comp
        (MonoidHom.toIntLinearMapAddEquiv N G).toAddMonoidHom := by
  refine AddMonoidHom.ext fun φ ↦ ?_
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.coe_toAddMonoidHom, MonoidHom.toAdditive_apply_apply, LinearMap.toAddMonoidHom_coe,
    LinearMap.lcomp_apply']
  -- Applying `compHom'` precomposes with the tagged subtype map.
  exact MonoidHom.toIntLinearMapAddEquiv_comp S.subtype φ.toMul

/-- Passing from multiplicative characters to integer-linear maps identifies the two
cokernels of restriction to a submodule. -/
noncomputable def Submodule.monoidHomCokernelAddEquiv
    (S : Submodule ℤ N) (G : Type*) [CommGroup G] :
    Additive ((Multiplicative S →* G) ⧸
        (MonoidHom.compHom' S.subtype.toAddMonoidHom.toMultiplicative :
          (Multiplicative N →* G) →* (Multiplicative S →* G)).range) ≃+
      ((S →ₗ[ℤ] Additive G) ⧸ LinearMap.range (S.subtype.lcomp ℤ (Additive G))) :=
  let res : (Multiplicative N →* G) →* Multiplicative S →* G :=
    MonoidHom.compHom' S.subtype.toAddMonoidHom.toMultiplicative
  let lres := S.subtype.lcomp ℤ (Additive G)
  let L := LinearMap.range lres
  let C := QuotientAddGroup.congr res.range.toAddSubgroup L.toAddSubgroup
    (MonoidHom.toIntLinearMapAddEquiv S G) (by
      rw [← MonoidHom.coe_toAdditive_range, LinearMap.range_toAddSubgroup, AddMonoidHom.map_range]
      exact (congrArg AddMonoidHom.range (toIntLinearMapAddEquiv_comp_restrict S G)).trans
        (AddMonoidHom.range_comp_of_surjective _ _
          (MonoidHom.toIntLinearMapAddEquiv N G).surjective))
  ((QuotientGroup.additiveQuotientEquiv res.range).trans C).trans L.quotientAddSubgroupEquiv

/-- The comparison takes the class of a character to the class of its integer-linear map. -/
@[simp] theorem Submodule.monoidHomCokernelAddEquiv_mk (S : Submodule ℤ N)
    (φ : Multiplicative S →* G) :
    S.monoidHomCokernelAddEquiv G (Additive.ofMul (QuotientGroup.mk φ)) =
      Submodule.Quotient.mk φ.toAdditiveRight.toIntLinearMap := by
  simp only [Submodule.monoidHomCokernelAddEquiv, AddEquiv.trans_apply,
    QuotientGroup.additiveQuotientEquiv_mk, QuotientAddGroup.congr_mk, quotientAddSubgroupEquiv_mk,
    MonoidHom.toIntLinearMapAddEquiv_apply]
