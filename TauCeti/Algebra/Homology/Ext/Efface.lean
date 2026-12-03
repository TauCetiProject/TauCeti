/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Effacement of positive Ext classes

In an abelian category each positive Ext class vanishes after pullback by some epimorphism,
and after pushforward by some monomorphism. The maps are constructed from representatives of
the class in the derived category.

## References

* The Stacks Project, *Derived Categories*, Lemma 13.27.5, Tag 06XU.
-/

public section

open CategoryTheory Category Limits HomologicalComplex DerivedCategory

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X Y : C} {n : ℕ}

/-- A positive Ext class pulls back to zero along an epimorphism. -/
theorem exists_epi_mk₀_comp_eq_zero (e : Ext.{w} X Y (n + 1)) :
    ∃ (Z : C) (f : Z ⟶ X), Epi f ∧ (Ext.mk₀ f).comp e (zero_add _) = 0 := by
  let := HasDerivedCategory.standard C
  let s := ((singleFunctors C).shiftIso (n + 1) (-(n + 1)) 0 (by lia)).hom.app Y
  let L := (CochainComplex.singleFunctor C (-(n + 1))).obj Y
  let S := CochainComplex.singleFunctor C 0
  obtain ⟨K, π, hπ, g, hg⟩ := right_fac (X := S.obj X) (Y := L) (e.hom ≫ s)
  have : QuasiIso π := (isIso_Q_map_iff_quasiIso C π).mp hπ
  -- The cycles of the roof in degree zero surject onto its homology, which is X.
  let f := K.homologyπ 0 ≫ homologyMap π 0 ≫ (singleObjHomologySelfIso _ _ _).hom
  let l : S.obj (K.cycles 0) ⟶ K := mkHomFromSingle (K.iCycles 0) (fun j _ ↦ K.iCycles_d 0 j)
  have hl : l ≫ π = S.map f := by
    apply from_single_hom_ext
    dsimp [l, S, f, CochainComplex.singleFunctor, CochainComplex.singleFunctors]
    rw [mkHomFromSingle_f, single_map_f_self, assoc, homologyπ_naturality_assoc,
      homologyπ_singleObjHomologySelfIso_hom, assoc, singleObjCyclesSelfIso_hom,
      assoc, Iso.hom_inv_id, comp_id, cyclesMap_i]
  have hzero : l ≫ g = 0 := by
    apply from_single_hom_ext
    exact (L.isZero_of_isStrictlyLE (-(n + 1)) 0 (by lia)).eq_of_tgt _ _
  refine ⟨_, f, inferInstanceAs (Epi (_ ≫ _ ≫ _)), homEquiv.injective ?_⟩
  simp only [← cancel_mono s, comp_hom, mk₀_hom, ShiftedHom.mk₀_comp, zero_hom,
    Limits.zero_comp, assoc, hg]
  -- In this roof the pullback is computed by precomposing with the map from the cycles.
  change Q.map (S.map f) ≫ inv (Q.map π) ≫ Q.map g = 0
  rw [← hl, Q.map_comp, assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, hzero, Q.map_zero]

/-- A positive Ext class pushes forward to zero along a monomorphism. -/
theorem exists_mono_comp_mk₀_eq_zero (e : Ext.{w} X Y (n + 1)) :
    ∃ (Z : C) (f : Y ⟶ Z), Mono f ∧ e.comp (Ext.mk₀ f) (add_zero _) = 0 := by
  let K := (CochainComplex.singleFunctor C 0).obj X
  let i : ℤ := -(n + 1 : ℤ)
  let := HasDerivedCategory.standard C
  let shiftIso := (singleFunctors C).shiftIso (n + 1) i 0 (by dsimp [i]; lia)
  let S := CochainComplex.singleFunctor C i
  let φ : Q.obj K ⟶ Q.obj (S.obj Y) := e.hom ≫ shiftIso.hom.app Y
  obtain ⟨L, g, s, hs, hφ⟩ := left_fac φ
  have : QuasiIso s := (isIso_Q_map_iff_quasiIso C s).mp hs
  -- In degree i the roof identifies Y with the homology, which embeds in the opcycles.
  let f := (singleObjHomologySelfIso _ _ _).inv ≫ homologyMap s i ≫ L.homologyι i
  let t : L ⟶ S.obj (L.opcycles i) := mkHomToSingle (L.pOpcycles i) (fun j _ ↦ L.d_pOpcycles j i)
  have hst : s ≫ t = S.map f := by
    apply to_single_hom_ext
    dsimp [S, t, f, CochainComplex.singleFunctor, CochainComplex.singleFunctors]
    rw [mkHomToSingle_f, single_map_f_self, assoc, assoc, homologyι_naturality_assoc,
      singleObjHomologySelfIso_inv_homologyι_assoc, singleObjOpcyclesSelfIso_hom,
      ← reassoc_of% (p_opcyclesMap s i), assoc, Iso.hom_inv_id_assoc]
  have hgt : g ≫ t = 0 := by
    apply to_single_hom_ext
    exact (K.isZero_of_isStrictlyGE 0 i (by dsimp [i]; lia)).eq_of_src _ _
  refine ⟨_, f, inferInstanceAs (Mono (_ ≫ _ ≫ _)), Ext.ext ?_⟩
  simp only [← cancel_mono (shiftIso.hom.app (L.opcycles i)), comp_hom, mk₀_hom,
    ShiftedHom.comp_mk₀, zero_hom, Limits.zero_comp, assoc]
  -- Naturality identifies the shifted pushforward with the map of single complexes in degree i.
  change e.hom ≫ ((singleFunctors C).functor 0 ⋙
    shiftFunctor (DerivedCategory C) (n + 1 : ℤ)).map f ≫ shiftIso.hom.app (L.opcycles i) = 0
  rw [shiftIso.hom.naturality f, ← assoc]
  -- The resulting composite is the roof followed by the map to the opcycles.
  change φ ≫ Q.map (S.map f) = 0
  rw [← hst, hφ, Q.map_comp, assoc, IsIso.inv_hom_id_assoc, ← Q.map_comp, hgt, Q.map_zero]

end CategoryTheory.Abelian.Ext
