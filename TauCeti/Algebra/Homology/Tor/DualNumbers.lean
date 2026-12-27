/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import TauCeti.Algebra.Homology.Ext.DualNumbers
import TauCeti.CategoryTheory.Abelian.LeftDerived

/-!
# Self-Tor of the residue module of the dual numbers

Tensoring the periodic resolution of `k[ε]/(ε)` with this module kills all
differentials. Over a nontrivial commutative ring the resulting Tor objects are
nonzero in every degree. This gives the algebraic nonvanishing in the point
check of DiamondEtaleCohomology C9.12, in particular for `k = ℤ`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace TauCeti

universe u

variable (k : Type u) [CommRing k]

/-- Tensoring the periodic resolution with the residue module kills its differentials. -/
theorem dualNumberResidue_whiskerLeft_d_eq_zero (i j : ℕ) :
    dualNumberResidue k ◁ (dualNumberProjectiveResolution k).complex.d i j = 0 := by
  by_cases h : j + 1 = i
  · subst i
    rw [dualNumberProjectiveResolution_complex_d]
    have hz : dualNumberResidue k ◁ dualNumberEpsSmul k = 0 := by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro x y
      rw [ModuleCat.hom_whiskerLeft, LinearMap.lTensor_tmul, dualNumberEpsSmul_hom,
        LinearMap.mulLeft_apply, ← smul_eq_mul]
      rw [← TensorProduct.smul_tmul, eps_smul_dualNumberResidue, TensorProduct.zero_tmul,
        ModuleCat.hom_zero, LinearMap.zero_apply]
    apply ModuleCat.hom_ext
    have hz' := congrArg ModuleCat.Hom.hom hz
    rw [ModuleCat.hom_whiskerLeft, ModuleCat.hom_zero] at hz'
    simp only [ModuleCat.hom_whiskerLeft, ModuleCat.hom_comp, LinearMap.lTensor_comp,
      hz', LinearMap.zero_comp, LinearMap.comp_zero, ModuleCat.hom_zero]
  · rw [(dualNumberProjectiveResolution k).complex.shape i j h]
    exact ModuleCat.hom_ext (by rw [ModuleCat.hom_whiskerLeft, ModuleCat.hom_zero,
      LinearMap.lTensor_zero, ModuleCat.hom_zero])

/-- The residue module of the dual numbers has nonzero self-Tor in every degree. -/
theorem dualNumberResidue_tor_not_isZero [Nontrivial k] (n : ℕ) :
    ¬ IsZero (((Tor (ModuleCat.{u} (DualNumber k)) n).obj (dualNumberResidue k)).obj
      (dualNumberResidue k)) := by
  let F := (tensoringLeft (ModuleCat.{u} (DualNumber k))).obj (dualNumberResidue k)
  let e := (dualNumberProjectiveResolution k).leftDerivedObjIsoOfMapDEqZero F n
    (dualNumberResidue_whiskerLeft_d_eq_zero k (n + 1) n)
    (dualNumberResidue_whiskerLeft_d_eq_zero k n _)
  let e' := e ≪≫ F.mapIso (dualNumberProjectiveResolutionXIso k n) ≪≫
    ρ_ (dualNumberResidue k)
  intro h
  have := ModuleCat.isZero_iff_subsingleton.mp (h.of_iso e'.symm)
  exact not_subsingleton k (dualNumberResidueEquiv k).symm.injective.subsingleton

end TauCeti
