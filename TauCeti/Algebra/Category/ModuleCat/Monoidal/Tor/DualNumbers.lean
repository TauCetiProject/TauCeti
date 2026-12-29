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

For a module `N` annihilated by `ε`, tensoring the periodic resolution of
`k[ε]/(ε)` with `N` kills all differentials. Thus the Tor object in each degree
is isomorphic to `N`. In particular, over a nontrivial commutative ring the residue
module has nonzero self-Tor in every degree. For `k = ℤ`, this gives a cyclic module
with nonzero self-Tor in every positive degree.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace TauCeti

universe u

variable (k : Type u) [CommRing k] {N : ModuleCat.{u} (DualNumber k)}

/-- Tensoring multiplication by `ε` with a module killed by `ε` gives zero. -/
theorem whiskerLeft_dualNumberEpsSmul_eq_zero
    (hN : ∀ x : N, (DualNumber.eps : DualNumber k) • x = 0) :
    N ◁ dualNumberEpsSmul k = 0 := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  rw [ModuleCat.hom_whiskerLeft, LinearMap.lTensor_tmul, dualNumberEpsSmul_hom,
    LinearMap.mulLeft_apply, ← smul_eq_mul, ← TensorProduct.smul_tmul, hN,
    TensorProduct.zero_tmul, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- Tensoring the periodic resolution with a module killed by `ε` kills its differentials. -/
theorem whiskerLeft_dualNumberProjectiveResolution_d_eq_zero
    (hN : ∀ x : N, (DualNumber.eps : DualNumber k) • x = 0) (i j : ℕ) :
    N ◁ (dualNumberProjectiveResolution k).complex.d i j = 0 := by
  by_cases h : j + 1 = i
  · subst i
    rw [dualNumberProjectiveResolution_complex_d]
    let f := (dualNumberProjectiveResolutionXIso k (j + 1)).hom
    let g := (dualNumberProjectiveResolutionXIso k j).inv
    have hz : N ◁ (dualNumberEpsSmul k ≫ g) = 0 :=
      (whiskerLeft_comp N _ _).trans (by
        rw [whiskerLeft_dualNumberEpsSmul_eq_zero k hN, zero_comp])
    exact (whiskerLeft_comp N f _).trans (by rw [hz, comp_zero])
  · rw [(dualNumberProjectiveResolution k).complex.shape i j h]
    exact @MonoidalPreadditive.whiskerLeft_zero (ModuleCat.{u} (DualNumber k))
      inferInstance inferInstance inferInstance inferInstance N
      ((dualNumberProjectiveResolution k).complex.X i)
      ((dualNumberProjectiveResolution k).complex.X j)

/-- The residue module kills multiplication by `ε` under tensor product. -/
@[simp]
theorem dualNumberResidue_whiskerLeft_dualNumberEpsSmul :
    dualNumberResidue k ◁ dualNumberEpsSmul k = 0 :=
  whiskerLeft_dualNumberEpsSmul_eq_zero k (eps_smul_dualNumberResidue k)

/-- All differentials vanish after tensoring the periodic resolution with the residue module. -/
@[simp]
theorem dualNumberResidue_whiskerLeft_d_eq_zero (i j : ℕ) :
    dualNumberResidue k ◁ (dualNumberProjectiveResolution k).complex.d i j = 0 :=
  whiskerLeft_dualNumberProjectiveResolution_d_eq_zero k (eps_smul_dualNumberResidue k) i j

/-- The Tor of a module killed by `ε` with the residue module is that module in every degree. -/
noncomputable def dualNumberTorIso (hN : ∀ x : N, (DualNumber.eps : DualNumber k) • x = 0) (n : ℕ) :
    ((Tor (ModuleCat.{u} (DualNumber k)) n).obj N).obj (dualNumberResidue k) ≅ N :=
  let F := (tensoringLeft (ModuleCat.{u} (DualNumber k))).obj N
  let e := (dualNumberProjectiveResolution k).leftDerivedObjIsoOfMapDEqZero F n
    (whiskerLeft_dualNumberProjectiveResolution_d_eq_zero k hN (n + 1) n)
    (whiskerLeft_dualNumberProjectiveResolution_d_eq_zero k hN n _)
  e ≪≫ F.mapIso (dualNumberProjectiveResolutionXIso k n) ≪≫ ρ_ N

/-- On cycle classes the Tor isomorphism includes the cycles into the tensor complex,
identifies the resolution term with the free module and applies the right unitor. -/
@[reassoc]
theorem homologyπ_isoLeftDerivedObj_inv_dualNumberTorIso_hom
    (hN : ∀ x : N, (DualNumber.eps : DualNumber k) • x = 0) (n : ℕ) :
    let F := (tensoringLeft (ModuleCat.{u} (DualNumber k))).obj N
    let P := dualNumberProjectiveResolution k
    let C := (F.mapHomologicalComplex _).obj P.complex
    C.homologyπ n ≫ (P.isoLeftDerivedObj F n).inv ≫ (dualNumberTorIso k hN n).hom =
      C.iCycles n ≫ F.map (dualNumberProjectiveResolutionXIso k n).hom ≫ (ρ_ N).hom := by
  let F := (tensoringLeft (ModuleCat.{u} (DualNumber k))).obj N
  let P := dualNumberProjectiveResolution k
  have h := P.homologyπ_isoLeftDerivedObj_inv_leftDerivedObjIsoOfMapDEqZero_hom_assoc F n
    (whiskerLeft_dualNumberProjectiveResolution_d_eq_zero k hN (n + 1) n)
    (whiskerLeft_dualNumberProjectiveResolution_d_eq_zero k hN n _)
    (F.map (dualNumberProjectiveResolutionXIso k n).hom ≫ (ρ_ N).hom)
  simpa only [dualNumberTorIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] using! h

/-- The residue module of the dual numbers has nonzero self-Tor in every degree. -/
theorem not_isZero_tor_dualNumberResidue [Nontrivial k] (n : ℕ) :
    ¬ IsZero (((Tor (ModuleCat.{u} (DualNumber k)) n).obj (dualNumberResidue k)).obj
      (dualNumberResidue k)) := by
  intro h
  have := ModuleCat.isZero_iff_subsingleton.mp
    (h.of_iso (dualNumberTorIso k (eps_smul_dualNumberResidue k) n).symm)
  exact not_subsingleton k (dualNumberResidueEquiv k).symm.injective.subsingleton

end TauCeti
