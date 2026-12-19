/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import TauCeti.Algebra.Homology.ModuleCat.Extend
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Canonical
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Comparison of canonical homology base change maps

Bijectivity of canonical homology base change is preserved by extension by zero and by chain
maps that induce homology isomorphisms before and after scalar extension.
-/

public section

open CategoryTheory ComplexShape Module TensorProduct

noncomputable section

namespace HomologicalComplex

universe u

variable {R : Type u} [CommRing R] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

private lemma mapExtendIso_hom_f_extendScalarsTmul (K : HomologicalComplex (ModuleCat.{u} R) c)
    (e : c.Embedding c') {j : ι} {j' : ι'} (hj : e.f j = j')
    (S : Type u) [CommRing S] [Algebra R S] (s : S) (z : K.X j) :
    let F := ModuleCat.extendScalars (algebraMap R S)
    let L := (F.mapHomologicalComplex c).obj K
    (mapExtendIso F K e).hom.f j'
      ((ModuleCat.extendScalarsAlgebraMapIso (S := S) ((K.extend e).X j')).inv
        (s ⊗ₜ[R] (K.extendXIso e hj).inv z)) =
      (L.extendXIso e hj).inv ((ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X j)).inv
        (s ⊗ₜ[R] z)) := by
  let F := ModuleCat.extendScalars (algebraMap R S)
  dsimp only
  rw [mapExtendIso_hom_f F K e hj, ModuleCat.comp_apply]
  congr 1
  let g := (K.extendXIso e hj).hom
  let y := (K.extendXIso e hj).inv z
  have hy : g y = z := (K.extendXIso e hj).toLinearEquiv.apply_symm_apply z
  exact (congrArg (F.map g ·)
    (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul ((K.extend e).X j') s y)).trans
    ((ModuleCat.ExtendScalars.map_tmul (algebraMap R S) g s y).trans (by
      rw [hy]
      exact (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (K.X j) s z).symm))

/-- Extension by zero along an embedding preserves the canonical homology base change map. -/
theorem homologyBaseChange_extend (K : HomologicalComplex (ModuleCat.{u} R) c)
    (e : c.Embedding c') {j : ι} {j' : ι'} (hj : e.f j = j')
    {i k : ι} {i' k' : ι'} (hi : c.prev j = i) (hk : c.next j = k)
    (hi' : c'.prev j' = i') (hk' : c'.next j' = k')
    (S : Type u) [CommRing S] [Algebra R S] :
    (homologyMap (mapExtendIso (ModuleCat.extendScalars (algebraMap R S)) K e).hom j').hom ∘ₗ
        (K.extend e).homologyBaseChange hi' hk' S ∘ₗ
        (K.extendHomologyIso e hj).inv.hom.baseChange S =
      (extendHomologyIso (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
        c).obj K) e hj).inv.hom ∘ₗ
        K.homologyBaseChange hi hk S := by
  subst i k i' k'
  let F := ModuleCat.extendScalars (algebraMap R S)
  let L := (F.mapHomologicalComplex c).obj K
  let H := (L.extend e).homology j'
  have hk : c.next j = c.next j := rfl
  have hk' : c'.next j' = c'.next j' := rfl
  have hi : c.prev j = c.prev j := rfl
  have hi' : c'.prev j' = c'.prev j' := rfl
  let : Module R H := Module.restrictScalars R S H
  let : IsScalarTower R S H := IsScalarTower.restrictScalars R S H
  refine TensorProduct.AlgebraTensorModule.ext fun s x ↦ ?_
  obtain ⟨z, rfl⟩ := K.moduleCatKerHomologyClass_surjective hk x
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
  let K' := K.extend e
  let ψ := (mapExtendIso F K e).hom
  -- Express the comparison on the chosen cycle representative in the two complexes.
  change homologyMap ψ j' (K'.homologyBaseChange rfl hk' S
      (s ⊗ₜ[R] (K.extendHomologyIso e hj).inv (K.moduleCatKerHomologyClass hk z))) =
    (L.extendHomologyIso e hj).inv
      (K.homologyBaseChange rfl hk S (s ⊗ₜ[R] K.moduleCatKerHomologyClass hk z))
  have hz := LinearMap.mem_ker.mp (K.extendKerCycle (k' := c'.next j') e hj hk z).property
  rw [extendKerCycle_val] at hz
  have hzπ : (K.extendHomologyIso e hj).inv (K.moduleCatKerHomologyClass hk z) =
      K'.moduleCatKerHomologyClass hk' (K.extendKerCycle e hj hk z) := by
    simpa only [moduleCatKerHomologyClass_apply, extendKerCycle_val] using
      K.extendHomologyIso_inv_homologyπ_moduleCatCyclesMk e hj z.val _ hk z.property _ hk' hz
  rw [hzπ,
    K'.homologyBaseChange_tmul_moduleCatKerHomologyClass hi' hk',
    K.homologyBaseChange_tmul_moduleCatKerHomologyClass hi hk]
  let w := K.extendScalarsTmulCycle S s z
  have hw := LinearMap.mem_ker.mp (L.extendKerCycle (k' := c'.next j') e hj hk w).property
  rw [extendKerCycle_val] at hw
  have hwπ : (L.extendHomologyIso e hj).inv (L.moduleCatKerHomologyClass hk w) =
      (L.extend e).moduleCatKerHomologyClass hk' (L.extendKerCycle e hj hk w) := by
    simpa only [moduleCatKerHomologyClass_apply, extendKerCycle_val] using
      L.extendHomologyIso_inv_homologyπ_moduleCatCyclesMk e hj w.val _ hk w.property _ hk' hw
  rw [hwπ, homologyMap_moduleCatKerHomologyClass hk']
  congr 1
  apply Subtype.ext
  simp only [w, extendScalarsTmulCycle_val, extendKerCycle_val]
  exact mapExtendIso_hom_f_extendScalarsTmul K e hj S s z.val

/-- Bijectivity of canonical homology base change is invariant under extension by zero. -/
theorem homologyBaseChange_bijective_extend_iff (K : HomologicalComplex (ModuleCat.{u} R) c)
    (e : c.Embedding c') {j : ι} {j' : ι'} (hj : e.f j = j')
    {i k : ι} {i' k' : ι'} (hi : c.prev j = i) (hk : c.next j = k)
    (hi' : c'.prev j' = i') (hk' : c'.next j' = k')
    (S : Type u) [CommRing S] [Algebra R S] :
    Function.Bijective ((K.extend e).homologyBaseChange hi' hk' S) ↔
    Function.Bijective (K.homologyBaseChange hi hk S) := by
  subst i k i' k'
  let F := ModuleCat.extendScalars (algebraMap R S)
  let e₁ := (K.extendHomologyIso e hj).toLinearEquiv.symm.baseChange R S _ _
  let e₂ := (homologyMapIso (mapExtendIso F K e) j').toLinearEquiv
  let e₃ := (extendHomologyIso ((F.mapHomologicalComplex c).obj K) e hj).toLinearEquiv.symm
  let f := (K.extend e).homologyBaseChange (rfl : c'.prev j' = c'.prev j')
    (rfl : c'.next j' = c'.next j') S
  let g := K.homologyBaseChange (rfl : c.prev j = c.prev j) (rfl : c.next j = c.next j) S
  have h : e₃.toLinearMap.comp g = (e₂.toLinearMap.comp f).comp e₁.toLinearMap :=
    (K.homologyBaseChange_extend e hj rfl rfl rfl rfl S).symm
  exact (e₂.bijective.of_comp_iff' f).symm.trans (LinearEquiv.bijective_iff_of_comp_eq e₁ e₃ h)

/-- A chain map inducing an isomorphism on homology before and after scalar extension transfers
bijectivity of the canonical base change comparison in that degree. -/
theorem homologyBaseChange_bijective_iff_of_quasiIsoAt
    {K L : HomologicalComplex (ModuleCat.{u} R) c} (φ : K ⟶ L)
    {i' i j : ι} (hi' : c.prev i = i') (hij : c.next i = j)
    (S : Type u) [CommRing S] [Algebra R S] [QuasiIsoAt φ i]
    [QuasiIsoAt (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).map φ) i] :
    Function.Bijective (K.homologyBaseChange hi' hij S) ↔
      Function.Bijective (L.homologyBaseChange hi' hij S) := by
  let F := (ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c
  let e := (asIso (homologyMap φ i)).toLinearEquiv
  let e' := (asIso (homologyMap (F.map φ) i)).toLinearEquiv
  exact (LinearEquiv.bijective_iff_of_comp_eq (e.baseChange R S _ _) e'
    (K.homologyBaseChange_naturality hi' hij φ S)).symm

end HomologicalComplex
