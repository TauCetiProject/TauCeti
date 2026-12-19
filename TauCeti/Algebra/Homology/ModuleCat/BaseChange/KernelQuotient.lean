/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Kernel-modulo-image models of homology

For a complex of modules, the homology in each degree is the image of the kernel of
the outgoing differential in the cokernel of the incoming differential. These
linear equivalences also describe homology after extension of scalars along any
algebra, and compute the image of each cycle class.

## Main results

* `HomologicalComplex.homologyLinearEquiv`: the kernel-modulo-image model.
* `HomologicalComplex.homologyExtendScalarsLinearEquiv`: the corresponding model after
  scalar extension.
-/

public section

noncomputable section

open CategoryTheory Limits Module TensorProduct

universe u

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c)

private def homologyLinearEquivOfShortComplexIso {i j k : ι} (hi : c.prev j = i)
    (hk : c.next j = k) {T : ShortComplex (ModuleCat.{u} R)} (e : K.sc' i j k ≅ T) :
    K.homology j ≃ₗ[R] (LinearMap.ker T.g.hom).map (LinearMap.range T.f.hom).mkQ :=
  (K.homologyIsoSc' i j k hi hk ≪≫ ShortComplex.homologyMapIso e ≪≫
    T.moduleCatHomologyIso).toLinearEquiv ≪≫ₗ LinearMap.mapMkQKerEquiv _ _ _

private theorem coe_homologyLinearEquivOfShortComplexIso_moduleCatKerHomologyClass
    {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k)
    {T : ShortComplex (ModuleCat.{u} R)} (e : K.sc' i j k ≅ T)
    (z : LinearMap.ker (K.d j k).hom) :
    (K.homologyLinearEquivOfShortComplexIso hi hk e (K.moduleCatKerHomologyClass hk z) :
      T.X₂ ⧸ LinearMap.range T.f.hom) = Submodule.Quotient.mk (e.hom.τ₂ z.val) := by
  let y := K.moduleCatCyclesMk z.val k hk z.property
  let y' := (K.cyclesIsoSc' i j k hi hk).hom y
  let t := ShortComplex.cyclesMap e.hom y'
  have hy : K.iCycles j y = z.val := K.iCycles_moduleCatCyclesMk _ _ _ _ _
  have hz : K.moduleCatCyclesToKer j k y = z :=
    Subtype.ext ((K.coe_moduleCatCyclesToKer j k y).trans hy)
  have hπ : (T.moduleCatHomologyIso.hom
      ((ShortComplex.homologyMapIso e).hom
        ((K.homologyIsoSc' i j k hi hk).hom (K.homologyπ j y)))) =
      T.moduleCatLeftHomologyData.π (T.moduleCatCyclesIso.hom t) := by
    simp only [t, y', ← ModuleCat.comp_apply, Category.assoc, π_homologyIsoSc'_hom_assoc,
      ShortComplex.homologyMapIso_hom, ShortComplex.homologyπ_naturality_assoc,
      ShortComplex.π_moduleCatCyclesIso_hom]
  have ht : (T.moduleCatCyclesIso.hom t).val = e.hom.τ₂ z.val := by
    calc
      _ = T.iCycles t := T.moduleCatCyclesIso_hom_i_apply t
      _ = e.hom.τ₂ ((K.sc' i j k).iCycles y') := by
        simp only [t, ← ModuleCat.comp_apply, ShortComplex.cyclesMap_i]
      _ = e.hom.τ₂ z.val := congrArg (fun a ↦ e.hom.τ₂ a) (by
        simpa only [y', ← ModuleCat.comp_apply, cyclesIsoSc'_hom_iCycles] using hy)
  rw [← hz, moduleCatKerHomologyClass_moduleCatCyclesToKer, hz]
  simp only [homologyLinearEquivOfShortComplexIso, LinearEquiv.trans_apply,
    CategoryTheory.Iso.toLinearEquiv_apply, Iso.trans_hom, ModuleCat.comp_apply]
  rw [hπ]
  exact (LinearMap.coe_mapMkQKerEquiv_mk _ _ _ _).trans (congrArg Submodule.Quotient.mk ht)

/-- The homology in degree `j` of a complex `K` of `R`-modules is the image of the kernel of
`d : K.X j → K.X k` in the cokernel of `d : K.X i → K.X j`, where `i` and `k` are the degrees
before and after `j`. -/
def homologyLinearEquiv {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k) :
    K.homology j ≃ₗ[R]
      (LinearMap.ker (K.d j k).hom).map (LinearMap.range (K.d i j).hom).mkQ :=
  K.homologyLinearEquivOfShortComplexIso hi hk (Iso.refl _)

/-- The homology class of a cycle is its class modulo the incoming boundaries. -/
@[simp]
theorem coe_homologyLinearEquiv_moduleCatKerHomologyClass {i j k : ι} (hi : c.prev j = i)
    (hk : c.next j = k) (z : LinearMap.ker (K.d j k).hom) :
    (K.homologyLinearEquiv hi hk (K.moduleCatKerHomologyClass hk z) :
      K.X j ⧸ LinearMap.range (K.d i j).hom) = Submodule.Quotient.mk z.val :=
  K.coe_homologyLinearEquivOfShortComplexIso_moduleCatKerHomologyClass hi hk (Iso.refl _) z

/-- A quotient element represented by a cycle corresponds to its homology class. -/
theorem homologyLinearEquiv_symm_apply {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k)
    (z : LinearMap.ker (K.d j k).hom)
    (q : (LinearMap.ker (K.d j k).hom).map (LinearMap.range (K.d i j).hom).mkQ)
    (hq : q.val = Submodule.Quotient.mk z.val) :
    (K.homologyLinearEquiv hi hk).symm q = K.moduleCatKerHomologyClass hk z :=
  (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext (by simpa only [
    coe_homologyLinearEquiv_moduleCatKerHomologyClass] using hq))

private def extendScalarsShortComplex (S : Type u) [CommRing S] [Algebra R S]
    (i j k : ι) : ShortComplex (ModuleCat.{u} S) :=
  ShortComplex.mk (ModuleCat.ofHom ((K.d i j).hom.baseChange S))
    (ModuleCat.ofHom ((K.d j k).hom.baseChange S)) (by
      ext
      simp [← LinearMap.baseChange_comp, K.hom_d_comp_hom_d])

private def extendScalarsShortComplexIso (S : Type u) [CommRing S] [Algebra R S]
    (i j k : ι) :
    (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj K).sc' i j k ≅
      K.extendScalarsShortComplex S i j k := by
  let e (n : ι) := ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X n)
  exact ShortComplex.isoMk (e i) (e j) (e k)
    (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (K.d i j)).symm
    (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (K.d j k)).symm

/-- Over an `R`-algebra `S`, the homology in degree `j` of the complex `S ⊗_R K` obtained by
extension of scalars is the image of the kernel of `S ⊗_R d : S ⊗_R K.X j → S ⊗_R K.X k` in the
cokernel of `S ⊗_R d : S ⊗_R K.X i → S ⊗_R K.X j`, where `i` and `k` are the degrees before and
after `j`. -/
def homologyExtendScalarsLinearEquiv (S : Type u) [CommRing S] [Algebra R S]
    {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k) :
    (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj
      K).homology j ≃ₗ[S] (LinearMap.ker ((K.d j k).hom.baseChange S)).map
        (LinearMap.range ((K.d i j).hom.baseChange S)).mkQ :=
  (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj
    K).homologyLinearEquivOfShortComplexIso hi hk (K.extendScalarsShortComplexIso S i j k)

/-- The class of a cycle after scalar extension is its tensor-model representative modulo the
incoming boundaries. -/
@[simp↓]
theorem coe_homologyExtendScalarsLinearEquiv_moduleCatKerHomologyClass
    (S : Type u) [CommRing S] [Algebra R S] {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k)
    (z : LinearMap.ker ((ModuleCat.extendScalars (algebraMap R S)).map (K.d j k)).hom) :
    (K.homologyExtendScalarsLinearEquiv S hi hk
      (moduleCatKerHomologyClass
        (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj K) hk z) :
      (S ⊗[R] K.X j) ⧸ LinearMap.range ((K.d i j).hom.baseChange S)) =
        Submodule.Quotient.mk ((ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X j)).hom
          z.val) :=
  coe_homologyLinearEquivOfShortComplexIso_moduleCatKerHomologyClass _ hi hk
    (K.extendScalarsShortComplexIso S i j k) z

/-- A quotient element represented by a cycle in the tensor model corresponds to the
homology class of that cycle in the scalar-extended complex. -/
theorem homologyExtendScalarsLinearEquiv_symm_apply
    (S : Type u) [CommRing S] [Algebra R S] {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k)
    (z : LinearMap.ker ((ModuleCat.extendScalars (algebraMap R S)).map (K.d j k)).hom)
    (q : (LinearMap.ker ((K.d j k).hom.baseChange S)).map
      (LinearMap.range ((K.d i j).hom.baseChange S)).mkQ)
    (hq : q.val = Submodule.Quotient.mk
      ((ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X j)).hom z.val)) :
    (K.homologyExtendScalarsLinearEquiv S hi hk).symm q =
      moduleCatKerHomologyClass
        (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj K) hk z :=
  (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext (by
    rw [K.coe_homologyExtendScalarsLinearEquiv_moduleCatKerHomologyClass]
    exact hq))

end HomologicalComplex
