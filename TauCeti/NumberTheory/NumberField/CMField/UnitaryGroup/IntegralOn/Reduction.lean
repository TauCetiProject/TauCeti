/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Inflate
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseChange
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseChange.Integral

/-!
# Reduction at a place on the level at that place

Let `E` be a CM field, `G_f` its finite adelic unitary group and `w` a finite place. The level
`K_{w} = integralOn E ι {w}` consists of the `g ∈ G_f` whose component `g_w` lies in `GL_n(𝒪_w)`.
This file defines the **integral component** `K_{w} → GL_n(𝒪_w)` and the **reduction**
`K_{w} → GL_n(k_w)`. They extend the integral component and the reduction of
`integralAdelicUnitaryGroup E ι ≤ K_{w}`
(`TauCeti.finiteAdelicUnitaryGroup.integralOnProj_inclusion`,
`TauCeti.finiteAdelicUnitaryGroup.residueOnProj_inclusion`). The reduction at `w` is the reduction
`HeckeRing.GLn.integralGLResidue` of `GL_n(𝒪_w) ⊆ GL_n(E_w)` applied to the component at `w`
(`TauCeti.finiteAdelicUnitaryGroup.integralGLResidue_proj`), so by the naturality of
`HeckeRing.GLn.integralGLResidue` it is compatible with the operations used to compare eigenforms
over a CM field `K` and an extension `L`:

* transport along an isomorphism `e : K ≃+* L` carrying `w` to `w'` maps `K_{w}` onto `K_{w'}`,
  and the reduction at `w'` of the transport of `g` is the reduction of `g` at `w` followed by the
  residue isomorphism `k_w ≃ k_{w'}` induced by `e`;
* base change maps `K_{v}` into `K_{w}` for `w` above `v`, and the reduction at `w` of the base
  change of `g` is the reduction of `g` at `v` followed by the residue-field map `k_v → k_w`.

Inflating a function of `GL_n(k_w)` along `integralGLResidue` and composing with the component at
`w` is its inflation along the reduction on `K_{w}`
(`inflateSubgroup_integralGLResidue_comp_proj`). These are the reductions of the Shintani matching
of inflated characters.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.integralOnProj`,
  `TauCeti.finiteAdelicUnitaryGroup.residueOnProj`: the integral component and the reduction on
  `K_{w}`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.residueOnProj_inclusion`: on `integralAdelicUnitaryGroup E ι`
  the reduction is `integralAdelicUnitaryGroup.residueProj`.
* `TauCeti.finiteAdelicUnitaryGroup.integralGLResidue_proj`: the reduction is
  `HeckeRing.GLn.integralGLResidue` of the component.
* `TauCeti.finiteAdelicUnitaryGroup.residueOnProj_mapEquiv`: reduction under transport.
* `TauCeti.finiteAdelicUnitaryGroup.residueOnProj_baseChange`: reduction of a base change.
* `TauCeti.finiteAdelicUnitaryGroup.inflateSubgroup_integralGLResidue_comp_proj`: inflation along
  the component at `w`.

## References

The reduction and its behaviour under the Galois action and base change follow `New.reduceGL`
(`src/Lib/Adelic/Unitary/CongruenceLevels.lean`), `New.map_locMap_mem_intGL_iff`
(`src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean`), and `New.reduceGL_map_locMap` and
`New.inflateConj` (`src/Lib/GaloisRep/BaseChange/ShintaniLift.lean`) of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). The source
reduces matrices over the completion with integral entries; here the reduction is read off the
level `K_{w}` of the adelic unitary group `finiteAdelicUnitaryGroup`, and transport is along any
field isomorphism.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField IsLocalRing
open HeckeRing.GLn

namespace TauCeti.finiteAdelicUnitaryGroup

section Proj

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (E ι) in
/-- The **integral component** `g_w ∈ GL_n(𝒪_w)` of an element `g` of the level `K_{w}`. -/
def integralOnProj (w : HeightOneSpectrum (𝓞 E)) :
    integralOn E ι {w} →* GL ι (w.adicCompletionIntegers E) :=
  (MonoidHom.ofInjective (GeneralLinearGroup.map_injective (n := ι)
    (f := (w.adicCompletionIntegers E).subtype) Subtype.val_injective)).symm.toMonoidHom.comp
    (((proj E ι w).comp (integralOn E ι {w}).subtype).codRestrict _
      fun g ↦ mem_integralOn_iff.1 g.property w rfl)

/-- The integral component at `w`, read in `GL_n(E_w)`, is the component `g_w`. -/
@[simp]
theorem map_subtype_integralOnProj (w : HeightOneSpectrum (𝓞 E)) (g : integralOn E ι {w}) :
    GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype (integralOnProj E ι w g) =
      proj E ι w g :=
  MonoidHom.apply_ofInjective_symm (GeneralLinearGroup.map_injective Subtype.val_injective) _

/-- The integral component at `w` is the matrix over `𝒪_w` that `g_w` comes from. -/
theorem integralOnProj_eq_iff {w : HeightOneSpectrum (𝓞 E)} {g : integralOn E ι {w}}
    {k : GL ι (w.adicCompletionIntegers E)} :
    integralOnProj E ι w g = k ↔
      proj E ι w g = GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype k := by
  rw [← map_subtype_integralOnProj,
    (GeneralLinearGroup.map_injective Subtype.val_injective).eq_iff]

variable (E ι) in
/-- The **reduction** `K_{w} → GL_n(k_w)` at the place `w`. -/
def residueOnProj (w : HeightOneSpectrum (𝓞 E)) :
    integralOn E ι {w} →* GL ι (ResidueField (w.adicCompletionIntegers E)) :=
  (GeneralLinearGroup.map (residue (w.adicCompletionIntegers E))).comp (integralOnProj E ι w)

/-- The reduction at `w` is the reduction of the integral component at `w`. -/
theorem residueOnProj_apply (w : HeightOneSpectrum (𝓞 E)) (g : integralOn E ι {w}) :
    residueOnProj E ι w g =
      GeneralLinearGroup.map (residue (w.adicCompletionIntegers E)) (integralOnProj E ι w g) :=
  (rfl)

/-- On `integralAdelicUnitaryGroup E ι ≤ K_{w}`, the integral component at `w` is
`integralAdelicUnitaryGroup.integralProj`. -/
@[simp]
theorem integralOnProj_inclusion (w : HeightOneSpectrum (𝓞 E))
    (g : integralAdelicUnitaryGroup E ι) :
    integralOnProj E ι w (Subgroup.inclusion (integralAdelicUnitaryGroup_le_integralOn {w}) g) =
      integralAdelicUnitaryGroup.integralProj E ι w g := by
  rw [integralOnProj_eq_iff, Subgroup.coe_inclusion,
    integralAdelicUnitaryGroup.map_subtype_integralProj]

/-- On `integralAdelicUnitaryGroup E ι ≤ K_{w}`, the reduction at `w` is
`integralAdelicUnitaryGroup.residueProj`. -/
@[simp]
theorem residueOnProj_inclusion (w : HeightOneSpectrum (𝓞 E))
    (g : integralAdelicUnitaryGroup E ι) :
    residueOnProj E ι w (Subgroup.inclusion (integralAdelicUnitaryGroup_le_integralOn {w}) g) =
      integralAdelicUnitaryGroup.residueProj E ι w g := by
  rw [residueOnProj_apply, integralOnProj_inclusion, integralAdelicUnitaryGroup.residueProj_apply]

omit [IsCMField E] in
/-- The map `GL_n(𝒪_w) → GL_n(E_w)` of `integralGL` is the one of `integralOn`: `algebraMap`
from `𝒪_w` is the inclusion `(w.adicCompletionIntegers E).subtype`. -/
private theorem map_algebraMap_eq_map_subtype (w : HeightOneSpectrum (𝓞 E)) :
    GeneralLinearGroup.map (n := ι) (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))
      = GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype :=
  congrArg _ (RingHom.ext fun x ↦ ValuationSubring.algebraMap_apply _ x)

/-- `g` lies in the level at `w` exactly when its component at `w` lies in `GL_n(𝒪_w)`. -/
theorem mem_integralOn_singleton_iff {w : HeightOneSpectrum (𝓞 E)}
    {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ integralOn E ι {w} ↔
      proj E ι w g ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι := by
  rw [mem_integralOn_iff, integralGL, map_algebraMap_eq_map_subtype]
  simp only [Set.mem_singleton_iff, forall_eq]

/-- **The reduction is the reduction of the component**: the reduction in `GL_n(k_w)` of the
component at `w` of `g ∈ K_{w}`, an element of `GL_n(𝒪_w)` inside `GL_n(E_w)`, is the reduction
of `g` at `w`. -/
theorem integralGLResidue_proj (w : HeightOneSpectrum (𝓞 E)) (g : integralOn E ι {w}) :
    integralGLResidue (w.adicCompletionIntegers E) (w.adicCompletion E) ι
        ⟨proj E ι w g, mem_integralOn_singleton_iff.1 g.property⟩ =
      residueOnProj E ι w g := by
  have h : (⟨proj E ι w g, mem_integralOn_singleton_iff.1 g.property⟩ :
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι) =
      ⟨GeneralLinearGroup.map (algebraMap _ _) (integralOnProj E ι w g), _, rfl⟩ :=
    Subtype.ext (by simp only [map_algebraMap_eq_map_subtype, map_subtype_integralOnProj])
  rw [h, integralGLResidue_map, residueOnProj_apply]

end Proj

section Transport

variable {K L : Type*} [Field K] [NumberField K] [IsCMField K] [Field L] [NumberField L]
  [IsCMField L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transport along `e : K ≃+* L` carrying `w` to `w'` maps the level `K_{w}` onto `K_{w'}`. -/
theorem mapEquiv_mem_integralOn_singleton_iff (e : K ≃+* L) {w : HeightOneSpectrum (𝓞 K)}
    {w' : HeightOneSpectrum (𝓞 L)} (hw : ∀ x, w'.valuation L (e x) = w.valuation K x)
    {g : finiteAdelicUnitaryGroup K ι} :
    mapEquiv ι e g ∈ integralOn L ι {w'} ↔ g ∈ integralOn K ι {w} := by
  simp only [mem_integralOn_iff, Set.mem_singleton_iff, forall_eq, proj_mapEquiv e hw]
  -- `ValuationSubring.subtype A` is by definition the inclusion of the subring `A.toSubring`
  exact GeneralLinearGroup.map_mem_range_map_subtype_iff
    (r := (w.adicCompletionIntegers K).toSubring) (s := (w'.adicCompletionIntegers L).toSubring)
    fun _ ↦ adicCompletionCongr_mem_adicCompletionIntegers_iff hw

/-- **Reduction under transport** at a single place: if `e : K ≃+* L` carries `w` to `w'`, the
reduction at `w'` of the transport of `g` is the reduction of `g` at `w` followed by the residue
isomorphism `k_w ≃ k_{w'}` induced by `e`. -/
theorem residueOnProj_mapEquiv (e : K ≃+* L) {w : HeightOneSpectrum (𝓞 K)}
    {w' : HeightOneSpectrum (𝓞 L)} (hw : ∀ x, w'.valuation L (e x) = w.valuation K x)
    (g : integralOn K ι {w}) :
    residueOnProj L ι w' ⟨mapEquiv ι e g, (mapEquiv_mem_integralOn_singleton_iff e hw).2
        g.property⟩ =
      GeneralLinearGroup.map
        (ResidueField.map (adicCompletionIntegersCongr w w' e hw : _ →+* _))
        (residueOnProj K ι w g) := by
  have hc : (adicCompletionCongr w w' e hw : w.adicCompletion K →+* w'.adicCompletion L).comp
      (algebraMap (w.adicCompletionIntegers K) (w.adicCompletion K)) =
      (algebraMap (w'.adicCompletionIntegers L) (w'.adicCompletion L)).comp
        (adicCompletionIntegersCongr w w' e hw :
          w.adicCompletionIntegers K →+* w'.adicCompletionIntegers L) :=
    RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, ValuationSubring.algebraMap_apply, RingHom.coe_coe,
        coe_adicCompletionIntegersCongr_apply]
  rw [← integralGLResidue_proj, ← integralGLResidue_proj, ← integralGLResidue_map_of_comp hc]
  congr 2
  exact proj_mapEquiv e hw g.val

end Transport

section BaseChange

open scoped AdicCompletionExtension

variable {K L : Type*} [Field K] [NumberField K] [IsCMField K] [Field L] [NumberField L]
  [IsCMField L] [Algebra K L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The base change of `g` lies in the level at a place `w` of `L` exactly when `g` lies in the
level at the place below `w`. -/
@[simp]
theorem baseChange_mem_integralOn_singleton_iff (w : HeightOneSpectrum (𝓞 L))
    {g : finiteAdelicUnitaryGroup K ι} :
    baseChange K L ι g ∈ integralOn L ι {w} ↔ g ∈ integralOn K ι {w.under (𝓞 K)} := by
  simp only [mem_integralOn_iff, Set.mem_singleton_iff, forall_eq]
  exact proj_baseChange_mem_range_iff g w

/-- **Reduction of a base change** at a single place: the reduction at `w` of the base change of
`g` is the reduction of `g` at the place `v` below `w` followed by the residue-field map
`k_v → k_w`. -/
theorem residueOnProj_baseChange (w : HeightOneSpectrum (𝓞 L))
    (g : integralOn K ι {w.under (𝓞 K)}) :
    residueOnProj L ι w
        ⟨baseChange K L ι g, (baseChange_mem_integralOn_singleton_iff w).2 g.property⟩ =
      GeneralLinearGroup.map (ResidueField.map (algebraMap
        ((w.under (𝓞 K)).adicCompletionIntegers K) (w.adicCompletionIntegers L)))
        (residueOnProj K ι (w.under (𝓞 K)) g) := by
  have hc : (algebraMap ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion L)).comp
      (algebraMap _ _) = (algebraMap _ _).comp (algebraMap
        ((w.under (𝓞 K)).adicCompletionIntegers K) (w.adicCompletionIntegers L)) :=
    RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, ValuationSubring.algebraMap_apply,
        algebraMap_adicCompletionIntegersExtensionAlgebra, coe_adicCompletionIntegersExtension,
        algebraMap_adicCompletionExtensionAlgebra]
  rw [← integralGLResidue_proj, ← integralGLResidue_proj, ← integralGLResidue_map_of_comp hc]
  congr 2
  rw [proj_baseChange, algebraMap_adicCompletionExtensionAlgebra]

end BaseChange

section Local

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **Inflation along the component at `w`.** Inflating `f : GL_n(k_w) → M` along the reduction
`GL_n(𝒪_w) → GL_n(k_w)` to a function on `GL_n(E_w)`, zero outside `GL_n(𝒪_w)`, and composing
with the component at `w` is the inflation of `f` along the reduction on the level `K_{w}`. -/
theorem inflateSubgroup_integralGLResidue_comp_proj {M : Type*} [Zero M]
    (w : HeightOneSpectrum (𝓞 E)) (f : GL ι (ResidueField (w.adicCompletionIntegers E)) → M) :
    (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι).inflateSubgroup
        (integralGLResidue _ _ ι) f ∘ proj E ι w =
      (integralOn E ι {w}).inflateSubgroup (residueOnProj E ι w) f := by
  set K := integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι
  funext g
  by_cases h : g ∈ integralOn E ι {w}
  · rw [Function.comp_apply,
      Subgroup.inflateSubgroup_of_mem (K := K) (mem_integralOn_singleton_iff.1 h),
      Subgroup.inflateSubgroup_of_mem h, integralGLResidue_proj w ⟨g, h⟩]
  · rw [Function.comp_apply,
      Subgroup.inflateSubgroup_of_notMem (mt mem_integralOn_singleton_iff.2 h),
      Subgroup.inflateSubgroup_of_notMem h]

end Local

end TauCeti.finiteAdelicUnitaryGroup
