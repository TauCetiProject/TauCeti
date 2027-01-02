/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.MarkedModel.TameKernel
public import TauCeti.GroupTheory.Torsion.DivisionHull
import TauCeti.Algebra.Ring.Hom
import TauCeti.AlgebraicGeometry.Blowup.Tower.TameSymbol
import TauCeti.AlgebraicGeometry.ValuativeCriterion

/-!
# The rational tame kernel of a regular proper model of a curve

Let `O` be a Dedekind domain with fraction field `F`, let `C` be an integral curve over `F`, and let
`M` be a regular proper model of `C` over `O`. The tame kernel `M.tameKernel` consists of the
classes in Milnor `K₂` of the function field of `C` with trivial tame symbol at every
codimension-one point of `M.X` (`TauCeti.RegularProperModel.tameKernel`). This file is about its
rational version: the span of `M.tameKernel` in `ℚ ⊗ K₂ᴹ`, or, before tensoring, its division hull,
the subgroup of the classes with a nonzero integer multiple in `M.tameKernel`. A class lies in the
division hull exactly when all its tame symbols on `M.X` have finite order
(`TauCeti.RegularProperModel.mem_divisionHull_tameKernel_iff`).

The main result is that, when the unit groups of the residue fields of `O` are torsion, the
rational tame kernel is the same for all regular proper models of `C`
(`TauCeti.RegularProperModel.divisionHull_tameKernel_eq` and
`TauCeti.RegularProperModel.baseChange_rat_tameKernel_eq`). The condition on `O` holds when its
residue fields are finite, so for rings of integers and of `S`-integers of number fields. More
precisely, on a class whose tame symbols on one model all have finite order, so has the tame symbol
of every discrete valuation ring of the function field which contains `O`
(`TauCeti.RegularProperModel.isOfFinAddOrder_tameHom_of_specMap_comp_eq`): by properness the
valuation ring has a centre on the model, and the model is a regular surface. The two models need
not dominate one another. Nothing is claimed about the tame kernels themselves, before tensoring
with `ℚ`.

## Main results

* `TauCeti.RegularProperModel.mem_divisionHull_tameKernel_iff`: the division hull of the tame kernel
  consists of the classes whose tame symbols have finite order.
* `mem_divisionHull_tameKernel_iff_functionField_and_forall_isOfFinAddOrder`: for a curve it is cut
  out, in the division hull of the tame kernel of the function field, by the vertical tame symbols.
* `TauCeti.RegularProperModel.isOfFinAddOrder_tameHom_of_specMap_comp_eq`: finite order of the tame
  symbols on a model implies finite order for every discrete valuation ring over `O`;
  `TauCeti.RegularProperModel.isOfFinAddOrder_tameHom_of_forall_mem_range` states the condition on
  the valuation ring in its fraction field.
* `TauCeti.RegularProperModel.divisionHull_tameKernel_eq` and
  `TauCeti.RegularProperModel.baseChange_rat_tameKernel_eq`: independence of the model.

## References

* T. Dokchitser, R. de Jeu and D. Zagier, *Numerical verification of Beilinson's conjecture for
  K₂ of hyperelliptic curves*, Compos. Math. 142 (2006), §3.
* A. J. Scholl, *Integral elements in K-theory and products of modular curves*, 1.1.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, §8.3.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open AlgebraicGeometry.Scheme (fromSpecFunctionField)
open IsDedekindDomain TauCeti.AlgebraicGeometry TauCeti.SymbolCandidate

namespace TauCeti.RegularProperModel

universe u

variable {O F : Type u} [CommRing O] [Field F] [Algebra O F] [IsFractionRing O F]
  {C : Scheme.{u}} {toField : C ⟶ Spec (.of F)}

/-! ### The division hull of the tame kernel -/

/-- **The rational tame kernel of a model.** A nonzero multiple of a class lies in the tame kernel
of a regular proper model over a noetherian base exactly when all tame symbols of the class at the
codimension-one points of the model have finite order. -/
theorem mem_divisionHull_tameKernel_iff [IsIntegral C] [IsNoetherianRing O]
    {M : RegularProperModel O F C toField} {c : MilnorK.degree C.functionField 2} :
    c ∈ M.tameKernel.divisionHull ↔ ∀ y, IsOfFinAddOrder (M.tameHom y c) := by
  rw [tameKernel_eq_comap, ← AddSubgroup.comap_divisionHull, AddSubgroup.mem_comap,
    Scheme.mem_divisionHull_tameKernel_iff]
  simp only [tameHom_apply, LinearMap.toAddMonoidHom_coe]

/-- **The rational tame kernel of a model of a curve.** For a regular proper model of a curve, a
nonzero multiple of a class lies in the tame kernel of the model exactly when a nonzero multiple
lies in the tame kernel of the function field and the tame symbols of the class at the
codimension-one points over the nonzero prime ideals of the base have finite order. -/
theorem mem_divisionHull_tameKernel_iff_functionField_and_forall_isOfFinAddOrder [IsIntegral C]
    [IsNoetherianRing O] [C.Over (Spec (.of F))] {M : RegularProperModel O F C (C ↘ Spec (.of F))}
    (hC : topologicalKrullDim C ≤ 1) {c : MilnorK.degree C.functionField 2} :
    c ∈ M.tameKernel.divisionHull ↔ c ∈ (TauCeti.tameKernel F C.functionField).divisionHull ∧
      ∀ p : HeightOneSpectrum O, ∀ y : CodimensionOnePoint M.X,
        (M.toBase y).asIdeal = p.asIdeal → IsOfFinAddOrder (M.tameHom y c) := by
  have hC' (x : C) : coheight x ≤ 1 :=
    WithBot.coe_le_coe.1 ((coheight_le_topologicalKrullDim x).trans hC)
  refine ⟨fun h ↦ ⟨AddSubgroup.divisionHull_mono (M.tameKernel_le_tameKernel_functionField hC') h,
    fun _ y _ ↦ mem_divisionHull_tameKernel_iff.1 h y⟩, fun ⟨h, hv⟩ ↦
      mem_divisionHull_tameKernel_iff.2 fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ | ⟨p, hp⟩ := M.exists_genericFibreInclusion_eq_or_exists_asIdeal_eq y
  · have := M.isRegularLocalRing_stalk
    obtain ⟨n, hn, hnc⟩ := AddSubgroup.mem_divisionHull.1 h
    refine isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨n, hn, ?_⟩
    rw [← map_zsmul, M.tameHom_eq_zero_iff_of_genericFibreInclusion_eq hx]
    exact Scheme.mem_tameKernel_iff.1 (Scheme.tameKernel_functionField_le_tameKernel F hnc) x
  · exact hv p y hp

/-! ### Independence of the model -/

variable [IsDedekindDomain O] [IsIntegral C]

/-- **Tame symbols of finite order at all discrete valuation rings over the base.** Let `M` be a
regular proper model of a curve `C` over a Dedekind domain `O` whose residue fields have torsion
unit groups. If all tame symbols of a class at the codimension-one points of `M.X` have finite
order, then so has its tame symbol for every discrete valuation ring `V` of the function field of
`C` over `O`. Here the fraction field `L` of `V` is identified with the function field by `e`, and
`V` is over `O` by a morphism `b : Spec V ⟶ Spec O` compatible with the structure of `C`. -/
theorem isOfFinAddOrder_tameHom_of_specMap_comp_eq (M : RegularProperModel O F C toField)
    (hO : ∀ p : HeightOneSpectrum O, IsMulTorsion (O ⧸ p.asIdeal)ˣ)
    (hC : topologicalKrullDim C ≤ 1) {c : MilnorK.degree C.functionField 2}
    (hc : ∀ x, IsOfFinAddOrder (M.tameHom x c)) {V L : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field L] [Algebra V L] [IsFractionRing V L]
    (e : C.functionField ≃+* L) (b : Spec (.of V) ⟶ Spec (.of O))
    (hb : Spec.map (CommRingCat.ofHom (algebraMap V L)) ≫ b =
      Spec.map (CommRingCat.ofHom (e : C.functionField →+* L)) ≫ fromSpecFunctionField C ≫
        toField ≫ Spec.map (CommRingCat.ofHom (algebraMap O F))) :
    IsOfFinAddOrder (IsDiscreteValuationRing.tameHom V L
      (MilnorK.degreeMap (e : C.functionField →+* L) 2 c)) := by
  -- Make the function field of `M.X` a fraction field of `V`.
  let g : L ≃+* M.X.functionField := e.symm.trans M.functionFieldEquiv
  have hg : (g : L →+* M.X.functionField).comp (e : C.functionField →+* L) =
      M.functionFieldEquiv := by
    ext
    simp [g]
  let _ : Algebra V M.X.functionField := ((g : L →+* M.X.functionField).comp
    (algebraMap V L)).toAlgebra
  have h : algebraMap V M.X.functionField = (g : L →+* M.X.functionField).comp (algebraMap V L) :=
    RingHom.algebraMap_toAlgebra _
  have : IsFractionRing V M.X.functionField :=
    (IsLocalization.isLocalization_iff_of_ringEquiv _ g).1 inferInstance
  have hsq : Spec.map (CommRingCat.ofHom (algebraMap V M.X.functionField)) ≫ b =
      fromSpecFunctionField M.X ≫ M.toBase := by
    rw [h, CommRingCat.ofHom_comp, Spec.map_comp_assoc, hb, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, hg, ← M.genericFibreInclusion_toBase,
      M.SpecMap_functionFieldEquiv_fromSpecFunctionField_genericFibreInclusion_assoc]
  have := M.isProper
  obtain ⟨⟨s, hs, -⟩⟩ := UniversallyClosed.valuativeCriterion_existence M.toBase
    ⟨V, M.X.functionField, fromSpecFunctionField M.X, b, ⟨hsq.symm⟩⟩
  have : IsRegular M.X := ⟨M.regular⟩
  refine (IsDiscreteValuationRing.isOfFinAddOrder_tameHom_degreeMap_iff (RingHom.id V)
    (g : L →+* M.X.functionField) fun a ↦ (RingHom.congr_fun h a).symm).1 ?_
  rw [MilnorK.degreeMap_degreeMap, hg]
  exact Scheme.isOfFinAddOrder_tameHom_of_specMap_comp_eq (M.topologicalKrullDim_X_le_two hC)
    (fun x hx ↦ M.isMulTorsion_units_residueField hO hC hx)
    (fun x _ ↦ M.tameHom_apply ⟨x, Scheme.coheight_eq_one_of_isDiscreteValuationRing⟩ c ▸ hc _) s hs

/-- **Tame symbols of finite order at all discrete valuation rings containing the base.** This is
`TauCeti.RegularProperModel.isOfFinAddOrder_tameHom_of_specMap_comp_eq` with the condition that `V`
is over `O` read in its fraction field `L`, identified with the function field of `C` by `e`: the
ring `V` contains the constants from `O`. -/
theorem isOfFinAddOrder_tameHom_of_forall_mem_range [C.Over (Spec (.of F))]
    (M : RegularProperModel O F C (C ↘ Spec (.of F)))
    (hO : ∀ p : HeightOneSpectrum O, IsMulTorsion (O ⧸ p.asIdeal)ˣ)
    (hC : topologicalKrullDim C ≤ 1) {c : MilnorK.degree C.functionField 2}
    (hc : ∀ x, IsOfFinAddOrder (M.tameHom x c)) {V L : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field L] [Algebra V L] [IsFractionRing V L]
    (e : C.functionField ≃+* L)
    (hV : ∀ a : O, e (algebraMap F C.functionField (algebraMap O F a)) ∈ (algebraMap V L).range) :
    IsOfFinAddOrder (IsDiscreteValuationRing.tameHom V L
      (MilnorK.degreeMap (e : C.functionField →+* L) 2 c)) := by
  let g : O →+* L :=
    (e : C.functionField →+* L).comp ((algebraMap F C.functionField).comp (algebraMap O F))
  let φ : O →+* V := g.codRestrictOfInjective _ (IsFractionRing.injective V L) hV
  have hφ : (algebraMap V L).comp φ = g := RingHom.codRestrictOfInjective_comp _ _ _ _
  refine M.isOfFinAddOrder_tameHom_of_specMap_comp_eq hO hC hc e (Spec.map (CommRingCat.ofHom φ)) ?_
  rw [Scheme.fromSpecFunctionField_def,
    reassoc_of% Scheme.fromSpecStalk_genericPoint_comp_over (k := F) (X := C)]
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [hφ]

/-- Let `M` and `N` be regular proper models of a curve over a Dedekind domain whose residue fields
have torsion unit groups. If all tame symbols of a class on `M` have finite order, then so have all
its tame symbols on `N`. -/
theorem isOfFinAddOrder_tameHom_of_forall (M N : RegularProperModel O F C toField)
    (hO : ∀ p : HeightOneSpectrum O, IsMulTorsion (O ⧸ p.asIdeal)ˣ)
    (hC : topologicalKrullDim C ≤ 1) {c : MilnorK.degree C.functionField 2}
    (hc : ∀ x, IsOfFinAddOrder (M.tameHom x c)) (y : CodimensionOnePoint N.X) :
    IsOfFinAddOrder (N.tameHom y c) := by
  rw [tameHom_apply, Scheme.tameHom_def]
  refine M.isOfFinAddOrder_tameHom_of_specMap_comp_eq hO hC hc N.functionFieldEquiv
    (N.X.fromSpecStalk y ≫ N.toBase) ?_
  -- The map of the local ring at `y` to the function field is that to the generic stalk.
  rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom,
    N.X.specFunctionFieldToSpecStalk_fromSpecStalk_assoc, ← Scheme.fromSpecFunctionField_def,
    ← N.genericFibreInclusion_toBase,
    N.SpecMap_functionFieldEquiv_fromSpecFunctionField_genericFibreInclusion_assoc]

/-- **The tame kernel of a regular proper model of a curve is independent of the model up to
torsion.** Let `M` and `N` be regular proper models of a curve over a Dedekind domain whose residue
fields have torsion unit groups, for instance finite residue fields. A class has a nonzero multiple
in the tame kernel of `M` exactly when it has one in the tame kernel of `N`. -/
theorem divisionHull_tameKernel_eq (M N : RegularProperModel O F C toField)
    (hO : ∀ p : HeightOneSpectrum O, IsMulTorsion (O ⧸ p.asIdeal)ˣ)
    (hC : topologicalKrullDim C ≤ 1) :
    M.tameKernel.divisionHull = N.tameKernel.divisionHull := by
  ext c
  rw [mem_divisionHull_tameKernel_iff, mem_divisionHull_tameKernel_iff]
  exact ⟨M.isOfFinAddOrder_tameHom_of_forall N hO hC, N.isOfFinAddOrder_tameHom_of_forall M hO hC⟩

/-- **The rational tame kernel of a curve is independent of the regular proper model.** The tame
kernels of two regular proper models of a curve over a Dedekind domain whose residue fields have
torsion unit groups span the same `ℚ`-subspace of `ℚ ⊗ K₂ᴹ` of the function field. -/
theorem baseChange_rat_tameKernel_eq (M N : RegularProperModel O F C toField)
    (hO : ∀ p : HeightOneSpectrum O, IsMulTorsion (O ⧸ p.asIdeal)ˣ)
    (hC : topologicalKrullDim C ≤ 1) :
    M.tameKernel.toIntSubmodule.baseChange ℚ = N.tameKernel.toIntSubmodule.baseChange ℚ := by
  rw [← AddSubgroup.baseChange_toIntSubmodule_divisionHull, M.divisionHull_tameKernel_eq N hO hC,
    AddSubgroup.baseChange_toIntSubmodule_divisionHull]

end TauCeti.RegularProperModel
