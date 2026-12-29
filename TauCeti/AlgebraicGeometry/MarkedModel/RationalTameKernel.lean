/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.MarkedModel.TameKernel
public import TauCeti.GroupTheory.Torsion.DivisionHull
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
  symbols on a model implies finite order for every discrete valuation ring over `O`.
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
open AlgebraicGeometry.Scheme (fromSpecFunctionField fromSpecFunctionField_def)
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

/-- An isomorphism `e` from the fraction field `K` of a discrete valuation ring `V` to a field `K'`
makes `K'` a fraction field of `V`, and whether a tame symbol of `V` has finite order can be tested
after `e`. -/
private theorem exists_isFractionRing_isOfFinAddOrder_tameHom_degreeMap_iff {V K K' : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
    [IsFractionRing V K] [Field K'] (e : K ≃+* K') :
    ∃ (_ : Algebra V K') (_ : IsFractionRing V K'),
      algebraMap V K' = (e : K →+* K').comp (algebraMap V K) ∧
      ∀ c : MilnorK.degree K 2,
        IsOfFinAddOrder (IsDiscreteValuationRing.tameHom V K'
          (MilnorK.degreeMap (e : K →+* K') 2 c)) ↔
            IsOfFinAddOrder (IsDiscreteValuationRing.tameHom V K c) := by
  let _ : Algebra V K' := ((e : K →+* K').comp (algebraMap V K)).toAlgebra
  have h : algebraMap V K' = (e : K →+* K').comp (algebraMap V K) := RingHom.algebraMap_toAlgebra _
  have : IsFractionRing V K' := (IsLocalization.isLocalization_iff_of_ringEquiv _ e).1 inferInstance
  exact ⟨_, this, h, fun _ ↦ IsDiscreteValuationRing.isOfFinAddOrder_tameHom_degreeMap_iff
    (RingHom.id V) (e : K →+* K') fun a ↦ (RingHom.congr_fun h a).symm⟩

variable [IsDedekindDomain O] [IsIntegral C]

/-- **Tame symbols of finite order at all discrete valuation rings over the base.** Let `M` be a
regular proper model of a curve `C` over a Dedekind domain `O` whose residue fields have torsion
unit groups. If all tame symbols of a class at the codimension-one points of `M.X` have finite
order, then so has its tame symbol for every discrete valuation ring `V` of the function field of
`C` over `O`, that is, with a morphism `b : Spec V ⟶ Spec O` compatible with the structure of
`C`. -/
theorem isOfFinAddOrder_tameHom_of_specMap_comp_eq (M : RegularProperModel O F C toField)
    (hO : ∀ p : HeightOneSpectrum O, IsMulTorsion (O ⧸ p.asIdeal)ˣ)
    (hC : topologicalKrullDim C ≤ 1) {c : MilnorK.degree C.functionField 2}
    (hc : ∀ x, IsOfFinAddOrder (M.tameHom x c)) {V : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra V C.functionField] [IsFractionRing V C.functionField]
    (b : Spec (.of V) ⟶ Spec (.of O))
    (hb : Spec.map (CommRingCat.ofHom (algebraMap V C.functionField)) ≫ b =
      fromSpecFunctionField C ≫ toField ≫ Spec.map (CommRingCat.ofHom (algebraMap O F))) :
    IsOfFinAddOrder (IsDiscreteValuationRing.tameHom V C.functionField c) := by
  let e := M.functionFieldEquiv
  obtain ⟨_, _, h, hiff⟩ :=
    exists_isFractionRing_isOfFinAddOrder_tameHom_degreeMap_iff (V := V) e
  have hsq : Spec.map (CommRingCat.ofHom (algebraMap V M.X.functionField)) ≫ b =
      fromSpecFunctionField M.X ≫ M.toBase := by
    rw [h, CommRingCat.ofHom_comp, Spec.map_comp_assoc, hb, ← M.genericFibreInclusion_toBase,
      ← M.SpecMap_functionFieldEquiv_fromSpecFunctionField_genericFibreInclusion]
    simp only [Category.assoc, e]
  have := M.isProper
  obtain ⟨⟨s, hs, -⟩⟩ := UniversallyClosed.valuativeCriterion_existence M.toBase
    ⟨V, M.X.functionField, fromSpecFunctionField M.X, b, ⟨hsq.symm⟩⟩
  have : IsRegular M.X := ⟨M.regular⟩
  exact (hiff c).1 <|
    Scheme.isOfFinAddOrder_tameHom_of_specMap_comp_eq (M.topologicalKrullDim_X_le_two hC)
      (fun x hx ↦ M.isMulTorsion_units_residueField hO hC hx)
      (fun x _ hx ↦ M.tameHom_apply ⟨x, hx⟩ c ▸ hc ⟨x, hx⟩) s hs

/-- Let `M` and `N` be regular proper models of a curve over a Dedekind domain whose residue fields
have torsion unit groups. If all tame symbols of a class on `M` have finite order, then so have all
its tame symbols on `N`. -/
theorem isOfFinAddOrder_tameHom_of_forall (M N : RegularProperModel O F C toField)
    (hO : ∀ p : HeightOneSpectrum O, IsMulTorsion (O ⧸ p.asIdeal)ˣ)
    (hC : topologicalKrullDim C ≤ 1) {c : MilnorK.degree C.functionField 2}
    (hc : ∀ x, IsOfFinAddOrder (M.tameHom x c)) (y : CodimensionOnePoint N.X) :
    IsOfFinAddOrder (N.tameHom y c) := by
  let e := N.functionFieldEquiv
  let V := N.X.presheaf.stalk (y : N.X)
  obtain ⟨_, _, h, hiff⟩ :=
    exists_isFractionRing_isOfFinAddOrder_tameHom_degreeMap_iff (V := V) e.symm
  have hgen : Spec.map (CommRingCat.ofHom (algebraMap V N.X.functionField)) ≫
      N.X.fromSpecStalk y = fromSpecFunctionField N.X := by
    rw [fromSpecFunctionField_def]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      ((genericPoint_spec N.X).specializes trivial)
  have hV : Spec.map (CommRingCat.ofHom (algebraMap V C.functionField)) ≫
      N.X.fromSpecStalk y ≫ N.toBase =
        fromSpecFunctionField C ≫ toField ≫ Spec.map (CommRingCat.ofHom (algebraMap O F)) := by
    rw [h, CommRingCat.ofHom_comp, Spec.map_comp_assoc, reassoc_of% hgen,
      N.SpecMap_functionFieldEquiv_symm_fromSpecFunctionField_assoc,
      N.genericFibreInclusion_toBase]
  rw [tameHom_apply, Scheme.tameHom_def]
  -- The residue field of `y` is by definition that of the local ring `V`.
  refine (hiff (MilnorK.degreeMap (e : C.functionField →+* N.X.functionField) 2 c)).1 ?_
  rw [MilnorK.degreeMap_degreeMap_of_comp_eq_id (RingEquiv.symm_comp e)]
  exact M.isOfFinAddOrder_tameHom_of_specMap_comp_eq hO hC hc _ hV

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
