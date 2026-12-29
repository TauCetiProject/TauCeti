/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.MarkedModel.TameKernel
public import TauCeti.GroupTheory.Torsion.DivisionHull
import TauCeti.AlgebraicGeometry.Blowup.Tower.TameSymbol
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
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
* `mem_divisionHull_tameKernel_iff_mem_divisionHull_tameKernel_functionField`: for a curve it is cut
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
  simp only [AddSubgroup.mem_divisionHull, mem_tameKernel_iff, map_zsmul]
  refine ⟨fun ⟨n, hn, h⟩ y ↦ isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨n, hn, h y⟩, fun h ↦ ?_⟩
  -- Finitely many tame symbols of `c` are nontrivial, so they have a common period.
  have := (M.finite_setOf_tameHom_ne_zero c).to_subtype
  obtain ⟨n, hn, hnc⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1
    (IsOfFinAddOrder.pi fun y : {y | M.tameHom y c ≠ 0} ↦ h y)
  refine ⟨n, hn, fun y ↦ ?_⟩
  by_cases hy : M.tameHom y c = 0
  · rw [hy, smul_zero]
  · exact congrFun hnc ⟨y, hy⟩

/-- **The rational tame kernel of a model of a curve.** For a regular proper model of a curve, a
nonzero multiple of a class lies in the tame kernel of the model exactly when a nonzero multiple
lies in the tame kernel of the function field and the tame symbols of the class at the
codimension-one points over the nonzero prime ideals of the base have finite order. -/
theorem mem_divisionHull_tameKernel_iff_mem_divisionHull_tameKernel_functionField [IsIntegral C]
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

variable [IsDedekindDomain O]

/-- A regular proper model of a curve over a Dedekind domain has dimension at most two. -/
theorem topologicalKrullDim_X_le_two (M : RegularProperModel O F C toField)
    (hC : topologicalKrullDim C ≤ 1) : topologicalKrullDim M.X ≤ 2 :=
  M.topologicalKrullDim_X_le.trans
    ((add_le_add hC (Ring.krullDimLE_iff.1 inferInstance)).trans_eq one_add_one_eq_two)

/-- If the residue fields of the Dedekind domain `O` have torsion unit groups, then so have those of
a regular proper model of a curve at the points of codimension two, which are closed points of the
closed fibres. -/
theorem isMulTorsion_units_residueField (M : RegularProperModel O F C toField)
    (hO : ∀ p : HeightOneSpectrum O, IsMulTorsion (O ⧸ p.asIdeal)ˣ)
    (hC : topologicalKrullDim C ≤ 1) {x : M.X} (hx : coheight x = 2) :
    IsMulTorsion (M.X.residueField x)ˣ := by
  have hp0 : (M.toBase x).asIdeal ≠ ⊥ := fun h ↦ by
    obtain ⟨z, rfl⟩ := M.mem_range_genericFibreInclusion_iff.2 h
    rw [coheight_genericFibreInclusion] at hx
    have h2 := (coheight_le_topologicalKrullDim z).trans hC
    rw [hx] at h2
    exact absurd h2 (by decide)
  let p : HeightOneSpectrum O := ⟨(M.toBase x).asIdeal, (M.toBase x).isPrime, hp0⟩
  have hmax : (M.toBase x).asIdeal.IsMaximal := p.isMaximal
  have hxc : IsClosed {x} := isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight (n := 2)
    (M.topologicalKrullDim_X_le_two hC) hx.ge
  let e := (RingEquiv.ofBijective _
    (Ideal.bijective_algebraMap_quotient_residueField (M.toBase x).asIdeal)).trans
      (Scheme.Spec.residueFieldIso (.of O) (M.toBase x)).commRingCatIsoToRingEquiv.symm
  exact M.toBase.isMulTorsion_units_residueField_of_isClosed hxc
    ((hO p).of_surjective (f := (Units.mapEquiv e.toMulEquiv).toMonoidHom)
      (Units.mapEquiv e.toMulEquiv).surjective)

variable [IsIntegral C]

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
  let _ : Algebra V M.X.functionField :=
    ((e : C.functionField →+* _).comp (algebraMap V _)).toAlgebra
  have : IsFractionRing V M.X.functionField :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors V)
      (AlgEquiv.ofCommutes e fun _ ↦ rfl)
  have hsq : Spec.map (CommRingCat.ofHom (algebraMap V M.X.functionField)) ≫ b =
      fromSpecFunctionField M.X ≫ M.toBase := by
    have h : CommRingCat.ofHom (algebraMap V M.X.functionField) =
      CommRingCat.ofHom (algebraMap V C.functionField) ≫
        CommRingCat.ofHom (e : C.functionField →+* M.X.functionField) := by
      rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_comp]
    rw [h, Spec.map_comp_assoc, hb, ← M.genericFibreInclusion_toBase,
      ← M.specMap_functionFieldEquiv]
    simp only [Category.assoc, e]
  have := M.isProper
  obtain ⟨⟨s, hs, -⟩⟩ := UniversallyClosed.valuativeCriterion_existence M.toBase
    ⟨V, M.X.functionField, fromSpecFunctionField M.X, b, ⟨hsq.symm⟩⟩
  have : IsRegular M.X := ⟨M.regular⟩
  have h := Scheme.isOfFinAddOrder_tameHom_of_specMap_comp_eq
    (c := MilnorK.degreeMap (e : C.functionField →+* M.X.functionField) 2 c)
    (M.topologicalKrullDim_X_le_two hC)
    (fun x hx ↦ M.isMulTorsion_units_residueField hO hC hx)
    (fun x _ hx ↦ M.tameHom_apply ⟨x, hx⟩ c ▸ hc ⟨x, hx⟩) s hs
  have h' := IsDiscreteValuationRing.isOfFinAddOrder_tameHom_degreeMap (K' := C.functionField)
    (RingHom.id V) (e.symm : M.X.functionField →+* C.functionField)
    (fun a ↦ e.symm_apply_apply _) h
  have hid : (e.symm : M.X.functionField →+* C.functionField).comp
      (e : C.functionField →+* M.X.functionField) = RingHom.id _ := by ext; simp
  rwa [MilnorK.degreeMap_degreeMap, hid, MilnorK.degreeMap_id, LinearMap.id_apply] at h'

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
  let _ : Algebra V C.functionField :=
    ((e.symm : N.X.functionField →+* _).comp (algebraMap V N.X.functionField)).toAlgebra
  have : IsFractionRing V C.functionField :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors V)
      (AlgEquiv.ofCommutes e.symm fun _ ↦ rfl)
  have h := M.isOfFinAddOrder_tameHom_of_specMap_comp_eq hO hC hc (V := V)
    (N.X.fromSpecStalk y ≫ N.toBase) (by
      have h1 : CommRingCat.ofHom (algebraMap V C.functionField) =
          CommRingCat.ofHom (algebraMap V N.X.functionField) ≫
            CommRingCat.ofHom (e.symm : N.X.functionField →+* C.functionField) := by
        rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_comp]
      have h2 : Spec.map (CommRingCat.ofHom (algebraMap V N.X.functionField)) ≫
          N.X.fromSpecStalk y = fromSpecFunctionField N.X := by
        rw [fromSpecFunctionField_def]
        exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk
          ((genericPoint_spec N.X).specializes trivial)
      rw [h1, Spec.map_comp_assoc, reassoc_of% h2, N.specMap_functionFieldEquiv_symm_assoc,
        N.genericFibreInclusion_toBase])
  rw [tameHom_apply, Scheme.tameHom_def]
  exact IsDiscreteValuationRing.isOfFinAddOrder_tameHom_degreeMap (RingHom.id V)
    (e : C.functionField →+* N.X.functionField) (fun a ↦ e.apply_symm_apply _) h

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
