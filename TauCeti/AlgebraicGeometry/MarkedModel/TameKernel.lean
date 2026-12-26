/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers.GenericPoint
public import TauCeti.AlgebraicGeometry.MarkedModel.RegularProper
public import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
public import TauCeti.AlgebraicGeometry.Scheme.TameKernel
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal

/-!
# The tame kernel of a regular proper model

Let `O` be a domain with fraction field `F`, let `C` be an integral scheme over `F`, and let `M` be
a regular proper model of `C` over `O` (`TauCeti.RegularProperModel`). The total space `M.X` is
integral and its function field is that of `C`, by restriction to the marked generic fibre
(`TauCeti.RegularProperModel.functionFieldEquiv`). So every codimension-one point `y` of `M.X`,
whose local ring is a discrete valuation ring, has a tame symbol `M.tameHom y` on `K₂ᴹ` of the
function field of `C`. The **tame kernel** `M.tameKernel` is the subgroup of the classes killed by
all of them.

Let `O` be a Dedekind domain. The codimension-one points of `M.X` are of two kinds. The horizontal
ones are the codimension-one points of `C`, where the tame symbol of the model is that of `C`. The
vertical ones are the generic points of the irreducible components of the closed fibres. For a curve
`C` the horizontal conditions cut out the tame kernel of the function field, so `M.tameKernel` is
its subgroup of the classes which are also unramified along the closed fibres. Whether this subgroup
depends on the model is not addressed here.

## Main definitions

* `TauCeti.RegularProperModel.functionFieldEquiv`: the function field of `C` is that of the total
  space.
* `TauCeti.RegularProperModel.tameHom`: the tame symbol at a codimension-one point of the model.
* `TauCeti.RegularProperModel.tameKernel`: the classes with trivial tame symbol at every
  codimension-one point of the model.

## Main results

* `TauCeti.RegularProperModel.exists_genericFibreInclusion_eq_or_exists_asIdeal_eq`: a
  codimension-one point of the model is horizontal or vertical.
* `TauCeti.RegularProperModel.coheight_eq_one_iff_isFiberGenericPoint`: the vertical codimension-one
  points are the generic points of the components of the closed fibres.
* `TauCeti.RegularProperModel.tameHom_eq_zero_iff_of_genericFibreInclusion_eq`: comparison of the
  horizontal tame symbols with those of `C`.
* `TauCeti.RegularProperModel.finite_setOf_exists_ord_ne_zero`: a rational function has zeros or
  poles along finitely many closed fibres.
* `TauCeti.RegularProperModel.tameKernel_eq_comap`: the tame kernel of the model corresponds to
  that of its total space as an integral scheme.
* `TauCeti.RegularProperModel.mem_tameKernel_iff_mem_tameKernel_functionField`: for a curve, the
  tame kernel of the model is cut out in that of the function field by the vertical tame symbols.

## References

* T. Dokchitser, R. de Jeu and D. Zagier, *Numerical verification of Beilinson's conjecture for
  K₂ of hyperelliptic curves*, Compos. Math. 142 (2006), §3.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, §8.3.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open IsDedekindDomain TauCeti.AlgebraicGeometry TauCeti.SymbolCandidate

namespace TauCeti.RegularProperModel

universe u

variable {O F : Type u} [CommRing O] [Field F] [Algebra O F] [IsFractionRing O F]
  {C : Scheme.{u}} [IsIntegral C] {toField : C ⟶ Spec (.of F)}
  (M : RegularProperModel O F C toField)

/-- The function field of the total space of a regular proper model of an integral scheme `C` is
the function field of `C`, by restriction to the marked generic fibre. This is the isomorphism from
the function field of `C`. -/
def functionFieldEquiv : C.functionField ≃+* M.X.functionField :=
  M.genericFibreInclusion.functionFieldEquiv.symm

/-- Restricting to the generic fibre the rational function on the model given by `f` returns
`f`. -/
@[simp]
theorem functionFieldMap_functionFieldEquiv (f : C.functionField) :
    M.genericFibreInclusion.functionFieldMap (M.functionFieldEquiv f) = f := by
  rw [functionFieldEquiv, ← Scheme.Hom.functionFieldEquiv_apply, RingEquiv.apply_symm_apply]

/-- The rational function on the model given by the restriction of `g` to the generic fibre is
`g`. -/
@[simp]
theorem functionFieldEquiv_functionFieldMap (g : M.X.functionField) :
    M.functionFieldEquiv (M.genericFibreInclusion.functionFieldMap g) = g := by
  rw [functionFieldEquiv, ← Scheme.Hom.functionFieldEquiv_apply, RingEquiv.symm_apply_apply]

/-- The inverse of `M.functionFieldEquiv` is the restriction of rational functions to the generic
fibre. -/
@[simp]
theorem functionFieldEquiv_symm_apply (g : M.X.functionField) :
    M.functionFieldEquiv.symm g = M.genericFibreInclusion.functionFieldMap g := by
  rw [RingEquiv.symm_apply_eq, functionFieldEquiv_functionFieldMap]

/-- **Orders on the generic fibre.** The order at a point `x` of the marked generic fibre of a
rational function on the model is its order on `C`. -/
@[simp]
theorem ord_functionFieldEquiv_genericFibreInclusion [IsNoetherianRing O] [IsLocallyNoetherian C]
    (f : C.functionField) (x : C) :
    M.X.ord (M.functionFieldEquiv f) (M.genericFibreInclusion x) = C.ord f x := by
  rw [← M.genericFibreInclusion.ord_functionFieldMap_of_isIso_stalkMap,
    functionFieldMap_functionFieldEquiv]

/-- **A rational function has zeros and poles along finitely many closed fibres.** For a
rational function `f` on the generic fibre of a regular proper model, there are finitely many
maximal ideals `p` of the base such that `f` has nonzero order at some codimension-one point over
`p`. -/
theorem finite_setOf_exists_ord_ne_zero [IsNoetherianRing O] (f : C.functionField) :
    {p : HeightOneSpectrum O | ∃ y : CodimensionOnePoint M.X,
      (M.toBase y).asIdeal = p.asIdeal ∧ M.X.ord (M.functionFieldEquiv f) y ≠ 0}.Finite := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have h := (SchemeWeilDivisor.finite_support_orderAt (Additive.ofMul
    (Units.map (M.functionFieldEquiv : C.functionField →* M.X.functionField) (.mk0 f hf)))).image
      fun y : CodimensionOnePoint M.X ↦ (M.toBase y).asIdeal
  refine (h.preimage HeightOneSpectrum.asIdeal_injective.injOn).subset ?_
  rintro p ⟨y, hp, hy⟩
  exact ⟨y, by simpa [SchemeWeilDivisor.orderAt_apply] using hy, hp⟩

/-- **Units of the base have order zero on a model**, at every point of the total space. -/
theorem ord_functionFieldEquiv_algebraMap_units [IsNoetherianRing O] [C.Over (Spec (.of F))]
    {M : RegularProperModel O F C (C ↘ Spec (.of F))} (y : M.X) (c : Oˣ) :
    M.X.ord (M.functionFieldEquiv (algebraMap F C.functionField (algebraMap O F c))) y = 0 := by
  let _ : M.X.Over (Spec (.of O)) := ⟨M.toBase⟩
  have h := M.genericFibreInclusion.functionFieldMap_algebraMap_of_comp_eq
    (φ := algebraMap O F) M.genericFibreInclusion_toBase c
  rw [← h, functionFieldEquiv_functionFieldMap,
    Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_apply]
  exact Scheme.ord_of_isUnit (c.isUnit.map _) trivial

/-! ### Tame symbols at the codimension-one points of the model -/

/-- The **tame symbol at a codimension-one point `y` of a regular proper model** of `C`, as a
homomorphism from `K₂ᴹ` of the function field of `C` to the units of the residue field of `y`,
written additively. -/
def tameHom (y : CodimensionOnePoint M.X) :
    MilnorK.degree C.functionField 2 →+ Additive (M.X.residueField (y : M.X))ˣ :=
  (M.X.tameHom (y : M.X)).comp
    (MilnorK.degreeMap (M.functionFieldEquiv : C.functionField →+* M.X.functionField) 2)

/-- The tame symbol at `y` of a class on the generic fibre is the tame symbol at `y` of the
corresponding class on the total space. -/
theorem tameHom_apply (y : CodimensionOnePoint M.X) (c : MilnorK.degree C.functionField 2) :
    M.tameHom y c = M.X.tameHom (y : M.X)
      (MilnorK.degreeMap (M.functionFieldEquiv : C.functionField →+* M.X.functionField) 2 c) :=
  (rfl)

/-- **The tame symbol at `y` kills the class of a symbol candidate all of whose functions have
order zero at `y`.** -/
theorem tameHom_toK2_eq_zero_of_forall_ord_eq_zero [IsNoetherianRing O]
    {α : SymbolCandidate C.functionField} {y : CodimensionOnePoint M.X}
    (h : ∀ fg ∈ α.support, M.X.ord (M.functionFieldEquiv (fg.1 : C.functionField)) y = 0 ∧
      M.X.ord (M.functionFieldEquiv (fg.2 : C.functionField)) y = 0) :
    M.tameHom y (toK2 α) = 0 := by
  -- The class of `α` on the total space is a sum of classes of symbols of units at `y`.
  rw [← α.sum_single, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun fg hfg ↦ ?_
  rw [tameHom_apply, degreeMap_toK2_single]
  refine Scheme.tameHom_toK2_eq_zero_of_forall_ord_eq_zero fun fg' hfg' ↦ ?_
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hfg')
  exact h fg hfg

variable {M} in
/-- The local ring of `C` at a point which has codimension one in the model is a discrete valuation
ring. -/
theorem isDiscreteValuationRing_stalk_of_genericFibreInclusion_eq {x : C}
    {y : CodimensionOnePoint M.X} (h : M.genericFibreInclusion x = y) :
    IsDiscreteValuationRing (C.presheaf.stalk x) := by
  obtain ⟨y, hy⟩ := y
  obtain rfl : _ = y := h
  have : IsDiscreteValuationRing (M.X.presheaf.stalk (M.genericFibreInclusion x)) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk ⟨_, hy⟩
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (asIso (M.genericFibreInclusion.stalkMap x)).commRingCatIsoToRingEquiv

/-- **Horizontal tame symbols.** At a codimension-one point of the marked generic fibre, the tame
symbol of the model vanishes on a class exactly when the tame symbol of `C` does. -/
theorem tameHom_eq_zero_iff_of_genericFibreInclusion_eq {x : C}
    [IsDiscreteValuationRing (C.presheaf.stalk x)] {y : CodimensionOnePoint M.X}
    (h : M.genericFibreInclusion x = y) (c : MilnorK.degree C.functionField 2) :
    M.tameHom y c = 0 ↔ C.tameHom x c = 0 := by
  obtain ⟨y, hy⟩ := y
  obtain rfl : _ = y := h
  have : IsDiscreteValuationRing (M.X.presheaf.stalk (M.genericFibreInclusion x)) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk ⟨_, hy⟩
  have hc : MilnorK.degreeMap M.genericFibreInclusion.functionFieldMap.hom 2 (MilnorK.degreeMap
      (M.functionFieldEquiv : C.functionField →+* M.X.functionField) 2 c) = c := by
    have hid : M.genericFibreInclusion.functionFieldMap.hom.comp
        (M.functionFieldEquiv : C.functionField →+* M.X.functionField) = RingHom.id _ :=
      RingHom.ext M.functionFieldMap_functionFieldEquiv
    rw [MilnorK.degreeMap_degreeMap, hid, MilnorK.degreeMap_id, LinearMap.id_apply]
  conv_rhs => rw [← hc]
  exact M.genericFibreInclusion.tameHom_functionFieldMap_eq_zero_iff x |>.symm

/-! ### The tame kernel of a model -/

/-- The **tame kernel of a regular proper model** of `C`: the subgroup of the classes in `K₂ᴹ` of
the function field of `C` whose tame symbol is trivial at every codimension-one point of the
model, those of the generic fibre and those of the closed fibres. -/
def tameKernel : AddSubgroup (MilnorK.degree C.functionField 2) :=
  ⨅ y : CodimensionOnePoint M.X, (M.tameHom y).ker

/-- A class lies in the tame kernel of a model exactly when its tame symbol at every
codimension-one point of the model is trivial. -/
theorem mem_tameKernel_iff {c : MilnorK.degree C.functionField 2} :
    c ∈ M.tameKernel ↔ ∀ y, M.tameHom y c = 0 := by
  simp [tameKernel, AddSubgroup.mem_iInf]

/-- The tame kernel of a model is the preimage of the tame kernel of its total space under the
isomorphism of function fields. -/
theorem tameKernel_eq_comap : M.tameKernel = M.X.tameKernel.comap
    (MilnorK.degreeMap (M.functionFieldEquiv : C.functionField →+* M.X.functionField)
      2).toAddMonoidHom := by
  ext c
  simp [mem_tameKernel_iff, Scheme.mem_tameKernel_iff, tameHom_apply]

/-! ### Horizontal and vertical codimension-one points -/

/-- **Codimension-one points of a model.** A codimension-one point of a regular proper model is
either a codimension-one point of the marked generic fibre, or lies over a nonzero prime ideal of
the base, that is, over a maximal ideal if the base is a Dedekind domain. -/
theorem exists_genericFibreInclusion_eq_or_exists_asIdeal_eq (y : CodimensionOnePoint M.X) :
    (∃ x : CodimensionOnePoint C, M.genericFibreInclusion (x : C) = y) ∨
      ∃ p : HeightOneSpectrum O, (M.toBase y).asIdeal = p.asIdeal := by
  by_cases hy : (M.toBase y).asIdeal = ⊥
  · obtain ⟨x, hx⟩ := M.mem_range_genericFibreInclusion_iff.2 hy
    have := isDiscreteValuationRing_stalk_of_genericFibreInclusion_eq hx
    exact .inl ⟨⟨x, Scheme.coheight_eq_one_of_isDiscreteValuationRing⟩, hx⟩
  · exact .inr ⟨⟨_, (M.toBase y).isPrime, hy⟩, rfl⟩

omit [IsFractionRing O F] [IsIntegral C] in
/-- **The vertical codimension-one points are the generic points of the components of the closed
fibres.** A point of a regular proper model over a maximal ideal of a Dedekind domain has
codimension one exactly when it is the generic point of an irreducible component of its fibre. -/
theorem coheight_eq_one_iff_isFiberGenericPoint [IsDedekindDomain O] {y : M.X}
    {p : HeightOneSpectrum O} (h : (M.toBase y).asIdeal = p.asIdeal) :
    coheight y = 1 ↔ M.toBase.IsFiberGenericPoint y := by
  have hgen : M.toBase y ≠ genericPoint (Spec (.of O)) := fun h' ↦ p.ne_bot <| by
    rw [← h, h', genericPoint_eq_bot_of_affine, PrimeSpectrum.asIdeal_bot]
  have hdim : topologicalKrullDim (Spec (.of O)) ≤ 1 :=
    (topologicalKrullDim_Spec _).trans_le (Ring.krullDimLE_iff.1 inferInstance)
  have hp := (Scheme.coheight_eq_one_iff_ne_genericPoint hdim).2 hgen
  rw [← hp]
  exact M.toBase.coheight_eq_coheight_apply_iff_isFiberGenericPoint
    (Flat.generalizingMap M.toBase)

/-! ### Comparison with the tame kernel of the function field -/

section Over

variable [C.Over (Spec (.of F))] {M : RegularProperModel O F C (C ↘ Spec (.of F))}

/-- A class of the tame kernel of the function field which is killed by the tame symbols at the
codimension-one points over the maximal ideals of the base lies in the tame kernel of the model. -/
theorem mem_tameKernel_of_mem_tameKernel_functionField
    {c : MilnorK.degree C.functionField 2} (hc : c ∈ TauCeti.tameKernel F C.functionField)
    (hv : ∀ p : HeightOneSpectrum O, ∀ y : CodimensionOnePoint M.X,
      (M.toBase y).asIdeal = p.asIdeal → M.tameHom y c = 0) : c ∈ M.tameKernel := by
  refine M.mem_tameKernel_iff.2 fun y ↦ ?_
  obtain ⟨x, hx⟩ | ⟨p, hp⟩ := M.exists_genericFibreInclusion_eq_or_exists_asIdeal_eq y
  · have := isDiscreteValuationRing_stalk_of_genericFibreInclusion_eq hx
    exact (M.tameHom_eq_zero_iff_of_genericFibreInclusion_eq hx c).2
      ((Scheme.tameHom_eq_zero_iff_toPlace F c).2 (TauCeti.mem_tameKernel_iff.1 hc _))
  · exact hv p y hp

variable (M) in
/-- **The tame kernel of a model of a curve lies in the tame kernel of its function field**: every
place of the function field of the curve is attached to a codimension-one point of the marked
generic fibre. -/
theorem tameKernel_le_tameKernel_functionField
    (hC : ∀ x : C, coheight x ≤ 1) : M.tameKernel ≤ TauCeti.tameKernel F C.functionField := by
  intro c hc
  have hreg (x : C) : IsRegularLocalRing (C.presheaf.stalk x) :=
    .of_ringEquiv (asIso (M.genericFibreInclusion.stalkMap x)).commRingCatIsoToRingEquiv
  have : IsProper (C ↘ Spec (.of F)) :=
    MorphismProperty.of_isPullback M.isPullback_genericFibreInclusion M.isProper
  refine TauCeti.mem_tameKernel_iff.2 fun P ↦ ?_
  obtain ⟨x, rfl⟩ := CodimensionOnePoint.toPlace_surjective
    (UniversallyClosed.eq_valuativeCriterion.le _ _ _ inferInstance).1 hC P
  have : IsDiscreteValuationRing (M.X.presheaf.stalk (M.genericFibreInclusion (x : C))) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (asIso (M.genericFibreInclusion.stalkMap (x : C))).commRingCatIsoToRingEquiv.symm
  let y : CodimensionOnePoint M.X :=
    ⟨M.genericFibreInclusion (x : C), Scheme.coheight_eq_one_of_isDiscreteValuationRing⟩
  exact (Scheme.tameHom_eq_zero_iff_toPlace F c).1
    ((M.tameHom_eq_zero_iff_of_genericFibreInclusion_eq (y := y) rfl c).1
      (M.mem_tameKernel_iff.1 hc y))

/-- **The tame kernel of a model, horizontally and vertically.** For a regular proper model of a
curve, a class lies in the tame kernel of the model exactly when it lies in the tame kernel of the
function field and its tame symbols at the codimension-one points over the maximal ideals of the
base are trivial. -/
theorem mem_tameKernel_iff_mem_tameKernel_functionField
    (hC : ∀ x : C, coheight x ≤ 1) {c : MilnorK.degree C.functionField 2} :
    c ∈ M.tameKernel ↔ c ∈ TauCeti.tameKernel F C.functionField ∧
      ∀ p : HeightOneSpectrum O, ∀ y : CodimensionOnePoint M.X,
        (M.toBase y).asIdeal = p.asIdeal → M.tameHom y c = 0 :=
  ⟨fun hc ↦ ⟨M.tameKernel_le_tameKernel_functionField hC hc, fun _ y _ ↦
    M.mem_tameKernel_iff.1 hc y⟩, fun h ↦ mem_tameKernel_of_mem_tameKernel_functionField h.1 h.2⟩

end Over

end TauCeti.RegularProperModel
