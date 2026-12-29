/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.MarkedModel.RegularProper
public import TauCeti.AlgebraicGeometry.Scheme.TameKernel

/-!
# The tame kernel of a regular proper model

Let `O` be a domain with fraction field `F`, let `C` be an integral scheme over `F`, and let `M` be
a regular proper model of `C` over `O` (`TauCeti.RegularProperModel`). The total space `M.X` is
integral and its function field is that of `C`, by restriction to the marked generic fibre
(`TauCeti.RegularProperModel.functionFieldEquiv`). So every codimension-one point `y` of `M.X`,
whose local ring is a discrete valuation ring, has a tame symbol `M.tameHom y` on `K₂ᴹ` of the
function field of `C`. The **tame kernel** `M.tameKernel` is the subgroup of the classes killed by
all of them.

Let `O` be a Dedekind domain. The codimension-one points of `M.X` are of two kinds
(`TauCeti.RegularProperModel.exists_genericFibreInclusion_eq_or_exists_asIdeal_eq`). The horizontal
ones are the codimension-one points of `C`, where the tame symbol of the model is that of `C`. The
vertical ones are the generic points of the irreducible components of the closed fibres
(`TauCeti.RegularProperModel.coheight_eq_one_iff_isFiberGenericPoint`). For a curve
`C` the horizontal conditions cut out the tame kernel of the function field, so `M.tameKernel` is
its subgroup of the classes which are also unramified along the closed fibres. That this subgroup is
independent of the model up to torsion is the subject of
`TauCeti.AlgebraicGeometry.MarkedModel.RationalTameKernel`.

## Main definitions

* `TauCeti.RegularProperModel.tameHom`: the tame symbol at a codimension-one point of the model.
* `TauCeti.RegularProperModel.tameKernel`: the classes with trivial tame symbol at every
  codimension-one point of the model.

## Main results

* `TauCeti.RegularProperModel.tameHom_eq_zero_iff_of_genericFibreInclusion_eq`: comparison of the
  horizontal tame symbols with those of `C`.
* `TauCeti.RegularProperModel.finite_setOf_tameHom_ne_zero`: a class has a nontrivial tame symbol at
  finitely many codimension-one points of the model.
* `TauCeti.RegularProperModel.tameKernel_eq_comap`: the tame kernel of the model corresponds to
  that of its total space as an integral scheme.
* `mem_tameKernel_iff_mem_tameKernel_genericFibre_and_forall_tameHom_eq_zero`: the tame kernel of
  the model is cut out in that of the scheme `C` by the vertical tame symbols.
* `mem_tameKernel_iff_mem_tameKernel_functionField_and_forall_tameHom_eq_zero`: for a curve, the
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
  simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe] using h fg hfg

/-- A class in `K₂ᴹ` of the function field has a nontrivial tame symbol at only finitely many
codimension-one points of the model, since each of its entries has a zero or a pole at only finitely
many. -/
theorem finite_setOf_tameHom_ne_zero [IsNoetherianRing O]
    (c : MilnorK.degree C.functionField 2) : {y | M.tameHom y c ≠ 0}.Finite := by
  obtain ⟨α, rfl⟩ := toK2_surjective c
  refine (α.support.finite_toSet.biUnion fun fg _ ↦
    (M.finite_setOf_ord_ne_zero (fg.1 : C.functionField)).union
      (M.finite_setOf_ord_ne_zero (fg.2 : C.functionField))).subset fun y hy ↦ ?_
  by_contra hy'
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_not] at hy'
  exact hy (M.tameHom_toK2_eq_zero_of_forall_ord_eq_zero hy')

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
model, those of the generic fibre and those over the nonzero prime ideals of the base. -/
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

/-! ### Comparison with the tame kernels of the generic fibre and of the function field -/

/-- **The tame kernel of a model, horizontally and vertically.** A class lies in the tame kernel of
a regular proper model of `C` exactly when it lies in the tame kernel of the scheme `C` and its tame
symbols at the codimension-one points over the nonzero prime ideals of the base are trivial. The
local rings of `C` are regular (`TauCeti.RegularProperModel.isRegularLocalRing_stalk`), so those of
codimension one are discrete valuation rings. -/
theorem mem_tameKernel_iff_mem_tameKernel_genericFibre_and_forall_tameHom_eq_zero
    [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    {c : MilnorK.degree C.functionField 2} :
    c ∈ M.tameKernel ↔ c ∈ C.tameKernel ∧
      ∀ p : HeightOneSpectrum O, ∀ y : CodimensionOnePoint M.X,
        (M.toBase y).asIdeal = p.asIdeal → M.tameHom y c = 0 := by
  refine ⟨fun hc ↦ ⟨Scheme.mem_tameKernel_iff.2 fun x ↦ ?_, fun _ y _ ↦
    M.mem_tameKernel_iff.1 hc y⟩, fun ⟨hc, hv⟩ ↦ M.mem_tameKernel_iff.2 fun y ↦ ?_⟩
  · let y : CodimensionOnePoint M.X :=
      ⟨M.genericFibreInclusion (x : C), (M.coheight_genericFibreInclusion _).trans x.property⟩
    exact (M.tameHom_eq_zero_iff_of_genericFibreInclusion_eq (y := y) rfl c).1
      (M.mem_tameKernel_iff.1 hc y)
  · obtain ⟨x, hx⟩ | ⟨p, hp⟩ := M.exists_genericFibreInclusion_eq_or_exists_asIdeal_eq y
    · exact (M.tameHom_eq_zero_iff_of_genericFibreInclusion_eq hx c).2
        (Scheme.mem_tameKernel_iff.1 hc x)
    · exact hv p y hp

section Over

variable [C.Over (Spec (.of F))] {M : RegularProperModel O F C (C ↘ Spec (.of F))}

/-- A class of the tame kernel of the function field which is killed by the tame symbols at the
codimension-one points over the nonzero prime ideals of the base lies in the tame kernel of the
model. -/
theorem mem_tameKernel_of_mem_tameKernel_functionField_of_forall_tameHom_eq_zero
    {c : MilnorK.degree C.functionField 2} (hc : c ∈ TauCeti.tameKernel F C.functionField)
    (hv : ∀ p : HeightOneSpectrum O, ∀ y : CodimensionOnePoint M.X,
      (M.toBase y).asIdeal = p.asIdeal → M.tameHom y c = 0) : c ∈ M.tameKernel :=
  have := M.isRegularLocalRing_stalk
  M.mem_tameKernel_iff_mem_tameKernel_genericFibre_and_forall_tameHom_eq_zero.2
    ⟨Scheme.tameKernel_functionField_le_tameKernel F hc, hv⟩

variable (M) in
/-- **The tame kernel of a model of a curve lies in the tame kernel of its function field**, which
is the tame kernel of the curve because the curve is proper. -/
theorem tameKernel_le_tameKernel_functionField
    (hC : ∀ x : C, coheight x ≤ 1) : M.tameKernel ≤ TauCeti.tameKernel F C.functionField := by
  have := M.isRegularLocalRing_stalk
  have : IsProper (C ↘ Spec (.of F)) :=
    MorphismProperty.of_isPullback M.isPullback_genericFibreInclusion M.isProper
  rw [← Scheme.tameKernel_eq_tameKernel_functionField F
    (UniversallyClosed.eq_valuativeCriterion.le _ _ _ inferInstance).1 hC]
  exact fun _ hc ↦
    (M.mem_tameKernel_iff_mem_tameKernel_genericFibre_and_forall_tameHom_eq_zero.1 hc).1

/-- **The tame kernel of a model of a curve.** For a regular proper model of a curve, a class lies
in the tame kernel of the model exactly when it lies in the tame kernel of the function field and
its tame symbols at the codimension-one points over the nonzero prime ideals of the base are
trivial. -/
theorem mem_tameKernel_iff_mem_tameKernel_functionField_and_forall_tameHom_eq_zero
    (hC : ∀ x : C, coheight x ≤ 1) {c : MilnorK.degree C.functionField 2} :
    c ∈ M.tameKernel ↔ c ∈ TauCeti.tameKernel F C.functionField ∧
      ∀ p : HeightOneSpectrum O, ∀ y : CodimensionOnePoint M.X,
        (M.toBase y).asIdeal = p.asIdeal → M.tameHom y c = 0 :=
  ⟨fun hc ↦ ⟨M.tameKernel_le_tameKernel_functionField hC hc, fun _ y _ ↦
    M.mem_tameKernel_iff.1 hc y⟩,
    fun h ↦ mem_tameKernel_of_mem_tameKernel_functionField_of_forall_tameHom_eq_zero h.1 h.2⟩

end Over

end TauCeti.RegularProperModel
