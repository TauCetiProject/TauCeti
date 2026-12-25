/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.FieldTheory.Normal.Embeddings

/-!
# Finite separable subextensions and open fixing subgroups

In a normal extension `Ω/K`, a separable intermediate field has an open fixing subgroup
exactly when it is finite over `K`. This criterion follows from
`IntermediateField.finrank_eq_fixingSubgroup_index_of_normal` in
`TauCeti.FieldTheory.Normal.Embeddings`. Hence the finite intermediate fields of a separable
`L/K` inside `Ω` correspond, reversing inclusion, to the open subgroups of `Gal(Ω/K)` containing
`L.fixingSubgroup`.

The inverse takes the separable part of the fixed field. This is essential over an imperfect
base: the full fixed field in an algebraic closure can contain purely inseparable elements.
The correspondence therefore applies in particular to Mathlib's algebraic-closure model of
the absolute Galois group, without assuming that `K` is perfect or that `L/K` is finite.

The subfield of an intermediate field `L` fixed by a subgroup `N` has fixing subgroup
`N ⊔ L.fixingSubgroup` as soon as that subgroup is closed
(`IntermediateField.fixingSubgroup_fixedField_inf`). For a separable `L` and `N ⊔ L.fixingSubgroup`
open, that subfield is therefore the finite subextension of `L/K` the correspondence attaches to
this open subgroup.

Every open subgroup of `Gal(L/K)` contains the fixing subgroup of a finite subextension, which can
be taken normal if `L/K` is
(`Field.absoluteGaloisGroup.exists_finiteDimensional_normal_fixingSubgroup_le`). So open subgroups
have finite quotient (`Field.absoluteGaloisGroup.finite_quotient_of_isOpen`), and the open subgroups
of any subgroup of `Gal(L/K)` have finite index there
(`Field.absoluteGaloisGroup.finiteIndex_of_isOpen`). If `L/K` is normal, a homomorphism from
`Gal(L/K)` with open kernel factors through the restriction to a finite Galois subextension
(`Field.absoluteGaloisGroup.exists_isGalois_comp_restrictNormalHom_eq`).

This refines `TauCeti.intermediateFieldEquivClosedSubgroup`, using its fixed-field identities
and restriction to the separable closure, as in the fundamental theorem of infinite Galois theory.
-/

public section

noncomputable section

namespace IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω]

/-- A separable intermediate field of a normal extension has an open fixing subgroup exactly
when it is finite over the base field. -/
theorem isOpen_fixingSubgroup_iff_of_le_separableClosure
    (M : IntermediateField K Ω) (hM : M ≤ separableClosure K Ω) :
    IsOpen (M.fixingSubgroup : Set Gal(Ω/K)) ↔ FiniteDimensional K M := by
  refine ⟨fun hopen ↦ ?_, fun _ ↦ M.fixingSubgroup_isOpen⟩
  have := (le_separableClosure_iff K Ω M).mp hM
  have := Subgroup.quotient_finite_of_isOpen M.fixingSubgroup hopen
  have : M.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  apply Module.finite_of_finrank_pos
  rw [finrank_eq_fixingSubgroup_index_of_normal M]
  exact Nat.pos_of_ne_zero (Subgroup.index_ne_zero (H := M.fixingSubgroup))

/-- The separable part of the fixed field of an open subgroup of a normal extension is finite
over the base field. The full fixed field need not be finite over an imperfect base. -/
theorem finiteDimensional_fixedField_inf_separableClosure_of_isOpen
    {H : Subgroup Gal(Ω/K)} (hH : IsOpen (H : Set Gal(Ω/K))) :
    FiniteDimensional K ↥(fixedField H ⊓ separableClosure K Ω) := by
  apply (isOpen_fixingSubgroup_iff_of_le_separableClosure _ inf_le_right).mp
  rw [fixingSubgroup_inf_separableClosure,
    TauCeti.fixingSubgroup_fixedField (Subgroup.isClosed_of_isOpen H hH)]
  exact hH

/-- **The separable part of the fixed field of `N ⊔ Gal(Ω/L)`** is the separable part of the
subfield of `L` fixed by `N`, for any intermediate field `L` and subgroup `N` of `Gal(Ω/K)`. -/
theorem fixedField_sup_fixingSubgroup_inf_separableClosure (N : Subgroup Gal(Ω/K))
    (L : IntermediateField K Ω) :
    fixedField (N ⊔ L.fixingSubgroup) ⊓ separableClosure K Ω =
      fixedField N ⊓ L ⊓ separableClosure K Ω := by
  rw [Subgroup.fixedField_sup, inf_assoc, inf_assoc, ← fixingSubgroup_inf_separableClosure L,
    fixedField_fixingSubgroup_inf_separableClosure inf_le_right]

/-- **The fixing subgroup of the subfield of `L` fixed by `N`** is `N ⊔ Gal(Ω/L)`, for an
intermediate field `L` of a normal extension and a subgroup `N` of `Gal(Ω/K)` such that
`N ⊔ Gal(Ω/L)` is closed. When `N` is normal this is the product `N · Gal(Ω/L)`. -/
theorem fixingSubgroup_fixedField_inf {N : Subgroup Gal(Ω/K)} {L : IntermediateField K Ω}
    (hN : IsClosed ((N ⊔ L.fixingSubgroup : Subgroup Gal(Ω/K)) : Set Gal(Ω/K))) :
    (fixedField N ⊓ L).fixingSubgroup = N ⊔ L.fixingSubgroup := by
  rw [← fixingSubgroup_inf_separableClosure (fixedField N ⊓ L),
    ← fixedField_sup_fixingSubgroup_inf_separableClosure, fixingSubgroup_inf_separableClosure,
    TauCeti.fixingSubgroup_fixedField hN]

variable (L : IntermediateField K Ω) [Algebra.IsSeparable K L]

/-- Finite intermediate fields contained in a separable `L/K` correspond, reversing inclusion,
to the open subgroups of `Gal(Ω/K)` containing `L.fixingSubgroup`. This uses only normality of
`Ω/K`; in particular it applies to an algebraic closure in every characteristic. -/
def finiteSubextensionEquivOpenSubgroup :
    {M : IntermediateField K Ω // M ≤ L ∧ FiniteDimensional K M} ≃o
      {U : OpenSubgroup Gal(Ω/K) // L.fixingSubgroup ≤ U.toSubgroup}ᵒᵈ where
  toFun M := ⟨⟨M.val.fixingSubgroup, by
    have := M.property.2
    exact M.val.fixingSubgroup_isOpen⟩, fixingSubgroup_antitone M.property.1⟩
  invFun U := ⟨fixedField U.val.toSubgroup ⊓ separableClosure K Ω, by
    constructor
    · calc
        fixedField U.val.toSubgroup ⊓ separableClosure K Ω ≤
            fixedField L.fixingSubgroup ⊓ separableClosure K Ω :=
          inf_le_inf_right _ (fixedField_le U.property)
        _ = L := fixedField_fixingSubgroup_inf_separableClosure (le_separableClosure K Ω L)
    · exact finiteDimensional_fixedField_inf_separableClosure_of_isOpen U.val.isOpen⟩
  left_inv M := Subtype.ext <|
    fixedField_fixingSubgroup_inf_separableClosure
      (M.property.1.trans (le_separableClosure K Ω L))
  right_inv U := by
    apply Subtype.ext
    apply OpenSubgroup.toSubgroup_injective
    exact (fixingSubgroup_inf_separableClosure _).trans
      (TauCeti.fixingSubgroup_fixedField U.val.isClosed)
  map_rel_iff' {M N} :=
    fixingSubgroup_le_iff_of_le_separableClosure
      (M.property.1.trans (le_separableClosure K Ω L))

/-- The finite-subextension correspondence sends a field to its pointwise fixing subgroup. -/
@[simp]
theorem finiteSubextensionEquivOpenSubgroup_apply
    (M : {M : IntermediateField K Ω // M ≤ L ∧ FiniteDimensional K M}) :
    (OrderDual.ofDual (L.finiteSubextensionEquivOpenSubgroup M)).val.toSubgroup =
      M.val.fixingSubgroup :=
  (rfl)

/-- The inverse correspondence takes the separable part of the fixed field. -/
@[simp]
theorem finiteSubextensionEquivOpenSubgroup_symm_apply
    (U : {U : OpenSubgroup Gal(Ω/K) // L.fixingSubgroup ≤ U.toSubgroup}) :
    (L.finiteSubextensionEquivOpenSubgroup.symm (OrderDual.toDual U)).val =
      fixedField U.val.toSubgroup ⊓ separableClosure K Ω :=
  (rfl)

end IntermediateField

namespace Field.absoluteGaloisGroup

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]

/-- Every open subgroup of the Galois group of a normal extension contains the fixing subgroup of
a finite-dimensional normal intermediate extension. -/
theorem exists_finiteDimensional_normal_fixingSubgroup_le
    (U : Subgroup Gal(L/K)) (hU : IsOpen (U : Set Gal(L/K))) :
    ∃ E : IntermediateField K L,
      FiniteDimensional K E ∧ Normal K E ∧ E.fixingSubgroup ≤ U := by
  have hU_nhds := hU.mem_nhds U.one_mem
  rw [_root_.krullTopology_mem_nhds_one_iff_of_normal K L] at hU_nhds
  exact hU_nhds

/-- A homomorphism with open kernel from the Galois group of a normal extension `L/K` factors
through the restriction to one finite Galois subextension. The base field may be imperfect. -/
theorem exists_isGalois_comp_restrictNormalHom_eq {M : Type*} [Monoid M]
    (f : Gal(L/K) →* M) (hf : IsOpen (f.ker : Set Gal(L/K))) :
    ∃ (E : IntermediateField K L) (_ : FiniteDimensional K E) (_ : IsGalois K E)
      (g : Gal(E/K) →* M), g.comp (AlgEquiv.restrictNormalHom E) = f := by
  obtain ⟨E, _, _, hE⟩ := exists_finiteDimensional_normal_fixingSubgroup_le f.ker hf
  -- The separable part of a finite normal extension is Galois and has the same fixing subgroup.
  let F : IntermediateField K L := E ⊓ separableClosure K L
  have : FiniteDimensional K F :=
    .of_injective (IntermediateField.inclusion inf_le_left).toLinearMap
      (IntermediateField.inclusion (inf_le_left : F ≤ E)).toRingHom.injective
  have : Algebra.IsSeparable K F := (le_separableClosure_iff K L F).mp inf_le_right
  have : IsGalois K F := {}
  have hF : F.fixingSubgroup ≤ f.ker := by
    rw [IntermediateField.fixingSubgroup_inf_separableClosure]
    exact hE
  refine ⟨F, inferInstance, inferInstance, (QuotientGroup.lift F.fixingSubgroup f hF).comp
    (TauCeti.quotientFixingSubgroupEquiv K L F).symm.toMulEquiv.toMonoidHom,
    MonoidHom.ext fun σ ↦ ?_⟩
  -- Only the composition of the homomorphisms is unfolded, to expose the inverse equivalence.
  change QuotientGroup.lift F.fixingSubgroup f hF
    ((TauCeti.quotientFixingSubgroupEquiv K L F).symm (AlgEquiv.restrictNormalHom F σ)) = f σ
  rw [TauCeti.quotientFixingSubgroupEquiv_symm_restrictNormalHom, QuotientGroup.lift_mk]

omit [Normal K L] in
/-- Every open subgroup of the automorphism group of an extension has finite quotient. -/
theorem finite_quotient_of_isOpen
    (U : Subgroup Gal(L/K)) (hU : IsOpen (U : Set Gal(L/K))) :
    Finite (Gal(L/K) ⧸ U) := by
  obtain ⟨E, hEfinite, hEU⟩ :=
    (_root_.krullTopology_mem_nhds_one_iff K L (U : Set Gal(L/K))).mp (hU.mem_nhds U.one_mem)
  have : U.FiniteIndex := Subgroup.finiteIndex_of_le hEU
  exact Subgroup.finite_quotient_of_finiteIndex (H := U)

omit [Normal K L] in
/-- In every subgroup `J` of the automorphism group of an extension, closed or not, the open
subgroups have finite index. -/
theorem finiteIndex_of_isOpen {J : Subgroup Gal(L/K)} (U : Subgroup J)
    (hU : IsOpen (U : Set J)) : U.FiniteIndex := by
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 (hU.mem_nhds U.one_mem)
  obtain ⟨E, hE, hEV⟩ := (_root_.krullTopology_mem_nhds_one_iff K L V).1 hV
  exact Subgroup.finiteIndex_of_le (H := E.fixingSubgroup.subgroupOf J) fun σ hσ ↦ hVU (hEV hσ)

end Field.absoluteGaloisGroup
