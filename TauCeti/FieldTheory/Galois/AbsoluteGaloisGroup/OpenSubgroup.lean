/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import Mathlib.RingTheory.IntegralDomain
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.GroupTheory.Exponent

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
(`Field.absoluteGaloisGroup.finiteIndex_of_isOpen`).

Degrees bound indices: the fixing subgroup of a finite intermediate field `M` has index at most
`[M : K]` (`IntermediateField.index_fixingSubgroup_le_finrank`), and every open subgroup is the
fixing subgroup of a finite intermediate field whose degree is its index
(`IntermediateField.exists_finiteDimensional_fixingSubgroup_eq_of_isOpen`). Hence an open subgroup
contains the fixing subgroup of an intermediate field of degree at most `n` exactly when its index
is at most `n` (`IntermediateField.exists_finrank_le_fixingSubgroup_le_iff`), and a character with
open kernel into the units of a domain becomes trivial over an extension of degree at most `n`
exactly when its order is at most `n`
(`IntermediateField.exists_finrank_le_fixingSubgroup_le_ker_iff_orderOf_le`). Over an algebraic
closure this counts all finite extensions of `K`, inseparable ones included.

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

namespace IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω]

omit [Normal K Ω] in
/-- The fixing subgroup of a finite intermediate field `M` of `Ω/K` has index at most `[M : K]`:
its cosets are determined by the restrictions to `M`, which are distinct `K`-embeddings of `M`
into `Ω`. For normal `Ω/K` the index is the separable degree of `M/K`, so the inequality is
strict for a nontrivial purely inseparable `M`. -/
theorem index_fixingSubgroup_le_finrank (M : IntermediateField K Ω) [FiniteDimensional K M] :
    M.fixingSubgroup.index ≤ Module.finrank K M := by
  have hres (σ τ : Gal(Ω/K)) : (σ : Ω →ₐ[K] Ω).comp M.val = (τ : Ω →ₐ[K] Ω).comp M.val ↔
      σ⁻¹ * τ ∈ M.fixingSubgroup := by
    rw [mem_fixingSubgroup_iff, AlgHom.ext_iff, Subtype.forall]
    refine forall₂_congr fun x _ ↦ ?_
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    exact eq_comm
  let f : Gal(Ω/K) ⧸ M.fixingSubgroup → (M →ₐ[K] Ω) :=
    Quotient.lift (fun σ ↦ (σ : Ω →ₐ[K] Ω).comp M.val) fun σ τ h ↦
      (hres σ τ).mpr (QuotientGroup.leftRel_apply.mp h)
  have hf : Function.Injective f := by
    rintro ⟨σ⟩ ⟨τ⟩ h
    exact Quotient.sound (QuotientGroup.leftRel_apply.mpr ((hres σ τ).mp h))
  rw [Subgroup.index_eq_card]
  exact (Nat.card_le_card_of_injective f hf).trans (card_algHom_le_finrank K M Ω)

/-- Every open subgroup `H` of `Gal(Ω/K)` is the fixing subgroup of a finite intermediate field
whose degree is the index of `H`, namely the separable part of the fixed field of `H`. -/
theorem exists_finiteDimensional_fixingSubgroup_eq_of_isOpen {H : Subgroup Gal(Ω/K)}
    (hH : IsOpen (H : Set Gal(Ω/K))) :
    ∃ M : IntermediateField K Ω, FiniteDimensional K M ∧ M.fixingSubgroup = H ∧
      Module.finrank K M = H.index := by
  have : Algebra.IsSeparable K ↥(fixedField H ⊓ separableClosure K Ω) :=
    (le_separableClosure_iff K Ω _).mp inf_le_right
  have hfix : (fixedField H ⊓ separableClosure K Ω).fixingSubgroup = H :=
    (fixingSubgroup_inf_separableClosure _).trans
      (TauCeti.fixingSubgroup_fixedField (Subgroup.isClosed_of_isOpen H hH))
  exact ⟨_, finiteDimensional_fixedField_inf_separableClosure_of_isOpen hH, hfix,
    (finrank_eq_fixingSubgroup_index_of_normal _).trans (congrArg Subgroup.index hfix)⟩

/-- An open subgroup `H` of `Gal(Ω/K)` contains the fixing subgroup of a finite intermediate
field of degree at most `n` exactly when the index of `H` is at most `n`. -/
theorem exists_finrank_le_fixingSubgroup_le_iff {H : Subgroup Gal(Ω/K)}
    (hH : IsOpen (H : Set Gal(Ω/K))) {n : ℕ} :
    (∃ M : IntermediateField K Ω, FiniteDimensional K M ∧ Module.finrank K M ≤ n ∧
      M.fixingSubgroup ≤ H) ↔ H.index ≤ n := by
  refine ⟨fun ⟨M, _, hMn, hMH⟩ ↦ ?_, fun hn ↦ ?_⟩
  · have := Subgroup.quotient_finite_of_isOpen M.fixingSubgroup M.fixingSubgroup_isOpen
    have : M.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact (Subgroup.index_antitone hMH).trans (M.index_fixingSubgroup_le_finrank.trans hMn)
  · obtain ⟨M, hM, hMH, hMn⟩ := exists_finiteDimensional_fixingSubgroup_eq_of_isOpen hH
    exact ⟨M, hM, hMn.trans_le hn, hMH.le⟩

/-- A character of `Gal(Ω/K)` with open kernel and values in the units of a domain is trivial on
the fixing subgroup of some finite intermediate field of degree at most `n` exactly when its order
is at most `n`. -/
theorem exists_finrank_le_fixingSubgroup_le_ker_iff_orderOf_le {R : Type*} [CommRing R]
    [IsDomain R] {ψ : Gal(Ω/K) →* Rˣ} (hψ : IsOpen (ψ.ker : Set Gal(Ω/K))) {n : ℕ} :
    (∃ M : IntermediateField K Ω, FiniteDimensional K M ∧ Module.finrank K M ≤ n ∧
      M.fixingSubgroup ≤ ψ.ker) ↔ orderOf ψ ≤ n := by
  have := Subgroup.quotient_finite_of_isOpen _ hψ
  have : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Finite ψ.range :=
    Nat.finite_of_card_ne_zero (Subgroup.index_ker ψ ▸ Subgroup.FiniteIndex.index_ne_zero)
  rw [exists_finrank_le_fixingSubgroup_le_iff hψ, Subgroup.index_ker ψ,
    ← ψ.exponent_range_eq_orderOf, IsCyclic.exponent_eq_card]

end IntermediateField
