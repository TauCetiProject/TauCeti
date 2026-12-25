/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.RepresentationTheory.Smooth.Invariants.Ext
import TauCeti.NumberTheory.LocalField.UnitFiltration.UnitProOrder
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Nonzero `Ext` groups in every degree

Let `E` be a nonarchimedean local field with residue field of order `q`, and let `A` be a
commutative ring in which `q - 1 = 0`, for instance `𝔽_ℓ` for a prime number `ℓ` that divides
`q - 1`. In the category of smooth representations of `Eˣ` over `A`,

`Extⁿ(A[Eˣ ⧸ 𝒪[E]ˣ], A) ≅ A` for every `n`

(`TauCeti.SmoothRep.nonempty_ext_coset_unitFiltration_zero_equiv`). So `A[Eˣ ⧸ 𝒪[E]ˣ]`, the compact
induction of the trivial representation of the maximal compact subgroup, has nonzero `Ext` groups in
arbitrarily high degrees. The group `𝒪[E]ˣ` does not have invertible pro-order in `A`; its principal
units do, and the `Ext` groups are the cohomology groups of the quotient `𝓀[E]ˣ`, a cyclic group of
order `q - 1`, with trivial coefficients.
-/

public section

open CategoryTheory CategoryTheory.Abelian Representation ValuativeRel

universe w u

namespace TauCeti.SmoothRep

/-- Let `E` be a nonarchimedean local field with residue field of order `q`, and let `A` be a
commutative ring in which `q - 1 = 0`. For the maximal compact subgroup `U = 𝒪[E]ˣ` of `Eˣ`, the
group `Extⁿ(A[Eˣ ⧸ U], A)` of smooth representations is isomorphic to `A` for every `n`. -/
theorem nonempty_ext_coset_unitFiltration_zero_equiv {A E : Type u} [CommRing A]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [HasExt.{w} (SmoothRep.{u} A Eˣ)] (hq : ((Nat.card 𝓀[E] - 1 : ℕ) : A) = 0)
    {U : OpenSubgroup Eˣ} (hU : (U : Subgroup Eˣ) = unitFiltration E 0) (n : ℕ) :
    Nonempty (Ext.{w} (of (ofMulAction A Eˣ (Eˣ ⧸ (U : Subgroup Eˣ)))) (of (trivial A Eˣ A)) n
      ≃ₗ[A] A) := by
  obtain rfl : U = ⟨unitFiltration E 0, isOpen_unitFiltration 0⟩ :=
    OpenSubgroup.toSubgroup_injective hU
  have hq' : (Nat.card 𝓀[E] : A) = 1 := by
    rw [Nat.cast_sub Finite.card_pos, Nat.cast_one, sub_eq_zero] at hq
    exact hq
  have := (hasCofinalUnitProOrder_units (A := A) E (hq' ▸ isUnit_one)).nonarchimedeanGroup
  let N : OpenNormalSubgroup (unitFiltration E 0) :=
    { toSubgroup := (unitFiltration E 1).subgroupOf (unitFiltration E 0)
      isOpen' := (isOpen_unitFiltration 1).preimage continuous_subtypeVal
      isNormal' := inferInstance }
  have hN : HasUnitProOrder A N.toSubgroup := (Subgroup.hasUnitProOrder_subgroupOf_iff
    (unitFiltration_antitone zero_le_one)).2
      (hasUnitProOrder_unitFiltration_succ (hq' ▸ isUnit_one) 0)
  have : CompactSpace (unitFiltration E 0) :=
    isCompact_iff_compactSpace.1 (isCompact_unitFiltration 0)
  let e : unitFiltration E 0 ⧸ N.toSubgroup ≃* 𝓀[E]ˣ :=
    unitFiltrationGradedZeroEquivResidueFieldUnits
  have : Finite (unitFiltration E 0 ⧸ N.toSubgroup) := .of_equiv _ e.symm.toEquiv
  have : IsCyclic (unitFiltration E 0 ⧸ N.toSubgroup) :=
    isCyclic_of_surjective e.symm e.symm.surjective
  have hcard : Nat.card (unitFiltration E 0 ⧸ N.toSubgroup) = Nat.card 𝓀[E] - 1 :=
    natCard_unitFiltrationGraded_zero
  obtain ⟨c⟩ := Rep.FiniteCyclicGroup.nonempty_linearEquiv_groupCohomology_trivial_of_isTorsionBy A
    (G := unitFiltration E 0 ⧸ N.toSubgroup) (M := A) (fun a ↦ by rw [hcard, hq, zero_smul]) n
  let i := levelInvariantsTrivialIso A
    (U := ⟨unitFiltration E 0, isOpen_unitFiltration 0⟩) (QuotientTopGroup.mk N.toSubgroup)
    QuotientGroup.isOpenQuotientMap_mk A
  exact ⟨(extCosetQuotientEquiv (U := ⟨unitFiltration E 0, isOpen_unitFiltration 0⟩) N hN _ n).trans
    (((groupCohomology.functor A _ n).mapIso i).symm.toLinearEquiv.trans c)⟩

end TauCeti.SmoothRep
