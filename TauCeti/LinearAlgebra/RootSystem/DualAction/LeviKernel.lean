/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DualAction.FundamentalGroup
import TauCeti.RepresentationTheory.Coinvariants.Permutation

/-!
# The kernel of a Levi subgroup on coinvariants of the fundamental group

Let `P` be a root pairing over a commutative ring `R` with coweight space `N` and base `b`, for
instance an integral root datum with cocharacter lattice `N`, and let `Γ` act on `P` by based
automorphisms. Let `J` be a `Γ`-stable set of simple roots, `Q_J` the span of the coroots of `J`,
and `Q` the span of all coroots. For a root datum, the quotient `N ⧸ Q_J` is the algebraic
fundamental group of the standard Levi subgroup of `J`, and `N ⧸ Q` is that of the group. This
file defines the
map `N ⧸ Q_J → N ⧸ Q` with its `Γ`-action and describes the kernel of the map
`(N ⧸ Q_J)_Γ → (N ⧸ Q)_Γ` on coinvariants. If `Γ` is a group that acts through a finite group and
`R` is a domain of characteristic zero, this kernel is free, with basis the classes of the simple
coroots outside `J`, one for each `Γ`-orbit.

## Main definitions

* `RootPairing.Base.leviCorootSubrepresentation`: the span `Q_J` as a subrepresentation of the
  coweight representation.
* `RootPairing.Base.leviFundamentalGroupMap`: the map `N ⧸ Q_J → N ⧸ Q` as an intertwining map to
  `RootPairing.fundamentalGroupRepresentation`.
* `RootPairing.Base.basisKerCoinvariantsMapLevi`: the basis of the kernel on coinvariants, for a
  group `Γ` acting through a finite group and a domain `R` of characteristic zero.

## Main results

* `RootPairing.Base.ker_coinvariantsMap_leviFundamentalGroupMap`: the classes of the simple coroots
  outside `J` span the kernel on coinvariants.
* `RootPairing.Base.linearIndependent_coinvariantsMk_mk_coroot`: for a group `Γ` acting through a
  finite group and a domain `R` of characteristic zero, the classes in `(N ⧸ Q_J)_Γ` of simple
  coroots outside `J` from distinct orbits are linearly independent.
* `RootPairing.Base.isAddTorsionFree_ker_coinvariantsMap_leviFundamentalGroupMap`: under the same
  hypotheses, the kernel on coinvariants is torsion-free.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda-Tate theory for Shimura varieties*,
  Proposition 1.1.13.
-/

public section

open Representation Submodule MulAction

namespace RootPairing.Base

variable {ι R M N Γ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base)

section Monoid

variable [Monoid Γ] (μ : Γ →* b.basedAut) (J : Set b.support)
  (hJ : ∀ γ, Set.MapsTo (b.basedAutSupportPerm (μ γ)) J J)

/-- **The coroot subrepresentation of a standard Levi subgroup**: the span of the simple coroots of
a `Γ`-stable set `J` of simple roots, as a subrepresentation of the coweight representation. -/
def leviCorootSubrepresentation :
    Subrepresentation (P.dualGaloisRepresentation (b.basedAut.subtype.comp μ)) where
  toSubmodule := span R ((fun j : b.support ↦ P.coroot j) '' J)
  apply_mem_toSubmodule γ :=
    Submodule.mapsTo_span (f := P.dualGaloisRepresentation (b.basedAut.subtype.comp μ) γ) <|
      Set.mapsTo_image_iff.2 fun j hj ↦
        ⟨_, hJ γ hj, (b.dualGaloisRepresentation_coroot_basedAutSupportPerm μ γ j).symm⟩

/-- The submodule underlying `leviCorootSubrepresentation` is the span of the coroots of `J`. -/
@[simp]
theorem toSubmodule_leviCorootSubrepresentation :
    (b.leviCorootSubrepresentation μ J hJ).toSubmodule =
      span R ((fun j : b.support ↦ P.coroot j) '' J) :=
  (rfl)

/-- Membership in `leviCorootSubrepresentation` is membership in the span of the coroots of `J`. -/
@[simp]
theorem mem_leviCorootSubrepresentation {x : N} :
    x ∈ b.leviCorootSubrepresentation μ J hJ ↔
      x ∈ span R ((fun j : b.support ↦ P.coroot j) '' J) := by
  rw [← Subrepresentation.mem_toSubmodule, toSubmodule_leviCorootSubrepresentation]

/-- For the set of all simple roots, `leviCorootSubrepresentation` is the span of all coroots. -/
@[simp]
theorem leviCorootSubrepresentation_univ :
    b.leviCorootSubrepresentation μ Set.univ (fun _ ↦ Set.mapsTo_univ _ _) =
      P.corootSubrepresentation _
        (P.mapsTo_dualGaloisRepresentation_range_coroot (b.basedAut.subtype.comp μ)) :=
  Subrepresentation.toSubmodule_injective <| by
    simp only [toSubmodule_leviCorootSubrepresentation,
      Set.image_univ, ← b.span_coroot_support]
    exact congrArg (span R) (Set.image_eq_range _ _).symm

/-- The coroots of `J` span a submodule of the span of all coroots. -/
theorem toSubmodule_leviCorootSubrepresentation_le :
    (b.leviCorootSubrepresentation μ J hJ).toSubmodule ≤ P.corootSpan R := by
  rw [toSubmodule_leviCorootSubrepresentation]
  exact span_mono (Set.image_subset_iff.2 fun j _ ↦ Set.mem_range_self _)

/-- **The map from the algebraic fundamental group of a standard Levi subgroup to that of the
group**: the projection `N ⧸ Q_J → N ⧸ Q` modulo the span `Q_J` of the coroots of `J` and the span
`Q` of all coroots, as an intertwining map. -/
noncomputable def leviFundamentalGroupMap :
    (b.leviCorootSubrepresentation μ J hJ).quotient.IntertwiningMap
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp μ)) :=
  Subrepresentation.liftQ _ (P.fundamentalGroupMk _) <| by
    rw [toLinearMap_fundamentalGroupMk, ker_mkQ]
    exact b.toSubmodule_leviCorootSubrepresentation_le μ J hJ

/-- The map `leviFundamentalGroupMap` sends the class of a coweight to its class. -/
@[simp]
theorem leviFundamentalGroupMap_mk (x : N) :
    b.leviFundamentalGroupMap μ J hJ (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by
  rw [leviFundamentalGroupMap, Subrepresentation.liftQ_mk, fundamentalGroupMk_apply]

/-- The projection from the coweights to the algebraic fundamental group factors through
`leviFundamentalGroupMap`. -/
@[simp]
theorem leviFundamentalGroupMap_comp_mkQ :
    (b.leviFundamentalGroupMap μ J hJ).comp (b.leviCorootSubrepresentation μ J hJ).mkQ =
      P.fundamentalGroupMk (b.basedAut.subtype.comp μ) := by
  rw [leviFundamentalGroupMap, Subrepresentation.liftQ_comp_mkQ]

/-- The map `leviFundamentalGroupMap` is surjective. -/
theorem leviFundamentalGroupMap_surjective :
    Function.Surjective (b.leviFundamentalGroupMap μ J hJ) := by
  rw [leviFundamentalGroupMap]
  exact Subrepresentation.liftQ_surjective _ _ _ (P.fundamentalGroupMk_surjective _)

/-- The kernel of `(N ⧸ Q_J)_Γ → (N ⧸ Q)_Γ` is spanned by the classes of the simple coroots
outside `J`. -/
theorem ker_coinvariantsMap_leviFundamentalGroupMap :
    LinearMap.ker (Coinvariants.map _ _ (b.leviFundamentalGroupMap μ J hJ)) =
      span R ((fun j : b.support ↦ Coinvariants.mk (b.leviCorootSubrepresentation μ J hJ).quotient
        (Submodule.Quotient.mk (P.coroot j))) '' Jᶜ) := by
  rw [IntertwiningMap.ker_coinvariantsMap_of_surjective _
      (b.leviFundamentalGroupMap_surjective μ J hJ), leviFundamentalGroupMap,
    Subrepresentation.toLinearMap_liftQ, ker_liftQ, toLinearMap_fundamentalGroupMk, ker_mkQ,
    ← b.span_coroot_support, map_span, map_span, Set.image_image, Set.image_image]
  refine le_antisymm (span_le.2 ?_) (span_mono ?_)
  · rintro _ ⟨j, hj, rfl⟩
    by_cases hjJ : ⟨j, hj⟩ ∈ J
    · have hmem : P.coroot j ∈ (b.leviCorootSubrepresentation μ J hJ).toSubmodule := by
        rw [toSubmodule_leviCorootSubrepresentation]
        exact subset_span ⟨_, hjJ, rfl⟩
      simp only [mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hmem, map_zero, SetLike.mem_coe,
        zero_mem]
    · exact subset_span ⟨_, hjJ, rfl⟩
  · rintro _ ⟨j, _, rfl⟩
    exact ⟨j, j.prop, rfl⟩

end Monoid

section Group

variable [Group Γ] (μ : Γ →* b.basedAut) (J : Set b.support)
  (hJ : ∀ γ, Set.MapsTo (b.basedAutSupportPerm (μ γ)) J J)

/-- Simple coroots whose simple roots lie in the same `Γ`-orbit have the same class in the
coinvariants of a quotient of the coweight representation. -/
theorem coinvariantsMk_mk_coroot_eq_of_orbitRel
    {U : Subrepresentation (P.dualGaloisRepresentation (b.basedAut.subtype.comp μ))}
    {i j : b.support} (hij : orbitRel (b.basedAutSupportPerm.comp μ).range b.support i j) :
    Coinvariants.mk U.quotient (Submodule.Quotient.mk (P.coroot i)) =
      Coinvariants.mk U.quotient (Submodule.Quotient.mk (P.coroot j)) := by
  obtain ⟨⟨_, γ, rfl⟩, hγ⟩ := hij
  -- A group of permutations acts by evaluation, by definition.
  have hi : i = b.basedAutSupportPerm (μ γ) j := hγ.symm
  rw [hi, ← b.dualGaloisRepresentation_coroot_basedAutSupportPerm, ← U.quotient_apply_quotientMk,
    Coinvariants.mk_self_apply]

/-- If `Γ` acts on `P` through a finite group, it acts through a finite group on each quotient of
the coweight representation. -/
private theorem finiteIndex_ker_quotient [μ.ker.FiniteIndex]
    (U : Subrepresentation (P.dualGaloisRepresentation (b.basedAut.subtype.comp μ))) :
    U.quotient.ker.FiniteIndex :=
  Subgroup.finiteIndex_of_le (H := μ.ker) fun γ hγ ↦ by
    have h1 : P.dualGaloisRepresentation (b.basedAut.subtype.comp μ) γ = 1 := by
      rw [dualGaloisRepresentation_comp, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hγ, map_one]
    refine MonoidHom.mem_ker.2 <| Submodule.linearMap_qext _ <| LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, mkQ_apply, U.quotient_apply_quotientMk, h1, one_apply_eq_self]

variable [IsDomain R] [CharZero R] [μ.ker.FiniteIndex]

/-- The classes in the coinvariants of `N ⧸ Q_J` of simple coroots outside `J` from distinct
`Γ`-orbits are linearly independent, if `Γ` acts through a finite group and `R` is a domain of
characteristic zero. -/
theorem linearIndependent_coinvariantsMk_mk_coroot {κ : Type*} {s : κ → b.support}
    (hsJ : ∀ i, s i ∉ J) (hs : Function.Injective fun i ↦
      Quotient.mk (orbitRel (b.basedAutSupportPerm.comp μ).range b.support) (s i)) :
    LinearIndependent R fun i ↦ Coinvariants.mk (b.leviCorootSubrepresentation μ J hJ).quotient
      (Submodule.Quotient.mk (P.coroot (s i))) := by
  let : MulAction Γ b.support := compHom b.support (b.basedAutSupportPerm.comp μ)
  -- This is the definition of the action by `compHom`.
  have hsmul (γ : Γ) (j : b.support) : γ • j = b.basedAutSupportPerm (μ γ) j := rfl
  -- The element of the range subgroup given by `γ` acts as `γ`, by the same definition.
  have hrange (γ : Γ) (j : b.support) :
      (⟨b.basedAutSupportPerm (μ γ), γ, rfl⟩ : (b.basedAutSupportPerm.comp μ).range) • j =
        γ • j := rfl
  have hli : LinearIndependent R fun j : b.support ↦ P.coroot j := b.linearIndepOn_coroot
  -- `J` is stable under the group `Γ`, so its complement is stable.
  let X : SubMulAction Γ b.support := ⟨Jᶜ, fun γ j hj hγ ↦ hj <| by
    have h := hJ γ⁻¹ hγ
    rwa [← hsmul, inv_smul_smul] at h⟩
  have he : LinearIndependent R fun x : X ↦
      (b.leviCorootSubrepresentation μ J hJ).toSubmodule.mkQ (P.coroot (x : b.support)) := by
    refine (hli.comp _ Subtype.val_injective).map ?_
    rw [ker_mkQ, toSubmodule_leviCorootSubrepresentation, Set.range_comp,
      Subtype.range_coe_subtype]
    exact hli.disjoint_span_image (s := (X : Set b.support)) disjoint_compl_left
  have := b.finiteIndex_ker_quotient μ (b.leviCorootSubrepresentation μ J hJ)
  refine linearIndependent_coinvariantsMk (ρ := (b.leviCorootSubrepresentation μ J hJ).quotient)
    (IsSMulRegular.of_ne_zero <| Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero) he
    (fun γ x ↦ ?_) (s := fun i ↦ ⟨s i, hsJ i⟩) fun i i' h ↦ hs ?_
  · rw [mkQ_apply, mkQ_apply, Subrepresentation.quotient_apply_quotientMk,
      dualGaloisRepresentation_coroot_basedAutSupportPerm, SubMulAction.val_smul, hsmul]
  · obtain ⟨γ, hγ⟩ := Quotient.exact h
    exact Quotient.sound ⟨⟨_, γ, rfl⟩, (hrange γ (s i')).trans (congrArg Subtype.val hγ)⟩

omit [IsDomain R] [CharZero R] [μ.ker.FiniteIndex] in
/-- Each `Γ`-orbit of simple roots outside `J` has a member outside `J`. -/
private theorem exists_notMem_mk_eq
    (o : Quotient.mk (orbitRel (b.basedAutSupportPerm.comp μ).range b.support) '' Jᶜ) :
    ∃ j ∉ J, Quotient.mk (orbitRel (b.basedAutSupportPerm.comp μ).range b.support) j = o :=
  o.prop

/-- The chosen representative outside `J` of a `Γ`-orbit of simple roots outside `J`. -/
private noncomputable def orbitRep
    (o : Quotient.mk (orbitRel (b.basedAutSupportPerm.comp μ).range b.support) '' Jᶜ) :
    b.support :=
  (b.exists_notMem_mk_eq μ J o).choose

omit [IsDomain R] [CharZero R] [μ.ker.FiniteIndex] in
private theorem orbitRep_notMem
    (o : Quotient.mk (orbitRel (b.basedAutSupportPerm.comp μ).range b.support) '' Jᶜ) :
    b.orbitRep μ J o ∉ J :=
  (b.exists_notMem_mk_eq μ J o).choose_spec.left

omit [IsDomain R] [CharZero R] [μ.ker.FiniteIndex] in
private theorem mk_orbitRep
    (o : Quotient.mk (orbitRel (b.basedAutSupportPerm.comp μ).range b.support) '' Jᶜ) :
    Quotient.mk (orbitRel (b.basedAutSupportPerm.comp μ).range b.support) (b.orbitRep μ J o) = o :=
  (b.exists_notMem_mk_eq μ J o).choose_spec.right

omit [IsDomain R] [CharZero R] [μ.ker.FiniteIndex] in
/-- The chosen representative of the orbit of `j` has the same class as `j`. -/
private theorem coinvariantsMk_mk_coroot_orbitRep (j : b.support) (hj : j ∉ J) :
    Coinvariants.mk (b.leviCorootSubrepresentation μ J hJ).quotient
        (Submodule.Quotient.mk (P.coroot (b.orbitRep μ J ⟨_, j, hj, rfl⟩))) =
      Coinvariants.mk (b.leviCorootSubrepresentation μ J hJ).quotient
        (Submodule.Quotient.mk (P.coroot j)) :=
  b.coinvariantsMk_mk_coroot_eq_of_orbitRel μ (Quotient.exact (b.mk_orbitRep μ J _))

/-- **A basis of the kernel of `(N ⧸ Q_J)_Γ → (N ⧸ Q)_Γ`**, indexed by the `Γ`-orbits of the
simple roots outside `J`, if `Γ` acts through a finite group and `R` is a domain of characteristic
zero. The vector of an orbit is the class of any of its simple coroots. -/
noncomputable def basisKerCoinvariantsMapLevi :
    Module.Basis (Quotient.mk (orbitRel (b.basedAutSupportPerm.comp μ).range b.support) '' Jᶜ) R
      (LinearMap.ker (Coinvariants.map _ _ (b.leviFundamentalGroupMap μ J hJ))) :=
  (Module.Basis.span <| b.linearIndependent_coinvariantsMk_mk_coroot μ J hJ
    (b.orbitRep_notMem μ J) fun o o' ho ↦ Subtype.ext <|
      (b.mk_orbitRep μ J o).symm.trans (ho.trans (b.mk_orbitRep μ J o'))).map <|
    LinearEquiv.ofEq _ _ <| by
      rw [b.ker_coinvariantsMap_leviFundamentalGroupMap μ J hJ]
      refine congrArg (span R) (Set.Subset.antisymm ?_ ?_)
      · rintro _ ⟨o, rfl⟩
        exact ⟨_, b.orbitRep_notMem μ J o, rfl⟩
      · rintro _ ⟨j, hj, rfl⟩
        exact ⟨_, b.coinvariantsMk_mk_coroot_orbitRep μ J hJ j hj⟩

/-- The basis vector of the orbit of a simple root `j` outside `J` is the class of its coroot. -/
@[simp]
theorem coe_basisKerCoinvariantsMapLevi_apply (j : b.support) (hj : j ∉ J) :
    (b.basisKerCoinvariantsMapLevi μ J hJ ⟨_, j, hj, rfl⟩ :
        Coinvariants (b.leviCorootSubrepresentation μ J hJ).quotient) =
      Coinvariants.mk (b.leviCorootSubrepresentation μ J hJ).quotient
        (Submodule.Quotient.mk (P.coroot j)) := by
  rw [basisKerCoinvariantsMapLevi, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]
  exact b.coinvariantsMk_mk_coroot_orbitRep μ J hJ j hj

/-- **The kernel of `(N ⧸ Q_J)_Γ → (N ⧸ Q)_Γ` is torsion-free**, if `Γ` acts through a finite group
and `R` is a domain of characteristic zero. -/
theorem isAddTorsionFree_ker_coinvariantsMap_leviFundamentalGroupMap :
    IsAddTorsionFree (LinearMap.ker (Coinvariants.map _ _ (b.leviFundamentalGroupMap μ J hJ))) :=
  (b.basisKerCoinvariantsMapLevi μ J hJ).repr.injective.isAddTorsionFree
    (b.basisKerCoinvariantsMapLevi μ J hJ).repr.toLinearMap.toAddMonoidHom

end Group

end RootPairing.Base
