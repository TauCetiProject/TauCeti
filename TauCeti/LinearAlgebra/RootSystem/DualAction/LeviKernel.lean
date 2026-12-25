/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.LinearAlgebra.RootSystem.DualAction
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient
import TauCeti.RepresentationTheory.Coinvariants.Permutation

/-!
# The kernel of a Levi subgroup on coinvariants of the fundamental group

Let `P` be an integral root datum with cocharacter lattice `N` and base `b`, and let a group `Γ`
act on `P` by based automorphisms through a finite group. Let `J` be a `Γ`-stable set of simple
roots, `Q_J` the span of the coroots of `J`, and `Q` the span of all coroots. The quotient
`N ⧸ Q_J` is the algebraic fundamental group of the standard Levi subgroup of `J`, and `N ⧸ Q` is
that of the group. The kernel of the map `(N ⧸ Q_J)_Γ → (N ⧸ Q)_Γ` is a free abelian group, with
basis the classes of the simple coroots outside `J`, one for each `Γ`-orbit.

The hypothesis that `J` is `Γ`-stable is carried by a subrepresentation `U` of the coweight
representation with underlying submodule `Q_J`.

## Main results

* `RootPairing.Base.linearIndependent_coinvariantsMk_mk_coroot`: the classes in `(N ⧸ Q_J)_Γ` of
  simple coroots outside `J` from distinct orbits are linearly independent.
* `RootPairing.Base.ker_coinvariantsMap_factor_eq_span`: the classes of the simple coroots outside
  `J` span the kernel.
* `RootPairing.Base.basisKerCoinvariantsMapFactor`: the basis of the kernel.
* `RootPairing.Base.isAddTorsionFree_ker_coinvariantsMap_factor`: the kernel is torsion-free.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda-Tate theory for Shimura varieties*,
  Proposition 1.1.13.
-/

public section

open Representation Submodule MulAction Finsupp

namespace RootPairing.Base

variable {ι M N Γ : Type*} [AddCommGroup M] [AddCommGroup N] [Group Γ]
  {P : RootPairing ι ℤ M N} (b : P.Base) (μ : Γ →* b.basedAut)
  (J : Set b.support)
  {U W : Subrepresentation (P.dualGaloisRepresentation (b.basedAut.subtype.comp μ))}
  (h : U.toSubmodule ≤ W.toSubmodule)
  (hU : U.toSubmodule = span ℤ ((fun j : b.support ↦ P.coroot j) '' J))
  (hW : W.toSubmodule = P.corootSpan ℤ)

/-- A based automorphism permutes the simple coroots as it permutes the simple roots. -/
theorem dualGaloisRepresentation_coroot_basedAutSupportPerm (γ : Γ) (j : b.support) :
    P.dualGaloisRepresentation (b.basedAut.subtype.comp μ) γ (P.coroot j) =
      P.coroot (b.basedAutSupportPerm (μ γ) j) := by
  rw [dualGaloisRepresentation_coroot]
  exact congrArg P.coroot (b.coe_basedAutSupportPerm_apply (μ γ) j).symm

/-- Simple coroots whose simple roots lie in the same `Γ`-orbit have the same class in the
coinvariants of a quotient of the coweight representation. -/
theorem coinvariantsMk_mk_coroot_eq_of_orbitRel {i j : b.support}
    (hij : orbitRel (b.basedAutSupportPerm.comp μ).range b.support i j) :
    Coinvariants.mk U.quotient (Submodule.Quotient.mk (P.coroot i)) =
      Coinvariants.mk U.quotient (Submodule.Quotient.mk (P.coroot j)) := by
  obtain ⟨⟨_, γ, rfl⟩, rfl⟩ := hij
  rw [← Coinvariants.mk_self_apply U.quotient γ (Submodule.Quotient.mk (P.coroot j))]
  exact congrArg (Coinvariants.mk U.quotient) <| (congrArg Submodule.Quotient.mk
    (b.dualGaloisRepresentation_coroot_basedAutSupportPerm μ γ j).symm).trans
    (U.quotient_apply_mk γ _).symm

/-- If `Γ` acts on `P` through a finite group, it acts through a finite group on each quotient of
the coweight representation. -/
private theorem finiteIndex_ker_quotient [μ.ker.FiniteIndex] : U.quotient.ker.FiniteIndex :=
  Subgroup.finiteIndex_of_le (H := μ.ker) fun γ hγ ↦ by
    have h1 : P.dualGaloisRepresentation (b.basedAut.subtype.comp μ) γ = 1 := by
      rw [dualGaloisRepresentation_comp, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hγ, map_one]
    exact MonoidHom.mem_ker.2 <| Submodule.linearMap_qext _ <| LinearMap.ext fun v ↦
      (U.quotient_apply_mk γ v).trans (congrArg Submodule.Quotient.mk (LinearMap.congr_fun h1 v))

include hU in
/-- The classes in the coinvariants of `N ⧸ Q_J` of simple coroots outside `J` from distinct
`Γ`-orbits are linearly independent. -/
theorem linearIndependent_coinvariantsMk_mk_coroot [μ.ker.FiniteIndex] {κ : Type*}
    {s : κ → b.support} (hsJ : ∀ i, s i ∉ J) (hs : Function.Injective fun i ↦
      Quotient.mk (orbitRel (b.basedAutSupportPerm.comp μ).range b.support) (s i)) :
    LinearIndependent ℤ fun i ↦
      Coinvariants.mk U.quotient (Submodule.Quotient.mk (P.coroot (s i))) := by
  let : MulAction Γ b.support := compHom b.support (b.basedAutSupportPerm.comp μ)
  have hli : LinearIndependent ℤ fun j : b.support ↦ P.coroot j := b.linearIndepOn_coroot
  have hcoroot := b.dualGaloisRepresentation_coroot_basedAutSupportPerm μ
  -- `U` is stable, so the complement of `J` is stable.
  let X : SubMulAction Γ b.support := ⟨Jᶜ, fun γ j hj hγ ↦ hli.notMem_span_image hj <| by
    have := U.apply_mem_toSubmodule γ⁻¹ (hU ▸ subset_span (Set.mem_image_of_mem _ hγ))
    rw [hcoroot, hU] at this
    exact (congrArg (P.coroot ·.val) (inv_smul_smul γ j)) ▸ this⟩
  have he : LinearIndependent ℤ fun x : X ↦ U.toSubmodule.mkQ (P.coroot (x : b.support)) := by
    refine (hli.comp _ Subtype.val_injective).map (f := U.toSubmodule.mkQ) ?_
    rw [ker_mkQ, hU, Set.range_comp, Subtype.range_coe_subtype]
    exact hli.disjoint_span_image (s := (X : Set b.support)) disjoint_compl_left
  have : U.quotient.ker.FiniteIndex := finiteIndex_ker_quotient b μ
  refine linearIndependent_coinvariantsMk (ρ := U.quotient)
    (IsSMulRegular.of_ne_zero <| Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero) he
    (fun γ x ↦ (U.quotient_apply_mk γ _).trans (congrArg Submodule.Quotient.mk (hcoroot γ x)))
    (s := fun i ↦ ⟨s i, hsJ i⟩) fun i i' h ↦ hs ?_
  obtain ⟨γ, hγ⟩ := Quotient.exact h
  exact Quotient.sound ⟨⟨_, γ, rfl⟩, congrArg Subtype.val hγ⟩

include hU hW in
/-- The kernel of `(N ⧸ Q_J)_Γ → (N ⧸ Q)_Γ` is spanned by the classes of the simple coroots
outside `J`. -/
theorem ker_coinvariantsMap_factor_eq_span :
    LinearMap.ker (Coinvariants.map U.quotient W.quotient (Subrepresentation.factor h)) =
      span ℤ ((fun j : b.support ↦
        Coinvariants.mk U.quotient (Submodule.Quotient.mk (P.coroot j))) '' Jᶜ) := by
  rw [IntertwiningMap.ker_coinvariantsMap_of_surjective _ (Subrepresentation.factor_surjective h),
    Subrepresentation.toLinearMap_factor, factor, ker_mapQ, comap_id, hW, corootSpan,
    ← b.span_int_coroot_support, map_span, map_span, Set.image_image, Set.image_image]
  refine le_antisymm (span_le.2 ?_) (span_mono ?_)
  · rintro _ ⟨j, hj, rfl⟩
    by_cases hjJ : ⟨j, hj⟩ ∈ J
    · have : U.toSubmodule.mkQ (P.coroot j) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (hU ▸ subset_span ⟨_, hjJ, rfl⟩)
      exact Set.mem_of_eq_of_mem
        ((congrArg (Coinvariants.mk U.quotient) this).trans (map_zero _)) (Submodule.zero_mem _)
    · exact subset_span ⟨_, hjJ, rfl⟩
  · rintro _ ⟨j, _, rfl⟩
    exact ⟨j, j.prop, rfl⟩

/-- **A basis of the kernel of `(N ⧸ Q_J)_Γ → (N ⧸ Q)_Γ`**, indexed by the `Γ`-orbits of the
simple roots outside `J`. The vector of an orbit is the class of any of its simple coroots. -/
noncomputable def basisKerCoinvariantsMapFactor [μ.ker.FiniteIndex] :
    Module.Basis (Quotient.mk (orbitRel (b.basedAutSupportPerm.comp μ).range b.support) '' Jᶜ) ℤ
      (LinearMap.ker (Coinvariants.map U.quotient W.quotient (Subrepresentation.factor h))) :=
  (Module.Basis.span <| b.linearIndependent_coinvariantsMk_mk_coroot μ J hU
    (fun o : Quotient.mk (orbitRel (b.basedAutSupportPerm.comp μ).range b.support) '' Jᶜ ↦
      o.prop.choose_spec.left)
    fun o o' ho ↦ Subtype.ext <|
      o.prop.choose_spec.right.symm.trans (ho.trans o'.prop.choose_spec.right)).map <|
    LinearEquiv.ofEq _ _ <| by
      rw [b.ker_coinvariantsMap_factor_eq_span μ J h hU hW]
      refine congrArg (span ℤ) (Set.Subset.antisymm ?_ ?_)
      · rintro _ ⟨o, rfl⟩
        exact ⟨_, o.prop.choose_spec.left, rfl⟩
      · rintro _ ⟨j, hj, rfl⟩
        have hj' := Set.mem_image_of_mem
          (Quotient.mk (orbitRel (b.basedAutSupportPerm.comp μ).range b.support)) hj
        exact ⟨⟨_, hj'⟩, b.coinvariantsMk_mk_coroot_eq_of_orbitRel μ
          (Quotient.exact hj'.choose_spec.right)⟩

/-- The basis vector of the orbit of a simple root `j` outside `J` is the class of its coroot. -/
@[simp]
theorem coe_basisKerCoinvariantsMapFactor_apply [μ.ker.FiniteIndex] (j : b.support) (hj : j ∉ J) :
    (b.basisKerCoinvariantsMapFactor μ J h hU hW ⟨_, j, hj, rfl⟩ :
        Coinvariants U.quotient) =
      Coinvariants.mk U.quotient (Submodule.Quotient.mk (P.coroot j)) := by
  rw [basisKerCoinvariantsMapFactor, Module.Basis.map_apply]
  refine (LinearEquiv.coe_ofEq_apply _ _).trans ?_
  rw [Module.Basis.span_apply]
  have hj' := Set.mem_image_of_mem
    (Quotient.mk (orbitRel (b.basedAutSupportPerm.comp μ).range b.support))
    (Set.mem_compl hj)
  exact b.coinvariantsMk_mk_coroot_eq_of_orbitRel μ (Quotient.exact hj'.choose_spec.right)

include hU hW in
/-- **The kernel of `(N ⧸ Q_J)_Γ → (N ⧸ Q)_Γ` is torsion-free.** -/
theorem isAddTorsionFree_ker_coinvariantsMap_factor [μ.ker.FiniteIndex] :
    IsAddTorsionFree
      (LinearMap.ker (Coinvariants.map U.quotient W.quotient (Subrepresentation.factor h))) :=
  (b.basisKerCoinvariantsMapFactor μ J h hU hW).repr.injective.isAddTorsionFree
    (b.basisKerCoinvariantsMapFactor μ J h hU hW).repr.toLinearMap.toAddMonoidHom

end RootPairing.Base
