/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.CoweightCocharacter
import TauCeti.LinearAlgebra.RootSystem.Base.RankOne
import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.LinearAlgebra.RootSystem.StandardCoweight
import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi.Pairing
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.FixedWeylGroup

/-!
# Cocharacters and the dominant chamber of a base

Let `P` be a root datum with character lattice `M`, and let `b` be a base of `P`. A cocharacter `ψ`
of the diagonalizable group `D(M)` is dominant if `⟨α, ψ⟩ ≥ 0` for every positive root `α`. This
file proves that the Weyl group moves every cocharacter into the dominant chamber, and that each
wall of the chamber has a cocharacter which vanishes on no roots other than those of the wall.

## Main results

* `RootPairing.exists_pairing_ofAdd_root_eq_zero_iff`: for a simple root `α_i` there is a dominant
  cocharacter that vanishes exactly on the roots `±α_i`.
* `RootPairing.exists_forall_mem_posRoots_pairing_comp_nonneg`: every cocharacter becomes dominant
  after composition with an element of the Weyl group.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §10.1 and §10.3.
-/

public section

open TauCeti

namespace RootPairing

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}

/-- **A cocharacter singular exactly at a simple root.** Let `ψ` be positive on the simple roots and
let `α_i` be a simple root. Among the roots, some cocharacter `ψ'` vanishes exactly on `±α_i`, is
nonnegative where `ψ` is nonnegative, and is nonpositive where `ψ` is nonpositive. -/
theorem exists_pairing_ofAdd_root_eq_zero_iff {b : P.Base}
    {ψ : Multiplicative M →* Multiplicative ℤ}
    (hψ : ∀ j ∈ b.support, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root j)) ψ)
    {i : ι} (hi : i ∈ b.support) :
    ∃ ψ' : Multiplicative M →* Multiplicative ℤ,
      (∀ j, DiagonalizableGroup.pairing (.ofAdd (P.root j)) ψ' = 0 ↔
        j = i ∨ j = P.reflectionPerm i i) ∧
      (∀ j, 0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root j)) ψ →
        0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root j)) ψ') ∧
      ∀ j, DiagonalizableGroup.pairing (.ofAdd (P.root j)) ψ ≤ 0 →
        DiagonalizableGroup.pairing (.ofAdd (P.root j)) ψ' ≤ 0 := by
  -- The negative of a standard coweight for `{α_i}` is dominant and vanishes on the span of `α_i`.
  obtain ⟨y, hy⟩ := b.exists_isStandardCoweight {⟨i, hi⟩}
  have hpair (j : ι) :
      DiagonalizableGroup.pairing (.ofAdd (P.root j)) (P.coweightCocharacter (-y)) =
        -P.root' j y := by
    rw [P.pairing_ofAdd_coweightCocharacter, map_neg, root']
  have hnonneg (j : ι) (hj : 0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root j)) ψ) :
      0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root j)) (P.coweightCocharacter (-y)) := by
    rw [hpair, neg_nonneg]
    simp only [DiagonalizableGroup.pairing_def] at hψ hj
    exact hy.root'_nonpos_of_isPos <| (mem_posRoots P b j).mp <|
      P.mem_posRoots_of_map_root_nonneg b (f := AddMonoidHom.toMultiplicative.symm ψ) hψ hj
  have hneg (φ : Multiplicative M →* Multiplicative ℤ) (j : ι) :
      DiagonalizableGroup.pairing (.ofAdd (P.root (P.reflectionPerm j j))) φ =
        -DiagonalizableGroup.pairing (.ofAdd (P.root j)) φ := by
    rw [P.root_reflectionPerm, P.reflection_apply_self, ofAdd_neg,
      DiagonalizableGroup.pairing_inv_left]
  refine ⟨P.coweightCocharacter (-y), fun j ↦ ?_, hnonneg, fun j hj ↦ ?_⟩
  · rw [hpair, neg_eq_zero, hy.root'_eq_zero_iff]
    refine ⟨fun hj ↦ ?_, ?_⟩
    · -- The roots in the span of `α_i` form a root datum of rank one.
      have hsupp : (b.leviBase {⟨i, hi⟩}).support =
          {⟨i, coe_mem_leviRoots (Set.mem_singleton _)⟩} := by
        ext k
        simp [Subtype.ext_iff]
      simpa [Subtype.ext_iff] using
        Base.eq_or_eq_reflectionPerm_of_support_eq_singleton hsupp ⟨j, hj⟩
    · have hi' : i ∈ leviRoots P b {⟨i, hi⟩} := coe_mem_leviRoots (Set.mem_singleton _)
      rintro (rfl | rfl)
      exacts [hi', (reflectionPerm_mem_leviRoots_iff hi' i).mpr hi']
  · rw [← neg_nonneg, ← hneg] at hj ⊢
    exact hnonneg _ hj

/-- **Every cocharacter is dominant up to the Weyl group**: for every cocharacter `ψ` there is some
`w` in the Weyl group such that `ψ ∘ w` is nonnegative on the positive roots. -/
theorem exists_forall_mem_posRoots_pairing_comp_nonneg (b : P.Base)
    (ψ : Multiplicative M →* Multiplicative ℤ) :
    ∃ w : P.weylGroup, ∀ j ∈ posRoots P b, 0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root j))
      (ψ.comp (MulDistribMulAction.toMulAut P.Aut (Multiplicative M) w).toMonoidHom) := by
  obtain ⟨w, -, hw⟩ := exists_forall_commute_and_map_smul_root_nonneg b
    (AddMonoidHom.toMultiplicative.symm ψ)
  refine ⟨w, fun j hj ↦ ?_⟩
  rw [DiagonalizableGroup.pairing_def]
  exact map_nonneg_of_mem_posRootCone (AddMonoidHom.toMultiplicative.symm (ψ.comp _))
    (fun i hi ↦ by simpa [Subgroup.smul_def] using hw i hi)
    (root_mem_posRootCone_of_mem_posRoots P b hj)

end RootPairing
