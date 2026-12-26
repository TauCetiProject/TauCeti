/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.Schreier
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
public import TauCeti.NumberTheory.Modular.Abelianization
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.FreeProduct
import TauCeti.GroupTheory.CoprodI.Kurosh
import TauCeti.GroupTheory.FreeGroup.Schreier
import TauCeti.NumberTheory.Modular.Torsion
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Principal
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Sanov

/-!
# Torsion-free subgroups of the modular group are free

A torsion-free subgroup `Γ` of `PSL(2, ℤ)` is a free group, and when `Γ` has finite index `n`, its
rank is `1 + n / 6`; in particular `6 ∣ n`. In the free-product picture `PSL(2, ℤ) ≅ ℤ/2 ∗ ℤ/3`
this is the formula `1 - rank Γ = n · χ(PSL(2, ℤ))` for the rational Euler characteristic
`χ(PSL(2, ℤ)) = 1/2 + 1/3 - 1 = -1/6`.

Freeness comes from Kurosh's theorem: a torsion-free subgroup of a free product of finite groups
meets no conjugate of a factor, so it acts freely on the Bass–Serre tree of the free product
(`Subgroup.isFreeGroup_of_isMulTorsionFree_of_isMulTorsion`). The rank is computed by comparing `Γ`
with one torsion-free subgroup of known rank and index, the projective image `GammaProjective 2` of
`Γ(2)`. It is the isomorphic image of Sanov's subgroup `⟨T², T′²⟩` of `SL(2, ℤ)`, which is free of
rank two and does not contain `-I`, so `GammaProjective 2` is free of rank two
(`TauCeti.CongruenceSubgroup.rank_GammaProjective_two`), and it has index `6`. By Schreier's index
formula, applied to `Γ ⊓ GammaProjective 2` inside `Γ` and inside `GammaProjective 2`, the quantity
`(rank - 1) / index` is the same for `Γ` and for `GammaProjective 2`
(`Subgroup.rank_sub_one_mul_index_eq_rank_sub_one_mul_index`), so `rank Γ - 1 = n / 6`.

The commutator subgroup of `PSL(2, ℤ)` is torsion-free of index `6`, so it is free of rank two as
well.

## Main results

* `Subgroup.isFreeGroup_of_isMulTorsionFree_psl2z`: a torsion-free subgroup of `PSL(2, ℤ)` is
  free.
* `Subgroup.six_mul_rank_eq_index_add_six_psl2z`: its rank `r` and finite index `n` satisfy
  `6 r = n + 6`.
* `Subgroup.nonempty_freeGroupBasis_of_isMulTorsionFree_psl2z`: it has a free basis indexed by
  `Fin (1 + n / 6)`.
* `TauCeti.ModularGroup.rank_commutator`: the commutator subgroup of `PSL(2, ℤ)` is free of rank
  two.

## References

* J.-P. Serre, *Trees*, Springer, 1980, Chapter I, §4.2 (`PSL(2, ℤ) ≅ ℤ/2 ∗ ℤ/3`) and §5.5,
  Theorem 14 (Kurosh's subgroup theorem).
-/

public section

open scoped MatrixGroups

namespace Subgroup

open TauCeti TauCeti.ModularGroup TauCeti.CongruenceSubgroup

/-- **A torsion-free subgroup of `PSL(2, ℤ)` is free.** The modular group is the free product
`ℤ/2 ∗ ℤ/3` of two finite groups (`TauCeti.ModularGroup.psl2zEquivCoprodI`), and a torsion-free
subgroup of a free product of torsion groups is free. No finiteness of the index is needed. -/
theorem isFreeGroup_of_isMulTorsionFree_psl2z (Γ : Subgroup PSL(2, ℤ)) [IsMulTorsionFree Γ] :
    IsFreeGroup Γ := by
  let f : PSL(2, ℤ) →* _ := psl2zEquivCoprodI.toMonoidHom
  let e := (Γ.equivMapOfInjective f psl2zEquivCoprodI.injective).symm
  have : IsMulTorsionFree (Γ.map f) := Function.Injective.isMulTorsionFree e.toMonoidHom e.injective
  have := (Γ.map f).isFreeGroup_of_isMulTorsionFree_of_isMulTorsion fun i ↦ by
    -- `psl2zCoprodOrder i` is `2` or `3`, so the factor `ZMod (psl2zCoprodOrder i)` is finite.
    have : NeZero (psl2zCoprodOrder i) := ⟨by fin_cases i <;> decide⟩
    exact isMulTorsion_of_finite
  exact IsFreeGroup.ofMulEquiv e

/-- **The rank of a torsion-free subgroup of `PSL(2, ℤ)`.** A torsion-free subgroup of finite index
`n` is free of rank `r` with `6 r = n + 6`, that is, `r = 1 + n / 6`; in particular `6 ∣ n`. -/
theorem six_mul_rank_eq_index_add_six_psl2z (Γ : Subgroup PSL(2, ℤ)) [Γ.FiniteIndex]
    [IsMulTorsionFree Γ] : 6 * Group.rank Γ = Γ.index + 6 := by
  have := Γ.isFreeGroup_of_isMulTorsionFree_psl2z
  have h := Γ.rank_sub_one_mul_index_eq_rank_sub_one_mul_index (GammaProjective 2)
  rw [rank_GammaProjective_two, GammaProjective_index_two] at h
  omega

/-- **Torsion-free subgroups of `PSL(2, ℤ)` are free of rank `1 + n / 6`.** A torsion-free subgroup
of finite index `n` has a free basis indexed by `Fin (1 + n / 6)`. -/
theorem nonempty_freeGroupBasis_of_isMulTorsionFree_psl2z (Γ : Subgroup PSL(2, ℤ))
    [Γ.FiniteIndex] [IsMulTorsionFree Γ] :
    Nonempty (FreeGroupBasis (Fin (1 + Γ.index / 6)) Γ) := by
  have := Γ.isFreeGroup_of_isMulTorsionFree_psl2z
  let b := IsFreeGroup.basis Γ
  have := b.finite_of_fg
  have hcard : Nat.card (IsFreeGroup.Generators Γ) = 1 + Γ.index / 6 := by
    have := Γ.six_mul_rank_eq_index_add_six_psl2z
    rw [b.rank_eq_nat_card] at this
    omega
  exact ⟨b.reindex (Finite.equivFin _ |>.trans (finCongr hcard))⟩

end Subgroup

namespace TauCeti.ModularGroup

/-- The commutator subgroup of `PSL(2, ℤ)` is a free group. -/
instance isFreeGroup_commutator : IsFreeGroup (commutator PSL(2, ℤ)) :=
  (commutator PSL(2, ℤ)).isFreeGroup_of_isMulTorsionFree_psl2z

/-- The commutator subgroup of `PSL(2, ℤ)`, torsion-free of index `6`, is free of rank two. -/
theorem rank_commutator : Group.rank (commutator PSL(2, ℤ)) = 2 := by
  have := (commutator PSL(2, ℤ)).six_mul_rank_eq_index_add_six_psl2z
  rw [index_commutator] at this
  omega

end TauCeti.ModularGroup
