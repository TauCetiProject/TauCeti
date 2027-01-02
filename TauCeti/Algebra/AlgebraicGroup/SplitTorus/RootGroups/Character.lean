/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.LinearAlgebra.RootSystem.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Restriction
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite

/-!
# Characters of a group with root groups

Let `G` be a connected affine group of finite type over a field, with a split maximal torus `T` and
a system of root groups for a root datum `P` on the characters of `T`. The restriction to `T` of a
character of `G` is invariant under the reflections, so it is killed by every coroot: it lies in
`P.corootKer`. Conversely, every element of `P.corootKer` has a positive multiple which is the
restriction of a character of `G`. So the image of the restriction map has finite index in the
lattice `P.corootKer`.

For the converse let `x` be a character of `T`. The intersection of the kernels of the roots is a
central diagonalizable subgroup of `G`, so a positive multiple `n x` agrees on it with a character
`χ` of `G`. The difference of `χ` and `n x` on `T` lies in the span of the roots. If `x` is killed
by the coroots, then so is the difference, and only `0` has both properties.

## Main results

* `BialgHom.exists_groupLike_map_eq_single_of_nontrivialAdjointWeights_subset`: every character of a
  closed diagonalizable subgroup has a positive power which extends to the group up to a product of
  adjoint weights.
* `TauCeti.SplitMaximalTorus.RootGroups.mem_corootKer_of_coordinateMap_eq_single`: characters of `G`
  restrict to elements of `P.corootKer`.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_coordinateMap_eq_single_nsmul`: every element of
  `P.corootKer` has a positive multiple which extends to `G`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §14.2.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 19 and 21.
-/

public section

open BialgHom RootPairing TauCeti

universe u v w

/-- **Every character of a closed diagonalizable subgroup has a power which extends to the ambient
group up to the adjoint weights.** Let `D(X)` be a closed subgroup of a connected affine group `G`
of finite type over a field, and let `Q` be a subgroup of `X` which contains the nontrivial adjoint
weights. For every `x` in `X` there are `n > 0` and a character `χ` of `G` whose restriction to
`D(X)` is congruent to `x ^ n` modulo `Q`. -/
theorem BialgHom.exists_groupLike_map_eq_single_of_nontrivialAdjointWeights_subset
    {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommGroup X]
    (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π) {Q : Subgroup X}
    (hQ : Derivation.nontrivialAdjointWeights π ⊆ Q) (x : X) :
    ∃ n, 0 < n ∧ ∃ (χ : GroupLike k H) (y : X),
      π χ.val = MonoidAlgebra.single y 1 ∧ y / x ^ n ∈ Q := by
  let q := QuotientGroup.mk' Q
  obtain ⟨n, hn, χ, hχ⟩ := exists_groupLike_map_eq_single_pow
    ((MonoidAlgebra.mapDomainBialgHom k q).comp π)
    ((MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k
      (QuotientGroup.mk'_surjective Q)).comp hπ)
    (by rwa [centralizerHopfIdeal_mapDomainBialgHom_comp_eq_bot_iff, QuotientGroup.ker_mk']) (q x)
  obtain ⟨y, hy⟩ := MonoidAlgebra.isGroupLikeElem_iff_mem_range_of.mp (χ.isGroupLikeElem_val.map π)
  replace hy : π χ.val = MonoidAlgebra.single y 1 := hy.symm
  refine ⟨n, hn, χ, y, hy, ?_⟩
  rw [BialgHom.comp_apply, hy, MonoidAlgebra.mapDomainBialgHom_single, ← map_pow] at hχ
  exact QuotientGroup.eq_iff_div_mem.mp (MonoidAlgebra.single_left_injective one_ne_zero hχ)

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- **The restriction to `T` of a character of `G` is killed by every coroot.** -/
theorem mem_corootKer_of_coordinateMap_eq_single (D : T.RootGroups P) (χ : GroupLike k H)
    {x : ULift.{u} (Fin r) →₀ ℤ}
    (hx : T.coordinateMap.hom χ.val = MonoidAlgebra.single (.ofAdd x) 1) :
    x ∈ P.corootKer := by
  refine mem_corootKer.mpr fun i ↦ ?_
  obtain ⟨w, hw, h⟩ := D.exists_mem_weylGroup_reflection i
  have h := (h x).symm.trans
    (apply_eq_self_of_mem_weylGroup_of_map_eq_single T.coordinateMap.hom T.surjective hw χ hx)
  have h := Multiplicative.ofAdd.injective h
  rw [reflection_apply, sub_eq_self] at h
  exact (smul_eq_zero.mp h).resolve_right (P.ne_zero i)

/-- **A character of `T` which is killed by every coroot has a positive multiple which extends to
`G`**, if `G` is connected. -/
theorem exists_coordinateMap_eq_single_nsmul [ConnectedSpace (PrimeSpectrum H)]
    (D : T.RootGroups P) {x : ULift.{u} (Fin r) →₀ ℤ} (hx : x ∈ P.corootKer) :
    ∃ n : ℕ, 0 < n ∧ ∃ χ : GroupLike k H,
      T.coordinateMap.hom χ.val = MonoidAlgebra.single (.ofAdd (n • x)) 1 := by
  have := D.finite_index
  obtain ⟨n, hn, χ, y, hy, hyx⟩ :=
    exists_groupLike_map_eq_single_of_nontrivialAdjointWeights_subset
      (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) T.coordinateMap.hom T.surjective
      (Q := (P.rootSpan ℤ).toAddSubgroup.toSubgroup) (fun χ hχ ↦ by
        obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_subset_range_root hχ
        exact show P.root i ∈ P.rootSpan ℤ from Submodule.subset_span (Set.mem_range_self i))
      (.ofAdd x)
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective y
  have hspan : y - n • x ∈ P.rootSpan ℤ := hyx
  obtain rfl : y = n • x := sub_eq_zero.mp <|
    Submodule.disjoint_def.mp P.disjoint_rootSpan_corootKer _ hspan
      (sub_mem (D.mem_corootKer_of_coordinateMap_eq_single χ hy) (nsmul_mem hx n))
  exact ⟨n, hn, χ, hy⟩

end TauCeti.SplitMaximalTorus.RootGroups
