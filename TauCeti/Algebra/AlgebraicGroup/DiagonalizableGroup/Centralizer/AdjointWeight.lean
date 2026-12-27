/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.InfinitesimalNeighborhood
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# The intersection of the kernels of the roots is central

Let `G = Spec H` be a connected affine group scheme of finite type over a field `k`, and let the
bialgebra map `π : H →ₐc[k] k[X]` present a homomorphism `D(X) → G` from a diagonalizable group.
Its **nontrivial adjoint weights** are the nontrivial weights of `D(X)` on the Lie algebra of `G`;
they are the roots when `D(X)` is a maximal torus of a reductive group. Let `Q` be the subgroup of
`X` that they generate, the root lattice. The subgroup `D(X ⧸ Q)` of `D(X)` is the intersection of
the kernels of these weights. This file proves the following.

1. The subgroup `D(X ⧸ Q)` is central in `G`.
2. The weights of `D(X)` on a simple representation of `G` lie in one coset of `Q`.
3. If `D(X)` is closed in `G`, every character `x` of `D(X)` has a power `x ^ n`, `n ≥ 1`, that
   agrees modulo `Q` with the restriction of a character of `G`.

These are the facts that make the order by the root lattice usable for the weights of a simple
module: its weights are comparable only within one coset of `Q`. There is no root datum, no
reductivity and no smoothness hypothesis, `D(X)` need not be a torus, and `D(X ⧸ Q)` need not be
reduced.

## Proof

The first statement is a case of the criterion
`BialgHom.centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty`: `D(X)` is central
exactly when it acts trivially on the Lie algebra of `G`. When `G` is smooth, the centralizer is
smooth with the full Lie algebra, so it is `G`. We argue without smoothness. The centralizer is the
fixed locus of the conjugation action. If `D(X)` fixes the first-order neighbourhood of the
identity it fixes every infinitesimal neighbourhood, because a diagonalizable group is linearly
reductive (`TauCeti.ComoduleAlgebra.fixedPointIdeal_le_pow`), and a closed subgroup of a connected
group containing all of them is the whole group
(`TauCeti.HopfIdeal.eq_bot_of_forall_toIdeal_le_pow_augmentationIdeal`).

Characters are written multiplicatively, so `x⁻¹ * y ∈ Q` says that `x` and `y` lie in one coset.

## Main results

* `BialgHom.centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty`: **a diagonalizable
  subgroup of a connected group is central exactly when it has no nontrivial adjoint weight.**
* `BialgHom.centralizerHopfIdeal_mapDomainBialgHom_comp_eq_bot_iff`: the subgroup that a
  homomorphism of character groups defines is central exactly when the homomorphism kills the
  nontrivial adjoint weights.
* `BialgHom.centralizerHopfIdeal_mapDomainBialgHom_mk'_closure_comp_eq_bot`: **the intersection of
  the kernels of the nontrivial adjoint weights is central.**
* `BialgHom.inv_mul_mem_closure_nontrivialAdjointWeights`: **the weights of a simple module lie in
  one coset of the root lattice.**
* `BialgHom.exists_groupLike_map_eq_single_and_inv_mul_mem_closure`: **a positive power of every
  character of a closed diagonalizable subgroup agrees modulo the root lattice with the restriction
  of a character of the group.**

## References

* J. E. Humphreys, *Linear Algebraic Groups*, Sections 31.2 and 31.4.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 12 and 21.
-/

public section

open scoped TensorProduct
open TauCeti

namespace BialgHom

universe u w

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommGroup X]

/-- The case of `BialgHom.centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty` in
which the characters lie in the universe of the base field. -/
private theorem centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty_aux
    (π : H →ₐc[k] MonoidAlgebra k X) :
    centralizerHopfIdeal π = ⊥ ↔ Derivation.nontrivialAdjointWeights π = ∅ := by
  have hmem := cotangentLinearEquiv_mem_lieSubalgebra_centralizerHopfIdeal_iff π
  rw [Derivation.nontrivialAdjointWeights_eq_empty_iff]
  constructor
  · intro h
    refine eq_top_iff.mpr fun x _ ↦ (hmem x).mp ?_
    rw [h, HopfIdeal.lieSubalgebra_bot]
    exact LieSubalgebra.mem_top _
  · intro h
    -- The centralizer has the full Lie algebra, so its ideal vanishes to second order.
    have hsq : (centralizerHopfIdeal π).toIdeal ≤ Bialgebra.AugmentationIdeal k H ^ 2 := by
      rw [← HopfIdeal.conormalSubspace_eq_bot_iff_toIdeal_le_sq_augmentationIdeal,
        ← HopfIdeal.quotientLieHom_surjective_iff_conormalSubspace_eq_bot]
      refine (LieHom.range_eq_top _).mp ?_
      rw [← HopfIdeal.lieSubalgebra_eq_range, eq_top_iff]
      intro d _
      obtain ⟨x, rfl⟩ := (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).surjective d
      exact (hmem x).mpr (h ▸ Submodule.mem_top)
    -- It is the fixed-point ideal of the conjugation action, so it vanishes to every order.
    let _ := conjugationComoduleAlgebra π
    have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
    refine HopfIdeal.eq_bot_of_forall_toIdeal_le_pow_augmentationIdeal fun n ↦ ?_
    rw [centralizerHopfIdeal_toIdeal_eq_fixedPointIdeal] at hsq ⊢
    exact ComoduleAlgebra.fixedPointIdeal_le_pow hsq n

/-- **A diagonalizable subgroup of a connected group is central exactly when it has no nontrivial
adjoint weight.** Let `π` present a homomorphism `D(X) → G` to a connected affine group of finite
type over a field. The centralizer of `D(X)` is all of `G` exactly when `D(X)` acts trivially on
the Lie algebra of `G`. The group `G` need not be smooth, `D(X)` need not be reduced, and the
characters may lie in another universe. -/
theorem centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty
    {X : Type w} [CommGroup X] [Small.{u} X] (π : H →ₐc[k] MonoidAlgebra k X) :
    centralizerHopfIdeal π = ⊥ ↔ Derivation.nontrivialAdjointWeights π = ∅ := by
  have he : ⇑(Shrink.mulEquiv.symm : X ≃* Shrink.{u} X).toMonoidHom ⁻¹' {1} = {1} :=
    Set.ext fun _ ↦ map_eq_one_iff _ Shrink.mulEquiv.symm.injective
  rw [← centralizerHopfIdeal_mapDomainBialgHom_shrink_comp.{_, _, _, u},
    centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty_aux,
    Derivation.nontrivialAdjointWeights_eq_empty_iff,
    Derivation.adjointWeightSpace_mapDomainBialgHom_comp, he, iSup_singleton,
    Derivation.nontrivialAdjointWeights_eq_empty_iff]

/-- **The central subgroups of a diagonalizable subgroup.** Let `G` be connected of finite type
over a field. For a homomorphism `q : X →* Y` of character groups, the image of
`D(Y) → D(X) → G` is central exactly when `q` kills every nontrivial adjoint weight of `D(X)`. -/
theorem centralizerHopfIdeal_mapDomainBialgHom_comp_eq_bot_iff
    (π : H →ₐc[k] MonoidAlgebra k X) {Y : Type u} [CommGroup Y] (q : X →* Y) :
    centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom k q).comp π) = ⊥ ↔
      Derivation.nontrivialAdjointWeights π ⊆ q.ker := by
  rw [centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty,
    Derivation.nontrivialAdjointWeights_eq_empty_iff,
    Derivation.adjointWeightSpace_mapDomainBialgHom_comp, MonoidHom.coe_ker]
  refine (Derivation.iSup_adjointWeightSpace_eq_top_iff π (· ∈ q ⁻¹' {1})).trans
    ⟨fun h χ hχ ↦ ?_, fun h χ hχ ↦ ?_⟩
  · by_contra hq
    exact (Derivation.mem_nontrivialAdjointWeights.mp hχ).2 (h χ hq)
  · by_contra hne
    exact hχ (h (Derivation.mem_nontrivialAdjointWeights.mpr
      ⟨fun h₁ ↦ hχ (by simp [h₁]), hne⟩))

/-- **The intersection of the kernels of the roots is central.** Let `G` be a connected affine
group of finite type over a field, `D(X) → G` a homomorphism from a diagonalizable group, and `Q`
the subgroup of `X` that the nontrivial adjoint weights generate. Then the subgroup `D(X ⧸ Q)` of
`D(X)`, the intersection of the kernels of these weights, is central in `G`. It need not be
reduced: for the diagonal torus of `SL₂` it is `μ₂`. -/
theorem centralizerHopfIdeal_mapDomainBialgHom_mk'_closure_comp_eq_bot
    (π : H →ₐc[k] MonoidAlgebra k X) :
    centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom k (QuotientGroup.mk'
      (Subgroup.closure (Derivation.nontrivialAdjointWeights π)))).comp π) = ⊥ := by
  rw [centralizerHopfIdeal_mapDomainBialgHom_comp_eq_bot_iff, QuotientGroup.ker_mk']
  exact Subgroup.subset_closure

/-- **The weights of a simple module lie in one coset of the root lattice.** Let `G` be a connected
affine group of finite type over a field, `D(X) → G` a homomorphism from a diagonalizable group,
and `V` a simple representation of `G`. Any two weights of `D(X)` on `V` differ by an element of
the subgroup of `X` that the nontrivial adjoint weights generate. -/
theorem inv_mul_mem_closure_nontrivialAdjointWeights
    (π : H →ₐc[k] MonoidAlgebra k X) {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V]
    [IsSimpleOrder (Subcomodule k H V)] {x y : X}
    (hx : DiagonalizableGroup.weightSpace V π.toCoalgHom x ≠ ⊥)
    (hy : DiagonalizableGroup.weightSpace V π.toCoalgHom y ≠ ⊥) :
    x⁻¹ * y ∈ Subgroup.closure (Derivation.nontrivialAdjointWeights π) := by
  let q := QuotientGroup.mk' (Subgroup.closure (Derivation.nontrivialAdjointWeights π))
  let πQ := (MonoidAlgebra.mapDomainBialgHom k q).comp π
  obtain ⟨z, hz⟩ := exists_weightSpace_eq_top πQ
    (centralizerHopfIdeal_mapDomainBialgHom_mk'_closure_comp_eq_bot π) V
  -- The central subgroup acts through the class of every weight.
  have hclass {w : X} (hw : DiagonalizableGroup.weightSpace V π.toCoalgHom w ≠ ⊥) : q w = z := by
    by_contra hne
    have hle : DiagonalizableGroup.weightSpace V π.toCoalgHom w ≤
        DiagonalizableGroup.weightSpace V πQ.toCoalgHom (q w) := by
      rw [BialgHom.comp_toCoalgHom, DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp]
      exact le_iSup₂_of_le w rfl le_rfl
    exact hw (le_bot_iff.mp
      (hle.trans_eq (DiagonalizableGroup.weightSpace_eq_bot_of_eq_top hz hne)))
  exact QuotientGroup.eq.mp ((hclass hx).trans (hclass hy).symm)

/-- **Every character of a diagonalizable subgroup extends to the group up to a power and the root
lattice.** Let `D(X)` be a closed diagonalizable subgroup of a connected affine group `G` of finite
type over a field. For every character `x` of `D(X)` there are `n ≥ 1` and a character of `G` whose
restriction `y` to `D(X)` differs from `x ^ n` by an element of the subgroup of `X` that the
nontrivial adjoint weights generate. -/
theorem exists_groupLike_map_eq_single_and_inv_mul_mem_closure
    (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π) (x : X) :
    ∃ n, 0 < n ∧ ∃ (g : GroupLike k H) (y : X), π g = MonoidAlgebra.single y 1 ∧
      (x ^ n)⁻¹ * y ∈ Subgroup.closure (Derivation.nontrivialAdjointWeights π) := by
  let q := QuotientGroup.mk' (Subgroup.closure (Derivation.nontrivialAdjointWeights π))
  have hq : Function.Surjective ((MonoidAlgebra.mapDomainBialgHom k q).comp π) := by
    rw [BialgHom.coe_comp]
    exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k
      (QuotientGroup.mk'_surjective _)).comp hπ
  obtain ⟨n, hn, g, hg⟩ := exists_groupLike_map_eq_single_pow _ hq
    (centralizerHopfIdeal_mapDomainBialgHom_mk'_closure_comp_eq_bot π) (q x)
  obtain ⟨y, hy, -⟩ :=
    (MonoidAlgebra.isGroupLikeElem_iff_eq_single _).mp (g.isGroupLikeElem_val.map π)
  refine ⟨n, hn, g, y, hy, QuotientGroup.eq.mp ?_⟩
  rw [BialgHom.comp_apply, hy, MonoidAlgebra.mapDomainBialgHom_single] at hg
  exact (map_pow q x n).trans (MonoidAlgebra.single_left_injective one_ne_zero hg).symm

end BialgHom
