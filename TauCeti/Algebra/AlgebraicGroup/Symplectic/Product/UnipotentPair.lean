/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Product.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.UnipotentPair
import TauCeti.Algebra.AlgebraicGroup.Symplectic.JointSurjectivity
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Smooth.Product
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Dominant

/-!
# Closed subgroups of a power of a symplectic group

Over a field `k` of characteristic zero, let `G` be a closed subgroup of the `N`-th power of the
standard symplectic group. Suppose that every projection of `G` to a factor is surjective on
geometric points, and that for every pair of distinct factors `G` has a point, over some field
extension of `k`, whose two components are unipotent with fixed spaces of different dimensions.
Then `G` is the whole product. This is the criterion by which Lawrence and Venkatesh prove Zariski
density of monodromy in a product of symplectic groups.

For each pair of factors, the unbalanced unipotent pair excludes the graph of a Lie algebra
automorphism, so the two differentials are jointly surjective. Since the symplectic groups are
perfect, pairwise surjectivity of the differentials lifts every tuple of geometric points.

## Main declarations

* `TauCeti.Symplectic.Product.eq_bot_of_pairwise_unbalanced_unipotent_pair`: the defining Hopf
  ideal of such a closed subgroup is zero.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, Invent. Math.
  221 (2020), §2.7, Lemma 2.12.
-/

public section

open Function WithConv Matrix.GeneralLinearGroup Module

namespace TauCeti.Symplectic.Product

universe u v w

/-- **Closed subgroups of a power of a symplectic group** (Lawrence–Venkatesh, Lemma 2.12). Over
a field `k` of characteristic zero, let a closed subgroup of the `ι`-indexed power of the standard
symplectic group project onto each factor on points over an algebraically closed extension `L`.
If for each pair of distinct factors it has a point over a field extension `F` of `k` whose two
components are unipotent with fixed spaces of different dimensions, then its defining Hopf ideal
is zero, that is, the subgroup is the whole product. Rational points are the case `F = k`. -/
theorem eq_bot_of_pairwise_unbalanced_unipotent_pair
    {k : Type u} [Field k] [CharZero k] {ι : Type*} [Finite ι] {m : ℕ}
    (I : HopfIdeal k (coordinateHopfAlgebra k fun _ : ι ↦ m))
    (L : Type v) [Field L] [Algebra k L] [IsAlgClosed L]
    (hsurj : ∀ i, (matrixSubgroup k (fun _ ↦ m) I L).map (Pi.evalMonoidHom _ i) = ⊤)
    (F : Type w) [Field F] [Algebra k F]
    (hpair : Pairwise fun i j ↦ ∃ g ∈ matrixSubgroup k (fun _ : ι ↦ m) I F,
      (toLin (g i).val).IsUnipotent ∧ (toLin (g j).val).IsUnipotent ∧
      finrank F (toLin (g i).val).toLinearEquiv.toLinearMap.fixedSubmodule ≠
        finrank F (toLin (g j).val).toLinearEquiv.toLinearMap.fixedSubmodule) :
    I = ⊥ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let H := coordinateHopfAlgebra k fun _ : ι ↦ m
  let q := (CommHopfAlgCat.mkQuotient H I).hom
  let f (i : ι) : Symplectic.coordinateHopfAlgebra k m →ₐc[k] CommHopfAlgCat.quotient H I :=
    q.comp (coordinateInclusion k (fun _ ↦ m) i).hom
  -- Each projection is surjective on geometric points, hence on tangent spaces.
  have hf (i : ι) : Surjective (BialgHom.mapDomain (A := L) (f i)) := by
    intro y
    have hy := Subgroup.mem_top (Symplectic.pointsMulEquiv k m (A := L) y)
    rw [← hsurj i, map_eval_matrixSubgroup] at hy
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Subgroup.mem_map.mp hy
    exact ⟨x, (Symplectic.pointsMulEquiv k m).injective hx⟩
  have hd (i : ι) : Surjective (derivationCompLieHom (B := F) (f i)) :=
    _root_.CommHopfAlgCat.Hom.derivationCompLieHom_surjective_of_surjective_geometricPoints
      (_root_.CommHopfAlgCat.ofHom (f i)) (L := L) (hf i) F
  -- An unbalanced unipotent pair makes each pair of differentials jointly surjective.
  have hpair' : Pairwise fun i j ↦ Surjective
      ((derivationCompLieHom (B := F) (f i)).prod (derivationCompLieHom (B := F) (f j))) := by
    intro i j hij
    obtain ⟨g, hg, hgi, hgj, hne⟩ := hpair hij
    rw [matrixSubgroup_def] at hg
    obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.mp hg
    obtain ⟨x, rfl⟩ := (CommHopfAlgCat.range_mapDomain_mkQuotient H I).ge hp
    have hx (l : ι) : Symplectic.pointsMulEquiv k m (A := F) (toConv (x.ofConv.comp (f l))) =
        pointsMulEquiv k (fun _ ↦ m) F (BialgHom.mapDomain q x) l := by
      rw [pointsMulEquiv_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
        BialgHom.mapDomain_apply]
    exact BialgHom.derivationCompLieHom_prod_surjective_of_unbalanced_unipotent_pair
      (f i) (f j) (hd i) (hd j) x.ofConv (hx i) (hx j) hgi hgj hne
  -- Hence the closed subgroup has all geometric points of the reduced ambient product.
  have hall := surjective_pi_mapDomain_of_pairwise_differential f hf hpair'
  have : Algebra.Smooth k H := FiniteTypeCommHopfAlgCat.smooth_iteratedTensorProduct k
    (fun _ ↦ FiniteTypeCommHopfAlgCat.of k (Symplectic.coordinateHopfAlgebra k m)) fun _ ↦
      (inferInstance : Algebra.Smooth k (Symplectic.coordinateHopfAlgebra k m))
  have : IsReduced H := isReduced_of_smooth k H
  refine HopfIdeal.eq_bot_of_quotientPointsSubgroup_eq_top (K := L) (eq_top_iff.mpr ?_)
  intro p _
  obtain ⟨x, hx⟩ := hall fun i ↦ BialgHom.mapDomain (coordinateInclusion k (fun _ ↦ m) i).hom p
  rw [← SetLike.mem_coe, ← CommHopfAlgCat.range_mapDomain_mkQuotient]
  refine ⟨x, (pointsMulEquiv k (fun _ ↦ m) L).injective (funext fun i ↦ ?_)⟩
  rw [pointsMulEquiv_apply, pointsMulEquiv_apply, ← congrFun hx i, MonoidHom.pi_apply,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

end TauCeti.Symplectic.Product
