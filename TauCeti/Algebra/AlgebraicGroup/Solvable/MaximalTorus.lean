/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.EssentialImage
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.SemidirectProduct
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SeparablyClosed
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Solvable.DiagonalizableConjugacy
import TauCeti.Algebra.AlgebraicGroup.Solvable.UnipotentRadical.Basic
import TauCeti.Algebra.AlgebraicGroup.Solvable.UnipotentRadical.Complement
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Torus.Complement

/-!
# Maximal tori of connected solvable groups

Let `G` be a smooth connected solvable affine group of finite type over an algebraically closed
field `k` of any characteristic, with unipotent radical `U = R_u(G)`. The quotient `G ⧸ U` is a
torus. This file proves the decomposition theorem of Milne, Theorem 16.33(d):

* the maximal tori of `G` are the closed subgroups that map isomorphically onto `G ⧸ U`, so such
  subgroups exist, as maximal tori do (`TauCeti.HopfIdeal.exists_isMaximalTorus`);
* `G = U ⋊ T` for every maximal torus `T`;
* every diagonalizable closed subgroup, which over `k` is the same as a closed subgroup of
  multiplicative type, is conjugate into `T` by a rational point of `U`;
* any two maximal tori are conjugate by a rational point of `U`.

Smoothness is assumed in the form `IsReduced G`, which is equivalent to it over the algebraically
closed field `k`. Solvability is solvability of the group of rational points.

A complement of `U` exists
(`TauCeti.Algebra.AlgebraicGroup.Solvable.UnipotentRadical.Complement`), and every diagonalizable
subgroup is conjugate into it by a rational point of `U`
(`TauCeti.FiniteTypeCommHopfAlgCat.exists_conjugate_le_of_isIso_of_isSolvable`). A complement is a
maximal torus, since a torus containing it also embeds into `G ⧸ U`. Conversely, a maximal torus is
contained in a conjugate of a complement, which is again a complement and a torus, and equals it by
maximality.

Coordinate rings reverse arrows: a closed subgroup `T` is cut out by a Hopf ideal `J` of the
coordinate algebra of `G`, a smaller subgroup has a larger ideal, and the homomorphism `T → G ⧸ U`
is represented by `coinvariantsι ≫ mkQuotient G.obj J`.

## Main declarations

In the `TauCeti.HopfIdeal` namespace:

* `isMaximalTorus_iff_isIso`: a closed subgroup is a maximal torus exactly when it maps
  isomorphically onto `G ⧸ U`.
* `IsMaximalTorus.isIso_productMapOfNormal_unipotentRadical`: `G = U ⋊ T`.
* `IsMaximalTorus.exists_conjugate_le` and
  `IsMaximalTorus.exists_conjugate_le_of_multiplicativeType`: diagonalizable subgroups, that is,
  subgroups of multiplicative type, are conjugate into `T` by a rational point of `U`.
* `IsMaximalTorus.exists_eq_conjugate`: maximal tori are conjugate by a rational point of `U`.
* `IsMaximalTorus.exists_sub_mem_forall_pointConjugationAlgHom_eq`: every function on `T` extends to
  a function on `G` invariant under conjugation by rational points.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33(d), p. 336.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G : FiniteTypeCommHopfAlgCat.{u, u} k} [IsReduced G] [ConnectedSpace (PrimeSpectrum G)]
  [Group.IsSolvable (WithConv (G →ₐ[k] k))] {J J' : HopfIdeal k G}

namespace HopfIdeal

open FiniteTypeCommHopfAlgCat

/-- A complement of the unipotent radical is a maximal torus. -/
private theorem isMaximalTorus_of_isIso
    [IsIso (CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G) ≫
      CommHopfAlgCat.mkQuotient G.obj J)] : IsMaximalTorus k G.obj J := by
  let ι := CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G)
  refine (isMaximalTorus_iff k G.obj J).mpr ⟨(torusCommHopfAlgProperty k).prop_of_iso
    (ObjectProperty.isoMk _ (asIso (ι ≫ CommHopfAlgCat.mkQuotient G.obj J)))
    (torus_coinvariants_unipotentRadical G), fun I hI hIJ x hx ↦ ?_⟩
  -- Every function on the larger torus `S` comes from the quotient `G ⧸ U`.
  obtain ⟨c, hc⟩ := coinvariantsι_unipotentRadical_comp_mkQuotient_surjective_of_groupLikeSpanned G
    ((torusCommHopfAlgProperty.split k _ hI).groupLikeSpanned k _)
    ((CommHopfAlgCat.mkQuotient G.obj I).hom x)
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at hc
  have hcx : x - ι.hom c ∈ I := (CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj I _).mp
    (by rw [map_sub, hc, sub_self])
  have hcJ : ι.hom c ∈ J := by
    simpa using J.toIdeal.sub_mem hx (hIJ hcx)
  have hc0 : c = 0 := (injective_iff_map_eq_zero _).mp
    (ConcreteCategory.bijective_of_isIso (ι ≫ CommHopfAlgCat.mkQuotient G.obj J)).1 c
    (by rw [_root_.CommHopfAlgCat.comp_apply]
        exact (CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj J _).mpr hcJ)
  simpa [hc0] using hcx

/-- **The maximal tori of a smooth connected solvable group are the complements of its unipotent
radical**, over an algebraically closed field: the closed subgroup `T` cut out by `J` is a maximal
torus exactly when the composite `T → G → G ⧸ R_u(G)` is an isomorphism. -/
theorem isMaximalTorus_iff_isIso :
    IsMaximalTorus k G.obj J ↔
      IsIso (CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G) ≫
        CommHopfAlgCat.mkQuotient G.obj J) := by
  refine ⟨fun hJ ↦ ?_, fun _ ↦ isMaximalTorus_of_isIso⟩
  obtain ⟨J₀, _⟩ := exists_isIso_coinvariantsι_unipotentRadical_comp_mkQuotient_of_isSolvable G
  obtain ⟨y, -, hy⟩ := exists_conjugate_le_of_isIso_of_isSolvable G (J := J₀)
    ((torusCommHopfAlgProperty.split k _ hJ.torus).groupLikeSpanned k _)
  have hy₀ : IsMaximalTorus k G.obj (J₀.conjugate y) := isMaximalTorus_of_isIso.conjugate y
  obtain rfl : J = J₀.conjugate y := le_antisymm
    (((isMaximalTorus_iff k G.obj J).mp hJ).2 _ hy₀.torus hy) hy
  exact CommHopfAlgCat.isIso_comp_mkQuotient_conjugate _ _ y

/-- **`G = U ⋊ T`** for a smooth connected solvable group `G` over an algebraically closed field,
its unipotent radical `U` and a maximal torus `T`, cut out by `J`: multiplication `U ⋊ T → G` is an
isomorphism of affine groups (Milne, Theorem 16.33(d)). -/
theorem IsMaximalTorus.isIso_productMapOfNormal_unipotentRadical (hJ : IsMaximalTorus k G.obj J) :
    IsIso (CommHopfAlgCat.productMapOfNormal G.obj (unipotentRadicalDefiningIdeal G) J
      (isNormal_unipotentRadicalDefiningIdeal G)) := by
  have : Algebra.Smooth k G :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k G.obj)
  have := isMaximalTorus_iff_isIso.mp hJ
  exact isIso_productMapOfNormal_unipotentRadical_of_isIso G J

/-- **Diagonalizable subgroups of a smooth connected solvable group are conjugate into a maximal
torus**, over an algebraically closed field: if `J` cuts out a maximal torus `T` and `J'` a
diagonalizable closed subgroup `T'`, there is a rational point `y` of the unipotent radical with
`T' ⊆ y T y⁻¹` (Milne, Theorem 16.33(d)). The subgroup `T'` may be nonreduced or disconnected. -/
theorem IsMaximalTorus.exists_conjugate_le (hJ : IsMaximalTorus k G.obj J)
    (hJ' : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G J')) :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
        (CommAlgCat.of k k), J.conjugate y ≤ J' :=
  have := isMaximalTorus_iff_isIso.mp hJ
  exists_conjugate_le_of_isIso_of_isSolvable G hJ'

/-- **Subgroups of multiplicative type of a smooth connected solvable group are conjugate into a
maximal torus**, over an algebraically closed field, by a rational point of the unipotent radical
(Milne, Theorem 16.33(d)). This is `IsMaximalTorus.exists_conjugate_le`, as a group of
multiplicative type over an algebraically closed field is diagonalizable. -/
theorem IsMaximalTorus.exists_conjugate_le_of_multiplicativeType
    (hJ : IsMaximalTorus k G.obj J)
    (hJ' : multiplicativeTypeCommHopfAlgProperty k (quotient G J')) :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
        (CommAlgCat.of k k), J.conjugate y ≤ J' :=
  hJ.exists_conjugate_le hJ'.groupLikeSpanned

/-- **Maximal tori of a smooth connected solvable group are conjugate**, over an algebraically
closed field, by a rational point of the unipotent radical (Milne, Theorem 16.33(d); Borel,
Theorem 10.6). -/
theorem IsMaximalTorus.exists_eq_conjugate (hJ : IsMaximalTorus k G.obj J)
    (hJ' : IsMaximalTorus k G.obj J') :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
        (CommAlgCat.of k k), J' = J.conjugate y := by
  have hJT := (isMaximalTorus_iff k G.obj J').mp hJ'
  obtain ⟨y, hy, hle⟩ := hJ.exists_conjugate_le
    ((torusCommHopfAlgProperty.split k _ hJT.1).groupLikeSpanned k _)
  have hJy : IsMaximalTorus k G.obj (J.conjugate y) := hJ.conjugate y
  exact ⟨y, hy, le_antisymm (hJT.2 _ hJy.torus hle) hle⟩

/-- **Functions on a maximal torus of a solvable group extend to conjugation-invariant functions.**
Let `J` cut out a maximal torus `T` of a reduced connected solvable affine group `G` over an
algebraically closed field. Every function on `G` agrees on `T` with a function that is invariant
under conjugation by the rational points of `G`, namely a function on the torus `G ⧸ R_u(G)`. -/
theorem IsMaximalTorus.exists_sub_mem_forall_pointConjugationAlgHom_eq
    (hJ : IsMaximalTorus k G.obj J) (y : G) :
    ∃ z : G, z - y ∈ J ∧
      ∀ m : WithConv (G →ₐ[k] k), HopfAlgebra.pointConjugationAlgHom m z = z := by
  have hU := isNormal_unipotentRadicalDefiningIdeal G
  obtain ⟨K, ι, _, hι⟩ : ∃ (K : _root_.CommHopfAlgCat.{u} k) (ι : K ⟶ G.obj),
      Coalgebra.IsCocomm k K ∧ Function.Surjective (ι ≫ CommHopfAlgCat.mkQuotient G.obj J).hom :=
    ⟨_, CommHopfAlgCat.coinvariantsι hU,
      torusCommHopfAlgProperty.isCocomm k _ (torus_coinvariants_unipotentRadical G),
      coinvariantsι_unipotentRadical_comp_mkQuotient_surjective_of_groupLikeSpanned G
        ((torusCommHopfAlgProperty.split k _ hJ.torus).groupLikeSpanned k _)⟩
  obtain ⟨c, hc⟩ := hι ((CommHopfAlgCat.mkQuotient G.obj J).hom y)
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at hc
  refine ⟨ι.hom c, (CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj J _).mp
    (by rw [map_sub, hc, sub_self]), fun m ↦ ?_⟩
  have h : ι.hom (HopfAlgebra.pointConjugationAlgHom (BialgHom.mapDomain ι.hom m) c) =
      HopfAlgebra.pointConjugationAlgHom m (ι.hom c) :=
    DFunLike.congr_fun (BialgHom.comp_pointConjugationAlgHom_mapDomain ι.hom m) c
  have h' : HopfAlgebra.pointConjugationAlgHom (BialgHom.mapDomain ι.hom m) c = c := by
    simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply, BialgHom.id_toAlgHom,
      AlgHom.id_comp, AlgHom.id_apply] using
      DFunLike.congr_fun (BialgHom.comp_pointConjugationAlgHom_mapDomain_of_isCocomm
        (.id k K) (BialgHom.mapDomain ι.hom m)) c
  rw [← h, h']

end HopfIdeal

end TauCeti
