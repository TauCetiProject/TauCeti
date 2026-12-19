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
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.SemidirectProduct
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Solvable.UnipotentRadical.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Diagonalizable.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Splitting
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Torus.Complement

/-!
# Maximal tori of connected solvable groups

Let `G` be a connected solvable affine group of finite type over an algebraically closed field `k`
of characteristic zero, with unipotent radical `U = R_u(G)`. The quotient `G ⧸ U` is a torus. This
file proves the decomposition theorem of Milne, Theorem 16.33(d), in characteristic zero only (see
the section on characteristic zero below):

* the maximal tori of `G` are the closed subgroups that map isomorphically onto `G ⧸ U`, so such
  subgroups exist, as maximal tori do (`TauCeti.HopfIdeal.exists_isMaximalTorus`);
* `G = U ⋊ T` for every maximal torus `T`;
* every diagonalizable closed subgroup, which over `k` is the same as a closed subgroup of
  multiplicative type, is conjugate into `T` by a rational point of `U`;
* any two maximal tori are conjugate by a rational point of `U`.

By Cartier's theorem `G` is smooth, so smoothness is not assumed. Solvability is solvability of the
group of rational points.

A complement of `U` exists as the torus `G ⧸ U` is linearly reductive
(`TauCeti.FiniteTypeCommHopfAlgCat.exists_isIso_coinvariantsι_unipotentRadical_comp_mkQuotient`),
and every diagonalizable subgroup is conjugate into it by a rational point of `U`
(`TauCeti.FiniteTypeCommHopfAlgCat.exists_conjugate_le_of_isIso`). A complement is a maximal torus,
since a torus containing it also embeds into `G ⧸ U`. Conversely, a maximal torus is contained in a
conjugate of a complement, which is again a complement and a torus, and equals it by maximality.

Coordinate rings reverse arrows: a closed subgroup `T` is cut out by a Hopf ideal `J` of the
coordinate algebra of `G`, a smaller subgroup has a larger ideal, and the homomorphism `T → G ⧸ U`
is represented by `coinvariantsι ≫ mkQuotient G.obj J`.

## Characteristic zero

Milne, Theorem 16.33(d), and Borel, Theorem 10.6, prove these results for every smooth connected
solvable group over an algebraically closed field, in every characteristic. Here they are proved
in characteristic zero only. The restriction comes from the two inputs named above, which assume
`CharZero k`: the existence of a complement
(`TauCeti.FiniteTypeCommHopfAlgCat.exists_isIso_coinvariantsι_unipotentRadical_comp_mkQuotient`)
and the conjugacy into it (`TauCeti.FiniteTypeCommHopfAlgCat.exists_conjugate_le_of_isIso`). Both
are proved by induction along the reduced connected centre `N` of `U`, using that `N` is the
vector group on the primitive elements of its coordinate ring
(`TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalCenterVectorGroupEquiv`) and that conjugation
acts on it linearly, as a natural action on a vector group over a `ℚ`-algebra does
(`TauCeti.AdditiveGroup.linearAutOfNaturality`). Neither argument works in characteristic `p`: for
`G = 𝔾ₐ` the primitive elements `x ^ p ^ n` of `k[x]` are linearly independent, so the symmetric
algebra on them is not of finite type, and the Frobenius `a ↦ a ^ p` is a natural additive
endomorphism of `𝔾ₐ` that is not linear. The other uses of characteristic zero in this file, that
`G` is reduced and smooth and that tori are reduced, hold for every reduced `G` over the
algebraically closed field `k`, so the proofs here would go through with `IsReduced G` in place of
`CharZero k` once these two inputs are available in that generality.

## Main declarations

In the `TauCeti.HopfIdeal` namespace:

* `isMaximalTorus_iff_isIso`: a closed subgroup is a maximal torus exactly when it maps
  isomorphically onto `G ⧸ U`.
* `IsMaximalTorus.isIso_productMapOfNormal_unipotentRadical`: `G = U ⋊ T`.
* `IsMaximalTorus.exists_conjugate_le`: diagonalizable subgroups are conjugate into `T` by a
  rational point of `U`.
* `IsMaximalTorus.exists_eq_conjugate`: maximal tori are conjugate by a rational point of `U`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33(d), p. 336.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {G : FiniteTypeCommHopfAlgCat.{u, u} k} [ConnectedSpace (PrimeSpectrum G)]
  [Group.IsSolvable (WithConv (G →ₐ[k] k))] {J J' : HopfIdeal k G}

namespace HopfIdeal

open FiniteTypeCommHopfAlgCat

/-- A complement of the unipotent radical is a maximal torus. -/
private theorem isMaximalTorus_of_isIso
    [IsIso (CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G) ≫
      CommHopfAlgCat.mkQuotient G.obj J)] : IsMaximalTorus k G.obj J := by
  have := HopfAlgebra.isReduced_of_charZero k G
  let ι := CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G)
  refine (isMaximalTorus_iff k G.obj J).mpr ⟨(torusCommHopfAlgProperty k).prop_of_iso
    (ObjectProperty.isoMk _ (asIso (ι ≫ CommHopfAlgCat.mkQuotient G.obj J)))
    (torus_coinvariants_unipotentRadical G), fun I hI hIJ x hx ↦ ?_⟩
  have : IsReduced (quotient G I) := HopfAlgebra.isReduced_of_charZero k _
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

/-- **The maximal tori of a connected solvable group are the complements of its unipotent radical**,
over an algebraically closed field of characteristic zero: the closed subgroup `T` cut out by `J` is
a maximal torus exactly when the composite `T → G → G ⧸ R_u(G)` is an isomorphism.

The sources prove this for smooth `G` in every characteristic (module docstring). Here
characteristic zero enters only the forward direction, through
`FiniteTypeCommHopfAlgCat.exists_isIso_coinvariantsι_unipotentRadical_comp_mkQuotient` and
`FiniteTypeCommHopfAlgCat.exists_conjugate_le_of_isIso`. The converse, that a complement is a
maximal torus, needs in place of characteristic zero only that `G` is reduced. -/
theorem isMaximalTorus_iff_isIso :
    IsMaximalTorus k G.obj J ↔
      IsIso (CommHopfAlgCat.coinvariantsι (isNormal_unipotentRadicalDefiningIdeal G) ≫
        CommHopfAlgCat.mkQuotient G.obj J) := by
  refine ⟨fun hJ ↦ ?_, fun _ ↦ isMaximalTorus_of_isIso⟩
  have := HopfAlgebra.isReduced_of_charZero k G
  obtain ⟨J₀, _⟩ := exists_isIso_coinvariantsι_unipotentRadical_comp_mkQuotient G
    ((torus_coinvariants_unipotentRadical G).linearlyReductive)
  have hJT := ((isMaximalTorus_iff k G.obj J).mp hJ).1
  obtain ⟨y, -, hy⟩ := exists_conjugate_le_of_isIso G (J := J₀)
    ((torusCommHopfAlgProperty.split k _ hJT).groupLikeSpanned k _)
  have hy₀ : IsMaximalTorus k G.obj (J₀.conjugate y) := isMaximalTorus_of_isIso.conjugate y
  obtain rfl : J = J₀.conjugate y := le_antisymm
    (((isMaximalTorus_iff k G.obj J).mp hJ).2 _ ((isMaximalTorus_iff k G.obj _).mp hy₀).1 hy) hy
  exact CommHopfAlgCat.isIso_comp_mkQuotient_conjugate _ _ y

/-- **`G = U ⋊ T`** for a connected solvable group `G` over an algebraically closed field of
characteristic zero, its unipotent radical `U` and a maximal torus `T`, cut out by `J`:
multiplication `U ⋊ T → G` is an isomorphism of affine groups (Milne, Theorem 16.33(d)).

Milne proves this for smooth `G` in every characteristic. Here characteristic zero is needed by
`isMaximalTorus_iff_isIso`, which shows that `T` is a complement of `U`; given a complement, the
decomposition needs only that `G` is geometrically reduced
(`FiniteTypeCommHopfAlgCat.isIso_productMapOfNormal_unipotentRadical_of_isIso`). -/
theorem IsMaximalTorus.isIso_productMapOfNormal_unipotentRadical (hJ : IsMaximalTorus k G.obj J) :
    IsIso (CommHopfAlgCat.productMapOfNormal G.obj (unipotentRadicalDefiningIdeal G) J
      (isNormal_unipotentRadicalDefiningIdeal G)) := by
  have : Algebra.Smooth k G :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k G.obj)
  have := isMaximalTorus_iff_isIso.mp hJ
  exact isIso_productMapOfNormal_unipotentRadical_of_isIso G J

/-- **Diagonalizable subgroups of a connected solvable group are conjugate into a maximal torus**,
over an algebraically closed field of characteristic zero: if `J` cuts out a maximal torus `T` and
`J'` a diagonalizable closed subgroup `T'`, there is a rational point `y` of the unipotent radical
with `T' ⊆ y T y⁻¹` (Milne, Theorem 16.33(d)).

Milne proves this for smooth `G` in every characteristic. Here characteristic zero is needed by
`FiniteTypeCommHopfAlgCat.exists_conjugate_le_of_isIso` and by `isMaximalTorus_iff_isIso` (module
docstring). -/
theorem IsMaximalTorus.exists_conjugate_le (hJ : IsMaximalTorus k G.obj J)
    (hJ' : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G J')) :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
        (CommAlgCat.of k k), J.conjugate y ≤ J' :=
  have := isMaximalTorus_iff_isIso.mp hJ
  exists_conjugate_le_of_isIso G hJ'

/-- **Maximal tori of a connected solvable group are conjugate**, over an algebraically closed field
of characteristic zero, by a rational point of the unipotent radical (Milne, Theorem 16.33(d)).

Milne and Borel, Theorem 10.6, prove this for smooth `G` in every characteristic. Here
characteristic zero is needed by `IsMaximalTorus.exists_conjugate_le`, through
`FiniteTypeCommHopfAlgCat.exists_conjugate_le_of_isIso` and `isMaximalTorus_iff_isIso` (module
docstring). -/
theorem IsMaximalTorus.exists_eq_conjugate (hJ : IsMaximalTorus k G.obj J)
    (hJ' : IsMaximalTorus k G.obj J') :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
        (CommAlgCat.of k k), J' = J.conjugate y := by
  have hJT := (isMaximalTorus_iff k G.obj J').mp hJ'
  obtain ⟨y, hy, hle⟩ := hJ.exists_conjugate_le
    ((torusCommHopfAlgProperty.split k _ hJT.1).groupLikeSpanned k _)
  have hJy : IsMaximalTorus k G.obj (J.conjugate y) := hJ.conjugate y
  exact ⟨y, hy, le_antisymm (hJT.2 _ ((isMaximalTorus_iff k G.obj _).mp hJy).1 hle) hle⟩

end HopfIdeal

end TauCeti
