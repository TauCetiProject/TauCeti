/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import TauCeti.Algebra.MonoidAlgebra.Frobenius
public import TauCeti.Algebra.MonoidAlgebra.NotReduced
public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Torsion in a character group

The group algebra of a group with torsion cannot be both reduced and connected over a field.
For torsion of order equal to the characteristic, the group algebra contains the familiar
nonzero nilpotent `g - 1`. For torsion of order prime to the characteristic, averaging over the
finite cyclic subgroup produces a nontrivial idempotent.

Consequently, if the group algebra of a commutative group is reduced and has connected prime
spectrum, then the group is torsion-free. This is the algebraic input that distinguishes tori
from general groups of multiplicative type.

Both hypotheses are needed. In exponential characteristic `p` the `p`-th power map of a monoid
algebra indexed by a `p`-torsion monoid is the `p`-th power of its counit, so every element differs
from a scalar by a `p`-nilpotent, and over a coefficient ring with connected prime spectrum the
monoid algebra again has connected prime spectrum, however much `p`-torsion the monoid carries.
The coordinate Hopf algebra of `μ_p` in characteristic `p` is the standard instance: connected,
not reduced, and with a character of order `p`.

## Main declarations

* `TauCeti.groupAlgebraSubgroupAverage`: the normalized sum of a finite subgroup.
* `TauCeti.isIdempotentElem_groupAlgebraSubgroupAverage`: the subgroup average is idempotent.
* `TauCeti.isMulTorsionFree_of_isReduced_monoidAlgebra_of_connectedSpace`: reducedness and
  connectedness of a group algebra force its indexing group to be torsion-free.
* `TauCeti.pow_expChar_monoidAlgebra_eq_algebraMap`: in exponential characteristic `p`, the
  `p`-th power map of a `p`-torsion monoid algebra is the `p`-th power of its counit.
* `TauCeti.connectedSpace_primeSpectrum_monoidAlgebra_of_pow_eq_one`: over a coefficient ring with
  connected prime spectrum, a `p`-torsion monoid algebra in exponential characteristic `p` again
  has connected prime spectrum.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

variable {G : Type*} [Group G]

variable (k : Type*) [Field k]

/-- The normalized sum of a finite subgroup: the character sum of the trivial character,
scaled by the inverse of the subgroup order. -/
noncomputable def groupAlgebraSubgroupAverage (P : Subgroup G) [Fintype P] : k[G] :=
  (Fintype.card P : k)⁻¹ • subgroupCharSum (1 : G →* k) P

/-- The subgroup average is the subgroup norm divided by the subgroup order. -/
theorem groupAlgebraSubgroupAverage_def (P : Subgroup G) [Fintype P] :
    groupAlgebraSubgroupAverage k P = (Fintype.card P : k)⁻¹ • subgroupCharSum (1 : G →* k) P :=
  (rfl)

/-- Left multiplication by a member of a finite subgroup fixes its normalized subgroup
average. -/
@[simp]
theorem single_mul_groupAlgebraSubgroupAverage (P : Subgroup G) [Fintype P] (x : P) :
    MonoidAlgebra.single (x : G) (1 : k) * groupAlgebraSubgroupAverage k P =
      groupAlgebraSubgroupAverage k P := by
  rw [groupAlgebraSubgroupAverage, mul_smul_comm, single_mul_subgroupCharSum]
  simp

/-- The normalized sum of a finite subgroup is idempotent. When its cardinality vanishes in the
base field the average is `0`, since `0⁻¹ = 0`. -/
theorem isIdempotentElem_groupAlgebraSubgroupAverage (P : Subgroup G) [Fintype P] :
    IsIdempotentElem (groupAlgebraSubgroupAverage k P) := by
  simpa only [groupAlgebraSubgroupAverage, Nat.card_eq_fintype_card] using
    isIdempotentElem_inv_natCard_smul_subgroupCharSum (1 : G →* k) P

/-- A finite subgroup average is nonzero when the subgroup cardinality is nonzero in the base
field. -/
theorem groupAlgebraSubgroupAverage_ne_zero (P : Subgroup G) [Fintype P]
    (hP : (Fintype.card P : k) ≠ 0) :
    groupAlgebraSubgroupAverage k P ≠ 0 := by
  intro hzero
  have h := congrArg (Coalgebra.counit (R := k)) hzero
  simp [groupAlgebraSubgroupAverage, subgroupCharSum_def, hP] at h

/-- The average over a nontrivial finite subgroup is not one. -/
theorem groupAlgebraSubgroupAverage_ne_one (P : Subgroup G) [Fintype P]
    (x : P) (hx : (x : G) ≠ 1) :
    groupAlgebraSubgroupAverage k P ≠ 1 := by
  intro hone
  have hinvariant := single_mul_groupAlgebraSubgroupAverage k P x
  rw [hone, mul_one, MonoidAlgebra.one_def] at hinvariant
  exact hx (MonoidAlgebra.single_left_injective one_ne_zero hinvariant)

/-- If a group algebra over a field is reduced and has connected prime spectrum, then the
indexing commutative group is torsion-free. -/
theorem isMulTorsionFree_of_isReduced_monoidAlgebra_of_connectedSpace
    (k : Type*) [Field k] (G : Type*) [CommGroup G]
    [IsReduced (MonoidAlgebra k G)] [ConnectedSpace (PrimeSpectrum (MonoidAlgebra k G))] :
    IsMulTorsionFree G := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  intro g hg hfinite
  have horder : orderOf g ≠ 0 := orderOf_ne_zero_iff.mpr hfinite
  have horder_one : orderOf g ≠ 1 := by
    exact fun h ↦ hg (orderOf_eq_one_iff.mp h)
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd horder_one
  let y := g ^ (orderOf g / p)
  have hy_order : orderOf y = p := orderOf_pow_orderOf_div horder hp_dvd
  have hy_ne_one : y ≠ 1 := by
    rw [ne_eq, ← orderOf_eq_one_iff, hy_order]
    exact hp.ne_one
  have hy_pow : y ^ p = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hy_order]
  by_cases hchar : (p : k) = 0
  · have _ : Fact p.Prime := ⟨hp⟩
    have _ : CharP k p := (CharP.charP_iff_prime_eq_zero hp).mpr hchar
    exact not_isReduced_monoidAlgebra (R := k) (G := G) p (n := 1) hy_ne_one
      (by rw [pow_one]; exact hy_pow) inferInstance
  · let P := Subgroup.zpowers y
    have hyfinite : IsOfFinOrder y := orderOf_ne_zero_iff.mp (hy_order ▸ hp.ne_zero)
    let _ : Fintype P := Fintype.ofEquiv (Fin (orderOf y)) (finEquivZPowers hyfinite)
    have hcard : Fintype.card P = p := by
      have hcard' : Fintype.card P = orderOf y := by
        simpa using (Fintype.card_congr (finEquivZPowers hyfinite)).symm
      exact hcard'.trans hy_order
    have havg := isIdempotentElem_groupAlgebraSubgroupAverage k P
    rcases havg.eq_zero_or_eq_one_of_preconnectedSpace with hzero | hone
    · exact groupAlgebraSubgroupAverage_ne_zero k P
        (by simpa only [hcard] using hchar) hzero
    · exact groupAlgebraSubgroupAverage_ne_one k P ⟨y, Subgroup.mem_zpowers y⟩ hy_ne_one hone

/-! ### Connectedness of a `p`-torsion group algebra in characteristic `p`

The two hypotheses of `isMulTorsionFree_of_isReduced_monoidAlgebra_of_connectedSpace` are
independent. Connectedness alone does not suffice: over a field of characteristic `p`, the group
algebra of a group killed by `p` is connected, while `not_isReduced_monoidAlgebra` shows it is not
reduced as soon as the group is nontrivial. The coordinate Hopf algebra of `μ_p` is the standard
instance. -/

section ExpChar

section Power

variable (k : Type*) [CommSemiring k] {M : Type*} [CommMonoid M] (p : ℕ) [ExpChar k p]

/-- In a monoid algebra over a commutative semiring of exponential characteristic `p`, indexed by a
commutative monoid killed by `p`, the `p`-th power map is the `p`-th power of the counit. -/
@[simp]
theorem pow_expChar_monoidAlgebra_eq_algebraMap (hM : ∀ m : M, m ^ p = 1) (x : k[M]) :
    x ^ p = algebraMap k k[M] (Coalgebra.counit (R := k) x ^ p) := by
  -- The `p`-th power map of `M` is trivial, and pushing forward along the trivial map is the
  -- counit followed by the inclusion of scalars.
  have hpow : (powMonoidHom p : M →* M) = 1 := MonoidHom.ext hM
  have hcounit : MonoidAlgebra.mapDomainRingHom k (1 : M →* M) =
      (algebraMap k k[M]).comp (Bialgebra.counitAlgHom k k[M]) :=
    MonoidAlgebra.ringHom_ext (by simp [MonoidAlgebra.coe_algebraMap])
      (by simp [MonoidAlgebra.coe_algebraMap])
  rw [← MonoidAlgebra.mapRingHom_frobenius_mapDomainRingHom_powMonoidHom p x, hpow, hcounit]
  simp [MonoidAlgebra.coe_algebraMap, frobenius_def]

end Power

section Connected

variable (k : Type*) [CommRing k] [ConnectedSpace (PrimeSpectrum k)]
  {M : Type*} [CommMonoid M] (p : ℕ) [ExpChar k p]

/-- Over a connected commutative ring of exponential characteristic `p`, the monoid algebra of a
commutative monoid killed by `p` has connected prime spectrum: every element differs from its
counit by a `p`-nilpotent element, so the only idempotents are the two trivial ones. -/
theorem connectedSpace_primeSpectrum_monoidAlgebra_of_pow_eq_one (hM : ∀ m : M, m ^ p = 1) :
    ConnectedSpace (PrimeSpectrum k[M]) := by
  let : Nontrivial k := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  -- Every element differs from the image of its counit by an element killed by the `p`-th power.
  have hnil : ∀ x : k[M], (x - algebraMap k k[M] (Coalgebra.counit (R := k) x)) ^ p = 0 := by
    intro x
    rw [sub_pow_expChar, ← map_pow (algebraMap k k[M]),
      pow_expChar_monoidAlgebra_eq_algebraMap k p hM x, sub_self]
  rw [connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one]
  intro e he
  have hcounit : IsIdempotentElem (Coalgebra.counit (R := k) e) :=
    he.map (Bialgebra.counitAlgHom k k[M])
  rcases hcounit.eq_zero_or_eq_one_of_preconnectedSpace with hc | hc
  · exact Or.inl (he.eq_zero_of_isNilpotent ⟨p, by simpa [hc] using hnil e⟩)
  · refine Or.inr (sub_eq_zero.mp (he.one_sub.eq_zero_of_isNilpotent ⟨p, ?_⟩)).symm
    have h := hnil e
    rw [hc, map_one] at h
    rw [← neg_sub e 1, neg_pow, h, mul_zero]

end Connected

end ExpChar

end TauCeti
