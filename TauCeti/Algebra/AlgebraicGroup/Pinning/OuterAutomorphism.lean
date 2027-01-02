/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import TauCeti.Algebra.AlgebraicGroup.Center.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Automorphism
import TauCeti.Algebra.AlgebraicGroup.Pinning.CenterQuotient
import TauCeti.Algebra.AlgebraicGroup.Pinning.Conjugacy
import TauCeti.GroupTheory.Complement.Basic

/-!
# Pinned automorphisms and outer automorphisms

Let `G = Spec H` be a reductive group over a field `k` of characteristic zero, with a pinning `P`
(`TauCeti.Pinning`). This file proves that the automorphism group of `G` is the semidirect product
of the normal subgroup given by the rational points of the adjoint group `G/Z(G)` and the group of
pinned automorphisms of `P`:

`Aut G = (G/Z(G))(k) ⋊ Aut(G, P)`.

So every class of automorphisms modulo `(G/Z(G))(k)` has exactly one pinned representative, and a
pinning splits the projection of `Aut G` onto the group of these classes. The statements come from
the action of `Aut G` on the pinnings of `G`, up to reindexing, on which the adjoint group acts
simply transitively (`TauCeti.Pinning.existsUnique_comapOfIso_centerQuotientAut_eq_reindex`).

Over an algebraically closed field the first factor is the group `Inn G` of the inner automorphisms
of rational points of `G`. Over other fields `Inn G` can be too small: conjugation by `diag(2, 1)`
is an automorphism of `SL₂` over `ℚ` which is not the product of conjugation by a point of `SL₂(ℚ)`
and a pinned automorphism. It comes from a rational point of the adjoint group `PGL₂`.

Automorphisms are taken on the coordinate Hopf algebra `H`, as in `TauCeti.Pinning.pinnedAut`. The
automorphisms given by the adjoint group are the range of
`CommHopfAlgCat.centerQuotientAut`, and the inner automorphisms of rational points are the
range of `CommHopfAlgCat.innerAut`.

## Main declarations

* `TauCeti.Pinning.disjoint_range_innerAut_pinnedAut`: over a domain of characteristic zero, a
  pinned automorphism that is inner is trivial.
* `TauCeti.Pinning.isComplement'_range_centerQuotientAut_pinnedAut`: the pinned automorphisms are a
  complement of the automorphisms given by the adjoint group. The isomorphism with the semidirect
  product is `SemidirectProduct.mulEquivSubgroup`. Over an algebraically closed field,
  `TauCeti.Pinning.isComplement'_range_innerAut_pinnedAut` is the same statement for the inner
  automorphisms.
* `TauCeti.Pinning.outerAutEquivPinnedAut`: the group of outer automorphisms is isomorphic to the
  group of pinned automorphisms.
* `TauCeti.Pinning.toPinnedAut`: the projection of the automorphisms onto the pinned automorphisms,
  with kernel the automorphisms given by the adjoint group. Over an algebraically closed field, two
  automorphisms differ by an inner automorphism exactly when their projections are equal
  (`TauCeti.Pinning.mul_inv_mem_range_innerAut_iff`).

## References

* B. Conrad, *Reductive Group Schemes* (2014), Proposition 7.1.6 and Theorem 7.1.9.
* T. A. Springer, *Reductive groups*, in *Automorphic Forms, Representations and L-functions*
  (1979), Corollary 2.14.
* J. S. Milne, *Algebraic Groups* (2017), Remark 23.26.
-/

public section

open CategoryTheory

namespace TauCeti.Pinning

universe u

/-- Over a domain of characteristic zero, the only pinned automorphism of a pinned group that is
the inner automorphism of a rational point is the identity. -/
theorem disjoint_range_innerAut_pinnedAut {R : Type u} [CommRing R] [IsDomain R] [CharZero R]
    {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ}
    (P : Pinning R H r) : Disjoint H.innerAut.range P.pinnedAut := by
  rw [Subgroup.disjoint_def]
  rintro _ ⟨g, rfl⟩ hg
  obtain ⟨φ, hφ⟩ := P.mem_pinnedAut_iff.mp hg
  rw [CommHopfAlgCat.innerAut_asIso, comapOfIso_innerConjugationIso_eq_reindex_iff,
    ← CommHopfAlgCat.innerConjugationIso_eq_refl_iff, ← CommHopfAlgCat.innerAut_asIso,
    ← Aut.one_asIso] at hφ
  exact Aut.ext hφ.1

section Field

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.Smooth k H] {r : ℕ} (P : Pinning k H r)

/-- Over a field of characteristic zero, the only pinned automorphism which comes from a rational
point of the adjoint group is the identity. -/
theorem disjoint_range_centerQuotientAut_pinnedAut :
    Disjoint H.centerQuotientAut.range P.pinnedAut := by
  rw [Subgroup.disjoint_def]
  rintro _ ⟨x, rfl⟩ hx
  obtain ⟨φ, hφ⟩ := P.mem_pinnedAut_iff.mp hx
  rw [(P.comapOfIso_centerQuotientAut_eq_reindex_iff.mp hφ).1, map_one]

/-- **The automorphism group of a split reductive group is the semidirect product of the rational
points of the adjoint group and the pinned automorphisms.** Over a field `k` of characteristic zero,
every automorphism of `G` is in a unique way the product of an automorphism given by a rational
point of `G/Z(G)` and a pinned one. The first factor is normal
(`TauCeti.CommHopfAlgCat.normal_range_centerQuotientAut`) and isomorphic to
`(G/Z(G))(k)` (`CommHopfAlgCat.centerQuotientAut_injective`). -/
theorem isComplement'_range_centerQuotientAut_pinnedAut :
    H.centerQuotientAut.range.IsComplement' P.pinnedAut := by
  refine (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    P.disjoint_range_centerQuotientAut_pinnedAut.symm (Set.eq_univ_of_forall fun σ ↦ ?_)).symm
  obtain ⟨x, φ, h⟩ := exists_comapOfIso_centerQuotientAut_eq_reindex (P.comapOfIso σ.asIso) P
  refine Set.mem_mul.mpr ⟨σ * H.centerQuotientAut x,
    P.mem_pinnedAut_iff.mpr ⟨φ, ?_⟩, H.centerQuotientAut x⁻¹,
    ⟨x⁻¹, rfl⟩, by rw [map_inv, mul_inv_cancel_right]⟩
  rw [← h, comapOfIso_comapOfIso]
  exact congrArg P.comapOfIso (Aut.mul_asIso ..)

/-- **The automorphism group of a reductive group over an algebraically closed field is the
semidirect product of the inner and the pinned automorphisms.** In characteristic zero, every
automorphism is in a unique way the product of an inner and a pinned one. The group of inner
automorphisms is normal (`TauCeti.CommHopfAlgCat.normal_range_innerAut`). -/
theorem isComplement'_range_innerAut_pinnedAut [IsAlgClosed k] :
    H.innerAut.range.IsComplement' P.pinnedAut :=
  H.range_centerQuotientAut_eq ▸
    P.isComplement'_range_centerQuotientAut_pinnedAut

/-- **A pinning identifies the outer automorphisms with the pinned automorphisms.** Here the outer
automorphisms are the classes modulo the rational points of the adjoint group `G/Z(G)`. Over an
algebraically closed field these are the inner automorphisms of rational points of `G`
(`CommHopfAlgCat.range_centerQuotientAut_eq`). The isomorphism sends the class of
an automorphism to the unique pinned automorphism in this class, see
`TauCeti.Pinning.outerAutEquivPinnedAut_symm_apply`. -/
noncomputable def outerAutEquivPinnedAut :
    Aut H ⧸ H.centerQuotientAut.range ≃* P.pinnedAut :=
  P.isComplement'_range_centerQuotientAut_pinnedAut.symm.QuotientMulEquiv

/-- The outer automorphism of a pinned automorphism is its class. -/
@[simp]
theorem outerAutEquivPinnedAut_symm_apply (σ : P.pinnedAut) :
    P.outerAutEquivPinnedAut.symm σ = QuotientGroup.mk (σ : Aut H) := by
  -- `Subgroup.IsComplement'.QuotientMulEquiv_symm_apply` gives a value of
  -- `Subgroup.IsComplement.leftQuotientEquiv.symm`, not the class, so evaluate the inverse.
  rw [MulEquiv.symm_apply_eq, outerAutEquivPinnedAut, Subgroup.IsComplement'.quotientMulEquiv_mk,
    Subgroup.IsComplement.equiv_fst_eq_self_of_mem_of_one_mem _ (one_mem _) σ.property,
    Subtype.coe_eta]

/-- The pinned automorphism of the class of a pinned automorphism is that automorphism. -/
@[simp]
theorem outerAutEquivPinnedAut_mk_coe (σ : P.pinnedAut) :
    P.outerAutEquivPinnedAut (QuotientGroup.mk (σ : Aut H)) = σ := by
  rw [← outerAutEquivPinnedAut_symm_apply, MulEquiv.apply_symm_apply]

/-- The class of the pinned automorphism of an outer automorphism `x` is `x`. -/
@[simp]
theorem mk_outerAutEquivPinnedAut (x : Aut H ⧸ H.centerQuotientAut.range) :
    (QuotientGroup.mk (P.outerAutEquivPinnedAut x : Aut H) :
      Aut H ⧸ H.centerQuotientAut.range) = x := by
  rw [← outerAutEquivPinnedAut_symm_apply, MulEquiv.symm_apply_apply]

/-- A pinned automorphism represents the class of `σ` exactly when it differs from `σ` by the
automorphism of a rational point of the adjoint group. -/
theorem outerAutEquivPinnedAut_mk_eq_iff {σ : Aut H} {τ : P.pinnedAut} :
    P.outerAutEquivPinnedAut (QuotientGroup.mk σ) = τ ↔
      σ⁻¹ * τ ∈ H.centerQuotientAut.range := by
  rw [← MulEquiv.eq_symm_apply, outerAutEquivPinnedAut_symm_apply, QuotientGroup.eq]

/-- **The pinned part of an automorphism**: the homomorphism from the automorphisms to the pinned
automorphisms that sends `σ` to the unique pinned automorphism which differs from `σ` by the
automorphism of a rational point of the adjoint group. Over an algebraically closed field these are
the inner automorphisms, see `TauCeti.Pinning.toPinnedAut_eq_iff`. -/
noncomputable def toPinnedAut : Aut H →* P.pinnedAut :=
  P.outerAutEquivPinnedAut.toMonoidHom.comp (QuotientGroup.mk' H.centerQuotientAut.range)

/-- The pinned part of an automorphism is the pinned automorphism of its class. -/
theorem toPinnedAut_apply (σ : Aut H) :
    P.toPinnedAut σ = P.outerAutEquivPinnedAut (QuotientGroup.mk σ) :=
  (rfl)

/-- A pinned automorphism is its own pinned part. -/
@[simp]
theorem toPinnedAut_coe (σ : P.pinnedAut) : P.toPinnedAut σ = σ := by
  rw [toPinnedAut_apply, outerAutEquivPinnedAut_mk_coe]

/-- An automorphism that preserves the pinning is its own pinned part. -/
theorem toPinnedAut_eq_self {σ : Aut H} (hσ : σ ∈ P.pinnedAut) : (P.toPinnedAut σ : Aut H) = σ :=
  congrArg Subtype.val (P.toPinnedAut_coe ⟨σ, hσ⟩)

/-- The automorphisms with trivial pinned part are those given by the rational points of the adjoint
group. Over an algebraically closed field these are the inner automorphisms
(`CommHopfAlgCat.range_centerQuotientAut_eq`). -/
@[simp]
theorem ker_toPinnedAut : P.toPinnedAut.ker = H.centerQuotientAut.range := by
  ext σ
  rw [MonoidHom.mem_ker, toPinnedAut_apply, EmbeddingLike.map_eq_one_iff,
    QuotientGroup.eq_one_iff]

/-- The pinned part of an inner automorphism is trivial. -/
@[simp]
theorem toPinnedAut_innerAut (g : WithConv (H →ₐ[k] k)) : P.toPinnedAut (H.innerAut g) = 1 := by
  rw [← MonoidHom.mem_ker, ker_toPinnedAut]
  exact H.range_innerAut_le_range_centerQuotientAut ⟨g, rfl⟩

/-- Over an algebraically closed field, two automorphisms differ by an inner automorphism exactly
when they have the same pinned part. -/
theorem mul_inv_mem_range_innerAut_iff [IsAlgClosed k] {σ τ : Aut H} :
    σ * τ⁻¹ ∈ H.innerAut.range ↔ P.toPinnedAut σ = P.toPinnedAut τ := by
  rw [← H.range_centerQuotientAut_eq, ← ker_toPinnedAut P, ← div_eq_mul_inv,
    MonoidHom.div_mem_ker_iff]

/-- Over an algebraically closed field, the pinned part of `σ` is the unique pinned automorphism
which differs from `σ` by an inner automorphism. -/
theorem toPinnedAut_eq_iff [IsAlgClosed k] {σ : Aut H} {τ : P.pinnedAut} :
    P.toPinnedAut σ = τ ↔ σ * (τ : Aut H)⁻¹ ∈ H.innerAut.range := by
  rw [mul_inv_mem_range_innerAut_iff P, toPinnedAut_coe]

/-- Over an algebraically closed field, an automorphism differs from its pinned part by an inner
automorphism. -/
theorem mul_inv_toPinnedAut_mem_range_innerAut [IsAlgClosed k] (σ : Aut H) :
    σ * (P.toPinnedAut σ : Aut H)⁻¹ ∈ H.innerAut.range :=
  P.toPinnedAut_eq_iff.1 rfl

end Field

end TauCeti.Pinning
