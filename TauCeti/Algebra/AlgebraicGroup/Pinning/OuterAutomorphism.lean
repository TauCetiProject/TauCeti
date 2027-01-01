/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Automorphism
import Mathlib.GroupTheory.ArchimedeanDensely
import TauCeti.Algebra.AlgebraicGroup.Pinning.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.Pinning.PositiveRoot
import TauCeti.GroupTheory.Complement.Basic

/-!
# Pinned automorphisms and outer automorphisms

Let `G = Spec H` be a reductive group over an algebraically closed field `k` of characteristic zero,
with a pinning `P` (`TauCeti.Pinning`). This file proves that the automorphism group of `G` is the
semidirect product of the normal subgroup of inner automorphisms and the group of pinned
automorphisms of `P`:

`Aut G = Inn G ⋊ Aut(G, P)`.

So every outer automorphism has exactly one pinned representative, and a pinning splits the
projection of `Aut G` onto the group of outer automorphisms `Out G = Aut G / Inn G`.

Both statements come from the action of `Aut G` on the pinnings of `G`, up to reindexing. The inner
automorphisms act transitively on them, and an inner automorphism that preserves `P` is trivial.

Automorphisms are taken on the coordinate Hopf algebra `H`, as in `TauCeti.Pinning.pinnedAut`. The
inner automorphisms are the range of `CommHopfAlgCat.innerAut`. Over a field that is not
algebraically closed the statement can fail for this group: conjugation by `diag(2, 1)` is an
automorphism of `SL₂` over `ℚ` which is not the product of conjugation by a point of `SL₂(ℚ)` and a
pinned automorphism.

## Main declarations

* `TauCeti.Pinning.disjoint_range_innerAut_pinnedAut`: over a domain of characteristic zero, a
  pinned automorphism that is inner is trivial.
* `TauCeti.Pinning.isComplement'_range_innerAut_pinnedAut`: the pinned automorphisms are a
  complement of the inner automorphisms. The isomorphism with the semidirect product is
  `SemidirectProduct.mulEquivSubgroup`.
* `TauCeti.Pinning.outerAutEquivPinnedAut`: the group of outer automorphisms is isomorphic to the
  group of pinned automorphisms.
* `TauCeti.Pinning.toPinnedAut`: the projection of the automorphisms onto the pinned automorphisms,
  with kernel the inner automorphisms. By `TauCeti.Pinning.mul_inv_mem_range_innerAut_iff`, two
  automorphisms differ by an inner automorphism exactly when their projections are equal.
* `TauCeti.Pinning.subsingleton_pinnedAut_of_isPositiveRoot`: a pinned group of rank one which is
  not a torus has no nontrivial pinned automorphisms.
* `TauCeti.Pinning.pinnedAut_eq_top_of_isCocomm`: every automorphism of a commutative group with a
  pinning is pinned.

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

/-- **A pinned group of rank one which is not a torus has no nontrivial pinned automorphisms**, over
a domain of characteristic zero. Examples are `SL₂` and `PGL₂`. -/
theorem subsingleton_pinnedAut_of_isPositiveRoot {R : Type u} [CommRing R] [IsDomain R] [CharZero R]
    {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] [Algebra.Smooth R H] (P : Pinning R H 1)
    {α : ULift.{u} (Fin 1) →₀ ℤ} (hα : P.torus.IsPositiveRoot P.borel α) :
    Subsingleton P.pinnedAut := by
  refine subsingleton_of_forall_eq 1 fun σ ↦ P.characterAction_injective ?_
  -- The action of `σ` on the characters is an automorphism of `ℤ`, so it is the identity or the
  -- negation, and the negation does not preserve the positive root `α`.
  let u : (ULift.{u} (Fin 1) →₀ ℤ) ≃+ ℤ := Finsupp.uniqueAddEquiv default
  have hα' := (P.isPositiveRoot_characterAction_iff σ α).2 hα
  obtain h | h := Int.addEquiv_eq_refl_or_neg ((u.symm.trans (P.characterAction σ).toAdd).trans u)
  · rw [map_one]
    refine Multiplicative.toAdd.injective (AddEquiv.ext fun x ↦ ?_)
    exact u.injective (by simpa using DFunLike.congr_fun h (u x))
  · have hneg : (P.characterAction σ).toAdd α = -α :=
      u.injective (by simpa using DFunLike.congr_fun h (u α))
    rw [hneg] at hα'
    exact absurd hα ((P.torus.isPositiveRoot_neg_iff P.reductive P.isBorel P.borel_le_torus
      ((P.torus.isPositiveRoot_iff _ _).1 hα).1).1 hα')

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ} (P : Pinning k H r)

/-- **The automorphism group of a reductive group is the semidirect product of the inner and the
pinned automorphisms.** Over an algebraically closed field of characteristic zero, every
automorphism is in a unique way the product of an inner and a pinned one. The group of inner
automorphisms is normal (`TauCeti.CommHopfAlgCat.normal_range_innerAut`). -/
theorem isComplement'_range_innerAut_pinnedAut : H.innerAut.range.IsComplement' P.pinnedAut := by
  refine (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    P.disjoint_range_innerAut_pinnedAut.symm (Set.eq_univ_of_forall fun σ ↦ ?_)).symm
  obtain ⟨g, φ, h⟩ := exists_comapOfIso_innerConjugationIso_eq_reindex (P.comapOfIso σ.asIso) P
  refine Set.mem_mul.mpr ⟨σ * H.innerAut g⁻¹, P.mem_pinnedAut_iff.mpr ⟨φ, ?_⟩,
    H.innerAut g, ⟨g, rfl⟩, by rw [map_inv, inv_mul_cancel_right]⟩
  rw [Aut.mul_asIso, CommHopfAlgCat.innerAut_asIso, inv_inv, ← h, comapOfIso_comapOfIso]

/-- **A pinning identifies the outer automorphisms with the pinned automorphisms.** The isomorphism
sends the class of an automorphism to the unique pinned automorphism in this class, see
`TauCeti.Pinning.outerAutEquivPinnedAut_symm_apply`. -/
noncomputable def outerAutEquivPinnedAut : Aut H ⧸ H.innerAut.range ≃* P.pinnedAut :=
  P.isComplement'_range_innerAut_pinnedAut.symm.QuotientMulEquiv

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
theorem mk_outerAutEquivPinnedAut (x : Aut H ⧸ H.innerAut.range) :
    (QuotientGroup.mk (P.outerAutEquivPinnedAut x : Aut H) : Aut H ⧸ H.innerAut.range) = x := by
  rw [← outerAutEquivPinnedAut_symm_apply, MulEquiv.symm_apply_apply]

/-- A pinned automorphism represents the class of `σ` exactly when it differs from `σ` by an inner
automorphism. -/
theorem outerAutEquivPinnedAut_mk_eq_iff {σ : Aut H} {τ : P.pinnedAut} :
    P.outerAutEquivPinnedAut (QuotientGroup.mk σ) = τ ↔ σ⁻¹ * τ ∈ H.innerAut.range := by
  rw [← MulEquiv.eq_symm_apply, outerAutEquivPinnedAut_symm_apply, QuotientGroup.eq]

/-- **The pinned part of an automorphism**: the homomorphism from the automorphisms to the pinned
automorphisms that sends `σ` to the unique pinned automorphism which differs from `σ` by an inner
one. -/
noncomputable def toPinnedAut : Aut H →* P.pinnedAut :=
  P.outerAutEquivPinnedAut.toMonoidHom.comp (QuotientGroup.mk' H.innerAut.range)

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

/-- The automorphisms with trivial pinned part are the inner automorphisms. -/
@[simp]
theorem ker_toPinnedAut : P.toPinnedAut.ker = H.innerAut.range := by
  ext σ
  rw [MonoidHom.mem_ker, toPinnedAut_apply, EmbeddingLike.map_eq_one_iff,
    QuotientGroup.eq_one_iff]

/-- The pinned part of an inner automorphism is trivial. -/
@[simp]
theorem toPinnedAut_innerAut (g : WithConv (H →ₐ[k] k)) : P.toPinnedAut (H.innerAut g) = 1 := by
  rw [← MonoidHom.mem_ker, ker_toPinnedAut]
  exact ⟨g, rfl⟩

/-- Two automorphisms differ by an inner automorphism exactly when they have the same pinned
part. -/
theorem mul_inv_mem_range_innerAut_iff {σ τ : Aut H} :
    σ * τ⁻¹ ∈ H.innerAut.range ↔ P.toPinnedAut σ = P.toPinnedAut τ := by
  rw [← ker_toPinnedAut P, ← div_eq_mul_inv, MonoidHom.div_mem_ker_iff]

/-- The pinned part of `σ` is the unique pinned automorphism which differs from `σ` by an inner
automorphism. -/
theorem toPinnedAut_eq_iff {σ : Aut H} {τ : P.pinnedAut} :
    P.toPinnedAut σ = τ ↔ σ * (τ : Aut H)⁻¹ ∈ H.innerAut.range := by
  rw [mul_inv_mem_range_innerAut_iff P, toPinnedAut_coe]

/-- An automorphism differs from its pinned part by an inner automorphism. -/
theorem mul_inv_toPinnedAut_mem_range_innerAut (σ : Aut H) :
    σ * (P.toPinnedAut σ : Aut H)⁻¹ ∈ H.innerAut.range :=
  P.toPinnedAut_eq_iff.1 rfl

/-- Every automorphism of a commutative group with a pinning is pinned. -/
@[simp]
theorem pinnedAut_eq_top_of_isCocomm [Coalgebra.IsCocomm k H] : P.pinnedAut = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun σ ↦ by
    obtain ⟨g, hg⟩ := P.mul_inv_toPinnedAut_mem_range_innerAut σ
    have h : H.innerAut g = 1 :=
      (CommHopfAlgCat.innerAut_eq_one_iff H g).2 (HopfAlgebra.isCentralPoint_of_isCocomm g)
    rw [mul_inv_eq_one.1 (hg.symm.trans h)]
    exact Subtype.property _

end TauCeti.Pinning
