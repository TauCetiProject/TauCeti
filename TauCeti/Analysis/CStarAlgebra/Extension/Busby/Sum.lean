/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Extension.Busby.Equivalence
public import TauCeti.Algebra.Star.CuntzFamily

/-!
# Addition of Busby invariants

Let `J` and `A` be C⋆-algebras. A finite family `s` of isometries with orthogonal ranges in the
multiplier algebra `𝓜(ℂ, J)` defines the sum `a ↦ ∑ i, q (s i) * τ i a * q (s i)⋆` of star
homomorphisms `τ i : A → 𝓜(ℂ, J) ⧸ J` into the corona algebra, where `q` is the quotient map. If `s`
is a Cuntz family, for instance a complete pair of isometries, then in terms of extensions of `A` by
`J` this is the sum of extensions. It is then unital if the summands are, and up to strong
equivalence it depends only on the strong equivalence classes of the summands, not on `s`.

Completeness of `s` cannot be dropped: for isometries with orthogonal ranges whose range projections
do not add up to `1` modulo `J`, no sum is unital.

## Main declarations

* `TauCeti.IsOrthogonalIsometryFamily.busbySum`: the sum of Busby invariants along a family of
  isometries with orthogonal ranges, in particular along a Cuntz family.
* `TauCeti.IsCuntzFamily.busbyStronglyEquivalent_busbySum`: independence of the Cuntz family, and
  compatibility with strong equivalence of the summands.
* `TauCeti.IsOrthogonalIsometryFamily.mkStarAlgHom_comp_sumHom`: the sum of multiplier lifts is a
  lift of the sum.
* `TauCeti.IsOrthogonalIsometryFamily.not_busbyWeaklyEquivalent_busbySum`: the failure for
  incomplete families.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Section 15.6.
-/

public section

noncomputable section

open DoubleCentralizer TwoSidedIdeal.Quotient
open scoped MultiplierAlgebra

namespace TauCeti

variable {J A ι : Type*} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A] [Fintype ι]
  {s t : ι → 𝓜(ℂ, J)} {τ σ : ι → A →⋆ₙₐ[ℂ] CoronaAlgebra J}

namespace IsOrthogonalIsometryFamily

/-- The **sum of Busby invariants** along a finite family `s` of multiplier isometries with
orthogonal ranges, for instance a complete pair: `a ↦ ∑ i, q (s i) * τ i a * q (s i)⋆` for the
quotient map `q`. -/
def busbySum (hs : IsOrthogonalIsometryFamily s) (τ : ι → A →⋆ₙₐ[ℂ] CoronaAlgebra J) :
    A →⋆ₙₐ[ℂ] CoronaAlgebra J :=
  (hs.map (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J))).sumHom τ

theorem busbySum_eq_sumHom (hs : IsOrthogonalIsometryFamily s)
    (τ : ι → A →⋆ₙₐ[ℂ] CoronaAlgebra J) :
    hs.busbySum τ = (hs.map (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J))).sumHom τ :=
  (rfl)

theorem busbySum_apply (hs : IsOrthogonalIsometryFamily s) (τ : ι → A →⋆ₙₐ[ℂ] CoronaAlgebra J)
    (a : A) :
    hs.busbySum τ a = ∑ i, TwoSidedIdeal.Quotient.mk (coeTwoSidedIdeal ℂ J) (s i) * τ i a *
      star (TwoSidedIdeal.Quotient.mk (coeTwoSidedIdeal ℂ J) (s i)) := by
  simp [busbySum_eq_sumHom, sumHom_apply]

/-- Relabelling the isometries and the summands simultaneously does not change the sum. -/
theorem busbySum_comp_equiv {κ : Type*} [Fintype κ] (hs : IsOrthogonalIsometryFamily s)
    (τ : ι → A →⋆ₙₐ[ℂ] CoronaAlgebra J) (e : κ ≃ ι) :
    (hs.comp_injective e.injective).busbySum (τ ∘ e) = hs.busbySum τ :=
  (hs.map (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J))).sumHom_comp_equiv τ e

/-- Sums of Busby invariants commute with restriction along star homomorphisms, that is with
pullbacks of extensions. -/
theorem busbySum_comp {A' : Type*} [NonUnitalCStarAlgebra A'] (hs : IsOrthogonalIsometryFamily s)
    (τ : ι → A →⋆ₙₐ[ℂ] CoronaAlgebra J) (f : A' →⋆ₙₐ[ℂ] A) :
    (hs.busbySum τ).comp f = hs.busbySum fun i ↦ (τ i).comp f :=
  sumHom_comp ..

/-- **Sums of split extensions split**: if the star homomorphisms `φ i : A → 𝓜(ℂ, J)` lift the
`τ i`, their sum along `s` lifts the sum of the `τ i`. -/
theorem mkStarAlgHom_comp_sumHom (hs : IsOrthogonalIsometryFamily s) {φ : ι → A →⋆ₙₐ[ℂ] 𝓜(ℂ, J)}
    (hφ : ∀ i, (mkStarAlgHom (coeTwoSidedIdeal ℂ J)).comp (φ i) = τ i) :
    (mkStarAlgHom (coeTwoSidedIdeal ℂ J)).comp (hs.sumHom φ) = hs.busbySum τ := by
  obtain rfl : (fun i ↦ (mkStarAlgHom (coeTwoSidedIdeal ℂ J)).comp (φ i)) = τ := funext hφ
  rw [← toNonUnitalStarAlgHom_mkUnitalStarAlgHom]
  exact hs.comp_sumHom φ (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J))

/-- **Orthogonal ranges alone do not suffice.** Let `s` be a finite family of isometries in
`𝓜(ℂ, J)` with orthogonal ranges such that `1 - ∑ i, s i * (s i)⋆` does not lie in `J`. Then no sum
along `s` is weakly equivalent to a unital Busby invariant; in particular the sum of unital Busby
invariants along `s` is not weakly equivalent to their sum along a Cuntz family. -/
theorem not_busbyWeaklyEquivalent_busbySum {A : Type*} [CStarAlgebra A]
    {τ : ι → A →⋆ₙₐ[ℂ] CoronaAlgebra J} {σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J}
    (hs : IsOrthogonalIsometryFamily s) (hR : 1 - ∑ i, s i * star (s i) ∉ coeTwoSidedIdeal ℂ J)
    (hσ : σ 1 = 1) : ¬ BusbyWeaklyEquivalent (hs.busbySum τ) σ := by
  intro h
  -- A unital sum would force the range projections to add up to `1` in the corona algebra.
  have h1 := sum_mul_star_mul_sumHom_apply (hs.map (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J))) τ 1
  rw [← hs.busbySum_eq_sumHom, h.map_one_iff.2 hσ, mul_one] at h1
  refine hR (eq_zero_iff_mem.1 ?_)
  rw [← mkUnitalStarAlgHom_apply, map_sub, map_one, map_sum, ← h1]
  simp

end IsOrthogonalIsometryFamily

namespace IsCuntzFamily

/-- The sum of unital Busby invariants along a Cuntz family is unital. -/
theorem busbySum_one {A : Type*} [CStarAlgebra A] {τ : ι → A →⋆ₙₐ[ℂ] CoronaAlgebra J}
    (hs : IsCuntzFamily s) (hτ : ∀ i, τ i 1 = 1) : hs.busbySum τ 1 = 1 :=
  (hs.map (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J))).sumHom_one hτ

/-- The quotient map sends the comparison unitary of two Cuntz families to that of their images. -/
theorem mkUnitary_comparisonUnitary (hs : IsCuntzFamily s) (ht : IsCuntzFamily t)
    (u : ι → unitary 𝓜(ℂ, J)) :
    CoronaAlgebra.mkUnitary J (hs.comparisonUnitary ht u) =
      (hs.map (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J))).comparisonUnitary
        (ht.map (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J)))
        fun i ↦ CoronaAlgebra.mkUnitary J (u i) :=
  Subtype.ext <| by simp [coe_comparisonUnitary, map_sum, map_mul]

/-- **The sum is well defined on strong equivalence classes and independent of the Cuntz family**:
if `τ i` and `σ i` are strongly equivalent for all `i`, then so are the sum of the `τ i` along `s`
and the sum of the `σ i` along `t`. -/
theorem busbyStronglyEquivalent_busbySum (hs : IsCuntzFamily s) (ht : IsCuntzFamily t)
    (h : ∀ i, BusbyStronglyEquivalent (τ i) (σ i)) :
    BusbyStronglyEquivalent (hs.busbySum τ) (ht.busbySum σ) := by
  choose u hu using fun i ↦ busbyStronglyEquivalent_iff.1 (h i)
  refine busbyStronglyEquivalent_iff.2 ⟨hs.comparisonUnitary ht u, fun a ↦ ?_⟩
  rw [mkUnitary_comparisonUnitary]
  exact comparisonUnitary_mul_sumHom_mul_star _ _ fun i ↦ hu i a

end IsCuntzFamily

end TauCeti
