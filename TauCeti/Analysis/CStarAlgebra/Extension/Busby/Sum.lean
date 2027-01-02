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
  lift of the sum, so sums of split extensions split (`busbySplit_busbySum`).
* `TauCeti.IsOrthogonalIsometryFamily.busbySum_cons`: nested sums are sums.
* `TauCeti.IsCuntzFamily.exists_busbySum_eq_busbySum`,
  `TauCeti.IsOrthogonalIsometryFamily.busbyStronglyEquivalent_busbySum_busbySum_zero`: sums along
  incomplete families are conjugates by isometries of sums along Cuntz families, and conjugation by
  an isometry does not change the strong equivalence class after adding `0`.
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

/-- If the star homomorphisms `φ i : A → 𝓜(ℂ, J)` lift the `τ i`, their sum along `s` lifts the sum
of the `τ i`. -/
theorem mkStarAlgHom_comp_sumHom (hs : IsOrthogonalIsometryFamily s) {φ : ι → A →⋆ₙₐ[ℂ] 𝓜(ℂ, J)}
    (hφ : ∀ i, (mkStarAlgHom (coeTwoSidedIdeal ℂ J)).comp (φ i) = τ i) :
    (mkStarAlgHom (coeTwoSidedIdeal ℂ J)).comp (hs.sumHom φ) = hs.busbySum τ := by
  obtain rfl : (fun i ↦ (mkStarAlgHom (coeTwoSidedIdeal ℂ J)).comp (φ i)) = τ := funext hφ
  rw [← toNonUnitalStarAlgHom_mkUnitalStarAlgHom]
  exact hs.comp_sumHom φ (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J))

/-- **Sums of split extensions split.** -/
theorem busbySplit_busbySum (hs : IsOrthogonalIsometryFamily s) (hτ : ∀ i, BusbySplit (τ i)) :
    BusbySplit (hs.busbySum τ) := by
  choose φ hφ using fun i ↦ busbySplit_iff.1 (hτ i)
  exact busbySplit_iff.2 ⟨hs.sumHom φ, hs.mkStarAlgHom_comp_sumHom hφ⟩

/-- Compression by the class of `s i` recovers `τ i` from the sum. -/
theorem star_mk_mul_busbySum_apply_mul_mk (hs : IsOrthogonalIsometryFamily s)
    (τ : ι → A →⋆ₙₐ[ℂ] CoronaAlgebra J) (a : A) (i : ι) :
    star (TwoSidedIdeal.Quotient.mk (coeTwoSidedIdeal ℂ J) (s i)) * hs.busbySum τ a *
      TwoSidedIdeal.Quotient.mk (coeTwoSidedIdeal ℂ J) (s i) = τ i a := by
  rw [busbySum_eq_sumHom]
  simpa only [Function.comp_apply, mkUnitalStarAlgHom_apply] using
    (hs.map (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J))).star_mul_sumHom_apply_mul τ a i

/-- **Nested sums of Busby invariants**: the sum of `τ 0, …, τ n` along the family
`s 0, s 1 * t 0, …, s 1 * t (n - 1)` is the sum along `s` of `τ 0` and the sum of `τ 1, …, τ n`
along `t`. -/
theorem busbySum_cons {s : Fin 2 → 𝓜(ℂ, J)} (hs : IsOrthogonalIsometryFamily s) {n : ℕ}
    {t : Fin n → 𝓜(ℂ, J)} (ht : IsOrthogonalIsometryFamily t)
    (τ : Fin (n + 1) → A →⋆ₙₐ[ℂ] CoronaAlgebra J) :
    (hs.cons ht).busbySum τ = hs.busbySum ![τ 0, ht.busbySum (Fin.tail τ)] := by
  rw [busbySum_eq_sumHom hs, busbySum_eq_sumHom ht, ← sumHom_cons]
  refine NonUnitalStarAlgHom.ext fun a ↦ ?_
  simp [busbySum_apply, sumHom_apply, Fin.sum_univ_succ]

/-- The sum along a fixed family is well defined on strong equivalence classes. -/
theorem busbyStronglyEquivalent_busbySum_congr (hs : IsOrthogonalIsometryFamily s)
    (h : ∀ i, BusbyStronglyEquivalent (τ i) (σ i)) :
    BusbyStronglyEquivalent (hs.busbySum τ) (hs.busbySum σ) := by
  choose u hu using fun i ↦ busbyStronglyEquivalent_iff.1 (h i)
  obtain ⟨w, hw⟩ := hs.exists_unitary_forall_mul_eq_mul u
  refine busbyStronglyEquivalent_iff.2 ⟨w, fun a ↦ ?_⟩
  refine mul_sumHom_mul_star _ _ (u := fun i ↦ (CoronaAlgebra.mkUnitary J (u i) : CoronaAlgebra J))
    (fun i ↦ ?_) fun i ↦ hu i a
  simpa using congrArg (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J)) (hw i)

/-- The conjugate of a Busby invariant `τ` by an isometry becomes strongly equivalent to `τ` after
adding `0` to both along a pair of isometries with orthogonal ranges. -/
theorem busbyStronglyEquivalent_busbySum_busbySum_zero {s : Fin 2 → 𝓜(ℂ, J)}
    (hs : IsOrthogonalIsometryFamily s) {v : 𝓜(ℂ, J)}
    (hv : IsOrthogonalIsometryFamily fun _ : Unit ↦ v) (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) :
    BusbyStronglyEquivalent (hs.busbySum ![τ, 0]) (hs.busbySum ![hv.busbySum fun _ ↦ τ, 0]) := by
  obtain ⟨w, hw⟩ := hs.exists_unitary_mul_eq_mul_of_star_mul_self (hv.star_mul_self ())
  refine busbyStronglyEquivalent_iff.2 ⟨w, fun a ↦ ?_⟩
  let q := mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J)
  have h (x : CoronaAlgebra J) :
      q w * (q (s 0) * x * star (q (s 0))) * star (q w) =
        q (s 0) * (q v * x * star (q v)) * star (q (s 0)) := by
    calc _ = q (w * s 0) * x * star (q (w * s 0)) := by
          simp only [map_mul, StarMul.star_mul, mul_assoc]
      _ = _ := by simp only [hw, map_mul, StarMul.star_mul, mul_assoc]
  simpa [q, busbySum_apply, Fin.sum_univ_two] using h (τ a)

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

/-- The sum along any family `s` of isometries with orthogonal ranges is the conjugate of the sum
along a Cuntz family `t` by an isometry, here written as the sum along a family with one member. -/
theorem exists_busbySum_eq_busbySum (ht : IsCuntzFamily t) (hs : IsOrthogonalIsometryFamily s) :
    ∃ (v : 𝓜(ℂ, J)) (hv : IsOrthogonalIsometryFamily fun _ : Unit ↦ v),
      ∀ τ : ι → A →⋆ₙₐ[ℂ] CoronaAlgebra J, hs.busbySum τ = hv.busbySum fun _ ↦ ht.busbySum τ := by
  let v := ∑ i, s i * star (t i)
  have hv : star v * v = 1 := by
    have h := hs.sum_mul_star_mul_sum t fun i ↦ star (t i)
    rw [ht.sum_mul_star] at h
    simpa [v] using h
  refine ⟨v, ⟨fun _ ↦ hv, fun h ↦ absurd (Subsingleton.elim _ _) h⟩, fun τ ↦
    NonUnitalStarAlgHom.ext fun a ↦ ?_⟩
  have h := (ht.map (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J))).mul_sumHom_mul_star
    (hs.map (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J)))
    (w := mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J) v) (u := 1) (τ := τ) (σ := τ) (a := a)
    (fun i ↦ by
      rw [Function.comp_apply, ← map_mul, ht.sum_mul_star_mul_apply, Pi.one_apply, mul_one,
        Function.comp_apply]) (by simp)
  simpa [IsOrthogonalIsometryFamily.busbySum_apply, IsOrthogonalIsometryFamily.sumHom_apply]
    using h.symm

end IsCuntzFamily

end TauCeti
