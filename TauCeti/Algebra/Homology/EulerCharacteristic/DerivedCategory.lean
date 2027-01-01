/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import TauCeti.Algebra.Homology.EulerCharacteristic.HomologicalFunctor
import TauCeti.Algebra.Homology.DerivedCategory.Plus.TStructure

/-!
# Euler characteristics on the bounded derived category

Let `F : D⁺(C) ⥤ R-Mod` be a homological functor with a shift sequence on the bounded below derived
category of an abelian category, for instance hypercohomology. Let `K` be an object of `D⁺(C)` with
bounded cohomology, and suppose that each cohomology object `Hᵠ(K)`, placed in degree `0`, has
finite length cohomology for `F`. Then so does `K`, and

`χ_F(K) = ∑_q (-1)ᵠ χ_F(Hᵠ(K)[0])`.

The proof is by induction on the number of degrees in which `K` may have cohomology, using the
truncation triangle `τ_{<b} K ⟶ K ⟶ τ_{≥b} K` and the additivity of `χ_F` on distinguished
triangles. This is the statement that the Euler characteristic can be computed on the second page
of the hypercohomology spectral sequence.

## Main results

* `CategoryTheory.Functor.HasFiniteLengthCohomology.of_homology`: finite length cohomology of `K`
  from that of its cohomology objects.
* `CategoryTheory.Functor.lengthEulerChar_eq_finsum_homology`: the formula for `χ_F(K)`.
-/

public section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

variable {R : Type*} [Ring R] (F : DerivedCategory.Plus C ⥤ ModuleCat R) [F.ShiftSequence ℤ]
  [F.IsHomological]

/-- If `K` is `≥ a` and `≤ b`, the sum over its cohomology objects runs over the interval
`[a, b]`. -/
private lemma finsum_homology_eq_sum (K : DerivedCategory.Plus C) (a b : ℤ) [K.IsGE a] [K.IsLE b] :
    ∑ᶠ q : ℤ, (q.negOnePow : ℤ) * F.lengthEulerChar
      ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K)) =
    ∑ q ∈ Finset.Icc a b, (q.negOnePow : ℤ) * F.lengthEulerChar
      ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K)) :=
  finsum_eq_sum_of_support_subset _ fun q hq ↦ by
    by_contra hqs
    rw [Finset.mem_coe, Finset.mem_Icc, not_and_or, not_le, not_le] at hqs
    refine hq ?_
    dsimp only
    rw [F.lengthEulerChar_of_isZero ((Plus.singleFunctor C 0).map_isZero
      (hqs.elim (K.isZero_homology_of_isGE _ q) (K.isZero_homology_of_isLE _ q))), mul_zero]

/-- If `K` is `≥ a` and `≤ b` with `a ≤ b`, the sum over its cohomology objects is the sum over the
degrees in `[a, b)` plus the term of degree `b`. -/
private lemma finsum_homology_eq_sum_add (K : DerivedCategory.Plus C) (a b : ℤ) [K.IsGE a]
    [K.IsLE b] (hab : a ≤ b) :
    ∑ᶠ q : ℤ, (q.negOnePow : ℤ) * F.lengthEulerChar
      ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K)) =
    ∑ q ∈ Finset.Ico a b, (q.negOnePow : ℤ) * F.lengthEulerChar
        ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K)) +
      (b.negOnePow : ℤ) * F.lengthEulerChar
        ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C b).obj K)) := by
  rw [F.finsum_homology_eq_sum K a b, Finset.sum_Ico_add_eq_sum_Icc hab]

/-- The simultaneous induction on the number `m` of degrees `b - m + 1, …, b` in which `K` may have
cohomology. -/
private lemma aux (m : ℕ) : ∀ (b : ℤ) (K : DerivedCategory.Plus C) [K.IsLE b]
    [K.IsGE (b - m + 1)], (∀ q, F.HasFiniteLengthCohomology
      ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K))) →
    F.HasFiniteLengthCohomology K ∧ F.lengthEulerChar K = ∑ᶠ q : ℤ, (q.negOnePow : ℤ) *
      F.lengthEulerChar ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K)) := by
  -- a zero cohomology object contributes nothing
  have h0 {A : C} (hA : IsZero A) : F.lengthEulerChar ((Plus.singleFunctor C 0).obj A) = 0 :=
    F.lengthEulerChar_of_isZero ((Plus.singleFunctor C 0).map_isZero hA)
  induction m with
  | zero =>
    intro b K _ hK _
    have hK0 : IsZero K := Plus.TStructure.t.isZero K b (b - (0 : ℕ) + 1) (by lia)
    refine ⟨.of_isZero hK0, ?_⟩
    rw [F.lengthEulerChar_of_isZero hK0, finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_]
    rw [h0 ((Plus.homologyFunctor C q).map_isZero hK0), mul_zero]
  | succ m ih =>
    intro b K _ hK h
    obtain ⟨L, M, f, g, δ, hT, hLa, hLb, ⟨eb⟩, eL⟩ :=
      Plus.exists_distTriang_top K (b - (m + 1 : ℕ) + 1) b
    have : L.IsGE (b - 1 - m + 1) := by convert hLa using 1; push_cast; ring
    have hLzero (q : ℤ) (hq : b ≤ q) := L.isZero_homology_of_isLE (b - 1) q (by lia)
    obtain ⟨hL, hχL⟩ := ih (b - 1) L fun q ↦ by
      obtain hq | hq := lt_or_ge q b
      · exact (h q).of_iso ((Plus.singleFunctor C 0).mapIso (eL q hq).some.symm)
      · exact .of_isZero
          ((Plus.singleFunctor C 0).map_isZero (hLzero q hq))
    have hM : F.HasFiniteLengthCohomology M := ((h b).shift (-b)).of_iso eb
    refine ⟨hL.obj₂ hT hM, ?_⟩
    have hχ : F.lengthEulerChar K = F.lengthEulerChar L + F.lengthEulerChar M :=
      F.lengthEulerChar_eq_add hT hL hM
    have : L.IsLE b := Plus.TStructure.t.isLE_of_le L (b - 1) b (by lia)
    have : K.IsGE (b - 1 - m + 1) := by convert hK using 1; push_cast; ring
    -- `M` contributes the term of degree `b`
    have hχM : F.lengthEulerChar M = (b.negOnePow : ℤ) * F.lengthEulerChar
        ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C b).obj K)) := by
      simp [← F.lengthEulerChar_congr eb]
    -- `L` has no term of degree `b`, and the same terms as `K` in the degrees `< b`
    have hsumL := F.finsum_homology_eq_sum_add L (b - 1 - m + 1) b (by lia)
    have hsumK := F.finsum_homology_eq_sum_add K (b - 1 - m + 1) b (by lia)
    rw [h0 (hLzero b le_rfl), mul_zero, add_zero] at hsumL
    rw [hχ, hχL, hχM, hsumL, hsumK]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [F.lengthEulerChar_congr
      ((Plus.singleFunctor C 0).mapIso (eL q (Finset.mem_Ico.1 hq).2).some)]

variable {F} in
/-- If `K` has bounded cohomology and its cohomology objects, placed in degree `0`, have finite
length cohomology for the homological functor `F`, then so does `K`. -/
theorem HasFiniteLengthCohomology.of_homology
    (K : DerivedCategory.Plus C) (a b : ℤ) [K.IsGE a] [K.IsLE b]
    (h : ∀ q, F.HasFiniteLengthCohomology
      ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K))) :
    F.HasFiniteLengthCohomology K :=
  have : K.IsGE (b - (b + 1 - a).toNat + 1) := Plus.TStructure.t.isGE_of_ge K _ a (by lia)
  (F.aux (b + 1 - a).toNat b K h).1

/-- **The Euler characteristic of a complex is the alternating sum of those of its cohomology
objects.** If `K` has bounded cohomology and its cohomology objects `Hᵠ(K)`, placed in degree `0`,
have finite length cohomology for the homological functor `F`, then
`χ_F(K) = ∑_q (-1)ᵠ χ_F(Hᵠ(K)[0])`. -/
theorem lengthEulerChar_eq_finsum_homology (K : DerivedCategory.Plus C) (a b : ℤ) [K.IsGE a]
    [K.IsLE b] (h : ∀ q, F.HasFiniteLengthCohomology
      ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K))) :
    F.lengthEulerChar K = ∑ᶠ q : ℤ, (q.negOnePow : ℤ) *
      F.lengthEulerChar ((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C q).obj K)) :=
  have : K.IsGE (b - (b + 1 - a).toNat + 1) := Plus.TStructure.t.isGE_of_ge K _ a (by lia)
  (F.aux (b + 1 - a).toNat b K h).2

end CategoryTheory.Functor
