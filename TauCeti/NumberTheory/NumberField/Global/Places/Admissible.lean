/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.NumberTheory.NumberField.Global.Places.LocalDegree
import Mathlib.Algebra.AlgebraicCard
import TauCeti.FieldTheory.Galois.CountableTower
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Admissible sets of places

For a fixed extension of number fields, every finite set of places of the base field
extends to an admissible set. The extension need not be Galois.

For any Galois extension of a number field,
`TauCeti.GlobalNumberFields.Place.exists_monotone_cofinal_isAdmissible` gives a cofinal
sequence of finite Galois subextensions paired with admissible finite sets of places.
Taking running unions preserves admissibility at each level by `IsAdmissible.mono`.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §10.
* The countability argument follows `FiniteGaloisIntermediateField.exists_orderHom_iSup_eq_top`.
-/

public section

open NumberField IsDedekindDomain
open scoped Pointwise nonZeroDivisors

namespace TauCeti.GlobalNumberFields.Place

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable (L) in
/-- A finite set `S` of places of `K` is admissible for the extension `L/K` if it satisfies
the four conditions below. A place of `L` lies over `S` if its restriction belongs to `S`.
Stabilizers must agree as subgroups, not just up to conjugacy. -/
structure IsAdmissible (S : Finset (Place K)) : Prop where
  /-- All archimedean places belong to the set. -/
  infinite : ∀ v : InfinitePlace K, Sum.inr v ∈ S
  /-- All finite primes ramified in the extension belong to the set. -/
  ramified : ∀ p ∈ Chebotarev.ramifiedPrimes K L, Sum.inl p ∈ S
  /-- Every ideal class has an integral representative supported over the set. -/
  idealClass : ∀ c : ClassGroup (𝓞 L), ∃ I : (Ideal (𝓞 L))⁰, ClassGroup.mk0 I = c ∧
    ∀ p : HeightOneSpectrum (𝓞 L), p.asIdeal ∣ I.val → under K (.inl p) ∈ S
  /-- Every stabilizer of a place occurs over the set. -/
  stabilizer : ∀ w : Place L, ∃ v : Place L, under K v ∈ S ∧
    MulAction.stabilizer (L ≃ₐ[K] L) v = MulAction.stabilizer (L ≃ₐ[K] L) w

/-- Admissibility is preserved by finite enlargement. -/
theorem IsAdmissible.mono {S T : Finset (Place K)} (h : IsAdmissible L S) (hst : S ⊆ T) :
    IsAdmissible L T := by
  refine ⟨fun v ↦ hst (h.infinite v), fun p hp ↦ hst (h.ramified p hp), ?_, ?_⟩
  · intro c
    obtain ⟨I, hI, hs⟩ := h.idealClass c
    exact ⟨I, hI, fun p hp ↦ hst (hs p hp)⟩
  · intro w
    obtain ⟨v, hv, he⟩ := h.stabilizer w
    exact ⟨v, hst hv, he⟩

variable (L) in
/-- Any prescribed finite set of places extends to an admissible set for `L/K`. -/
theorem exists_isAdmissible_superset (S : Finset (Place K)) :
    ∃ T : Finset (Place K), S ⊆ T ∧ IsAdmissible L T := by
  classical
  let I := Function.surjInv (ClassGroup.mk0_surjective (R := 𝓞 L))
  let D := MulAction.stabilizer (L ≃ₐ[K] L) (α := Place L)
  have hi := Set.finite_range (Sum.inr : InfinitePlace K → Place K)
  have hr := (Chebotarev.ramifiedPrimes K L).finite_toSet.image
    (Sum.inl : HeightOneSpectrum (𝓞 K) → Place K)
  have hc := Set.finite_iUnion fun c : ClassGroup (𝓞 L) ↦
    (Ideal.finite_factors (nonZeroDivisors.coe_ne_zero (I c))).image
      (fun p ↦ under K (Sum.inl p : Place L))
  have hd := Set.finite_range (under K ∘ Set.rangeSplitting D)
  have h := (hi.union hr).union (hc.union hd)
  refine ⟨S ∪ h.toFinset, Finset.subset_union_left, ?_⟩
  refine IsAdmissible.mono (S := h.toFinset) ?_ Finset.subset_union_right
  constructor
  · exact fun v ↦ h.mem_toFinset.mpr (Or.inl (Or.inl ⟨v, rfl⟩))
  · exact fun p hp ↦ h.mem_toFinset.mpr (Or.inl (Or.inr ⟨p, hp, rfl⟩))
  · refine fun c ↦ ⟨I c, Function.surjInv_eq (ClassGroup.mk0_surjective (R := 𝓞 L)) c,
      fun p hp ↦ h.mem_toFinset.mpr ?_⟩
    exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨c, p, hp, rfl⟩))
  · intro w
    let d := Set.rangeFactorization D w
    exact ⟨Set.rangeSplitting D d, h.mem_toFinset.mpr (Or.inr (Or.inr ⟨d, rfl⟩)),
      Set.apply_rangeSplitting D d⟩

variable (K) in
/-- In a Galois extension of a number field, there are increasing sequences of finite
Galois subextensions and admissible sets of places. Every finite intermediate field
and every finite set of base places are contained simultaneously at some level. -/
theorem exists_monotone_cofinal_isAdmissible (Ω : Type*) [Field Ω] [Algebra K Ω]
    [IsGalois K Ω] :
    ∃ (E : ℕ →o FiniteGaloisIntermediateField K Ω) (S : ℕ →o Finset (Place K)),
      (∀ n, letI := NumberField.of_module_finite K (E n); IsAdmissible (E n) (S n)) ∧
      ∀ F : IntermediateField K Ω, FiniteDimensional K F → ∀ T : Finset (Place K),
        ∃ n, F ≤ (E n).toIntermediateField ∧ T ⊆ S n := by
  classical
  have : Countable Ω := Set.countable_univ_iff.mp <|
    (Algebraic.countable K Ω).mono fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨E, _, hE⟩ :=
    TauCeti.FiniteGaloisIntermediateField.exists_monotone_cofinal_of_countable K Ω
  obtain ⟨A, hA⟩ := exists_surjective_nat (Finset (Place K))
  have (n : ℕ) : NumberField (E n) := NumberField.of_module_finite K (E n)
  choose B hB h using fun n ↦ exists_isAdmissible_superset (E n) (A n)
  refine ⟨E, partialSups B, fun n ↦ (h n).mono (le_partialSups B n), ?_⟩
  intro F hF T
  obtain ⟨i, hi⟩ := hE F hF
  obtain ⟨j, rfl⟩ := hA T
  exact ⟨max i j, hi.trans ((FiniteGaloisIntermediateField.le_iff _ _).mp
    (E.monotone (le_max_left i j))), (hB j).trans (le_partialSups_of_le B (le_max_right i j))⟩

end TauCeti.GlobalNumberFields.Place
