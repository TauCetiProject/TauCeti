/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Category.ModuleCat.Finrank

/-!
# Semicharacteristics of cochain complexes

For a cochain complex `C` of modules and an integer cutoff `m`, the *semicharacteristic*
`χ≤m(C) = ∑_{q ≤ m} (-1)^q dim H^q(C)` is the alternating sum of the cohomology dimensions in
degrees at most `m`. For an odd-dimensional Poincaré complex of dimension `2m + 1` the cutoff `m`
is the middle degree; there `χ≤m` is the integer semicharacteristic `χ½` used by Abdurrahman and
Venkatesh, whose reduction modulo two is the classical semicharacteristic of Kervaire and of
Lusztig, Milnor and Peterson. For a local system on a closed three-manifold it is
`dim H⁰ - dim H¹`. Unlike the full Euler characteristic, it is in general nonzero for
odd-dimensional Poincaré complexes. For local systems with symplectic coefficients, the setting of
Abdurrahman and Venkatesh, it enters the normalization of Reidemeister torsion modulo squares.

Like Mathlib's `HomologicalComplex.homologyEulerChar`, the definition is a total `finsum` of
finranks over the degrees `q ≤ m`: it returns zero when infinitely many of these summands are
nonzero (as always happens over the zero ring, where every module has finrank one), and
`Module.finrank` is zero on modules of infinite rank. Over a nontrivial ring, the lemmas below
identify it with an honest finite sum on every complex whose cohomology is bounded below. They
also record how it behaves under the operations it is used with: quasi-isomorphism (where the
integer value, not only its parity, is preserved), finite direct sums, shifts, and complexes
concentrated in one degree.

## Main definitions

* `CochainComplex.semicharacteristic C m`: the alternating sum `∑_{q ≤ m} (-1)^q dim H^q(C)`.

## Main results

* `CochainComplex.semicharacteristic_eq_sum_Icc`: over a nontrivial ring, if the cohomology of
  `C` vanishes below `a`, then `χ≤m(C)` is the finite sum over `Finset.Icc a m`, for every such
  lower bound `a`.
* `CochainComplex.semicharacteristic_add_one`: over a nontrivial ring, for `C` with cohomology
  bounded below, `χ≤(m + 1) = χ≤m + (-1)^(m + 1) dim H^(m + 1)`.
* `CochainComplex.semicharacteristic_eq_homologyEulerChar`: past the top nonzero cohomology the
  semicharacteristic is the homology Euler characteristic.
* `CochainComplex.semicharacteristic_eq_of_quasiIso`,
  `CochainComplex.semicharacteristic_eq_of_iso_Q`: quasi-isomorphic complexes, and more generally
  complexes isomorphic in the derived category, have the same semicharacteristic at every cutoff.
* `CochainComplex.semicharacteristic_biprod`, `CochainComplex.semicharacteristic_biproduct`:
  over a ring with the strong rank condition and `HasRankNullity`, additivity under finite direct
  sums of complexes whose cohomology is bounded below and finitely generated up to the cutoff.
* `CochainComplex.semicharacteristic_shift`: `χ≤m(C⟦n⟧) = (-1)^n χ≤(m + n)(C)`.
* `CochainComplex.semicharacteristic_single`: over a nontrivial ring, the value on a module placed
  in a single degree.
* `CochainComplex.semicharacteristic_one`: for a complex with cohomology in degrees `≥ 0`,
  `χ≤1 = dim H⁰ - dim H¹`.

## References

* Michel A. Kervaire, *Courbure intégrale généralisée et homotopie*, Math. Ann. 131 (1956).
* George Lusztig, John Milnor and Franklin P. Peterson, *Semi-characteristics and cobordism*,
  Topology 8 (1969).
* Amina Abdurrahman and Akshay Venkatesh, *Symplectic L-functions and symplectic Reidemeister
  torsion (mod squares)*, Invent. Math. 241 (2025); arXiv:2303.13436v1, Appendix A.6, (A.10).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CochainComplex

variable {R : Type u} [Ring R]

/-- The *semicharacteristic* of a cochain complex `C` of modules with cutoff `m`: the alternating
sum `∑_{q ≤ m} (-1)^q dim H^q(C)` of the finranks of its cohomology in degrees at most `m`.

As with `HomologicalComplex.homologyEulerChar`, this is a total `finsum`, so it is zero when
infinitely many summands are nonzero; `CochainComplex.semicharacteristic_eq_sum_Icc` computes it
as a finite sum whenever `R` is nontrivial and the cohomology of `C` is bounded below. -/
noncomputable def semicharacteristic (C : CochainComplex (ModuleCat.{v} R) ℤ) (m : ℤ) : ℤ :=
  ∑ᶠ q ∈ Set.Iic m, (q.negOnePow : ℤ) * Module.finrank R (C.homology q)

lemma semicharacteristic_def (C : CochainComplex (ModuleCat.{v} R) ℤ) (m : ℤ) :
    C.semicharacteristic m =
      ∑ᶠ q ∈ Set.Iic m, (q.negOnePow : ℤ) * Module.finrank R (C.homology q) := by
  rw [semicharacteristic]

/-- If two complexes have cohomology of the same finrank in every degree `q ≤ m`, they have the
same semicharacteristic at the cutoff `m`. -/
theorem semicharacteristic_congr {C D : CochainComplex (ModuleCat.{v} R) ℤ} {m : ℤ}
    (h : ∀ q ≤ m, Module.finrank R (C.homology q) = Module.finrank R (D.homology q)) :
    C.semicharacteristic m = D.semicharacteristic m :=
  finsum_mem_congr rfl fun q hq ↦ by rw [h q hq]

section Invariance

variable {C D : CochainComplex (ModuleCat.{v} R) ℤ}

/-- A morphism inducing isomorphisms on cohomology in every degree `q ≤ m` preserves the
semicharacteristic at the cutoff `m`. -/
theorem semicharacteristic_eq_of_quasiIsoAt (f : C ⟶ D) {m : ℤ}
    (hf : ∀ q ≤ m, QuasiIsoAt f q) :
    C.semicharacteristic m = D.semicharacteristic m :=
  semicharacteristic_congr fun q hq ↦
    have := hf q hq
    (asIso (HomologicalComplex.homologyMap f q)).toLinearEquiv.finrank_eq

/-- Quasi-isomorphic complexes have the same semicharacteristic at every cutoff. -/
theorem semicharacteristic_eq_of_quasiIso (f : C ⟶ D) [QuasiIso f] (m : ℤ) :
    C.semicharacteristic m = D.semicharacteristic m :=
  semicharacteristic_eq_of_quasiIsoAt f fun _ _ ↦ inferInstance

/-- Isomorphic complexes have the same semicharacteristic at every cutoff. -/
theorem semicharacteristic_eq_of_iso (e : C ≅ D) (m : ℤ) :
    C.semicharacteristic m = D.semicharacteristic m :=
  semicharacteristic_eq_of_quasiIso e.hom m

/-- Complexes that become isomorphic in the derived category, that is, complexes related by a
zigzag of quasi-isomorphisms, have the same semicharacteristic at every cutoff. -/
theorem semicharacteristic_eq_of_iso_Q [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    (e : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj D) (m : ℤ) :
    C.semicharacteristic m = D.semicharacteristic m :=
  semicharacteristic_congr fun q _ ↦
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) q).symm.app C ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{v} R) q).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) q).app D).toLinearEquiv.finrank_eq

end Invariance

/-- Shifting a complex by `n` moves its cohomology down by `n` degrees, so the semicharacteristic
of `C⟦n⟧` with cutoff `m` is `(-1)^n` times that of `C` with cutoff `m + n`. -/
@[simp]
theorem semicharacteristic_shift (C : CochainComplex (ModuleCat.{v} R) ℤ) (n m : ℤ) :
    (C⟦n⟧).semicharacteristic m = n.negOnePow * C.semicharacteristic (m + n) := by
  -- Reindex by `q ↦ q + n`, using `H^q(C⟦n⟧) ≅ H^(q + n)(C)`.
  have hsq : (n.negOnePow : ℤ) * n.negOnePow = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [semicharacteristic_def, semicharacteristic_def, mul_finsum_mem]
  refine finsum_mem_eq_of_bijOn (· + n) ⟨fun q hq ↦ by simpa using hq,
    (add_left_injective n).injOn, fun p hp ↦ ⟨p - n, by simpa using hp, by simp⟩⟩ fun q _ ↦ ?_
  have e : (C⟦n⟧).homology q ≅ C.homology (q + n) :=
    ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).shiftIso n q (q + n)
      (add_comm n q)).app C
  rw [e.toLinearEquiv.finrank_eq, Int.negOnePow_add, Units.val_mul]
  linear_combination (-(q.negOnePow : ℤ) * Module.finrank R (C.homology (q + n))) * hsq

section Finite

variable (C : CochainComplex (ModuleCat.{v} R) ℤ)

/-- Over the zero ring every module has finrank one, so no summand vanishes and the total `finsum`
defining the semicharacteristic takes its junk value zero. -/
private lemma semicharacteristic_eq_zero_of_subsingleton [Subsingleton R] (m : ℤ) :
    C.semicharacteristic m = 0 :=
  finsum_mem_eq_zero_of_infinite (by
    simpa [Function.support, Module.finrank_subsingleton] using Set.Iic_infinite m)

/-- The summand of the semicharacteristic vanishes in every degree where the cohomology does. -/
private lemma semicharacteristic_summand_eq_zero [Nontrivial R] {q : ℤ}
    (hq : IsZero (C.homology q)) :
    (q.negOnePow : ℤ) * Module.finrank R (C.homology q) = 0 := by
  rw [ModuleCat.finrank_eq_zero_of_isZero hq, Nat.cast_zero, mul_zero]

/-- On a complex whose cohomology vanishes below `a`, only the degrees in `[a, m]` contribute to
the semicharacteristic with cutoff `m`. -/
private lemma Iic_inter_support_subset [Nontrivial R] (a m : ℤ) [C.IsGE a] :
    Set.Iic m ∩ Function.support
        (fun q : ℤ ↦ (q.negOnePow : ℤ) * Module.finrank R (C.homology q)) ⊆
      (Finset.Icc a m : Set ℤ) := by
  rintro q ⟨hqm, hq⟩
  by_contra h
  have hqa : q < a := by
    simp only [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at h
    exact h.resolve_right (not_lt.2 hqm)
  exact hq (C.semicharacteristic_summand_eq_zero (C.isZero_of_isGE a q hqa))

private lemma finite_Iic_inter_support [Nontrivial R] (a m : ℤ) [C.IsGE a] :
    (Set.Iic m ∩ Function.support
        (fun q : ℤ ↦ (q.negOnePow : ℤ) * Module.finrank R (C.homology q))).Finite :=
  (Finset.Icc a m).finite_toSet.subset (C.Iic_inter_support_subset a m)

/-- Over a nontrivial ring, if the cohomology of `C` vanishes below `a`, the semicharacteristic
with cutoff `m` is the honest finite sum `∑_{a ≤ q ≤ m} (-1)^q dim H^q(C)`. In particular this sum
does not depend on the choice of the lower bound `a`. -/
theorem semicharacteristic_eq_sum_Icc [Nontrivial R] (a m : ℤ) [C.IsGE a] :
    C.semicharacteristic m =
      ∑ q ∈ Finset.Icc a m, (q.negOnePow : ℤ) * Module.finrank R (C.homology q) := by
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  refine Set.Subset.antisymm (fun q hq ↦ ⟨C.Iic_inter_support_subset a m hq, hq.2⟩) ?_
  rintro q ⟨hq, hq'⟩
  exact ⟨(Finset.mem_Icc.1 hq).2, hq'⟩

/-- The semicharacteristic with cutoff `m` vanishes when the cohomology vanishes in every degree
`q ≤ m`. -/
theorem semicharacteristic_eq_zero_of_isZero_homology {m : ℤ}
    (h : ∀ q ≤ m, IsZero (C.homology q)) : C.semicharacteristic m = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact C.semicharacteristic_eq_zero_of_subsingleton m
  exact finsum_mem_of_eqOn_zero fun q hq ↦ C.semicharacteristic_summand_eq_zero (h q hq)

/-- The semicharacteristic vanishes at every cutoff below the lowest possibly nonzero degree. -/
theorem semicharacteristic_eq_zero_of_lt {a m : ℤ} [C.IsGE a] (h : m < a) :
    C.semicharacteristic m = 0 :=
  C.semicharacteristic_eq_zero_of_isZero_homology fun q hq ↦ C.isZero_of_isGE a q (by omega)

/-- Over a nontrivial ring, for a complex whose cohomology vanishes below `a`, raising the cutoff
by one adds the signed dimension of the cohomology in the new degree. -/
theorem semicharacteristic_add_one [Nontrivial R] (a m : ℤ) [C.IsGE a] :
    C.semicharacteristic (m + 1) =
      C.semicharacteristic m +
        ((m + 1).negOnePow : ℤ) * Module.finrank R (C.homology (m + 1)) := by
  have h : Set.Iic (m + 1) = insert (m + 1) (Set.Iic m) := by
    ext q
    simp only [Set.mem_Iic, Set.mem_insert_iff]
    omega
  rw [semicharacteristic_def, h, finsum_mem_insert' _ (by simp) (C.finite_Iic_inter_support a m),
    add_comm, semicharacteristic_def]

/-- Once the cutoff reaches an upper bound for the cohomology of `C`, the semicharacteristic is the
homology Euler characteristic of `C`. -/
theorem semicharacteristic_eq_homologyEulerChar {b m : ℤ} [C.IsLE b] (h : b ≤ m) :
    C.semicharacteristic m = C.homologyEulerChar := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [C.semicharacteristic_eq_zero_of_subsingleton m, HomologicalComplex.homologyEulerChar,
      GradedObject.eulerChar, finsum_of_infinite_support]
    simpa [Function.support, Module.finrank_subsingleton] using Set.infinite_univ
  rw [semicharacteristic_def, finsum_mem_def, HomologicalComplex.homologyEulerChar,
    GradedObject.eulerChar]
  refine finsum_congr fun q ↦ ?_
  simp only [ComplexShape.χ, ComplexShape.eulerCharSignsUpInt_χ]
  by_cases hq : q ≤ m
  · exact Set.indicator_of_mem (Set.mem_Iic.2 hq) _
  · rw [Set.indicator_of_notMem (Set.mem_Iic.not.2 hq),
      C.semicharacteristic_summand_eq_zero (C.isZero_of_isLE b q (by omega))]

/-- The semicharacteristic of a zero complex vanishes at every cutoff. -/
theorem semicharacteristic_eq_zero_of_isZero {C : CochainComplex (ModuleCat.{v} R) ℤ}
    (hC : IsZero C) (m : ℤ) : C.semicharacteristic m = 0 :=
  C.semicharacteristic_eq_zero_of_isZero_homology fun q _ ↦
    (HomologicalComplex.homologyFunctor _ _ q).map_isZero hC

/-- Over a nontrivial ring, a module `V` placed in degree `p` has semicharacteristic
`(-1)^p dim V` at every cutoff `m ≥ p`, and `0` at every cutoff `m < p`. -/
@[simp]
theorem semicharacteristic_single [Nontrivial R] (V : ModuleCat.{v} R) (p m : ℤ) :
    semicharacteristic ((HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.up ℤ) p).obj V)
        m =
      if p ≤ m then (p.negOnePow : ℤ) * Module.finrank R V else 0 := by
  split_ifs with h
  · rw [semicharacteristic_eq_sum_Icc _ p m, Finset.sum_eq_single_of_mem p
      (Finset.mem_Icc.2 ⟨le_rfl, h⟩) fun q _ hq ↦ semicharacteristic_summand_eq_zero _
        (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hq),
      (HomologicalComplex.singleObjHomologySelfIso _ p V).toLinearEquiv.finrank_eq]
  · exact semicharacteristic_eq_zero_of_lt _ (a := p) (not_le.1 h)

/-- For a complex with cohomology concentrated in degrees `≥ 0`, such as the cochains of a space
with local coefficients, the semicharacteristic with cutoff `1` is `dim H⁰ - dim H¹`. -/
theorem semicharacteristic_one [C.IsGE 0] :
    C.semicharacteristic 1 =
      Module.finrank R (C.homology 0) - Module.finrank R (C.homology 1) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [C.semicharacteristic_eq_zero_of_subsingleton]
  have hIcc : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
  rw [C.semicharacteristic_eq_sum_Icc 0 1, hIcc,
    Finset.sum_pair zero_ne_one, Int.negOnePow_zero, Int.negOnePow_one]
  simp [sub_eq_add_neg]

end Finite

section Additivity

/-- Cohomology that is finitely generated in the degrees `[a, m]` is finitely generated in every
degree `q ≤ m`, since it vanishes below `a`. -/
private lemma finite_homology_of_le (C : CochainComplex (ModuleCat.{v} R) ℤ) {a m : ℤ} [C.IsGE a]
    (hC : ∀ q ∈ Finset.Icc a m, Module.Finite R (C.homology q)) {q : ℤ} (hq : q ≤ m) :
    Module.Finite R (C.homology q) := by
  by_cases hqa : a ≤ q
  · exact hC q (Finset.mem_Icc.2 ⟨hqa, hq⟩)
  · have := ModuleCat.subsingleton_of_isZero (C.isZero_of_isGE a q (not_le.1 hqa))
    infer_instance

variable [StrongRankCondition R] [HasRankNullity.{v} R]

/-- The semicharacteristic is additive on binary biproducts of complexes whose cohomology is
bounded below and finitely generated in the degrees between the lower bound and the cutoff. -/
theorem semicharacteristic_biprod (C D : CochainComplex (ModuleCat.{v} R) ℤ) (a b m : ℤ)
    [C.IsGE a] [D.IsGE b] (hC : ∀ q ∈ Finset.Icc a m, Module.Finite R (C.homology q))
    (hD : ∀ q ∈ Finset.Icc b m, Module.Finite R (D.homology q)) :
    (C ⊞ D).semicharacteristic m = C.semicharacteristic m + D.semicharacteristic m := by
  rw [semicharacteristic_def, semicharacteristic_def, semicharacteristic_def,
    ← finsum_mem_add_distrib' (C.finite_Iic_inter_support a m) (D.finite_Iic_inter_support b m)]
  refine finsum_mem_congr rfl fun q hq ↦ ?_
  have := C.finite_homology_of_le hC hq
  have := D.finite_homology_of_le hD hq
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) q)
  have e : (C ⊞ D).homology q ≅ C.homology q ⊞ D.homology q :=
    (HomologicalComplex.homologyFunctor _ _ q).mapBiprod C D
  rw [e.toLinearEquiv.finrank_eq, ModuleCat.finrank_biprod_of_hasRankNullity, Nat.cast_add,
    mul_add]

/-- The semicharacteristic is additive on finite biproducts of complexes whose cohomology is
bounded below and finitely generated in the degrees between the lower bounds and the cutoff. -/
theorem semicharacteristic_biproduct {ι : Type*} [Fintype ι]
    (C : ι → CochainComplex (ModuleCat.{v} R) ℤ) [HasBiproduct C] (a : ι → ℤ) (m : ℤ)
    [∀ i, (C i).IsGE (a i)]
    (hC : ∀ i, ∀ q ∈ Finset.Icc (a i) m, Module.Finite R ((C i).homology q)) :
    (⨁ C).semicharacteristic m = ∑ i, (C i).semicharacteristic m := by
  have h : ∀ q ∈ Set.Iic m, (q.negOnePow : ℤ) * Module.finrank R ((⨁ C).homology q) =
      ∑ i, (q.negOnePow : ℤ) * Module.finrank R ((C i).homology q) := fun q hq ↦ by
    have := fun i ↦ (C i).finite_homology_of_le (hC i) hq
    -- `PreservesFiniteBiproducts` only covers index types in `Type`, so build the instance for
    -- `ι` directly from additivity of the homology functor.
    have : PreservesBiproduct C (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) q) :=
      ⟨fun {b} hb ↦ ⟨isBilimitOfTotal _ (by
        have := congrArg (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) q).map
          (IsBilimit.total hb)
        rw [Functor.map_sum, CategoryTheory.Functor.map_id] at this
        simp only [CategoryTheory.Functor.map_comp] at this
        exact this)⟩⟩
    have e : (⨁ C).homology q ≅ ⨁ fun i ↦ (C i).homology q :=
      (HomologicalComplex.homologyFunctor _ _ q).mapBiproduct C
    rw [e.toLinearEquiv.finrank_eq, ModuleCat.finrank_biproduct, Nat.cast_sum, Finset.mul_sum]
  rw [semicharacteristic_def, finsum_mem_congr rfl h, finsum_mem_def]
  simp only [semicharacteristic_def, finsum_mem_def]
  rw [← finsum_sum_comm _ _ fun i _ ↦ by
    simpa only [Function.HasFiniteSupport, Set.support_indicator] using
      (C i).finite_Iic_inter_support (a i) m]
  refine finsum_congr fun q ↦ ?_
  by_cases hq : q ∈ Set.Iic m <;> simp [hq]

end Additivity

/-! ### Examples -/

section Examples

/-- A line placed in degree one has semicharacteristic `-1` at the cutoff one: the alternating sign
is essential. -/
example :
    semicharacteristic
      ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 1).obj
        (ModuleCat.of ℚ ℚ)) 1 = -1 := by
  simp

/-- The cohomology of the three-sphere with coefficients in a constant rank-two system, the plane
`ℚ²` in degrees zero and three, has semicharacteristic `2` at the middle cutoff one. -/
example :
    semicharacteristic
      ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of ℚ (Fin 2 → ℚ)) ⊞
        (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 3).obj
          (ModuleCat.of ℚ (Fin 2 → ℚ))) 1 = 2 := by
  have hV (p q : ℤ) : Module.Finite ℚ
      (((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) p).obj
        (ModuleCat.of ℚ (Fin 2 → ℚ))).homology q) := by
    by_cases h : q = p
    · subst h
      exact Module.Finite.equiv
        (HomologicalComplex.singleObjHomologySelfIso _ q _).symm.toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero (R := ℚ)
        (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) p
          (ModuleCat.of ℚ (Fin 2 → ℚ)) q h)
      infer_instance
  rw [semicharacteristic_biprod (R := ℚ) _ _ 0 3 1 (fun q _ ↦ hV 0 q) (fun q _ ↦ hV 3 q)]
  simp

end Examples

end CochainComplex
