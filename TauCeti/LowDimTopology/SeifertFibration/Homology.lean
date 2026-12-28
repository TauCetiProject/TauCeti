/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LowDimTopology.SeifertFibration.Presentation

/-!
# The integral relation matrix of the oriented Seifert presentation

The exceptional rows and columns carry their original indices. The distinguished index denotes
the global relation on the row side and the fibre on the column side. This file advances
GraphManifolds §2.7.
-/

@[expose] public section

namespace TauCeti.SeifertPresentation

open Matrix
open scoped BigOperators

variable {n : ℕ}

/-- The arrowhead relation matrix. Row `none` is the global relation,
and column `none` is the fibre. -/
def relationMatrix (c : Coefficients n) : Matrix (Option (Fin n)) (Option (Fin n)) ℤ
  | none, none => -c.obstruction
  | none, some _ => 1
  | some i, none => c.beta i
  | some i, some j => if i = j then c.alpha i else 0

/-- The integral determinant as a polynomial in the Seifert coefficients. -/
def determinantPolynomial (c : Coefficients n) : ℤ :=
  -c.obstruction * (∏ i, c.alpha i) -
    ∑ i, c.beta i * ∏ j ∈ Finset.univ.erase i, c.alpha j

private theorem perm_eq_swap_of_arrowhead (σ : Equiv.Perm (Option (Fin n)))
    (h : ∀ i, σ (some i) = none ∨ σ (some i) = some i) :
    σ = Equiv.swap none (σ none) := by
  ext x
  cases x with
  | none => rw [Equiv.swap_apply_left]
  | some i =>
    rcases h i with hi | hi
    · have ht : σ none = some i := by
        obtain ⟨x, hx⟩ := σ.surjective (some i)
        cases x with
        | none => exact hx
        | some j =>
          rcases h j with hj | hj
          · rw [hj] at hx
            contradiction
          · have hji : j = i := Option.some.inj (hj.symm.trans hx)
            subst j
            rw [hi] at hx
            contradiction
      rw [ht, Equiv.swap_apply_right, hi]
    · have ht : some i ≠ σ none := by
        intro he
        have hbad := σ.injective (hi.trans he)
        simp at hbad
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) ht, hi]

private def arrowheadSwaps (n : ℕ) : Option (Fin n) ↪ Equiv.Perm (Option (Fin n)) where
  toFun := Equiv.swap none
  inj' := fun _ _ h => by
    simpa only [Equiv.swap_apply_left] using congrArg (fun (e : Equiv.Perm _) => e none) h

private theorem arrowhead_term_zero (c : Coefficients n) (σ : Equiv.Perm (Option (Fin n)))
    (hσ : σ ∉ Finset.univ.map (arrowheadSwaps n)) :
    ↑↑(Equiv.Perm.sign σ) * (∏ i, relationMatrix c (σ i) i) = 0 := by
  have bad : ∃ i : Fin n, σ (some i) ≠ none ∧ σ (some i) ≠ some i := by
    by_contra! h
    apply hσ
    exact Finset.mem_map.mpr ⟨σ none, Finset.mem_univ _,
      (perm_eq_swap_of_arrowhead σ (fun i => or_iff_not_imp_left.mpr (h i))).symm⟩
  obtain ⟨i, hnone, hself⟩ := bad
  have hzero : relationMatrix c (σ (some i)) (some i) = 0 := by
    cases h : σ (some i) with
    | none => exact (hnone h).elim
    | some j =>
      have hji : j ≠ i := fun hji => hself (h.trans (congrArg some hji))
      simp [relationMatrix, hji]
  rw [Finset.prod_eq_zero (f := fun j => relationMatrix c (σ j) j)
    (Finset.mem_univ (some i)) hzero, mul_zero]

private theorem arrowhead_swap_prod (c : Coefficients n) (i : Fin n) :
    (∏ j, relationMatrix c (Equiv.swap none (some i) j) j) =
      c.beta i * ∏ j ∈ Finset.univ.erase i, c.alpha j := by
  rw [Fintype.prod_option, Equiv.swap_apply_left]
  have hprod : (∏ j : Fin n, relationMatrix c (Equiv.swap none (some i) (some j)) (some j)) =
      ∏ j ∈ Finset.univ.erase i, c.alpha j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Equiv.swap_apply_right]
    change 1 * _ = _
    rw [one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (fun h => hji (Option.some.inj h))]
    simp [relationMatrix]
  rw [hprod]
  rfl

/-- The determinant formula holds over the integers, including zero and negative multiplicities. -/
theorem det_relationMatrix (c : Coefficients n) :
    (relationMatrix c).det = determinantPolynomial c := by
  rw [Matrix.det_apply']
  change (∑ σ : Equiv.Perm (Option (Fin n)),
    (↑↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, relationMatrix c (σ i) i) = _
  rw [← Finset.sum_subset
    (f := fun σ : Equiv.Perm (Option (Fin n)) =>
      (↑↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, relationMatrix c (σ i) i)
    (Finset.subset_univ (Finset.univ.map (arrowheadSwaps n)))
    (fun σ _ h => arrowhead_term_zero c σ h), Finset.sum_map, Fintype.sum_option]
  have hnone : arrowheadSwaps n none = 1 := Equiv.swap_self _
  simp only [hnone, Equiv.Perm.sign_one, Units.val_one, one_mul, Equiv.Perm.one_apply]
  rw [Fintype.prod_option]
  have hs (i : Fin n) : ↑↑(Equiv.Perm.sign (arrowheadSwaps n (some i))) *
      (∏ j, relationMatrix c (arrowheadSwaps n (some i) j) j) =
      -(c.beta i * ∏ j ∈ Finset.univ.erase i, c.alpha j) := by
    change (↑↑(Equiv.Perm.sign (Equiv.swap none (some i))) : ℤ) *
      (∏ j, relationMatrix c (Equiv.swap none (some i) j) j) = _
    rw [Equiv.Perm.sign_swap (by simp), arrowhead_swap_prod]
    simp
  simp only [hs, Finset.sum_neg_distrib]
  simp [relationMatrix, determinantPolynomial, sub_eq_add_neg]

/-- The rational Euler expression in Orlik's sign convention. -/
def eulerNumber (c : Coefficients n) : ℚ :=
  -(c.obstruction : ℚ) - ∑ i, (c.beta i : ℚ) / (c.alpha i : ℚ)

/-- The integral determinant is the Euler expression multiplied by all multiplicities. -/
theorem determinantPolynomial_eq_eulerNumber_mul (c : Coefficients n)
    (h : ∀ i, c.alpha i ≠ 0) :
    (determinantPolynomial c : ℚ) = eulerNumber c * ∏ i, (c.alpha i : ℚ) := by
  simp only [determinantPolynomial, eulerNumber, Int.cast_sub, Int.cast_mul, Int.cast_neg,
    Int.cast_prod, Int.cast_sum, sub_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase _ (fun j : Fin n => (c.alpha j : ℚ)) hi, ← mul_assoc,
    div_mul_cancel₀ _ (Int.cast_ne_zero.mpr (h i))]

/-- When all multiplicities are nonzero, determinant zero is exactly Euler number zero. -/
theorem determinantPolynomial_eq_zero_iff_eulerNumber (c : Coefficients n)
    (h : ∀ i, c.alpha i ≠ 0) : determinantPolynomial c = 0 ↔ eulerNumber c = 0 := by
  have hp : (∏ i, (c.alpha i : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Int.cast_ne_zero.mpr (h i)
  rw [← Int.cast_eq_zero (α := ℚ), determinantPolynomial_eq_eulerNumber_mul c h]
  exact mul_eq_zero_iff_right hp

/-- The two handle generators per handle give free rank twice the genus. -/
theorem finrank_handleModule (g : ℕ) : Module.finrank ℤ (HandleModule g) = 2 * g := by
  rw [Module.finrank_finsupp_self, Fintype.card_sum, Fintype.card_fin, two_mul]

private def genusZeroIndex : Option (Fin n) ≃ Generator 0 n where
  toFun
    | none => .fibre
    | some i => .exceptional i
  invFun
    | .fibre => none
    | .exceptional i => some i
    | .handleA i | .handleB i => Fin.elim0 i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    cases x with
    | handleA i | handleB i => exact Fin.elim0 i
    | fibre | exceptional _ => rfl

private noncomputable def genusZeroBasis (n : ℕ) :
    Module.Basis (Option (Fin n)) ℤ (GeneratorModule 0 n) :=
  Finsupp.basisSingleOne.reindex genusZeroIndex.symm

private theorem genusZeroBasis_apply (i : Option (Fin n)) :
    genusZeroBasis n i = generatorVector (genusZeroIndex i) := by
  rw [genusZeroBasis, Module.Basis.reindex_apply]
  rfl

/-- The map with the integral relation vectors as its columns in the marked basis. -/
@[no_expose]
noncomputable def relationLinearMap (c : Coefficients n) :
    GeneratorModule 0 n →ₗ[ℤ] GeneratorModule 0 n :=
  Matrix.toLin (genusZeroBasis n) (genusZeroBasis n) (relationMatrix c)ᵀ

private theorem relationLinearMap_none (c : Coefficients n) :
    relationLinearMap c (genusZeroBasis n none) = globalVector 0 c := by
  rw [relationLinearMap, Matrix.toLin_self, Fintype.sum_option, globalVector, List.sum_ofFn]
  simp only [Matrix.transpose_apply, relationMatrix, genusZeroBasis_apply, genusZeroIndex,
    Equiv.coe_fn_mk, one_smul, neg_smul, sub_eq_add_neg]
  exact add_comm _ _

private theorem relationLinearMap_some (c : Coefficients n) (i : Fin n) :
    relationLinearMap c (genusZeroBasis n (some i)) = exceptionalVector c i := by
  rw [relationLinearMap, Matrix.toLin_self, Fintype.sum_option, exceptionalVector]
  simp only [Matrix.transpose_apply, relationMatrix, genusZeroBasis_apply, genusZeroIndex,
    Equiv.coe_fn_mk]
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp [add_comm]

/-- The image of the relation matrix transposed is exactly the defining relation submodule. -/
theorem range_relationLinearMap (c : Coefficients n) :
    (relationLinearMap c).range = relationSpan 0 c := by
  have hspan : Submodule.span ℤ (Set.range (relationLinearMap c ∘ genusZeroBasis n)) =
      (relationLinearMap c).range := by
    rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, LinearMap.range_eq_map]
  rw [← hspan, relationSpan]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | none => exact Or.inr (relationLinearMap_none c)
    | some i => exact Or.inl ⟨i, (relationLinearMap_some c i).symm⟩
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨some i, relationLinearMap_some c i⟩
    · exact ⟨none, relationLinearMap_none c⟩

/-- The endomorphism defining the relation submodule has the same determinant as the row matrix. -/
theorem det_relationLinearMap (c : Coefficients n) :
    LinearMap.det (relationLinearMap c) = determinantPolynomial c := by
  rw [← LinearMap.det_toMatrix (genusZeroBasis n), relationLinearMap, LinearMap.toMatrix_toLin,
    Matrix.det_transpose, det_relationMatrix]

/-- For a nonzero integral determinant, the relation quotient has cardinality its absolute value. -/
private theorem natCard_relationQuotient_of_det_ne_zero (c : Coefficients n)
    (h : determinantPolynomial c ≠ 0) :
    Nat.card (RelationQuotient 0 c) = (determinantPolynomial c).natAbs := by
  let _ := Module.Finite.of_basis (genusZeroBasis n)
  have hinj : Function.Injective (relationLinearMap c) := by
    rw [← LinearMap.ker_eq_bot, ← not_ne_iff, ← LinearMap.det_eq_zero_iff_ker_ne_bot,
      det_relationLinearMap]
    exact h
  let e := LinearEquiv.ofInjective (relationLinearMap c) hinj
  have hcard := Submodule.natAbs_det_equiv (relationLinearMap c).range e.toAddEquiv
  change (LinearMap.det (relationLinearMap c)).natAbs =
    Nat.card (GeneratorModule 0 n ⧸ (relationLinearMap c).range) at hcard
  rw [det_relationLinearMap, range_relationLinearMap] at hcard
  exact hcard.symm

/-- A nonzero integral determinant gives a finite quotient, with no assumption on individual
multiplicities. -/
theorem finite_relationQuotient (c : Coefficients n) (h : determinantPolynomial c ≠ 0) :
    Finite (RelationQuotient 0 c) := by
  apply Nat.finite_of_card_ne_zero
  rwa [natCard_relationQuotient_of_det_ne_zero c h, Int.natAbs_ne_zero]

private noncomputable def exceptionalLinearMap (c : Coefficients n) :
    (Fin n →₀ ℤ) →ₗ[ℤ] GeneratorModule 0 n :=
  Finsupp.linearCombination ℤ (exceptionalVector c)

private theorem exceptionalLinearMap_coordinate (c : Coefficients n) (i : Fin n) :
    (FunLike.evalLinearMap ℤ (GeneratorModule 0 n) (.exceptional i)).comp (exceptionalLinearMap c) =
      c.alpha i • FunLike.evalLinearMap ℤ (Fin n →₀ ℤ) i := by
  classical
  apply Finsupp.lhom_ext
  intro j m
  simp only [LinearMap.comp_apply, exceptionalLinearMap, Finsupp.linearCombination_single,
    FunLike.evalLinearMap_apply, LinearMap.smul_apply]
  by_cases h : j = i
  · subst j
    simp [exceptionalVector, generatorVector, mul_comm]
  · simp [exceptionalVector, generatorVector, Ne.symm h]

private theorem exceptionalLinearMap_injective (c : Coefficients n) (h : ∀ i, c.alpha i ≠ 0) :
    Function.Injective (exceptionalLinearMap c) := by
  intro x y hxy
  ext i
  have hi := congrArg (fun v : GeneratorModule 0 n => v (.exceptional i)) hxy
  change ((FunLike.evalLinearMap ℤ (GeneratorModule 0 n) (.exceptional i)).comp
      (exceptionalLinearMap c)) x =
    ((FunLike.evalLinearMap ℤ (GeneratorModule 0 n) (.exceptional i)).comp
      (exceptionalLinearMap c)) y at hi
  rw [exceptionalLinearMap_coordinate c i] at hi
  exact mul_left_cancel₀ (h i) hi

private theorem exceptionalLinearMap_mem (c : Coefficients n) (v : Fin n →₀ ℤ) :
    exceptionalLinearMap c v ∈ relationSpan 0 c := by
  rw [exceptionalLinearMap, Finsupp.linearCombination_apply]
  exact (relationSpan 0 c).sum_mem fun i _ =>
    (relationSpan 0 c).smul_mem _ (exceptionalVector_mem_relationSpan 0 c i)

private theorem le_finrank_relationSpan (c : Coefficients n) (h : ∀ i, c.alpha i ≠ 0) :
    n ≤ Module.finrank ℤ (relationSpan 0 c) := by
  let _ := Module.Finite.of_basis (genusZeroBasis n)
  let f := (exceptionalLinearMap c).codRestrict (relationSpan 0 c) (exceptionalLinearMap_mem c)
  have hf : Function.Injective f := fun _ _ hxy =>
    exceptionalLinearMap_injective c h (congrArg Subtype.val hxy)
  simpa using f.finrank_le_finrank_of_injective hf

private theorem finrank_generatorModule_zero (n : ℕ) :
    Module.finrank ℤ (GeneratorModule 0 n) = n + 1 := by
  rw [Module.finrank_eq_card_basis (genusZeroBasis n), Fintype.card_option, Fintype.card_fin]

private theorem finrank_quotient_add_finrank_relations (c : Coefficients n) :
    Module.finrank ℤ (RelationQuotient 0 c) + Module.finrank ℤ (relationSpan 0 c) = n + 1 := by
  let _ := Module.Finite.of_basis (genusZeroBasis n)
  rw [Submodule.finrank_quotient_add_finrank, finrank_generatorModule_zero]

private theorem finrank_range_add_finrank_kernel (c : Coefficients n) :
    Module.finrank ℤ (relationSpan 0 c) + Module.finrank ℤ (relationLinearMap c).ker = n + 1 := by
  let _ := Module.Finite.of_basis (genusZeroBasis n)
  rw [← range_relationLinearMap, LinearMap.finrank_range_add_finrank_ker,
    finrank_generatorModule_zero]

/-- A nonsingular integral relation matrix has a rank-zero quotient, including when some
exceptional multiplicities are zero. -/
theorem finrank_relationQuotient_eq_zero (c : Coefficients n)
    (h : determinantPolynomial c ≠ 0) : Module.finrank ℤ (RelationQuotient 0 c) = 0 := by
  let _ := Module.Finite.of_basis (genusZeroBasis n)
  have hk : (relationLinearMap c).ker = ⊥ := by
    rwa [← not_ne_iff, ← LinearMap.det_eq_zero_iff_ker_ne_bot, det_relationLinearMap]
  have hq := finrank_quotient_add_finrank_relations c
  have hr := finrank_range_add_finrank_kernel c
  rw [hk, finrank_bot, add_zero] at hr
  omega

/-- The relation quotient has rank zero or one according to its determinant, provided the
exceptional multiplicities are nonzero. -/
theorem finrank_relationQuotient_zero (c : Coefficients n) (h : ∀ i, c.alpha i ≠ 0) :
    Module.finrank ℤ (RelationQuotient 0 c) = if determinantPolynomial c = 0 then 1 else 0 := by
  let _ := Module.Finite.of_basis (genusZeroBasis n)
  have hker : (relationLinearMap c).ker ≠ ⊥ ↔ determinantPolynomial c = 0 := by
    rw [← LinearMap.det_eq_zero_iff_ker_ne_bot, det_relationLinearMap]
  have hq := finrank_quotient_add_finrank_relations c
  have hr := finrank_range_add_finrank_kernel c
  have hn := le_finrank_relationSpan c h
  by_cases hd : determinantPolynomial c = 0
  · have hpos : 0 < Module.finrank ℤ (relationLinearMap c).ker :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (hker.mpr hd))
    simp only [hd, ite_true]
    omega
  · simpa only [hd, ite_false] using finrank_relationQuotient_eq_zero c hd

/-- A singular integral relation matrix has an infinite quotient. -/
theorem infinite_relationQuotient (c : Coefficients n) (h : determinantPolynomial c = 0) :
    Infinite (RelationQuotient 0 c) := by
  let _ := Module.Finite.of_basis (genusZeroBasis n)
  have hk : (relationLinearMap c).ker ≠ ⊥ := by
    rw [← LinearMap.det_eq_zero_iff_ker_ne_bot, det_relationLinearMap]
    exact h
  have hp : 0 < Module.finrank ℤ (relationLinearMap c).ker :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hk)
  apply not_finite_iff_infinite.mp
  intro hf
  have heq := (Submodule.finiteQuotient_iff (relationSpan 0 c)).mp hf
  have hr := finrank_range_add_finrank_kernel c
  rw [finrank_generatorModule_zero] at heq
  omega

/-- The cardinality of the relation quotient is the absolute integral determinant.
The singular case is infinite, so both sides are zero in that case. -/
theorem natCard_relationQuotient (c : Coefficients n) :
    Nat.card (RelationQuotient 0 c) = (determinantPolynomial c).natAbs := by
  by_cases h : determinantPolynomial c = 0
  · have := infinite_relationQuotient c h
    rw [Nat.card_eq_zero_of_infinite, h, Int.natAbs_zero]
  · exact natCard_relationQuotient_of_det_ne_zero c h

/-- The full abelianization has the handle rank and the genus-zero contribution. -/
theorem finrank_abelianization_eq_add (g : ℕ) (c : Coefficients n) :
    Module.finrank ℤ (Additive (Group.Abelianization (Presented g c))) =
      2 * g + Module.finrank ℤ (RelationQuotient 0 c) := by
  let _ := Module.Finite.of_basis (genusZeroBasis n)
  let _ := Module.Finite.of_surjective (relationSpan 0 c).mkQ (relationSpan 0 c).mkQ_surjective
  let e : Additive (Group.Abelianization (Presented g c)) ≃ₗ[ℤ]
      HandleModule g × RelationQuotient 0 c :=
    (MulEquiv.toAdditive (abelianizationEquivProd g c)).toIntLinearEquiv
  rw [e.finrank_eq]
  have hfst : (LinearMap.fst ℤ (HandleModule g) (RelationQuotient 0 c)).range = ⊤ :=
    LinearMap.range_eq_top.mpr fun x => ⟨(x, 0), rfl⟩
  have hp := (LinearMap.fst ℤ (HandleModule g) (RelationQuotient 0 c)).finrank_range_add_finrank_ker
  rw [hfst, finrank_top, LinearMap.ker_fst, ← LinearMap.range_inr,
    LinearMap.finrank_range_of_inj (LinearMap.inr_injective ..), finrank_handleModule] at hp
  exact hp.symm

/-- If the multiplicities are nonzero, the genus-zero rank is one precisely at zero Euler
number. -/
theorem finrank_abelianization (g : ℕ) (c : Coefficients n) (h : ∀ i, c.alpha i ≠ 0) :
    Module.finrank ℤ (Additive (Group.Abelianization (Presented g c))) =
      2 * g + (if eulerNumber c = 0 then 1 else 0) := by
  simp only [finrank_abelianization_eq_add, finrank_relationQuotient_zero c h,
    determinantPolynomial_eq_zero_iff_eulerNumber c h]

/-- Finiteness holds exactly in genus zero with nonzero determinant. -/
theorem finite_abelianization_iff_det (g : ℕ) (c : Coefficients n) :
    Finite (Group.Abelianization (Presented g c)) ↔ g = 0 ∧ determinantPolynomial c ≠ 0 := by
  constructor
  · intro hf
    have hg : g = 0 := by
      by_contra h
      let i : Fin g := ⟨0, Nat.pos_of_ne_zero h⟩
      let e := (abelianizationEquivProd g c).toEquiv
      have hp : Finite (HandleModule g × RelationQuotient 0 c) := Finite.of_equiv _ e
      have hi : Function.Injective
          (fun z : ℤ =>
            ((Finsupp.single (Sum.inl i) z : HandleModule g), (0 : RelationQuotient 0 c))) := by
        intro a b he
        simpa using congrArg (fun p : HandleModule g × RelationQuotient 0 c => p.1 (.inl i)) he
      exact Infinite.not_finite (Finite.of_injective _ hi)
    subst g
    refine ⟨rfl, ?_⟩
    intro hd
    have hq := infinite_relationQuotient c hd
    exact Infinite.not_finite (Finite.of_equiv _ (abelianizationEquivQuotient 0 c).toEquiv)
  · rintro ⟨rfl, hd⟩
    have hq := finite_relationQuotient c hd
    exact Finite.of_equiv _ (abelianizationEquivQuotient 0 c).symm.toEquiv

/-- With nonzero exceptional multiplicities, finiteness is genus zero and nonzero Euler number. -/
theorem finite_abelianization_iff (g : ℕ) (c : Coefficients n) (h : ∀ i, c.alpha i ≠ 0) :
    Finite (Group.Abelianization (Presented g c)) ↔ g = 0 ∧ eulerNumber c ≠ 0 := by
  rw [finite_abelianization_iff_det, ne_eq, determinantPolynomial_eq_zero_iff_eulerNumber c h]

/-- In genus zero, the cardinality of the native abelianization is `|Δ|`, with the
infinite case counted as zero. -/
theorem natCard_abelianization_zero (c : Coefficients n) :
    Nat.card (Group.Abelianization (Presented 0 c)) = (determinantPolynomial c).natAbs :=
  (Nat.card_congr (abelianizationEquivQuotient 0 c).toEquiv).trans (natCard_relationQuotient c)

/-- For positive multiplicities, the genus-zero cardinality is the absolute Euler number times
the product of the multiplicities. This applies to Orlik's normalized coprime pairs. -/
theorem natCard_abelianization_eq_abs_eulerNumber (c : Coefficients n)
    (h : ∀ i, 0 < c.alpha i) :
    (Nat.card (Group.Abelianization (Presented 0 c)) : ℚ) =
      |eulerNumber c| * ∏ i, (c.alpha i : ℚ) := by
  have ha (i : Fin n) := (h i).ne'
  have hp : 0 < ∏ i, (c.alpha i : ℚ) :=
    Finset.prod_pos fun i _ => Int.cast_pos.mpr (h i)
  rw [natCard_abelianization_zero c, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
    determinantPolynomial_eq_eulerNumber_mul c ha, abs_mul, abs_of_pos hp]

private instance : Unique (Generator 0 0) where
  default := .fibre
  uniq x := by
    cases x with
    | handleA i | handleB i | exceptional i => exact Fin.elim0 i
    | fibre => rfl

private noncomputable def fibreCoordinate : GeneratorModule 0 0 ≃ₗ[ℤ] ℤ :=
  (Finsupp.linearEquivFunOnFinite ℤ ℤ (Generator 0 0)).trans
    (LinearEquiv.funUnique (Generator 0 0) ℤ ℤ)

private theorem fibreCoordinate_fibre : fibreCoordinate (generatorVector .fibre) = 1 := by
  change generatorVector (.fibre : Generator 0 0) .fibre = 1
  simp [generatorVector]

private theorem map_relationSpan_empty (c : Coefficients 0) :
    (relationSpan 0 c).map fibreCoordinate.toLinearMap = (Ideal.span {c.obstruction}) := by
  rw [relationSpan, Set.range_eq_empty, Set.empty_union, Submodule.map_span, Set.image_singleton]
  have hc : fibreCoordinate (globalVector 0 c) = -c.obstruction := by
    simp [globalVector, fibreCoordinate_fibre]
  change Submodule.span ℤ {fibreCoordinate (globalVector 0 c)} = _
  rw [hc]
  exact Ideal.span_singleton_neg c.obstruction

/-- With no exceptional fibres or handles the quotient is the cyclic group of order
`|b|`, with `ZMod 0` retaining the infinite case. -/
@[no_expose]
noncomputable def emptyRelationQuotientEquivZMod (c : Coefficients 0) :
    RelationQuotient 0 c ≃+ ZMod c.obstruction.natAbs :=
  (Submodule.Quotient.equiv (relationSpan 0 c) (Ideal.span {c.obstruction})
    fibreCoordinate (map_relationSpan_empty c)).toAddEquiv.trans
      (Int.quotientSpanEquivZMod c.obstruction).toAddEquiv

@[simp]
theorem emptyRelationQuotientEquivZMod_fibre (c : Coefficients 0) :
    emptyRelationQuotientEquivZMod c (generatorClass c .fibre) = 1 := by
  change Int.quotientSpanEquivZMod c.obstruction
    (Ideal.Quotient.mk _ (fibreCoordinate (generatorVector .fibre))) = 1
  rw [fibreCoordinate_fibre, map_one, map_one]

/-- The marked cyclic description of the native abelianization for the empty exceptional list. -/
noncomputable def emptyAbelianizationEquivZMod (c : Coefficients 0) :
    Group.Abelianization (Presented 0 c) ≃* Multiplicative (ZMod c.obstruction.natAbs) :=
  (abelianizationEquivQuotient 0 c).trans
    (AddEquiv.toMultiplicative (emptyRelationQuotientEquivZMod c))

@[simp]
theorem emptyAbelianizationEquivZMod_fibre (c : Coefficients 0) :
    emptyAbelianizationEquivZMod c (abelianGenerator c .fibre) = Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd (emptyRelationQuotientEquivZMod c (Multiplicative.toAdd
    (abelianizationEquivQuotient 0 c (abelianGenerator c .fibre)))) = _
  rw [abelianizationEquivQuotient_generator]
  exact congrArg Multiplicative.ofAdd (emptyRelationQuotientEquivZMod_fibre c)

end TauCeti.SeifertPresentation
