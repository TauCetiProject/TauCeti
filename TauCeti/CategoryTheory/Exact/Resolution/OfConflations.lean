/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.CategoryTheory.Exact.Resolution.ChainComplex

/-!
# Finite resolutions from chains of conflations

A finite chain of conflations `Zᵢ₊₁ ↪ Qᵢ ↠ Zᵢ`, ending in an isomorphism `Qₙ ≅ Zₙ`,
builds a finite resolution of `Z₀`. Only the conflations below `n` and the final
isomorphism are required. This supplies the common construction for spliced complexes in
an exact category and for bounded exact complexes in an abelian category.

`TauCeti.ExactStructure.FiniteResolution.ofConflations` constructs the resolution;
`length_ofConflations` and `foldAlternating_ofConflations` compute its length and alternating
folds. When the composites of successive maps are the differentials of a complex vanishing
above `n`, `toChainComplexOfConflationsIso` identifies the complex of the resolution with it,
compatibly with the augmentation.

The construction follows the description of resolutions by conflations in Theo Bühler,
*Exact categories*, Section 12, and factors the recursion from
`TauCeti.ExactStructure.FiniteResolution.ofChainComplex`.
-/

public section

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u

namespace TauCeti.ExactStructure.FiniteResolution

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C}

section Construction

variable {Q Z : ℕ → C} (ι : ∀ i, Z (i + 1) ⟶ Q i) (p : ∀ i, Q i ⟶ Z i) {n : ℕ}
  (zero : ∀ i < n, ι i ≫ p i = 0)
  (hc : ∀ i (hi : i < n), E.Conflation (ShortComplex.mk (ι i) (p i) (zero i hi)))
  [IsIso (p n)] [P.IsClosedUnderIsomorphisms] (hP : ∀ i ≤ n, P (Q i))

/-- The resolution of `Zᵢ` by the `m` remaining conflations `Zⱼ₊₁ ↪ Qⱼ ↠ Zⱼ`, `i ≤ j < n`,
ending at `Zₙ ≅ Qₙ`. -/
private noncomputable def go : (m i : ℕ) → i + m = n → FiniteResolution E P (Z i)
  | 0, i, hi => FiniteResolution.base (by
      obtain rfl : i = n := hi
      exact P.prop_of_iso (asIso (p i)) (hP i le_rfl))
  | m + 1, i, hi => FiniteResolution.step (hP i (by omega)) (ι i) (p i) (zero i (by omega))
      (hc i (by omega)) (go m (i + 1) (by omega))

/-- A chain of conflations `Zᵢ₊₁ ↪ Qᵢ ↠ Zᵢ` for `i < n`, ending in an isomorphism
`Qₙ ≅ Zₙ`, gives a finite `P`-resolution of `Z₀` when `Q₀, …, Qₙ` satisfy `P`.
No data or laws in degrees above `n` are used. -/
noncomputable def ofConflations : FiniteResolution E P (Z 0) :=
  go ι p zero hc hP n 0 (zero_add n)

private theorem length_go (m i : ℕ) (hi : i + m = n) : (go ι p zero hc hP m i hi).length = m := by
  induction m generalizing i with
  | zero => rw [go, FiniteResolution.length_base]
  | succ m ih => rw [go, FiniteResolution.length_step, ih]

/-- The resolution of a chain of conflations ending in `Qₙ ≅ Zₙ` has length `n`. -/
@[simp]
theorem length_ofConflations : (ofConflations ι p zero hc hP).length = n :=
  length_go ι p zero hc hP n 0 (zero_add n)

private theorem foldAlternating_go {A : Type*} [AddCommGroup A] (f : ∀ Z : C, P Z → A)
    (hf : ∀ {Y Z : C} (_ : Y ≅ Z) (hY : P Y) (hZ : P Z), f Y hY = f Z hZ)
    (m i : ℕ) (hi : i + m = n) :
    (go ι p zero hc hP m i hi).foldAlternating f =
      ∑ j : Fin (m + 1),
        (-1 : ℤ) ^ (j : ℕ) • f (Q (i + j)) (hP _ (by have := j.isLt; omega)) := by
  induction m generalizing i with
  | zero =>
    obtain rfl : i = n := hi
    rw [go, FiniteResolution.foldAlternating_base, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    simpa using hf (asIso (p i)).symm _ _
  | succ m ih =>
    rw [go, FiniteResolution.foldAlternating_step, ih, Fin.sum_univ_succ (n := m + 1),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, neg_inj]
      congr 3
      omega

/-- **Alternating sums along the resolution of a chain of conflations** are the alternating sums
`f Q₀ - f Q₁ + ⋯ + (-1)ⁿ f Qₙ` over the resolving terms, for any `f` invariant under
isomorphism. -/
theorem foldAlternating_ofConflations {A : Type*} [AddCommGroup A] (f : ∀ Z : C, P Z → A)
    (hf : ∀ {Y Z : C} (_ : Y ≅ Z) (hY : P Y) (hZ : P Z), f Y hY = f Z hZ) :
    (ofConflations ι p zero hc hP).foldAlternating f =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • f (Q i) (hP i (Nat.le_of_lt_succ i.isLt)) := by
  rw [ofConflations, foldAlternating_go ι p zero hc hP f hf]
  simp only [zero_add]

end Construction

section Complex

variable {K : ChainComplex C ℕ} {Z : ℕ → C}
  (ι : ∀ i, Z (i + 1) ⟶ K.X i) (p : ∀ i, K.X i ⟶ Z i) {n : ℕ}
  (zero : ∀ i < n, ι i ≫ p i = 0)
  (hc : ∀ i (hi : i < n), E.Conflation (ShortComplex.mk (ι i) (p i) (zero i hi)))
  [IsIso (p n)] [P.IsClosedUnderIsomorphisms] (hP : ∀ i ≤ n, P (K.X i))
  (hzero : ∀ i, n < i → IsZero (K.X i))

/-- The terms of the resolution of `Zᵢ` are the terms `Kᵢ₊ⱼ` of the complex: the identity below
the last syzygy, the inverse of `Kₙ ≅ Zₙ` at it, and the unique isomorphism of zero objects
beyond. -/
private noncomputable def goTermIso :
    (m i : ℕ) → (hi : i + m = n) → (j : ℕ) → (go ι p zero hc hP m i hi).term j ≅ K.X (i + j)
  | 0, i, hi, 0 =>
    haveI : IsIso (p i) := by
      obtain rfl : i = n := hi
      infer_instance
    (asIso (p i)).symm
  | 0, i, hi, j + 1 => (isZero_zero C).iso (hzero _ (by omega))
  | m + 1, i, _, 0 => Iso.refl _
  | m + 1, i, hi, j + 1 => goTermIso m (i + 1) (by omega) j ≪≫ K.XIsoOfEq (by omega)

private theorem goTermIso_hom_comp_p (m i : ℕ) (hi : i + m = n) :
    (goTermIso ι p zero hc hP hzero m i hi 0).hom ≫ p i = (go ι p zero hc hP m i hi).aug := by
  cases m with
  | zero => simp [goTermIso, go]
  | succ m => simp [goTermIso, go]

/-- The terms of the resolution are the terms of the complex. -/
private noncomputable def termIso (j : ℕ) : (go ι p zero hc hP n 0 (zero_add n)).term j ≅ K.X j :=
  goTermIso ι p zero hc hP hzero n 0 (zero_add n) j ≪≫ K.XIsoOfEq (zero_add j)

private theorem termIso_hom_zero_comp :
    (termIso ι p zero hc hP hzero 0).hom ≫ p 0 = (go ι p zero hc hP n 0 (zero_add n)).aug := by
  rw [← goTermIso_hom_comp_p ι p zero hc hP hzero n 0 (zero_add n), termIso,
    Iso.trans_hom, Category.assoc, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Category.id_comp]

variable (hd : ∀ i < n, p (i + 1) ≫ ι i = K.d (i + 1) i)

include hd in
private theorem goTermIso_comm (m i : ℕ) (hi : i + m = n) (j : ℕ) :
    (goTermIso ι p zero hc hP hzero m i hi (j + 1)).hom ≫ K.d (i + (j + 1)) (i + j) =
      (go ι p zero hc hP m i hi).d j ≫ (goTermIso ι p zero hc hP hzero m i hi j).hom := by
  induction m generalizing i j with
  | zero => exact (isZero_zero C).eq_of_src _ _
  | succ m ih =>
    cases j with
    | zero =>
      simp only [goTermIso, go, FiniteResolution.d_step_zero, Iso.trans_hom, Category.assoc,
        HomologicalComplex.XIsoOfEq_hom_comp_d, Iso.refl_hom, Category.comp_id]
      rw [← goTermIso_hom_comp_p ι p zero hc hP hzero m (i + 1) (by omega), Category.assoc,
        hd i (by omega)]
      -- The two sides differ only by the indices `i + 1 + 0` and `i + 0` of the differential.
      rfl
    | succ j =>
      simp only [goTermIso, go, FiniteResolution.d_step_succ, Iso.trans_hom, Category.assoc,
        HomologicalComplex.XIsoOfEq_hom_comp_d]
      rw [← HomologicalComplex.d_comp_XIsoOfEq_hom K (by omega : i + 1 + j = i + (j + 1)),
        ← Category.assoc, ih, Category.assoc]

include hd in
private theorem termIso_comm (j : ℕ) :
    (termIso ι p zero hc hP hzero (j + 1)).hom ≫ K.d (j + 1) j =
      (go ι p zero hc hP n 0 (zero_add n)).toChainComplex.d (j + 1) j ≫
        (termIso ι p zero hc hP hzero j).hom := by
  rw [FiniteResolution.toChainComplex_d]
  simp only [termIso, Iso.trans_hom, Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d]
  rw [← HomologicalComplex.d_comp_XIsoOfEq_hom K (zero_add j), ← Category.assoc,
    goTermIso_comm ι p zero hc hP hzero hd, Category.assoc]

/-- The complex of a resolution built from conflations is the given complex when the
composites are its differentials below `n` and its terms vanish above `n`. -/
noncomputable def toChainComplexOfConflationsIso :
    (ofConflations ι p zero hc hP).toChainComplex ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (termIso ι p zero hc hP hzero) (by
    rintro _ j rfl
    exact termIso_comm ι p zero hc hP hzero hd j)

/-- The complex isomorphism for a chain of conflations respects its augmentation `p 0`. -/
@[reassoc (attr := simp)]
theorem toChainComplexOfConflationsIso_hom_f_zero_comp :
    (toChainComplexOfConflationsIso ι p zero hc hP hzero hd).hom.f 0 ≫ p 0 =
      (ofConflations ι p zero hc hP).aug :=
  termIso_hom_zero_comp ι p zero hc hP hzero

end Complex

end TauCeti.ExactStructure.FiniteResolution
