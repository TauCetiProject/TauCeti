/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.CategoryTheory.Exact.Resolution.ChainComplex

/-!
# Finite resolutions as bounded complexes spliced from conflations

A finite `P`-resolution of `X` in an exact category is recorded recursively, as a chain of
conflations, and `TauCeti.ExactStructure.FiniteResolution.toChainComplex` splices it into a bounded
augmented chain complex. This file shows that nothing is lost in the passage, for an arbitrary
exact structure `E`, with no ambient kernels or cokernels.

An augmented chain complex `⋯ ⟶ K₁ ⟶ K₀ ⟶ X` is *spliced from conflations* of `E` when there are
objects `Z₀ = X, Z₁, Z₂, …` and conflations

```text
Zᵢ₊₁ ↪ Kᵢ ↠ Zᵢ
```

whose composites `Kᵢ₊₁ ↠ Zᵢ₊₁ ↪ Kᵢ` are the differentials and whose first deflation `K₀ ↠ X` is the
augmentation; `TauCeti.ExactStructure.AugmentedAcyclicData` records such a factorization. This is
the augmented form of acyclicity in an exact category (Bühler, Definition 10.1). If moreover
`Zₙ₊₁ = 0` and `K₀, …, Kₙ` satisfy a replete property `P`, the conflations `Zᵢ₊₁ ↪ Kᵢ ↠ Zᵢ` for
`i < n` together with `Zₙ ≅ Kₙ` form a finite `P`-resolution of `X` of length `n`. Conversely, the
complex of every finite resolution is spliced from conflations, vanishing above the length, and
the complex of the resolution of a spliced complex vanishing above `n` is that complex, compatibly
with the augmentations. So for every exact structure an object admits a finite `P`-resolution
exactly when it is the target of such a bounded spliced complex with terms in `P`.

For the canonical exact structure of an abelian category, exact augmented complexes are spliced
from their kernels, and `TauCeti.ExactStructure.FiniteResolution.ofChainComplex` builds the
resolution from exactness alone.

## Main definitions

* `TauCeti.ExactStructure.AugmentedAcyclicData E K ε`: a splicing of the augmented complex
  `ε : K₀ ⟶ X` from conflations of `E`.
* `TauCeti.ExactStructure.AugmentedAcyclicData.toFiniteResolution`: the finite `P`-resolution of
  `X` of length `n` given by a splicing with `Zₙ₊₁ = 0` and terms `K₀, …, Kₙ` in `P`.
* `TauCeti.ExactStructure.AugmentedAcyclicData.toChainComplexIso`: the complex of that resolution
  is `K`, when `K` vanishes above `n`.
* `TauCeti.ExactStructure.FiniteResolution.augmentedAcyclicData`: the complex of a finite
  resolution is spliced from conflations.

## Main results

* `TauCeti.ExactStructure.AugmentedAcyclicData.length_toFiniteResolution`: the resolution has
  length `n`.
* `TauCeti.ExactStructure.AugmentedAcyclicData.foldAlternating_toFiniteResolution`: alternating
  folds along the resolution are alternating sums over the terms `K₀, …, Kₙ`.
* `TauCeti.ExactStructure.AugmentedAcyclicData.toChainComplexIso_hom_f_zero_comp`: the
  identification of complexes carries the augmentation of the resolution to `ε`.
* `TauCeti.ExactStructure.FiniteResolution.isZero_augmentedAcyclicData_Z_length`: the splicing of
  the complex of a resolution ends at its length.
* `TauCeti.ExactStructure.admitsFiniteResolution_iff_exists_augmentedAcyclicData`: an object
  admits a finite `P`-resolution exactly when it is the target of a bounded augmented complex with
  terms in `P` spliced from conflations.

## Implementation notes

The field `Z n` of `TauCeti.ExactStructure.AugmentedAcyclicData` is the syzygy `Zₙ₊₁`; the syzygy
`Z₀` is the target `X` itself, so that the resolution built from a splicing is literally a
resolution of `X` and no isomorphism `Z₀ ≅ X` has to be carried along. Accordingly the first
conflation `Z₁ ↪ K₀ ↠ X` and the later ones `Zᵢ₊₂ ↪ Kᵢ₊₁ ↠ Zᵢ₊₁` are separate fields. Internally
the two are merged into one family indexed by `ℕ`, through a reducible recursion whose value at
`0` is `X`, as in `TauCeti.ExactStructure.FiniteResolution.ofChainComplex`.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69, Definition 10.1
  for acyclic complexes as complexes spliced from conflations, and Section 12 for resolutions.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

namespace ExactStructure

variable (E : ExactStructure C)

/-- A splicing of an augmented chain complex `⋯ ⟶ K₁ ⟶ K₀ ⟶ X` from conflations of `E`: objects
`Z₁, Z₂, …` (the field `Z n` is `Zₙ₊₁`) with conflations `Z₁ ↪ K₀ ↠ X`, whose deflation is the
augmentation `ε`, and `Zᵢ₊₂ ↪ Kᵢ₊₁ ↠ Zᵢ₊₁`, such that each differential `Kᵢ₊₁ ⟶ Kᵢ` is the
composite `Kᵢ₊₁ ↠ Zᵢ₊₁ ↪ Kᵢ`. -/
structure AugmentedAcyclicData (K : ChainComplex C ℕ) {X : C} (ε : K.X 0 ⟶ X) where
  /-- The syzygies: `Z n` is the `(n + 1)`-st syzygy `Zₙ₊₁`, the zeroth syzygy being `X`. -/
  Z : ℕ → C
  /-- The inflation `Zₙ₊₁ ↪ Kₙ`. -/
  ι (n : ℕ) : Z n ⟶ K.X n
  /-- The deflation `Kₙ₊₁ ↠ Zₙ₊₁`. -/
  π (n : ℕ) : K.X (n + 1) ⟶ Z n
  ι_comp_ε : ι 0 ≫ ε = 0
  /-- The first conflation `Z₁ ↪ K₀ ↠ X`. -/
  conflation_zero : E.Conflation (ShortComplex.mk (ι 0) ε ι_comp_ε)
  ι_comp_π (n : ℕ) : ι (n + 1) ≫ π n = 0
  /-- The conflation `Zₙ₊₂ ↪ Kₙ₊₁ ↠ Zₙ₊₁`. -/
  conflation_succ (n : ℕ) : E.Conflation (ShortComplex.mk (ι (n + 1)) (π n) (ι_comp_π n))
  π_comp_ι (n : ℕ) : π n ≫ ι n = K.d (n + 1) n

attribute [reassoc (attr := simp)] AugmentedAcyclicData.ι_comp_ε AugmentedAcyclicData.ι_comp_π
  AugmentedAcyclicData.π_comp_ι

namespace AugmentedAcyclicData

variable {E} {K : ChainComplex C ℕ} {X : C} {ε : K.X 0 ⟶ X} (h : E.AugmentedAcyclicData K ε)

/-- The syzygies of a splicing, including the zeroth one `X`. -/
@[reducible] private def syz : ℕ → C
  | 0 => X
  | n + 1 => h.Z n

/-- The deflations `Kₙ ↠ Zₙ` of a splicing, starting with the augmentation. -/
private def p : (n : ℕ) → K.X n ⟶ h.syz n
  | 0 => ε
  | n + 1 => h.π n

private theorem ι_comp_p (n : ℕ) : h.ι n ≫ h.p n = 0 := by
  cases n with
  | zero => exact h.ι_comp_ε
  | succ n => exact h.ι_comp_π n

private theorem conflation (n : ℕ) :
    E.Conflation (ShortComplex.mk (h.ι n) (h.p n) (h.ι_comp_p n)) := by
  cases n with
  | zero => exact h.conflation_zero
  | succ n => exact h.conflation_succ n

/-- If the syzygy `Zₙ₊₁` vanishes, the deflation `Kₙ ↠ Zₙ` is an isomorphism. -/
private theorem isIso_p {n : ℕ} (hn : IsZero (h.Z n)) : IsIso (h.p n) :=
  CokernelCofork.IsColimit.isIso_π _
    (E.isKernelCokernelPair _ (h.conflation n)).gIsCokernel (hn.eq_of_src _ _)

/-- The syzygy `Zₙ₊₁` vanishes as soon as the term `Kₙ₊₁` does, since `Kₙ₊₁ ↠ Zₙ₊₁` is a
deflation. -/
theorem isZero_Z {n : ℕ} (hn : IsZero (K.X (n + 1))) : IsZero (h.Z n) := by
  have : Epi (h.π n) := (E.isDeflation_g (h.conflation_succ n)).epi
  exact hn.of_epi (h.π n)

variable {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms] {n : ℕ} (hn : IsZero (h.Z n))
  (hP : ∀ i ≤ n, P (K.X i))

/-- The resolution of `Zᵢ` by the `m` remaining conflations `Zⱼ₊₁ ↪ Kⱼ ↠ Zⱼ`, `i ≤ j < n`,
ending at `Zₙ ≅ Kₙ`. -/
private noncomputable def go : (m i : ℕ) → i + m = n → FiniteResolution E P (h.syz i)
  | 0, i, hi => FiniteResolution.base (by
      obtain rfl : i = n := hi
      have := h.isIso_p hn
      exact P.prop_of_iso (asIso (h.p i)) (hP i le_rfl))
  | m + 1, i, hi => FiniteResolution.step (hP i (by omega)) (h.ι i) (h.p i) (h.ι_comp_p i)
      (h.conflation i) (go m (i + 1) (by omega))

/-- **The finite resolution of a bounded spliced complex.** If `⋯ ⟶ K₁ ⟶ K₀ ⟶ X` is spliced from
conflations `Zᵢ₊₁ ↪ Kᵢ ↠ Zᵢ` of `E`, with `Zₙ₊₁ = 0` and `K₀, …, Kₙ` satisfying `P`, then the
conflations `Zᵢ₊₁ ↪ Kᵢ ↠ Zᵢ` for `i < n`, ending at `Zₙ ≅ Kₙ`, form a finite `P`-resolution of `X`
of length `n`. -/
noncomputable def toFiniteResolution : FiniteResolution E P X :=
  h.go hn hP n 0 (zero_add n)

private theorem length_go (m i : ℕ) (hi : i + m = n) : (h.go hn hP m i hi).length = m := by
  induction m generalizing i with
  | zero => rw [go, FiniteResolution.length_base]
  | succ m ih => rw [go, FiniteResolution.length_step, ih]

/-- The resolution of a spliced complex with `Zₙ₊₁ = 0` has length `n`. -/
@[simp]
theorem length_toFiniteResolution : (h.toFiniteResolution hn hP).length = n :=
  h.length_go hn hP n 0 (zero_add n)

private theorem foldAlternating_go {A : Type*} [AddCommGroup A] (f : ∀ Z : C, P Z → A)
    (hf : ∀ {Y Z : C} (_ : Y ≅ Z) (hY : P Y) (hZ : P Z), f Y hY = f Z hZ)
    (m i : ℕ) (hi : i + m = n) :
    (h.go hn hP m i hi).foldAlternating f =
      ∑ j : Fin (m + 1),
        (-1 : ℤ) ^ (j : ℕ) • f (K.X (i + j)) (hP _ (by have := j.isLt; omega)) := by
  induction m generalizing i with
  | zero =>
    obtain rfl : i = n := hi
    have := h.isIso_p hn
    rw [go, FiniteResolution.foldAlternating_base, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    simpa using hf (asIso (h.p i)).symm _ _
  | succ m ih =>
    rw [go, FiniteResolution.foldAlternating_step, ih, Fin.sum_univ_succ (n := m + 1),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, neg_inj]
      congr 3
      omega

/-- **Alternating sums along the resolution of a bounded spliced complex** are the alternating sums
`f K₀ - f K₁ + ⋯ + (-1)ⁿ f Kₙ` over the terms of the complex, for any `f` invariant under
isomorphism. -/
theorem foldAlternating_toFiniteResolution {A : Type*} [AddCommGroup A] (f : ∀ Z : C, P Z → A)
    (hf : ∀ {Y Z : C} (_ : Y ≅ Z) (hY : P Y) (hZ : P Z), f Y hY = f Z hZ) :
    (h.toFiniteResolution hn hP).foldAlternating f =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • f (K.X i) (hP i (Nat.le_of_lt_succ i.isLt)) := by
  rw [toFiniteResolution, h.foldAlternating_go hn hP f hf]
  simp only [zero_add]

section Complex

variable (hzero : ∀ i, n < i → IsZero (K.X i))

/-- The terms of the resolution of `Zᵢ` are the terms `Kᵢ₊ⱼ` of the complex: the identity below
the last syzygy, the inverse of `Kₙ ≅ Zₙ` at it, and the unique isomorphism of zero objects
beyond. -/
private noncomputable def goTermIso :
    (m i : ℕ) → (hi : i + m = n) → (j : ℕ) → (h.go hn hP m i hi).term j ≅ K.X (i + j)
  | 0, i, hi, 0 =>
    haveI : IsIso (h.p i) := by
      obtain rfl : i = n := hi
      exact h.isIso_p hn
    (asIso (h.p i)).symm
  | 0, i, hi, j + 1 => (isZero_zero C).iso (hzero _ (by omega))
  | m + 1, i, _, 0 => Iso.refl _
  | m + 1, i, hi, j + 1 => goTermIso m (i + 1) (by omega) j ≪≫ K.XIsoOfEq (by omega)

private theorem goTermIso_hom_comp_p (m i : ℕ) (hi : i + m = n) :
    (h.goTermIso hn hP hzero m i hi 0).hom ≫ h.p i = (h.go hn hP m i hi).aug := by
  cases m with
  | zero => simp [goTermIso, go]
  | succ m => simp [goTermIso, go]

private theorem p_succ_comp_ι (i : ℕ) : h.p (i + 1) ≫ h.ι i = K.d (i + 1) i :=
  h.π_comp_ι i

private theorem goTermIso_comm (m i : ℕ) (hi : i + m = n) (j : ℕ) :
    (h.goTermIso hn hP hzero m i hi (j + 1)).hom ≫ K.d (i + (j + 1)) (i + j) =
      (h.go hn hP m i hi).d j ≫ (h.goTermIso hn hP hzero m i hi j).hom := by
  induction m generalizing i j with
  | zero => exact (isZero_zero C).eq_of_src _ _
  | succ m ih =>
    cases j with
    | zero =>
      simp only [goTermIso, go, FiniteResolution.d_step_zero, Iso.trans_hom, Category.assoc,
        HomologicalComplex.XIsoOfEq_hom_comp_d, Iso.refl_hom, Category.comp_id]
      rw [← h.goTermIso_hom_comp_p hn hP hzero m (i + 1) (by omega), Category.assoc,
        p_succ_comp_ι]
      -- The two sides differ only by the indices `i + 1 + 0` and `i + 0` of the differential.
      rfl
    | succ j =>
      simp only [goTermIso, go, FiniteResolution.d_step_succ, Iso.trans_hom, Category.assoc,
        HomologicalComplex.XIsoOfEq_hom_comp_d]
      rw [← HomologicalComplex.d_comp_XIsoOfEq_hom K (by omega : i + 1 + j = i + (j + 1)),
        ← Category.assoc, ih, Category.assoc]

/-- The terms of the resolution are the terms of the complex. -/
private noncomputable def termIso (j : ℕ) : (h.go hn hP n 0 (zero_add n)).term j ≅ K.X j :=
  h.goTermIso hn hP hzero n 0 (zero_add n) j ≪≫ K.XIsoOfEq (zero_add j)

private theorem termIso_comm (j : ℕ) :
    (h.termIso hn hP hzero (j + 1)).hom ≫ K.d (j + 1) j =
      (h.go hn hP n 0 (zero_add n)).toChainComplex.d (j + 1) j ≫
        (h.termIso hn hP hzero j).hom := by
  rw [FiniteResolution.toChainComplex_d]
  simp only [termIso, Iso.trans_hom, Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d]
  rw [← HomologicalComplex.d_comp_XIsoOfEq_hom K (zero_add j), ← Category.assoc,
    goTermIso_comm, Category.assoc]

private theorem termIso_hom_zero_comp :
    (h.termIso hn hP hzero 0).hom ≫ ε = (h.go hn hP n 0 (zero_add n)).aug := by
  rw [← h.goTermIso_hom_comp_p hn hP hzero n 0 (zero_add n), termIso,
    Iso.trans_hom, Category.assoc, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Category.id_comp]
  rfl

/-- **The complex of the resolution of a bounded spliced complex is that complex**, when it
vanishes in all degrees above the length: passing from the spliced complex to the recursive
presentation of the resolution loses nothing. -/
noncomputable def toChainComplexIso :
    (h.toFiniteResolution (h.isZero_Z (hzero _ n.lt_succ_self)) hP).toChainComplex ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (h.termIso (h.isZero_Z (hzero _ n.lt_succ_self)) hP hzero) (by
      rintro _ j rfl
      exact h.termIso_comm (h.isZero_Z (hzero _ n.lt_succ_self)) hP hzero j)

/-- The identification of complexes carries the augmentation of the resolution to the
augmentation `ε` of the complex. -/
@[reassoc (attr := simp)]
theorem toChainComplexIso_hom_f_zero_comp :
    (h.toChainComplexIso hP hzero).hom.f 0 ≫ ε =
      (h.toFiniteResolution (h.isZero_Z (hzero _ n.lt_succ_self)) hP).aug :=
  h.termIso_hom_zero_comp (h.isZero_Z (hzero _ n.lt_succ_self)) hP hzero

end Complex

end AugmentedAcyclicData

namespace FiniteResolution

variable {E} {P : ObjectProperty C}

/-- **The complex of a finite resolution is spliced from conflations**: the conflations of the
resolution, followed by the trivial conflations `0 ↪ 0 ↠ 0` beyond its length. -/
noncomputable def augmentedAcyclicData :
    ∀ {X : C} (r : FiniteResolution E P X), E.AugmentedAcyclicData r.toChainComplex r.aug
  | X, .base _ =>
    { Z := fun _ => 0
      ι := fun _ => 0
      π := fun _ => 0
      ι_comp_ε := by simp
      conflation_zero := by
        simpa only [aug_base] using E.conflation_zero_id X
      ι_comp_π := fun _ => by simp
      conflation_succ := fun _ =>
        E.conflation_mk_of_eq (E.conflation_zero_id 0) rfl ((isZero_zero C).eq_of_src _ _)
      π_comp_ι := fun _ => (isZero_zero C).eq_of_src _ _ }
  | _, .step (K := K) _ i _ zero hp r =>
    { Z := fun
        | 0 => K
        | n + 1 => r.augmentedAcyclicData.Z n
      ι := fun
        | 0 => i
        | n + 1 => r.augmentedAcyclicData.ι n
      π := fun
        | 0 => r.aug
        | n + 1 => r.augmentedAcyclicData.π n
      ι_comp_ε := by rw [aug_step]; exact zero
      conflation_zero := E.conflation_mk_of_eq hp rfl (aug_step ..).symm
      ι_comp_π := fun
        | 0 => r.augmentedAcyclicData.ι_comp_ε
        | n + 1 => r.augmentedAcyclicData.ι_comp_π n
      conflation_succ := fun
        | 0 => r.augmentedAcyclicData.conflation_zero
        | n + 1 => r.augmentedAcyclicData.conflation_succ n
      π_comp_ι := fun
        | 0 => by rw [toChainComplex_d, d_step_zero]
        | n + 1 => by
          rw [toChainComplex_d, d_step_succ, ← toChainComplex_d]
          exact r.augmentedAcyclicData.π_comp_ι n }

/-- The splicing of the complex of a resolution ends at its length: the syzygy beyond the last
term vanishes. -/
theorem isZero_augmentedAcyclicData_Z_length {X : C} (r : FiniteResolution E P X) :
    IsZero (r.augmentedAcyclicData.Z r.length) := by
  induction r with
  | base _ => exact isZero_zero C
  | step hQ i p zero hp r ih =>
    rw [length_step]
    exact ih

end FiniteResolution

variable {E} {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]

/-- **The complex presentation of finite resolutions.** An object `X` admits a finite
`P`-resolution exactly when it is the target of an augmented chain complex spliced from
conflations, vanishing above some degree `n`, whose terms in degrees at most `n` satisfy `P`. -/
theorem admitsFiniteResolution_iff_exists_augmentedAcyclicData {X : C} :
    E.admitsFiniteResolution P X ↔
      ∃ (K : ChainComplex C ℕ) (ε : K.X 0 ⟶ X) (n : ℕ),
        Nonempty (E.AugmentedAcyclicData K ε) ∧ (∀ i, n < i → IsZero (K.X i)) ∧
          ∀ i ≤ n, P (K.X i) := by
  rw [admitsFiniteResolution_iff]
  constructor
  · rintro ⟨r⟩
    exact ⟨r.toChainComplex, r.aug, r.length, ⟨r.augmentedAcyclicData⟩,
      fun _ hi ↦ r.isZero_term_of_length_lt hi, fun _ hi ↦ r.prop_term_of_le_length hi⟩
  · rintro ⟨K, ε, n, ⟨h⟩, hzero, hP⟩
    exact ⟨h.toFiniteResolution (h.isZero_Z (hzero _ n.lt_succ_self)) hP⟩

end ExactStructure

end TauCeti
