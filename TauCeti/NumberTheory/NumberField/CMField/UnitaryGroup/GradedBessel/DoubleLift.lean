/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.GradeZeroPart
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Composition
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Kronecker.Target
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Levi
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import TauCeti.Data.Fin.Rev
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Determinant
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Hom

/-!
# Pairs of consecutive edges and their grade-zero splittings

Three graded hermitian spaces `V`, `V′`, `V′′` with adelic frames over a CM field `E`, presenting
their Gram matrices as definite parts `X`, `X′`, `X₀` plus strings of lengths `s` (odd),
`s′ = s − 1` and `s′′ = max(s − 2, 0)` with the same constant `N`, and with `Y` and `Y′` sharing
the same generic constant `c`, form a **pair of consecutive edges** `Y → Y′ → Y′′`
(`TauCeti.FramedHermitianSpace.DoubleLiftData`) when accompanied by:

* a grade-zero part (`TauCeti.GradeZeroPart`) identifying the grade-zero subspace of `V⁻ ⊕ V′′`
  with the orthogonal sum of `|q|` hyperbolic planes and `I_X⁻ ⊕ I_{X′′}`,
* a determinant-preserving homomorphism `embX : U(X₀)(𝔸) →* U(X′′)(𝔸)` intertwined by the inclusion
  with the Levi sections of `Y` and `Y′′`, and
* an injection `gradeOne` of `q` into the grade-one basis vectors of `V′` describing the
  grade-zero rows of the stacked string map `(sh*, sh′) : V′ → V⁻ ⊕ V′′`
  (`TauCeti.HasConsecutiveStrings.stackedStringMap`).

Composing the grade-zero splitting on `Hom(V′, V⁻ ⊕ V′′)` with the splitting that removes the `|q|`
hyperbolic planes yields the isotropic splitting `DoubleLiftData.splitting` down to
`Hom(I_{X′}, I_X⁻ ⊕ I_{X′′})`. The two instances used along the theta lift chain are the **middle
pair** (`s ≠ 1`, `X′′ = X₀`, one hyperbolic plane spanned by `(z − z′)/(2N)` and `z + z′`,
`middleDoubleLift`) and the **last pair** (`s = 1`, `N = p * star p`, no plane, `X′′ = X₀ ⊕ Unit`
with last vector `z/p`, `lastDoubleLift`).

## Main definitions

* `TauCeti.HasConsecutiveStrings`: the length conditions `Odd s`, `s′ = s − 1`, `s′′ = s′ − 1` on
  three gradings `Y`, `Y′`, `Y′′`.
* `TauCeti.HasConsecutiveStrings.stackedStringMap`: the stacked string map `(sh*, sh′)` from `V′`
  to `V⁻ ⊕ V′′`.
* `TauCeti.FramedHermitianSpace.DoubleLiftData`: data of a pair of consecutive edges `Y → Y′ → Y′′`.
* `TauCeti.FramedHermitianSpace.DoubleLiftData.homZeroPart`,
  `TauCeti.FramedHermitianSpace.DoubleLiftData.splitting`: the grade-zero part and isotropic
  splitting of `Hom(V′, V⁻ ⊕ V′′)` down to `Hom(I_{X′}, I_X⁻ ⊕ I_{X′′})`.
* `TauCeti.FramedHermitianSpace.middleDoubleLift`,
  `TauCeti.FramedHermitianSpace.lastDoubleLift`: the middle (`s ≠ 1`) and last (`s = 1`) pairs.

## Attribution

Adapted from `New.Seesaw.HasConsecutiveStrings`, `New.Seesaw.stackedStringMap`,
`New.Seesaw.DoubleLiftData`, `New.Seesaw.DoubleLiftData.homZeroPart`,
`New.Seesaw.DoubleLiftData.splitting`, `New.Seesaw.middleDoubleLift` and
`New.Seesaw.lastDoubleLift` in `src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC; also in
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`).
-/

public section

noncomputable section

open LieAlgebra.Orthogonal Matrix NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

/-! ### Consecutive string gradings and the stacked string map -/

section ConsecutiveStrings

variable {R ι ι' ι'' X X' X₀ : Type*} [Zero R] [One R] [Neg R]
  [DecidableEq X] [DecidableEq X'] [DecidableEq X₀]
  {J : Matrix ι ι R} {J' : Matrix ι' ι' R} {J'' : Matrix ι'' ι'' R}
  {s s' s'' : ℕ} {N c c'' : R}

/-- Three gradings `Y`, `Y′`, `Y′′` have **consecutive strings** when `Y` has odd string length
`s`, `Y′` has string length `s′ = s − 1`, and `Y′′` has string length `s′′ = s′ − 1` (truncated
subtraction). The first two gradings share the same generic constant `c`. -/
structure HasConsecutiveStrings (Y : J.Grading X s N c) (Y' : J'.Grading X' s' N c)
    (Y'' : J''.Grading X₀ s'' N c'') : Prop where
  /-- The string of `Y` has odd length. -/
  odd_length : Odd s
  /-- The string of `Y′` is one shorter than that of `Y`. -/
  length_middle : s' = s - 1
  /-- The string of `Y′′` is one shorter than that of `Y′`, or both are empty. -/
  length_last : s'' = s' - 1

namespace HasConsecutiveStrings

variable {Y : J.Grading X s N c} {Y' : J'.Grading X' s' N c} {Y'' : J''.Grading X₀ s'' N c''}

/-- The string of `Y` has length `s′ + 1`. -/
theorem length_eq_succ (h : HasConsecutiveStrings Y Y' Y'') : s = s' + 1 := by
  obtain ⟨k, hk⟩ := h.odd_length
  have := h.length_middle
  omega

/-- The middle string has even length. -/
theorem even_length_middle (h : HasConsecutiveStrings Y Y' Y'') : Even s' := by
  obtain ⟨k, hk⟩ := h.odd_length
  exact ⟨k, by have := h.length_middle; omega⟩

/-- Every basis index of `V⁻ ⊕ V′′` has even grade. -/
theorem even_grade (h : HasConsecutiveStrings Y Y' Y'') (i : ι ⊕ ι'') :
    Even (Sum.elim Y.grade Y''.grade i) := by
  obtain ⟨k, hk⟩ := h.odd_length
  have hm := h.length_middle
  have hl := h.length_last
  rcases i with i | i
  · rw [Sum.elim_inl, Matrix.Grading.grade_def, Function.comp_apply]
    exact even_gradedGrade ⟨k, hk⟩ (Y.indexEquiv i)
  · rcases k with _ | k
    · rcases hi : Y''.indexEquiv i with x | a
      · simp [Matrix.Grading.grade_def, hi]
      · exact (Nat.not_lt_zero _ (show (a : ℕ) < 0 by omega)).elim
    · rw [Sum.elim_inr, Matrix.Grading.grade_def, Function.comp_apply]
      exact even_gradedGrade ⟨k, by omega⟩ (Y''.indexEquiv i)

end HasConsecutiveStrings

/-- The **stacked string map** `(sh*, sh′) : V′ → V⁻ ⊕ V′′` of three consecutive gradings, where
`sh*` is the form adjoint of `Y.stringMap Y′` and `sh′` is `Y′.stringMap Y′′` when `s′ = s′′ + 1`
(and `0` when `s′ = s′′ = 0`). -/
def HasConsecutiveStrings.stackedStringMap {R : Type*} [CommRing R] [StarRing R]
    [Fintype ι] [DecidableEq ι] [Fintype ι']
    {J : Matrix ι ι R} {J' : Matrix ι' ι' R} {J'' : Matrix ι'' ι'' R}
    {N c c'' : R} {Y : J.Grading X s N c} {Y' : J'.Grading X' s' N c}
    {Y'' : J''.Grading X₀ s'' N c''} (h : HasConsecutiveStrings Y Y' Y'') :
    Matrix (ι ⊕ ι'') ι' R :=
  fromRows
    (formAdjoint J J' ((h.length_eq_succ ▸ Y).stringMap Y'))
    (if hs' : s' = s'' + 1 then
      (hs' ▸ Y').stringMap ⟨Y''.indexEquiv, Y''.gram_eq⟩
    else 0)

@[simp]
theorem HasConsecutiveStrings.stackedStringMap_inl {R : Type*} [CommRing R] [StarRing R]
    [Fintype ι] [DecidableEq ι] [Fintype ι']
    {J : Matrix ι ι R} {J' : Matrix ι' ι' R} {J'' : Matrix ι'' ι'' R}
    {N c c'' : R} {Y : J.Grading X s N c} {Y' : J'.Grading X' s' N c}
    {Y'' : J''.Grading X₀ s'' N c''} (h : HasConsecutiveStrings Y Y' Y'') (i : ι) (l : ι') :
    h.stackedStringMap (.inl i) l =
      formAdjoint J J' ((h.length_eq_succ ▸ Y).stringMap Y') i l :=
  (rfl)

@[simp]
theorem HasConsecutiveStrings.stackedStringMap_inr {R : Type*} [CommRing R] [StarRing R]
    [Fintype ι] [DecidableEq ι] [Fintype ι']
    {J : Matrix ι ι R} {J' : Matrix ι' ι' R} {J'' : Matrix ι'' ι'' R}
    {N c c'' : R} {Y : J.Grading X s N c} {Y' : J'.Grading X' s' N c}
    {Y'' : J''.Grading X₀ s'' N c''} (h : HasConsecutiveStrings Y Y' Y'') (i : ι'') (l : ι') :
    h.stackedStringMap (.inr i) l =
      (if hs' : s' = s'' + 1 then
        (hs' ▸ Y').stringMap ⟨Y''.indexEquiv, Y''.gram_eq⟩
      else 0) i l :=
  (rfl)

end ConsecutiveStrings

/-! ### Pairs of consecutive edges on framed hermitian spaces -/

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι ι' ι'' X X' X₀ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype X₀] [DecidableEq X₀]
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
  {V : FramedHermitianSpace E ε} {V' : FramedHermitianSpace E ε'}
  {V'' : FramedHermitianSpace E ε''}
  {s s' s'' : ℕ} {N c c'' : E}

/-- Data of a **pair of consecutive edges** `Y → Y′ → Y′′` with consecutive strings and
`Even (card ι + card ι′′)`: a grade-zero part identifying the grade-zero subspace of `V⁻ ⊕ V′′` with
`q` hyperbolic planes plus `I_X⁻ ⊕ I_{X′′}`, a determinant-preserving homomorphism
`embX : U(X₀)(𝔸) →* U(X′′)(𝔸)` intertwined with the Levi sections, and an injection `gradeOne` of
`q` into the grade-one basis vectors of `V′` governing the grade-zero rows of the stacked string
map. -/
structure DoubleLiftData (X'' q : Type*) [Fintype X''] [DecidableEq X'']
    [Fintype q] [DecidableEq q]
    (Y : V.gram.Grading X s N c) (Y' : V'.gram.Grading X' s' N c)
    (Y'' : V''.gram.Grading X₀ s'' N c'') extends HasConsecutiveStrings Y Y' Y'' where
  /-- The grade-zero part of `V⁻ ⊕ V′′` is the sum of `q` hyperbolic planes and `I_X⁻ ⊕ I_{X′′}`. -/
  zeroPart : GradeZeroPart (fromBlocks (-V.gram) 0 0 V''.gram)
    (fromBlocks (JD q E) 0 0 (fromBlocks (-1 : Matrix X X E) 0 0 (1 : Matrix X'' X'' E)))
    (Sum.elim Y.grade Y''.grade)
  /-- The dimensions of `V` and `V′′` have even sum. -/
  even_card_add : Even (Fintype.card ι + Fintype.card ι'')
  /-- A homomorphism from `U(I_{X₀})(𝔸)` to `U(I_{X′′})(𝔸)`. -/
  embX : adelicUnitaryGroup E (1 : X₀ → ℤˣ) →* adelicUnitaryGroup E (1 : X'' → ℤˣ)
  /-- `embX` preserves determinants. -/
  det_embX (k : adelicUnitaryGroup E (1 : X₀ → ℤˣ)) :
    adelicUnitaryGroup.det E (1 : X'' → ℤˣ) (embX k) =
      adelicUnitaryGroup.det E (1 : X₀ → ℤˣ) k
  /-- At the infinite places, `zeroPart.ι` intertwines the Levi sections of `Y` and `Y′′` with
  `diag(1, diag(g, embX k))`. -/
  intertwines_fst (g : adelicUnitaryGroup E (1 : X → ℤˣ))
      (k : adelicUnitaryGroup E (1 : X₀ → ℤˣ)) :
    fromBlocks
      ((V.frame.1 * (V.besselLeviSection Y g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 *
        V.frame.1⁻¹ : GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E))
      0 0
      ((V''.frame.1 * (V''.besselLeviSection Y'' k :
        GL ι'' (InfiniteAdeleRing E) × GL ι'' 𝔸ᶠ[E]).1 *
        V''.frame.1⁻¹ : GL ι'' (InfiniteAdeleRing E)) : Matrix ι'' ι'' (InfiniteAdeleRing E)) *
      zeroPart.ι.map (algebraMap E (InfiniteAdeleRing E)) =
    zeroPart.ι.map (algebraMap E (InfiniteAdeleRing E)) *
      fromBlocks (1 : Matrix (q ⊕ q) (q ⊕ q) (InfiniteAdeleRing E)) 0 0
        (fromBlocks
          ((g : GL X (InfiniteAdeleRing E) × GL X 𝔸ᶠ[E]).1 : Matrix X X (InfiniteAdeleRing E))
          0 0
          ((embX k : GL X'' (InfiniteAdeleRing E) × GL X'' 𝔸ᶠ[E]).1 :
            Matrix X'' X'' (InfiniteAdeleRing E)))
  /-- At the finite places, `zeroPart.ι` intertwines the Levi sections of `Y` and `Y′′` with
  `diag(1, diag(g, embX k))`. -/
  intertwines_snd (g : adelicUnitaryGroup E (1 : X → ℤˣ))
      (k : adelicUnitaryGroup E (1 : X₀ → ℤˣ)) :
    fromBlocks
      ((V.frame.2 * (V.besselLeviSection Y g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 *
        V.frame.2⁻¹ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])
      0 0
      ((V''.frame.2 * (V''.besselLeviSection Y'' k :
        GL ι'' (InfiniteAdeleRing E) × GL ι'' 𝔸ᶠ[E]).2 *
        V''.frame.2⁻¹ : GL ι'' 𝔸ᶠ[E]) : Matrix ι'' ι'' 𝔸ᶠ[E]) *
      zeroPart.ι.map (algebraMap E 𝔸ᶠ[E]) =
    zeroPart.ι.map (algebraMap E 𝔸ᶠ[E]) *
      fromBlocks (1 : Matrix (q ⊕ q) (q ⊕ q) 𝔸ᶠ[E]) 0 0
        (fromBlocks
          ((g : GL X (InfiniteAdeleRing E) × GL X 𝔸ᶠ[E]).2 : Matrix X X 𝔸ᶠ[E])
          0 0
          ((embX k : GL X'' (InfiniteAdeleRing E) × GL X'' 𝔸ᶠ[E]).2 : Matrix X'' X'' 𝔸ᶠ[E]))
  /-- An injection of `q` into the grade-one basis vectors of `V′`. -/
  gradeOne : q ↪ {l : ι' // Y'.grade l = 1}
  /-- In the grade-zero rows, column `gradeOne k` of the stacked string map is `c` times the
  included second basis vector of the `k`-th plane, and all other columns vanish. -/
  stackedStringMap_apply (i : ι ⊕ ι'') (l : ι') : Sum.elim Y.grade Y''.grade i = 0 →
    toHasConsecutiveStrings.stackedStringMap i l =
      ∑ k : q, if l = (gradeOne k).val then zeroPart.ι i (Sum.inl (Sum.inr k)) * c else 0

namespace DoubleLiftData

variable {X'' q : Type*} [Fintype X''] [DecidableEq X''] [Fintype q] [DecidableEq q]
  {Y : V.gram.Grading X s N c} {Y' : V'.gram.Grading X' s' N c}
  {Y'' : V''.gram.Grading X₀ s'' N c''}

/-- The grade-zero part of `Hom(V′, V⁻ ⊕ V′′)` over `Hom(I_{X′}, H_q ⊕ I_X⁻ ⊕ I_{X′′})`. -/
def homZeroPart (D : DoubleLiftData X'' q Y Y' Y'') :
    GradeZeroPart ((fromBlocks (-V.gram) 0 0 V''.gram) ⊗ₖ V'.gram⁻¹ᵀ)
      ((fromBlocks (JD q E) 0 0 (fromBlocks (-1 : Matrix X X E) 0 0 (1 : Matrix X'' X'' E))) ⊗ₖ
        (1 : Matrix X' X' E))
      fun r : (ι ⊕ ι'') × ι' ↦ Sum.elim Y.grade Y''.grade r.1 + -Y'.grade r.2 :=
  D.zeroPart.kronecker (Y'.invTransposeGradeZeroPart D.even_length_middle) fun a b ↦ by
    -- the grades of `V⁻ ⊕ V′′` are even, and those of `V′` are odd on the string
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2, add_zero]⟩
    obtain ⟨m, hm⟩ := D.even_grade a
    obtain ⟨k, hk⟩ := D.even_length_middle
    obtain ⟨x | d, rfl⟩ := Y'.indexEquiv.symm.surjective b
    · simpa using h
    · rw [Y'.grade_symm_inr] at h
      omega

omit [Fintype X'] in
/-- The grade-zero part of `Hom(V′, V⁻ ⊕ V′′)` is included by the Kronecker product of the
inclusions of the grade-zero parts. -/
@[simp]
theorem homZeroPart_ι (D : DoubleLiftData X'' q Y Y' Y'') :
    D.homZeroPart.ι =
      D.zeroPart.ι ⊗ₖ (1 : Matrix ι' ι' E).submatrix id (Y'.indexEquiv.symm ∘ Sum.inl) := by
  rw [homZeroPart, GradeZeroPart.kronecker_ι, Matrix.Grading.invTransposeGradeZeroPart_ι]

/-- The isotropic splitting of `Hom(V′, V⁻ ⊕ V′′)` down to `Hom(I_{X′}, I_X⁻ ⊕ I_{X′′})`, obtained
by first removing the nonzero-degree maps and then removing the maps into the `q` hyperbolic
planes. -/
def splitting (D : DoubleLiftData X'' q Y Y' Y'') :
    IsotropicSplitting ((fromBlocks (-V.gram) 0 0 V''.gram) ⊗ₖ V'.gram⁻¹ᵀ)
      ((fromBlocks (-1 : Matrix X X E) 0 0 (1 : Matrix X'' X'' E)) ⊗ₖ (1 : Matrix X' X' E))
      ({i : (ι ⊕ ι'') × ι' // 0 < Sum.elim Y.grade Y''.grade i.1 + -Y'.grade i.2} ⊕ q × X') :=
  have hA : (fromBlocks (-V.gram) 0 0 V''.gram).IsHermitian :=
    V.isHermitian_gram.neg.fromBlocks conjTranspose_zero V''.isHermitian_gram
  have huA : IsUnit (fromBlocks (-V.gram) 0 0 V''.gram) :=
    isUnit_fromBlocks_zero₂₁.2 ⟨V.isUnit_gram.neg, V''.isUnit_gram⟩
  have hH : (fromBlocks (-1 : Matrix X X E) 0 0 (1 : Matrix X'' X'' E)).IsHermitian :=
    isHermitian_one.neg.fromBlocks conjTranspose_zero isHermitian_one
  have hu : IsUnit (fromBlocks (-1 : Matrix X X E) 0 0 (1 : Matrix X'' X'' E)) :=
    isUnit_fromBlocks_zero₂₁.2 ⟨isUnit_one.neg, isUnit_one⟩
  (D.homZeroPart.splitting
    (by rw [IsHermitian, conjTranspose_kronecker, hA.eq, V'.isHermitian_gram.inv.transpose.eq])
    (Matrix.IsUnit.kronecker huA ((isUnit_transpose _).2 (isUnit_nonsing_inv_iff.2 V'.isUnit_gram)))
    (Matrix.IsUnit.kronecker (isUnit_fromBlocks_zero₂₁.2 ⟨isUnit_JD, hu⟩) isUnit_one)).comp
    (((IsotropicSplitting.removePlanes q hH hu).kroneckerTarget
      (isHermitian_one (n := X') (α := E)) isUnit_one).copy
      (by simp only [inv_one, transpose_one]) (by simp only [inv_one, transpose_one]))

end DoubleLiftData

/-! ### Helper lemmas for the middle and last pairs -/

omit [Fintype X] in
private theorem n_ne_zero_and_star_eq_of_odd {Y : V.gram.Grading X s N c} (hs : Odd s) :
    N ≠ 0 ∧ star N = N := by
  let a : Fin s := ⟨s / 2, by obtain ⟨k, rfl⟩ := hs; omega⟩
  have ha : a.rev = a := by ext; simp only [Fin.val_rev, a]; obtain ⟨k, rfl⟩ := hs; omega
  have hdiag : V.gram (Y.indexEquiv.symm (.inr a)) (Y.indexEquiv.symm (.inr a)) = -N := by
    simp [Y.gram_apply, ha]
  have hstar : star N = N := by
    have h := congrFun (congrFun V.isHermitian_gram.eq (Y.indexEquiv.symm (.inr a)))
      (Y.indexEquiv.symm (.inr a))
    rw [conjTranspose_apply, hdiag, star_neg, neg_inj] at h
    exact h
  exact ⟨((Y.isUnit_gram_iff.1 V.isUnit_gram).resolve_left (Nat.not_even_iff_odd.2 hs)).ne_zero,
    hstar⟩

omit [Fintype X] [Fintype X₀] in
private theorem pairsOppositeWeights_fromBlocks_neg (Y : V.gram.Grading X s N c)
    (Y'' : V''.gram.Grading X₀ s'' N c'') :
    (fromBlocks (-V.gram) 0 0 V''.gram).PairsOppositeWeights (Sum.elim Y.grade Y''.grade) := by
  refine .of_apply_eq_zero ?_
  rintro (i | i) (l | l) h
  · simpa using Y.gram_apply_eq_zero_of_grade_add_ne_zero h
  · simp
  · simp
  · simpa using Y''.gram_apply_eq_zero_of_grade_add_ne_zero h

private theorem besselLeviSection_ratCoord_eq_fst (Y : V.gram.Grading X s N c)
    (g : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    ((V.frame.1 * (V.besselLeviSection Y g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 *
      V.frame.1⁻¹ : GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)) =
      (fromBlocks
        ((g : GL X (InfiniteAdeleRing E) × GL X 𝔸ᶠ[E]).1 : Matrix X X (InfiniteAdeleRing E))
        0 0 (1 : Matrix (Fin s) (Fin s) (InfiniteAdeleRing E))).submatrix
        Y.indexEquiv Y.indexEquiv := by
  refine Matrix.ext fun i j ↦ ?_
  have h := congrFun (congrFun (V.coe_infiniteGradedCoords Y (V.besselLeviSection Y g))
    (Y.indexEquiv i)) (Y.indexEquiv j)
  simp only [submatrix_apply, Equiv.symm_apply_apply, infiniteGradedCoords_besselLeviSection,
    coe_gradedInclusion, coe_unitaryEquivOfEq, adelicUnitaryGroup.coe_infinitePart] at h
  exact h.symm

private theorem besselLeviSection_ratCoord_eq_snd (Y : V.gram.Grading X s N c)
    (g : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    ((V.frame.2 * (V.besselLeviSection Y g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 *
      V.frame.2⁻¹ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) =
      (fromBlocks
        ((g : GL X (InfiniteAdeleRing E) × GL X 𝔸ᶠ[E]).2 : Matrix X X 𝔸ᶠ[E])
        0 0 (1 : Matrix (Fin s) (Fin s) 𝔸ᶠ[E])).submatrix
        Y.indexEquiv Y.indexEquiv := by
  refine Matrix.ext fun i j ↦ ?_
  have h := congrFun (congrFun (V.coe_finiteGradedCoords Y (V.besselLeviSection Y g))
    (Y.indexEquiv i)) (Y.indexEquiv j)
  simp only [submatrix_apply, Equiv.symm_apply_apply, finiteGradedCoords_besselLeviSection,
    coe_gradedInclusion, coe_unitaryEquivOfEq, adelicUnitaryGroup.coe_finitePart] at h
  exact h.symm

omit [Fintype X] [Fintype X'] in
private theorem formAdjoint_stringMap_apply_mid {Y : V.gram.Grading X (s' + 1) N c}
    {Y' : V'.gram.Grading X' s' N c} (hc : star c = c) (hs' : Even s') (hs'0 : 0 < s')
    (i : ι) (l : ι')
    (hi : Y.indexEquiv i = .inr ⟨s' / 2, by omega⟩) :
    formAdjoint V.gram V'.gram (Y.stringMap Y') i l =
      if Y'.indexEquiv l = .inr ⟨(s' - 1) / 2, by omega⟩ then c else 0 := by
  have ⟨hN, hNstar⟩ := n_ne_zero_and_star_eq_of_odd (Y := Y) hs'.add_one
  -- `X` and `X'` are finite, as they embed in `ι` and `ι'`
  let : Fintype X := @Fintype.sumLeft X (Fin (s' + 1)) (Fintype.ofEquiv ι Y.indexEquiv)
  let : Fintype X' := @Fintype.sumLeft X' (Fin s') (Fintype.ofEquiv ι' Y'.indexEquiv)
  rw [Matrix.Grading.formAdjoint_stringMap, submatrix_apply, hi, formAdjoint_def,
    inv_gradedGram (mul_inv_cancel₀ hN), Matrix.mul_assoc, gradedGram_mul_apply_inr]
  set mid : Fin (s' + 1) := ⟨s' / 2, by omega⟩
  have hmid : mid.rev = mid := by
    ext; simp only [Fin.val_rev, mid]; obtain ⟨k, rfl⟩ := hs'; omega
  rw [hmid, gradedGram_inr_inr, ite_eq_left hmid, ite_eq_left rfl]
  rcases hl : Y'.indexEquiv l with x | b
  · simp [Matrix.mul_apply]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single (Sum.inr b.rev)]
    · have hbreq : b.rev ≠ b := (Fin.ne_rev_of_even b hs').symm
      rw [gradedGram_inr_inr, Fin.rev_rev, ite_eq_left rfl, ite_eq_right hbreq, mul_one,
        conjTranspose_apply, stringMap_inr_inr]
      by_cases hb : b = ⟨(s' - 1) / 2, by omega⟩
      · have hcast : mid = b.rev.castSucc := by
          ext; simp only [Fin.val_castSucc, Fin.val_rev, hb, mid]; obtain ⟨k, rfl⟩ := hs'; omega
        have hcoeff : stringMapCoeff s' N c (s' / 2) = -N * c := by
          obtain ⟨k, rfl⟩ := hs'
          simp [stringMapCoeff_def, ite_eq_right (by omega : ¬ 2 * ((k + k) / 2) < k + k),
            ite_eq_left (by omega : 2 * ((k + k) / 2) = k + k)]
        rw [ite_eq_left hcast, ite_eq_left (congrArg Sum.inr hb),
          show (mid : ℕ) = s' / 2 from rfl, hcoeff, star_mul, star_neg, hNstar, hc]
        field_simp [hN]
      · have hcast : mid ≠ b.rev.castSucc := by
          intro h; apply hb; ext; dsimp only
          have hv : s' / 2 = (b.rev : ℕ) := congrArg Fin.val h
          rw [Fin.val_rev] at hv; obtain ⟨k, rfl⟩ := hs'; have := b.isLt; omega
        rw [ite_eq_right hcast, ite_eq_right (fun h ↦ hb (Sum.inr.inj h)), star_zero, mul_zero]
    · intro z hz; rcases z with y | d
      · simp
      · rw [gradedGram_inr_inr,
          ite_eq_right (fun hd ↦ hz (congrArg Sum.inr (by rw [← hd, Fin.rev_rev]))), mul_zero]

omit [Fintype X] [Fintype X'] in
private theorem formAdjoint_stringMap_apply_inl {Y : V.gram.Grading X (s' + 1) N c}
    {Y' : V'.gram.Grading X' s' N c} (i : ι) (l : ι') (x : X) (hi : Y.indexEquiv i = .inl x) :
    formAdjoint V.gram V'.gram (Y.stringMap Y') i l = 0 := by
  obtain rfl := Y.indexEquiv.symm_apply_eq.2 hi.symm
  rw [← Y.gram_mul_apply_symm_inl (formAdjoint _ _ _), formAdjoint_def, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 V.isUnit_gram)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases hj : Y'.indexEquiv j with y | b <;> simp [Matrix.Grading.stringMap_def, hj]

/-! ### The middle pair (`s ≠ 1`) -/

private def middleInclMat (Y : V.gram.Grading X s N c) (Y'' : V''.gram.Grading X₀ s'' N c'')
    (hz : s / 2 < s) (hz' : s'' / 2 < s'') : Matrix (ι ⊕ ι'') ((Unit ⊕ Unit) ⊕ X ⊕ X₀) E :=
  let z : ι ⊕ ι'' := Sum.inl (Y.indexEquiv.symm (.inr ⟨s / 2, hz⟩))
  let z' : ι ⊕ ι'' := Sum.inr (Y''.indexEquiv.symm (.inr ⟨s'' / 2, hz'⟩))
  let j : X ⊕ X₀ → ι ⊕ ι'' :=
    Sum.map (fun x ↦ Y.indexEquiv.symm (.inl x)) (fun x ↦ Y''.indexEquiv.symm (.inl x))
  of fun a b ↦ match b with
    | .inl (.inl ()) => if a = z then (2 * N)⁻¹ else if a = z' then -(2 * N)⁻¹ else 0
    | .inl (.inr ()) => if a = z then 1 else if a = z' then 1 else 0
    | .inr x => if a = j x then 1 else 0

private theorem middleInclMat_intertwines {R : Type*} [CommRing R] (f : E →+* R)
    (Y : V.gram.Grading X s N c) (Y'' : V''.gram.Grading X₀ s'' N c'')
    (hz : s / 2 < s) (hz' : s'' / 2 < s'') (G : Matrix X X R) (K : Matrix X₀ X₀ R) :
    fromBlocks ((fromBlocks G 0 0 (1 : Matrix (Fin s) (Fin s) R)).submatrix Y.indexEquiv
        Y.indexEquiv) 0 0
      ((fromBlocks K 0 0 (1 : Matrix (Fin s'') (Fin s'') R)).submatrix Y''.indexEquiv
        Y''.indexEquiv) * (middleInclMat Y Y'' hz hz').map f =
      (middleInclMat Y Y'' hz hz').map f *
        fromBlocks (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R) 0 0 (fromBlocks G 0 0 K) := by
  ext a b
  rcases a with i | i <;> rcases b with ((⟨⟩ | ⟨⟩) | x | x)
  · rcases Y.indexEquiv.symm.surjective i with ⟨y | d, rfl⟩ <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, middleInclMat, Matrix.one_apply, apply_ite f]
  · rcases Y.indexEquiv.symm.surjective i with ⟨y | d, rfl⟩ <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, middleInclMat, Matrix.one_apply, apply_ite f]
  · rcases Y.indexEquiv.symm.surjective i with ⟨y | d, rfl⟩ <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, middleInclMat, apply_ite f]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, middleInclMat]
  · rcases Y''.indexEquiv.symm.surjective i with ⟨y | d, rfl⟩ <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, middleInclMat, Matrix.one_apply, apply_ite f]
    split_ifs <;> simp
  · rcases Y''.indexEquiv.symm.surjective i with ⟨y | d, rfl⟩ <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, middleInclMat, Matrix.one_apply, apply_ite f]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, middleInclMat]
  · rcases Y''.indexEquiv.symm.surjective i with ⟨y | d, rfl⟩ <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, middleInclMat, apply_ite f]

private def middleIdx (Y : V.gram.Grading X s N c) (Y'' : V''.gram.Grading X₀ s'' N c'')
    (hz : s / 2 < s) (hz' : s'' / 2 < s'') : (Unit ⊕ Unit) ⊕ X ⊕ X₀ → ι ⊕ ι'' :=
  Sum.elim
    (Sum.elim (fun _ ↦ Sum.inl (Y.indexEquiv.symm (.inr ⟨s / 2, hz⟩)))
      (fun _ ↦ Sum.inr (Y''.indexEquiv.symm (.inr ⟨s'' / 2, hz'⟩))))
    (Sum.map (fun x ↦ Y.indexEquiv.symm (.inl x)) (fun x ↦ Y''.indexEquiv.symm (.inl x)))

omit [Fintype X] [Fintype X₀] in
private theorem middleIdx_injective (Y : V.gram.Grading X s N c)
    (Y'' : V''.gram.Grading X₀ s'' N c'') (hz : s / 2 < s) (hz' : s'' / 2 < s'') :
    Function.Injective (middleIdx Y Y'' hz hz') := by
  rintro ((⟨⟩ | ⟨⟩) | x | x) ((⟨⟩ | ⟨⟩) | y | y) h <;>
    simp only [middleIdx, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Equiv.apply_eq_iff_eq] at h ⊢
  all_goals exact h

omit [Fintype X] [Fintype X₀] in
private theorem middleIdx_mem_range_iff (Y : V.gram.Grading X s N c)
    (Y'' : V''.gram.Grading X₀ s'' N c'') (hodd : Odd s) (hs'' : s'' = s - 2) (hs : s ≠ 1)
    (hz : s / 2 < s) (hz' : s'' / 2 < s'') (a : ι ⊕ ι'') :
    a ∈ Set.range (middleIdx Y Y'' hz hz') ↔ Sum.elim Y.grade Y''.grade a = 0 := by
  rcases a with i | i
  · rcases Y.indexEquiv.symm.surjective i with ⟨x | b, rfl⟩
    · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨.inr (.inl x), by simp [middleIdx]⟩⟩
    · rw [Sum.elim_inl, Y.grade_symm_inr]
      refine ⟨?_, fun hb ↦ ⟨.inl (.inl ()), ?_⟩⟩
      · rintro ⟨((⟨⟩ | ⟨⟩) | x | x), h⟩
        · have hb : (⟨s / 2, hz⟩ : Fin s) = b :=
            Sum.inr.inj (Y.indexEquiv.symm.injective (Sum.inl.inj h))
          rw [← hb]; dsimp only; obtain ⟨k, rfl⟩ := hodd; omega
        · simp [middleIdx] at h
        · simp [middleIdx] at h
        · simp [middleIdx] at h
      · refine congrArg Sum.inl (congrArg Y.indexEquiv.symm (congrArg Sum.inr (Fin.ext ?_)))
        dsimp only; obtain ⟨k, rfl⟩ := hodd; omega
  · rcases Y''.indexEquiv.symm.surjective i with ⟨x | b, rfl⟩
    · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨.inr (.inr x), by simp [middleIdx]⟩⟩
    · rw [Sum.elim_inr, Y''.grade_symm_inr]
      refine ⟨?_, fun hb ↦ ⟨.inl (.inr ()), ?_⟩⟩
      · rintro ⟨((⟨⟩ | ⟨⟩) | x | x), h⟩
        · simp [middleIdx] at h
        · have hb : (⟨s'' / 2, hz'⟩ : Fin s'') = b :=
            Sum.inr.inj (Y''.indexEquiv.symm.injective (Sum.inr.inj h))
          rw [← hb]; dsimp only; obtain ⟨k, rfl⟩ := hodd; omega
        · simp [middleIdx] at h
        · simp [middleIdx] at h
      · refine congrArg Sum.inr (congrArg Y''.indexEquiv.symm (congrArg Sum.inr (Fin.ext ?_)))
        dsimp only; obtain ⟨k, rfl⟩ := hodd; omega

private def middleZeroPart (Y : V.gram.Grading X s N c) (Y'' : V''.gram.Grading X₀ s'' N c'')
    (hodd : Odd s) (hs'' : s'' = s - 2) (hs : s ≠ 1) :
    GradeZeroPart (fromBlocks (-V.gram) 0 0 V''.gram)
      (fromBlocks (JD Unit E) 0 0 (fromBlocks (-1 : Matrix X X E) 0 0 (1 : Matrix X₀ X₀ E)))
      (Sum.elim Y.grade Y''.grade) :=
  have hz : s / 2 < s := by obtain ⟨k, rfl⟩ := hodd; omega
  have hz' : s'' / 2 < s'' := by obtain ⟨k, rfl⟩ := hodd; omega
  have hNboth := n_ne_zero_and_star_eq_of_odd (V := V) (Y := Y) hodd
  { ι := middleInclMat Y Y'' hz hz'
    nonempty_equiv := ⟨(Equiv.ofInjective _ (middleIdx_injective Y Y'' hz hz')).trans
      (Equiv.subtypeEquivRight (middleIdx_mem_range_iff Y Y'' hodd hs'' hs hz hz'))⟩
    ι_apply_eq_zero := fun a b ha ↦ by
      rcases b with ((⟨⟩ | ⟨⟩) | x | x) <;> simp only [middleInclMat, of_apply]
      · split_ifs with h1 h2
        · subst h1; simp at ha; obtain ⟨k, rfl⟩ := hodd; omega
        · subst h2; simp at ha; obtain ⟨k, rfl⟩ := hodd; omega
        · rfl
      · split_ifs with h1 h2
        · subst h1; simp at ha; obtain ⟨k, rfl⟩ := hodd; omega
        · subst h2; simp at ha; obtain ⟨k, rfl⟩ := hodd; omega
        · rfl
      · split_ifs with h1
        · subst h1; simp at ha
        · rfl
      · split_ifs with h1
        · subst h1; simp at ha
        · rfl
    gram_ιι := by
      have hmidV : (⟨s / 2, hz⟩ : Fin s).rev = ⟨s / 2, hz⟩ := by
        ext; simp only [Fin.val_rev]; obtain ⟨k, rfl⟩ := hodd; omega
      have hmidV'' : (⟨s'' / 2, hz'⟩ : Fin s'').rev = ⟨s'' / 2, hz'⟩ := by
        ext; simp only [Fin.val_rev]; obtain ⟨k, rfl⟩ := hodd; omega
      have hN : N ≠ 0 := hNboth.1
      have hNstar' : IsCMField.complexConj E N = N := hNboth.2
      have h2star : IsCMField.complexConj E 2 = 2 := map_ofNat _ 2
      have htwo : (2 : E) ≠ 0 := two_ne_zero
      ext a b
      rcases a with ((⟨⟩ | ⟨⟩) | x | x) <;> rcases b with ((⟨⟩ | ⟨⟩) | y | y) <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, middleInclMat, JD, Y.gram_apply,
          Y''.gram_apply, hmidV, hmidV'', hNstar', h2star, Matrix.one_apply, eq_comm,
          apply_ite (IsCMField.complexConj E)]
      all_goals field_simp [hN, htwo]
      all_goals ring
    pairsOppositeWeights := pairsOppositeWeights_fromBlocks_neg Y Y'' }

omit [Fintype X] [Fintype X₀] in
private theorem middleZeroPart_ι (Y : V.gram.Grading X s N c)
    (Y'' : V''.gram.Grading X₀ s'' N c'') (hodd : Odd s) (hs'' : s'' = s - 2) (hs : s ≠ 1) :
    (middleZeroPart Y Y'' hodd hs'' hs).ι =
      middleInclMat Y Y'' (by obtain ⟨k, rfl⟩ := hodd; omega)
        (by obtain ⟨k, rfl⟩ := hodd; omega) :=
  rfl

private def middleGradeOne (Y' : V'.gram.Grading X' s' N c) (hs' : s' / 2 - 1 < s')
    (hgrade : (s' : ℤ) - 1 - 2 * ((s' / 2 - 1 : ℕ) : ℤ) = 1) :
    Unit ↪ {l : ι' // Y'.grade l = 1} :=
  ⟨fun _ ↦ ⟨Y'.indexEquiv.symm (.inr ⟨s' / 2 - 1, hs'⟩), by simp [hgrade]⟩, fun ⟨⟩ ⟨⟩ _ ↦ rfl⟩

omit [Fintype X'] in
private theorem middleGradeOne_apply (Y' : V'.gram.Grading X' s' N c) (hs' : s' / 2 - 1 < s')
    (hgrade : (s' : ℤ) - 1 - 2 * ((s' / 2 - 1 : ℕ) : ℤ) = 1) (u : Unit) :
    (middleGradeOne Y' hs' hgrade u).val = Y'.indexEquiv.symm (.inr ⟨s' / 2 - 1, hs'⟩) :=
  rfl

omit [Fintype X] [Fintype X'] [Fintype X₀] in
private theorem middle_stackedStringMap_apply {Y : V.gram.Grading X s N c}
    {Y' : V'.gram.Grading X' s' N c} {Y'' : V''.gram.Grading X₀ s'' N c''}
    (hstring : HasConsecutiveStrings Y Y' Y'') (hs : s ≠ 1) (hc : star c = c)
    (hz : s / 2 < s) (hz' : s'' / 2 < s'') (hs' : s' / 2 - 1 < s')
    (hgrade : (s' : ℤ) - 1 - 2 * ((s' / 2 - 1 : ℕ) : ℤ) = 1)
    (a : (Unit ⊕ Unit) ⊕ X ⊕ X₀) (l : ι') :
    hstring.stackedStringMap (middleIdx Y Y'' hz hz' a) l =
      ∑ k : Unit, if l = (middleGradeOne Y' hs' hgrade k).val then
        middleInclMat Y Y'' hz hz' (middleIdx Y Y'' hz hz' a) (Sum.inl (Sum.inr k)) * c else 0 := by
  have ⟨hodd, hm, hl⟩ := hstring
  have hs'pos : 0 < s' := by obtain ⟨k, rfl⟩ := hodd; omega
  have hs'succ : s' = s'' + 1 := by obtain ⟨k, rfl⟩ := hodd; omega
  have hmid_eq : (s' - 1) / 2 = s' / 2 - 1 := by obtain ⟨k, rfl⟩ := hodd; omega
  have hmid_eq' : s'' / 2 = s' / 2 - 1 := by obtain ⟨k, rfl⟩ := hodd; omega
  rcases a with ((⟨⟩ | ⟨⟩) | x | x)
  · dsimp only [middleIdx, middleInclMat, Sum.elim_inl, of_apply]
    rw [HasConsecutiveStrings.stackedStringMap_inl, Finset.univ_unique,
      Finset.sum_singleton, middleGradeOne_apply, ite_eq_left rfl, one_mul]
    have hcast : (hstring.length_eq_succ ▸ Y).indexEquiv
        (Y.indexEquiv.symm (.inr ⟨s / 2, hz⟩)) = .inr ⟨s' / 2, by omega⟩ := by
      have heq := hstring.length_eq_succ
      subst heq; simp only [Equiv.apply_symm_apply, Sum.inr.injEq, Fin.ext_iff]
      obtain ⟨k, hk⟩ := hodd; omega
    rw [formAdjoint_stringMap_apply_mid hc hstring.even_length_middle
      hs'pos _ _ hcast]
    simp only [hmid_eq, Equiv.eq_symm_apply]
  · dsimp only [middleIdx, middleInclMat, Sum.elim_inl, Sum.elim_inr, of_apply]
    rw [HasConsecutiveStrings.stackedStringMap_inr, dite_eq_left hs'succ, Finset.univ_unique,
      Finset.sum_singleton, middleGradeOne_apply, ite_eq_right Sum.inr_ne_inl,
      ite_eq_left rfl, one_mul, Matrix.Grading.stringMap_def, submatrix_apply,
      Equiv.apply_symm_apply]
    have hcast' : ∀ w, (hs'succ ▸ Y').indexEquiv w =
        Sum.map id (Fin.cast hs'succ) (Y'.indexEquiv w) := fun w ↦ by cases hs'succ; simp
    rw [hcast']
    rcases hl' : Y'.indexEquiv l with y | b
    · simp [Equiv.eq_symm_apply, hl']
    · simp only [Sum.map_inr, stringMap_inr_inr, Equiv.eq_symm_apply, hl', Sum.inr.injEq,
        Fin.ext_iff, Fin.val_cast, Fin.val_castSucc, hmid_eq']
      split_ifs with h1
      · have hnot : ¬ Even s'' := by
          obtain ⟨k, rfl⟩ := hodd
          exact Nat.not_even_iff_odd.mpr ⟨k - 1, by omega⟩
        rw [h1, stringMapCoeff_def, ite_eq_right hnot,
          ite_eq_left (by obtain ⟨k, rfl⟩ := hodd; omega)]
      · rfl
  · dsimp only [middleIdx, middleInclMat, Sum.elim_inr, Sum.map_inl, of_apply]
    rw [HasConsecutiveStrings.stackedStringMap_inl, Finset.univ_unique, Finset.sum_singleton]
    simp only [Sum.inl.injEq, Equiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, zero_mul, ite_self]
    have hcast : (hstring.length_eq_succ ▸ Y).indexEquiv (Y.indexEquiv.symm (.inl x)) = .inl x := by
      cases hstring.length_eq_succ; simp
    exact formAdjoint_stringMap_apply_inl _ _ x hcast
  · dsimp only [middleIdx, middleInclMat, Sum.elim_inr, Sum.map_inr, of_apply]
    rw [HasConsecutiveStrings.stackedStringMap_inr, dite_eq_left hs'succ, Finset.univ_unique,
      Finset.sum_singleton]
    simp only [Sum.inr.injEq, Equiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, zero_mul,
      ite_self, Matrix.Grading.stringMap_def, submatrix_apply, Equiv.apply_symm_apply]
    cases hs'succ; simp

/-- The **middle pair** (`s ≠ 1`) of consecutive edges `Y → Y′ → Y′′`: `X′′ = X₀`, `embX = id`, and
one hyperbolic plane spanned by `(z − z′)/(2N)` and `z + z′`, where `z` and `z′` are the middle
string vectors of `V` and `V′′`. -/
def middleDoubleLift (Y : V.gram.Grading X s N c) (Y' : V'.gram.Grading X' s' N c)
    (Y'' : V''.gram.Grading X₀ s'' N c'') (hstring : HasConsecutiveStrings Y Y' Y'')
    (hcard : Even (Fintype.card ι + Fintype.card ι'')) (hs : s ≠ 1) (hc : star c = c) :
    DoubleLiftData X₀ Unit Y Y' Y'' :=
  have hodd : Odd s := hstring.odd_length
  have hm : s' = s - 1 := hstring.length_middle
  have hl : s'' = s' - 1 := hstring.length_last
  have hs'' : s'' = s - 2 := by omega
  { toHasConsecutiveStrings := hstring
    zeroPart := middleZeroPart Y Y'' hodd hs'' hs
    even_card_add := hcard
    embX := MonoidHom.id _
    det_embX := fun _ ↦ rfl
    intertwines_fst := fun g k ↦ by
      rw [besselLeviSection_ratCoord_eq_fst, besselLeviSection_ratCoord_eq_fst]
      exact middleInclMat_intertwines (algebraMap E (InfiniteAdeleRing E)) Y Y'' _ _ _ _
    intertwines_snd := fun g k ↦ by
      rw [besselLeviSection_ratCoord_eq_snd, besselLeviSection_ratCoord_eq_snd]
      exact middleInclMat_intertwines (algebraMap E 𝔸ᶠ[E]) Y Y'' _ _ _ _
    gradeOne := middleGradeOne Y' (by obtain ⟨k, rfl⟩ := hodd; omega)
      (by obtain ⟨k, rfl⟩ := hodd; omega)
    stackedStringMap_apply := fun i l hi ↦ by
      have hz : s / 2 < s := by obtain ⟨k, rfl⟩ := hodd; omega
      have hz' : s'' / 2 < s'' := by obtain ⟨k, rfl⟩ := hodd; omega
      obtain ⟨a, rfl⟩ := (middleIdx_mem_range_iff Y Y'' hodd hs'' hs hz hz' i).2 hi
      rw [middleZeroPart_ι]
      exact middle_stackedStringMap_apply hstring hs hc _ _ _ _ a l }

/-! ### The last pair (`s = 1`) -/

private def lastIdx (Y : V.gram.Grading X s N c) (Y'' : V''.gram.Grading X₀ s'' N c'')
    (hz : 0 < s) : (Empty ⊕ Empty) ⊕ X ⊕ X₀ ⊕ Unit → ι ⊕ ι'' :=
  Sum.elim (Sum.elim Empty.elim Empty.elim)
    (Sum.elim (fun x ↦ Sum.inl (Y.indexEquiv.symm (.inl x)))
      (Sum.elim (fun x ↦ Sum.inr (Y''.indexEquiv.symm (.inl x)))
        (fun _ ↦ Sum.inl (Y.indexEquiv.symm (.inr ⟨0, hz⟩)))))

private def lastInclMat (Y : V.gram.Grading X s N c) (Y'' : V''.gram.Grading X₀ s'' N c'')
    (hz : 0 < s) (p : E) : Matrix (ι ⊕ ι'') ((Empty ⊕ Empty) ⊕ X ⊕ X₀ ⊕ Unit) E :=
  of fun a b ↦ if a = lastIdx Y Y'' hz b then
    match b with
    | .inr (.inr (.inr ())) => p⁻¹
    | _ => 1
  else 0

private theorem lastInclMat_intertwines {R : Type*} [CommRing R] (f : E →+* R)
    (Y : V.gram.Grading X s N c) (Y'' : V''.gram.Grading X₀ s'' N c'')
    (hz : 0 < s) (p : E) (G : Matrix X X R) (K : Matrix X₀ X₀ R) :
    fromBlocks ((fromBlocks G 0 0 (1 : Matrix (Fin s) (Fin s) R)).submatrix Y.indexEquiv
        Y.indexEquiv) 0 0
      ((fromBlocks K 0 0 (1 : Matrix (Fin s'') (Fin s'') R)).submatrix Y''.indexEquiv
        Y''.indexEquiv) * (lastInclMat Y Y'' hz p).map f =
      (lastInclMat Y Y'' hz p).map f *
        fromBlocks (1 : Matrix (Empty ⊕ Empty) (Empty ⊕ Empty) R) 0 0
          (fromBlocks G 0 0 (fromBlocks K 0 0 (1 : Matrix Unit Unit R))) := by
  ext a b
  rcases a with i | i <;> rcases b with ((e | e) | x | x | ⟨⟩)
  all_goals try exact Empty.elim e
  · rcases Y.indexEquiv.symm.surjective i with ⟨y | d, rfl⟩ <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, lastInclMat, lastIdx, apply_ite f]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, lastInclMat, lastIdx]
  · rcases Y.indexEquiv.symm.surjective i with ⟨y | d, rfl⟩ <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, lastInclMat, lastIdx, Matrix.one_apply,
        eq_comm, apply_ite f]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, lastInclMat, lastIdx]
  · rcases Y''.indexEquiv.symm.surjective i with ⟨y | d, rfl⟩ <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, lastInclMat, lastIdx, apply_ite f]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, lastInclMat, lastIdx]

omit [Fintype X] [Fintype X₀] in
private theorem lastIdx_injective (Y : V.gram.Grading X s N c)
    (Y'' : V''.gram.Grading X₀ s'' N c'') (hz : 0 < s) :
    Function.Injective (lastIdx Y Y'' hz) := by
  rintro ((e | e) | x | x | ⟨⟩) ((e' | e') | y | y | ⟨⟩) h
  all_goals try exact Empty.elim e
  all_goals try exact Empty.elim e'
  all_goals simp only [lastIdx, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, Equiv.apply_eq_iff_eq] at h ⊢
  all_goals exact h

omit [Fintype X] [Fintype X₀] in
private theorem lastIdx_mem_range_iff (Y : V.gram.Grading X s N c)
    (Y'' : V''.gram.Grading X₀ s'' N c'') (hz : 0 < s) (hs : s = 1) (hs'' : s'' = 0)
    (a : ι ⊕ ι'') :
    a ∈ Set.range (lastIdx Y Y'' hz) ↔ Sum.elim Y.grade Y''.grade a = 0 := by
  rcases a with i | i
  · rcases hi : Y.indexEquiv i with x | b
    · have hi' : i = Y.indexEquiv.symm (.inl x) :=
        (Y.indexEquiv.symm_apply_eq.mpr hi.symm).symm
      exact ⟨fun _ ↦ by simp [hi'], fun _ ↦ ⟨.inr (.inl x), by simp [lastIdx, hi']⟩⟩
    · have hb : b = ⟨0, hz⟩ := by ext; omega
      have hi' : i = Y.indexEquiv.symm (.inr ⟨0, hz⟩) :=
        (Y.indexEquiv.symm_apply_eq.mpr (hb ▸ hi).symm).symm
      exact ⟨fun _ ↦ by simp [hi', hs],
        fun _ ↦ ⟨.inr (.inr (.inr ())), by simp [lastIdx, hi']⟩⟩
  · rcases hi : Y''.indexEquiv i with x | b
    · have hi' : i = Y''.indexEquiv.symm (.inl x) :=
        (Y''.indexEquiv.symm_apply_eq.mpr hi.symm).symm
      exact ⟨fun _ ↦ by simp [hi'], fun _ ↦ ⟨.inr (.inr (.inl x)), by simp [lastIdx, hi']⟩⟩
    · exact (Nat.not_lt_zero _ (show (b : ℕ) < 0 by omega)).elim

private def lastZeroPart (Y : V.gram.Grading X s N c) (Y'' : V''.gram.Grading X₀ s'' N c'')
    {p : E} (hp : p * star p = N) (hs : s = 1) (hs'' : s'' = 0) :
    GradeZeroPart (fromBlocks (-V.gram) 0 0 V''.gram)
      (fromBlocks (JD Empty E) 0 0
        (fromBlocks (-1 : Matrix X X E) 0 0 (1 : Matrix (X₀ ⊕ Unit) (X₀ ⊕ Unit) E)))
      (Sum.elim Y.grade Y''.grade) :=
  have hz : 0 < s := by omega
  have hN : N ≠ 0 := (n_ne_zero_and_star_eq_of_odd (V := V) (Y := Y) ⟨0, by omega⟩).1
  have hp_ne : p ≠ 0 := fun h0 ↦ hN (by rw [← hp, h0, zero_mul])
  { ι := lastInclMat Y Y'' hz p
    nonempty_equiv := ⟨(Equiv.ofInjective _ (lastIdx_injective Y Y'' hz)).trans
      (Equiv.subtypeEquivRight (lastIdx_mem_range_iff Y Y'' hz hs hs''))⟩
    ι_apply_eq_zero := fun a _ ha ↦ by
      exfalso
      rcases a with i | i
      · rcases hi : Y.indexEquiv i with x | b
        · have hi' : i = Y.indexEquiv.symm (.inl x) :=
            (Y.indexEquiv.symm_apply_eq.mpr hi.symm).symm
          simp [hi'] at ha
        · have hb : (b : ℕ) = 0 := by omega
          have hi' : i = Y.indexEquiv.symm (.inr b) :=
            (Y.indexEquiv.symm_apply_eq.mpr hi.symm).symm
          simp [hi', hs, hb] at ha
      · rcases hi : Y''.indexEquiv i with x | b
        · have hi' : i = Y''.indexEquiv.symm (.inl x) :=
            (Y''.indexEquiv.symm_apply_eq.mpr hi.symm).symm
          simp [hi'] at ha
        · exact Nat.not_lt_zero _ (show (b : ℕ) < 0 by omega)
    gram_ιι := by
      have h0rev : (⟨0, hz⟩ : Fin s).rev = ⟨0, hz⟩ := by ext; simp [Fin.val_rev, hs]
      have hstar_ne : star p ≠ 0 := by simpa using hp_ne
      have hunit : (IsCMField.complexConj E p)⁻¹ * N * p⁻¹ = 1 := by
        rw [show IsCMField.complexConj E p = star p from rfl, ← hp]
        field_simp [hp_ne, hstar_ne]
      ext a b
      rcases a with ((e | e) | x | x | ⟨⟩) <;> rcases b with ((e' | e') | y | y | ⟨⟩)
      all_goals try exact Empty.elim e
      all_goals try exact Empty.elim e'
      all_goals
        simp [Matrix.mul_apply, Fintype.sum_sum_type, lastInclMat, lastIdx, Y.gram_apply,
          Y''.gram_apply, h0rev, Matrix.one_apply, eq_comm, apply_ite (IsCMField.complexConj E),
          hunit]
    pairsOppositeWeights := pairsOppositeWeights_fromBlocks_neg Y Y'' }

private def lastEmbX (E X₀ : Type*) [Field E] [NumberField E] [IsCMField E]
    [Fintype X₀] [DecidableEq X₀] :
    adelicUnitaryGroup E (1 : X₀ → ℤˣ) →* adelicUnitaryGroup E (1 : X₀ ⊕ Unit → ℤˣ) :=
  (adelicUnitaryGroup.reindexEquivOfEq E (Equiv.refl (X₀ ⊕ Unit))
    (funext fun x ↦ by rcases x with x | x <;> rfl)).toMonoidHom.comp
    ((adelicUnitaryGroup.sumHom E (1 : X₀ → ℤˣ) (1 : Unit → ℤˣ)).comp
      (MonoidHom.inl (adelicUnitaryGroup E (1 : X₀ → ℤˣ))
        (adelicUnitaryGroup E (1 : Unit → ℤˣ))))

private theorem lastEmbX_fst (k : adelicUnitaryGroup E (1 : X₀ → ℤˣ)) :
    ((lastEmbX E X₀ k : GL (X₀ ⊕ Unit) (InfiniteAdeleRing E) × GL (X₀ ⊕ Unit) 𝔸ᶠ[E]).1 :
      Matrix (X₀ ⊕ Unit) (X₀ ⊕ Unit) (InfiniteAdeleRing E)) =
      fromBlocks ((k : GL X₀ (InfiniteAdeleRing E) × GL X₀ 𝔸ᶠ[E]).1 :
        Matrix X₀ X₀ (InfiniteAdeleRing E)) 0 0 1 := by
  rw [lastEmbX, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MonoidHom.inl_apply, adelicUnitaryGroup.coe_reindexEquivOfEq, adelicUnitaryGroup.coe_sumHom]
  simp

private theorem lastEmbX_snd (k : adelicUnitaryGroup E (1 : X₀ → ℤˣ)) :
    ((lastEmbX E X₀ k : GL (X₀ ⊕ Unit) (InfiniteAdeleRing E) × GL (X₀ ⊕ Unit) 𝔸ᶠ[E]).2 :
      Matrix (X₀ ⊕ Unit) (X₀ ⊕ Unit) 𝔸ᶠ[E]) =
      fromBlocks ((k : GL X₀ (InfiniteAdeleRing E) × GL X₀ 𝔸ᶠ[E]).2 :
        Matrix X₀ X₀ 𝔸ᶠ[E]) 0 0 1 := by
  rw [lastEmbX, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MonoidHom.inl_apply, adelicUnitaryGroup.coe_reindexEquivOfEq, adelicUnitaryGroup.coe_sumHom]
  simp

/-- The **last pair** (`s = 1`, `N = p * star p`) of consecutive edges `Y → Y′ → Y′′`: no
hyperbolic plane (`q = Empty`), `X′′ = X₀ ⊕ Unit` with last basis vector `z / p` (`z` the unique
string vector of `V`), and `embX k = diag(k, 1)`. -/
def lastDoubleLift (Y : V.gram.Grading X s N c) (Y' : V'.gram.Grading X' s' N c)
    (Y'' : V''.gram.Grading X₀ s'' N c'') (hstring : HasConsecutiveStrings Y Y' Y'')
    (hcard : Even (Fintype.card ι + Fintype.card ι'')) {p : E} (hp : p * star p = N)
    (hs : s = 1) : DoubleLiftData (X₀ ⊕ Unit) Empty Y Y' Y'' :=
  have hm : s' = 0 := by have := hstring.length_middle; omega
  have hl : s'' = 0 := by have := hstring.length_last; omega
  { toHasConsecutiveStrings := hstring
    zeroPart := lastZeroPart Y Y'' hp hs hl
    even_card_add := hcard
    embX := lastEmbX E X₀
    det_embX := fun k ↦ by
      have hdet1 : GeneralLinearGroup.det
          ((lastEmbX E X₀ k : GL (X₀ ⊕ Unit) (InfiniteAdeleRing E) × GL (X₀ ⊕ Unit) 𝔸ᶠ[E]).1) =
          GeneralLinearGroup.det ((k : GL X₀ (InfiniteAdeleRing E) × GL X₀ 𝔸ᶠ[E]).1) := by
        ext; simp [lastEmbX_fst]
      have hdet2 : GeneralLinearGroup.det
          ((lastEmbX E X₀ k : GL (X₀ ⊕ Unit) (InfiniteAdeleRing E) × GL (X₀ ⊕ Unit) 𝔸ᶠ[E]).2) =
          GeneralLinearGroup.det ((k : GL X₀ (InfiniteAdeleRing E) × GL X₀ 𝔸ᶠ[E]).2) := by
        ext; simp [lastEmbX_snd]
      ext : 2 <;> simp [adelicUnitaryGroup.coe_det, hdet1, hdet2]
    intertwines_fst := fun g k ↦ by
      rw [besselLeviSection_ratCoord_eq_fst, besselLeviSection_ratCoord_eq_fst, lastEmbX_fst]
      exact lastInclMat_intertwines (algebraMap E (InfiniteAdeleRing E)) Y Y'' _ p _ _
    intertwines_snd := fun g k ↦ by
      rw [besselLeviSection_ratCoord_eq_snd, besselLeviSection_ratCoord_eq_snd, lastEmbX_snd]
      exact lastInclMat_intertwines (algebraMap E 𝔸ᶠ[E]) Y Y'' _ p _ _
    gradeOne := Function.Embedding.ofIsEmpty
    stackedStringMap_apply := fun i l hi ↦ by
      have hz : 0 < s := by omega
      obtain ⟨a, rfl⟩ := (lastIdx_mem_range_iff Y Y'' hz hs hl i).2 hi
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rcases a with ((e | e) | x | x | ⟨⟩)
      · exact Empty.elim e
      · exact Empty.elim e
      · dsimp only [lastIdx, Sum.elim_inr, Sum.elim_inl]
        rw [HasConsecutiveStrings.stackedStringMap_inl]
        have hcast : (hstring.length_eq_succ ▸ Y).indexEquiv (Y.indexEquiv.symm (.inl x)) =
            .inl x := by
          cases hstring.length_eq_succ; simp
        exact formAdjoint_stringMap_apply_inl _ _ x hcast
      · dsimp only [lastIdx, Sum.elim_inr, Sum.elim_inl]
        rw [HasConsecutiveStrings.stackedStringMap_inr, dite_eq_right (by omega : ¬ s' = s'' + 1),
          Matrix.zero_apply]
      · dsimp only [lastIdx, Sum.elim_inr]
        rw [HasConsecutiveStrings.stackedStringMap_inl]
        have hlen := hstring.length_eq_succ
        cases hlen
        rw [Matrix.Grading.formAdjoint_stringMap, submatrix_apply, formAdjoint_def]
        have hzero : TauCeti.stringMap X X' s' N c = 0 := by
          ext (y | b) _
          · simp
          · exact (Nat.not_lt_zero _ (show (b : ℕ) < 0 by omega)).elim
        simp [hzero] }

end FramedHermitianSpace

end TauCeti
