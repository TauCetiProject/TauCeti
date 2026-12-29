/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.ConsecutiveStrings
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.GradeZeroPart
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Composition
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Kronecker.Target
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Levi
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import TauCeti.Data.Fin.Rev
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Determinant

/-!
# Pairs of consecutive edges and their grade-zero splittings

Three graded hermitian spaces `V`, `V′`, `V′′` with adelic frames over a CM field `E`, presenting
their Gram matrices as definite parts `X`, `X′`, `X₀` plus strings of lengths `s` (odd),
`s′ = s − 1` and `s′′ = max(s − 2, 0)` with the same constant `N`, and with `Y` and `Y′` sharing
the same generic constant `c`, and with `dim V + dim V′′` even, form a **pair of consecutive edges**
`Y → Y′ → Y′′` (`TauCeti.FramedHermitianSpace.DoubleLiftData`) when accompanied by:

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
pair** (`s ≠ 1`, `star c = c`, `X′′ = X₀`, one hyperbolic plane spanned by `(z − z′)/(2N)` and
`z + z′`, `middleDoubleLift`) and the **last pair** (`s = 1`, `N = p * star p`, no plane,
`X′′ = X₀ ⊕ Unit` with last vector `z/p`, `lastDoubleLift`).

## Main definitions

* `TauCeti.FramedHermitianSpace.DoubleLiftData`: data of a pair of consecutive edges `Y → Y′ → Y′′`.
* `TauCeti.FramedHermitianSpace.DoubleLiftData.homZeroPart`,
  `TauCeti.FramedHermitianSpace.DoubleLiftData.splitting`: the grade-zero part and isotropic
  splitting of `Hom(V′, V⁻ ⊕ V′′)` down to `Hom(I_{X′}, I_X⁻ ⊕ I_{X′′})`.
* `TauCeti.FramedHermitianSpace.middleDoubleLift`,
  `TauCeti.FramedHermitianSpace.lastDoubleLift`: the middle (`s ≠ 1`) and last (`s = 1`) pairs.

## Main results

* `TauCeti.FramedHermitianSpace.DoubleLiftData.ext`: two pairs of consecutive edges with the same
  grade-zero part are equal.
* `TauCeti.FramedHermitianSpace.DoubleLiftData.splitting_k`,
  `TauCeti.FramedHermitianSpace.DoubleLiftData.splitting_l`,
  `TauCeti.FramedHermitianSpace.DoubleLiftData.splitting_ι`: the frames and the core of the
  splitting, in terms of the columns of the inclusion of the grade-zero part.
* `TauCeti.FramedHermitianSpace.middleDoubleLift_zeroPart_ι_inl_inl` and the lemmas after it, and
  `TauCeti.FramedHermitianSpace.lastDoubleLift_zeroPart_ι_inr_inl` and the lemmas after it: the
  bases, embeddings and grade-one vector of the middle and last pairs.

## Attribution

Adapted from `New.Seesaw.DoubleLiftData`, `New.Seesaw.DoubleLiftData.homZeroPart`,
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

/-! ### Pairs of consecutive edges on framed hermitian spaces -/

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι ι' ι'' X X' X₀ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] [Fintype X] [DecidableEq X] [DecidableEq X']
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

private theorem isHermitian_neg_fromBlocks (V : FramedHermitianSpace E ε)
    (V'' : FramedHermitianSpace E ε'') :
    (fromBlocks (-V.gram) 0 0 V''.gram).IsHermitian :=
  V.isHermitian_gram.neg.fromBlocks conjTranspose_zero V''.isHermitian_gram

private theorem isUnit_neg_fromBlocks (V : FramedHermitianSpace E ε)
    (V'' : FramedHermitianSpace E ε'') :
    IsUnit (fromBlocks (-V.gram) 0 0 V''.gram) :=
  isUnit_fromBlocks_zero₂₁.2 ⟨V.isUnit_gram.neg, V''.isUnit_gram⟩

omit [Fintype ι'] [DecidableEq ι'] [DecidableEq X'] in
private theorem gradeZeroPart_map_ι_cancel {n n₀ R : Type*} [Fintype n] [DecidableEq n]
    [Fintype n₀] [DecidableEq n₀] [CommRing R] {A : Matrix n n E} {A₀ : Matrix n₀ n₀ E}
    {w : n → ℤ} (Z : GradeZeroPart A A₀ w) (hA : A.IsHermitian) (huA : IsUnit A)
    (huA₀ : IsUnit A₀) (f : E →+* R) {M₁ M₂ : Matrix n₀ n₀ R}
    (hM : Z.ι.map f * M₁ = Z.ι.map f * M₂) : M₁ = M₂ := by
  let S := Z.splitting hA huA huA₀
  have hLf : S.ιCoord.map f * Z.ι.map f = 1 := by
    rw [← Matrix.map_mul, ← GradeZeroPart.splitting_ι Z hA huA huA₀, S.ιCoord_mul_ι,
      Matrix.map_one f (map_zero f) (map_one f)]
  exact Matrix.mul_right_injective_of_inv (S.ιCoord.map f) (Z.ι.map f) hLf hM

private theorem eq_of_grade_eq_one {l₁ l₂ : ι'} (h₁ : Y'.grade l₁ = 1) (h₂ : Y'.grade l₂ = 1) :
    l₁ = l₂ := by
  obtain ⟨x | b₁, hb₁⟩ := Y'.indexEquiv.symm.surjective l₁
  · rw [← hb₁, Y'.grade_symm_inl] at h₁; omega
  obtain ⟨y | b₂, hb₂⟩ := Y'.indexEquiv.symm.surjective l₂
  · rw [← hb₂, Y'.grade_symm_inl] at h₂; omega
  rw [← hb₁, Y'.grade_symm_inr] at h₁
  rw [← hb₂, Y'.grade_symm_inr] at h₂
  rw [← hb₁, ← hb₂, show b₁ = b₂ from Fin.ext (by omega)]

/-- Two pairs of consecutive edges with the same grade-zero part are equal: `embX` is determined by
intertwining `zeroPart.ι` (which has a left inverse) with the Levi sections, and `V′` has at most
one basis vector of grade one, so `gradeOne` is unique. -/
@[ext]
theorem ext {D₁ D₂ : DoubleLiftData X'' q Y Y' Y''} (h : D₁.zeroPart = D₂.zeroPart) :
    D₁ = D₂ := by
  have hgradeOne : D₁.gradeOne = D₂.gradeOne := by
    ext k
    exact eq_of_grade_eq_one (D₁.gradeOne k).property (D₂.gradeOne k).property
  have hB : IsUnit (fromBlocks (JD q E) 0 0
      (fromBlocks (-1 : Matrix X X E) 0 0 (1 : Matrix X'' X'' E))) :=
    isUnit_fromBlocks_zero₂₁.2 ⟨isUnit_JD, isUnit_fromBlocks_zero₂₁.2 ⟨isUnit_one.neg, isUnit_one⟩⟩
  have hA := isHermitian_neg_fromBlocks V V''
  have huA := isUnit_neg_fromBlocks V V''
  have hembX : D₁.embX = D₂.embX := by
    ext1 k
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      have hfst := gradeZeroPart_map_ι_cancel D₁.zeroPart hA huA hB
        (algebraMap E (InfiniteAdeleRing E))
        ((D₁.intertwines_fst 1 k).symm.trans (h ▸ D₂.intertwines_fst 1 k))
      ext x y
      simpa using congrFun (congrFun hfst (.inr (.inr x))) (.inr (.inr y))
    · apply Units.ext
      have hsnd := gradeZeroPart_map_ι_cancel D₁.zeroPart hA huA hB (algebraMap E 𝔸ᶠ[E])
        ((D₁.intertwines_snd 1 k).symm.trans (h ▸ D₂.intertwines_snd 1 k))
      refine Matrix.ext fun x y ↦ ?_
      simpa using congrFun (congrFun hsnd (.inr (.inr x))) (.inr (.inr y))
  cases D₁
  cases D₂
  cases h
  cases hembX
  cases hgradeOne
  rfl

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

/-- The grade-zero part of `Hom(V′, V⁻ ⊕ V′′)` is included by the Kronecker product of the
inclusions of the grade-zero parts. -/
@[simp]
theorem homZeroPart_ι (D : DoubleLiftData X'' q Y Y' Y'') :
    D.homZeroPart.ι =
      D.zeroPart.ι ⊗ₖ (1 : Matrix ι' ι' E).submatrix id (Y'.indexEquiv.symm ∘ Sum.inl) := by
  rw [homZeroPart, GradeZeroPart.kronecker_ι, Matrix.Grading.invTransposeGradeZeroPart_ι]

variable [Fintype X']

/-- The isotropic splitting of `Hom(V′, V⁻ ⊕ V′′)` down to `Hom(I_{X′}, I_X⁻ ⊕ I_{X′′})`, obtained
by first removing the nonzero-degree maps and then removing the maps into the `q` hyperbolic
planes. -/
def splitting (D : DoubleLiftData X'' q Y Y' Y'') :
    IsotropicSplitting ((fromBlocks (-V.gram) 0 0 V''.gram) ⊗ₖ V'.gram⁻¹ᵀ)
      ((fromBlocks (-1 : Matrix X X E) 0 0 (1 : Matrix X'' X'' E)) ⊗ₖ (1 : Matrix X' X' E))
      ({i : (ι ⊕ ι'') × ι' // 0 < Sum.elim Y.grade Y''.grade i.1 + -Y'.grade i.2} ⊕ q × X') :=
  have hH : (fromBlocks (-1 : Matrix X X E) 0 0 (1 : Matrix X'' X'' E)).IsHermitian :=
    isHermitian_one.neg.fromBlocks conjTranspose_zero isHermitian_one
  have hu : IsUnit (fromBlocks (-1 : Matrix X X E) 0 0 (1 : Matrix X'' X'' E)) :=
    isUnit_fromBlocks_zero₂₁.2 ⟨isUnit_one.neg, isUnit_one⟩
  (D.homZeroPart.splitting
    ((isHermitian_neg_fromBlocks V V'').kronecker V'.isHermitian_gram.inv.transpose)
    (Matrix.IsUnit.kronecker (isUnit_neg_fromBlocks V V'')
      ((isUnit_transpose _).2 (isUnit_nonsing_inv_iff.2 V'.isUnit_gram)))
    (Matrix.IsUnit.kronecker (isUnit_fromBlocks_zero₂₁.2 ⟨isUnit_JD, hu⟩) isUnit_one)).comp
    (((IsotropicSplitting.removePlanes q hH hu).kroneckerTarget
      (isHermitian_one (n := X') (α := E)) isUnit_one).copy
      (by simp only [inv_one, transpose_one]) (by simp only [inv_one, transpose_one]))

/-- The isotropic frame of `splitting`: the basis vectors of positive degree, followed by the second
basis vectors of the planes. -/
@[simp]
theorem splitting_k (D : DoubleLiftData X'' q Y Y' Y'') :
    D.splitting.k =
      fromCols
        ((1 : Matrix ((ι ⊕ ι'') × ι') ((ι ⊕ ι'') × ι') E).submatrix id Subtype.val)
        (D.zeroPart.ι.submatrix id (Sum.inl ∘ Sum.inr) ⊗ₖ
          (1 : Matrix ι' ι' E).submatrix id (Y'.indexEquiv.symm ∘ Sum.inl)) := by
  rw [splitting, IsotropicSplitting.comp_k, GradeZeroPart.splitting_k, GradeZeroPart.splitting_ι,
    IsotropicSplitting.copy_k, IsotropicSplitting.kroneckerTarget_k,
    IsotropicSplitting.removePlanes_k, homZeroPart_ι, transpose_one, ← mul_kronecker_mul,
    Matrix.mul_one]
  congr 2
  ext a k
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- The dual frame of `splitting`: the dual basis of the vectors of positive degree, followed by the
first basis vectors of the planes. -/
@[simp]
theorem splitting_l (D : DoubleLiftData X'' q Y Y' Y'') :
    D.splitting.l =
      fromCols
        (((fromBlocks (-V.gram) 0 0 V''.gram) ⊗ₖ V'.gram⁻¹ᵀ)⁻¹ *
          (1 : Matrix ((ι ⊕ ι'') × ι') ((ι ⊕ ι'') × ι') E).submatrix id Subtype.val)
        (D.zeroPart.ι.submatrix id (Sum.inl ∘ Sum.inl) ⊗ₖ
          (1 : Matrix ι' ι' E).submatrix id (Y'.indexEquiv.symm ∘ Sum.inl)) := by
  rw [splitting, IsotropicSplitting.comp_l, GradeZeroPart.splitting_l, GradeZeroPart.splitting_ι,
    IsotropicSplitting.copy_l, IsotropicSplitting.kroneckerTarget_l,
    IsotropicSplitting.removePlanes_l, homZeroPart_ι, ← mul_kronecker_mul, Matrix.mul_one]
  congr 2
  ext a k
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- The core of `splitting` is included by the columns of the grade-zero part at `X` and `X′′`. -/
@[simp]
theorem splitting_ι (D : DoubleLiftData X'' q Y Y' Y'') :
    D.splitting.ι =
      D.zeroPart.ι.submatrix id Sum.inr ⊗ₖ
        (1 : Matrix ι' ι' E).submatrix id (Y'.indexEquiv.symm ∘ Sum.inl) := by
  rw [splitting, IsotropicSplitting.comp_ι, GradeZeroPart.splitting_ι,
    IsotropicSplitting.copy_ι, IsotropicSplitting.kroneckerTarget_ι,
    IsotropicSplitting.removePlanes_ι, homZeroPart_ι, ← mul_kronecker_mul, Matrix.mul_one]
  congr 1
  ext a k
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

end DoubleLiftData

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
    (Y'' : V''.gram.Grading X₀ s'' N c'') (hodd : Odd s) (hs'' : s'' = s - 2)
    (hz : s / 2 < s) (hz' : s'' / 2 < s'') (a : ι ⊕ ι'') :
    a ∈ Set.range (middleIdx Y Y'' hz hz') ↔ Sum.elim Y.grade Y''.grade a = 0 := by
  have hodd'' : Odd s'' := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k - 1, by omega⟩
  rcases a with i | i
  · rw [Sum.elim_inl, Y.grade_eq_zero_iff_of_odd hodd]
    refine ⟨?_, ?_⟩
    · rintro ⟨((⟨⟩ | ⟨⟩) | x | x), h⟩ <;>
        simp only [middleIdx, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
          Sum.inl.injEq, reduceCtorEq] at h
      · exact .inr h
      · exact .inl ⟨x, h⟩
    · rintro (⟨x, rfl⟩ | rfl)
      · exact ⟨.inr (.inl x), by simp [middleIdx]⟩
      · exact ⟨.inl (.inl ()), by simp [middleIdx]⟩
  · rw [Sum.elim_inr, Y''.grade_eq_zero_iff_of_odd hodd'']
    refine ⟨?_, ?_⟩
    · rintro ⟨((⟨⟩ | ⟨⟩) | x | x), h⟩ <;>
        simp only [middleIdx, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
          Sum.inr.injEq, reduceCtorEq] at h
      · exact .inr h
      · exact .inl ⟨x, h⟩
    · rintro (⟨x, rfl⟩ | rfl)
      · exact ⟨.inr (.inr x), by simp [middleIdx]⟩
      · exact ⟨.inl (.inr ()), by simp [middleIdx]⟩

private def middleZeroPart (Y : V.gram.Grading X s N c) (Y'' : V''.gram.Grading X₀ s'' N c'')
    (hodd : Odd s) (hs'' : s'' = s - 2) (hs : s ≠ 1) :
    GradeZeroPart (fromBlocks (-V.gram) 0 0 V''.gram)
      (fromBlocks (JD Unit E) 0 0 (fromBlocks (-1 : Matrix X X E) 0 0 (1 : Matrix X₀ X₀ E)))
      (Sum.elim Y.grade Y''.grade) :=
  have hodd'' : Odd s'' := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k - 1, by omega⟩
  have hz : s / 2 < s := Nat.div_lt_self hodd.pos one_lt_two
  have hz' : s'' / 2 < s'' := Nat.div_lt_self hodd''.pos one_lt_two
  { ι := middleInclMat Y Y'' hz hz'
    nonempty_equiv := ⟨(Equiv.ofInjective _ (middleIdx_injective Y Y'' hz hz')).trans
      (Equiv.subtypeEquivRight (middleIdx_mem_range_iff Y Y'' hodd hs'' hz hz'))⟩
    ι_apply_eq_zero := fun a b ha ↦ by
      have hb (b) : a ≠ middleIdx Y Y'' hz hz' b := fun h ↦
        ha ((middleIdx_mem_range_iff Y Y'' hodd hs'' hz hz' a).1 ⟨b, h.symm⟩)
      have h₁ := hb (.inl (.inl ()))
      have h₂ := hb (.inl (.inr ()))
      have h₃ := fun x ↦ hb (.inr x)
      simp only [middleIdx, Sum.elim_inl, Sum.elim_inr] at h₁ h₂ h₃
      rcases b with ((⟨⟩ | ⟨⟩) | x) <;> simp [middleInclMat, h₁, h₂, h₃]
    gram_ιι := by
      have hmidV : (⟨s / 2, hz⟩ : Fin s).rev = ⟨s / 2, hz⟩ := Fin.rev_mid_of_odd hodd
      have hmidV'' : (⟨s'' / 2, hz'⟩ : Fin s'').rev = ⟨s'' / 2, hz'⟩ := Fin.rev_mid_of_odd hodd''
      have hN : N ≠ 0 :=
        ((Y.isUnit_gram_iff.1 V.isUnit_gram).resolve_left (Nat.not_even_iff_odd.2 hodd)).ne_zero
      have hNstar' : IsCMField.complexConj E N = N :=
        (IsCMField.star_eq_complexConj N).symm.trans (Y.star_eq_of_odd V.isHermitian_gram hodd)
      have h2star : IsCMField.complexConj E 2 = 2 := map_ofNat _ 2
      have htwo : (2 : E) ≠ 0 := two_ne_zero
      ext a b
      rcases a with ((⟨⟩ | ⟨⟩) | x | x) <;> rcases b with ((⟨⟩ | ⟨⟩) | y | y) <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, middleInclMat, JD, Y.gram_apply,
          Y''.gram_apply, hmidV, hmidV'', hNstar', h2star, Matrix.one_apply, eq_comm,
          apply_ite (IsCMField.complexConj E)]
      all_goals field_simp [hN, htwo]
      all_goals ring
    pairsOppositeWeights :=
      (PairsOppositeWeights.of_apply_eq_zero fun _ _ ↦
        Y.gram_apply_eq_zero_of_grade_add_ne_zero).neg.fromBlocks
        (.of_apply_eq_zero fun _ _ ↦ Y''.gram_apply_eq_zero_of_grade_add_ne_zero) }

omit [Fintype X] [Fintype X₀] in
private theorem middleZeroPart_ι (Y : V.gram.Grading X s N c)
    (Y'' : V''.gram.Grading X₀ s'' N c'') (hodd : Odd s) (hs'' : s'' = s - 2) (hs : s ≠ 1) :
    (middleZeroPart Y Y'' hodd hs'' hs).ι =
      middleInclMat Y Y'' (Nat.div_lt_self hodd.pos one_lt_two)
        (Nat.div_lt_self (by obtain ⟨k, rfl⟩ := hodd; exact ⟨k - 1, by omega⟩ : Odd s'').pos
          one_lt_two) :=
  rfl

private def middleGradeOne (Y' : V'.gram.Grading X' s' N c) (hs' : s' / 2 - 1 < s')
    (hgrade : (s' : ℤ) - 1 - 2 * ((s' / 2 - 1 : ℕ) : ℤ) = 1) :
    Unit ↪ {l : ι' // Y'.grade l = 1} :=
  ⟨fun _ ↦ ⟨Y'.indexEquiv.symm (.inr ⟨s' / 2 - 1, hs'⟩), by simp [hgrade]⟩, fun ⟨⟩ ⟨⟩ _ ↦ rfl⟩

private theorem middleGradeOne_apply (Y' : V'.gram.Grading X' s' N c) (hs' : s' / 2 - 1 < s')
    (hgrade : (s' : ℤ) - 1 - 2 * ((s' / 2 - 1 : ℕ) : ℤ) = 1) (u : Unit) :
    (middleGradeOne Y' hs' hgrade u).val = Y'.indexEquiv.symm (.inr ⟨s' / 2 - 1, hs'⟩) :=
  rfl

omit [Fintype X] [Fintype X₀] in
private theorem middle_stackedStringMap_apply {Y : V.gram.Grading X s N c}
    {Y' : V'.gram.Grading X' s' N c} {Y'' : V''.gram.Grading X₀ s'' N c''}
    (hstring : HasConsecutiveStrings Y Y' Y'') (hc : star c = c)
    (hz : s / 2 < s) (hz' : s'' / 2 < s'') (hs' : s' / 2 - 1 < s')
    (hgrade : (s' : ℤ) - 1 - 2 * ((s' / 2 - 1 : ℕ) : ℤ) = 1)
    (a : (Unit ⊕ Unit) ⊕ X ⊕ X₀) (l : ι') :
    hstring.stackedStringMap (middleIdx Y Y'' hz hz' a) l =
      ∑ k : Unit, if l = (middleGradeOne Y' hs' hgrade k).val then
        middleInclMat Y Y'' hz hz' (middleIdx Y Y'' hz hz' a) (Sum.inl (Sum.inr k)) * c else 0 := by
  obtain rfl : s' = s'' + 1 := by have := hstring.length_last; omega
  obtain rfl := hstring.length_eq_succ
  obtain ⟨k, hk⟩ := hstring.even_length_middle
  have hN : IsUnit N :=
    (Y.isUnit_gram_iff.1 V.isUnit_gram).resolve_left (Nat.not_even_iff_odd.2 hstring.odd_length)
  have hNstar : star N = N := Y.star_eq_of_odd V.isHermitian_gram hstring.odd_length
  rw [Finset.univ_unique, Finset.sum_singleton, middleGradeOne_apply]
  simp only [Equiv.eq_symm_apply]
  rcases a with ((⟨⟩ | ⟨⟩) | x | x)
  · have hmid : (⟨(s'' + 1 + 1) / 2, hz⟩ : Fin (s'' + 1 + 1)) =
        Fin.succ ⟨(s'' + 1) / 2 - 1, hs'⟩ := Fin.ext (by simp only [Fin.succ_mk]; omega)
    simp only [middleIdx, middleInclMat, Sum.elim_inl, of_apply, ite_true, one_mul,
      HasConsecutiveStrings.stackedStringMap_inl]
    rw [hmid]
    refine (Y.formAdjoint_stringMap_apply_symm_inr_succ_of_even Y' hN hNstar
      hstring.even_length_middle (by dsimp only; omega) l).trans ?_
    rw [hc]
  · have hodd : ¬ Even s'' := fun ⟨j, hj⟩ ↦ by omega
    have hmid : s'' / 2 = (s'' + 1) / 2 - 1 := by omega
    simp only [middleIdx, middleInclMat, Sum.elim_inl, Sum.elim_inr, of_apply, reduceCtorEq,
      ite_true, ite_false, one_mul, HasConsecutiveStrings.stackedStringMap_inr, dite_true,
      Matrix.Grading.stringMap_def, submatrix_apply, Equiv.apply_symm_apply]
    rcases Y'.indexEquiv l with y | b
    · simp
    · simp only [stringMap_inr_inr, Sum.inr.injEq, Fin.ext_iff, Fin.val_castSucc, hmid]
      split_ifs with h
      · rw [h, stringMapCoeff_def, ite_eq_right hodd, ite_eq_left (by omega)]
      · rfl
  · simp only [middleIdx, middleInclMat, Sum.elim_inr, Sum.map_inl, of_apply, Sum.inl.injEq,
      Equiv.apply_eq_iff_eq, reduceCtorEq, ite_false, zero_mul, ite_self,
      HasConsecutiveStrings.stackedStringMap_inl]
    exact Y.formAdjoint_stringMap_apply_symm_inl Y' x l
  · simp [middleIdx, middleInclMat, Matrix.Grading.stringMap_def]

/-- The **middle pair** (`s ≠ 1`, `star c = c`) of consecutive edges `Y → Y′ → Y′′`: `X′′ = X₀`,
`embX = id`, and one hyperbolic plane spanned by `(z − z′)/(2N)` and `z + z′`, where `z` and `z′`
are the middle string vectors of `V` and `V′′`. -/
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
      rw [besselLeviSection_ratCoord_eq_fst, besselLeviSection_ratCoord_eq_fst,
        middleZeroPart_ι, MonoidHom.id_apply]
      exact middleInclMat_intertwines (algebraMap E (InfiniteAdeleRing E)) Y Y'' _ _ _ _
    intertwines_snd := fun g k ↦ by
      rw [besselLeviSection_ratCoord_eq_snd, besselLeviSection_ratCoord_eq_snd,
        middleZeroPart_ι, MonoidHom.id_apply]
      exact middleInclMat_intertwines (algebraMap E 𝔸ᶠ[E]) Y Y'' _ _ _ _
    gradeOne := middleGradeOne Y' (hstring.div_two_sub_one_lt_length_middle hs)
      (by obtain ⟨k, rfl⟩ := hodd; omega)
    stackedStringMap_apply := fun i l hi ↦ by
      obtain ⟨a, rfl⟩ := (middleIdx_mem_range_iff Y Y'' hodd hs'' hstring.div_two_lt_length
        (hstring.div_two_lt_length_last hs) i).2 hi
      rw [middleZeroPart_ι]
      exact middle_stackedStringMap_apply hstring hc _ _ _ _ a l }

section MiddleDoubleLift

variable (Y : V.gram.Grading X s N c) (Y' : V'.gram.Grading X' s' N c)
  (Y'' : V''.gram.Grading X₀ s'' N c'') (hstring : HasConsecutiveStrings Y Y' Y'')
  (hcard : Even (Fintype.card ι + Fintype.card ι'')) (hs : s ≠ 1) (hc : star c = c)

/-- The first basis vector of the plane of the middle pair is `(z - z′) / (2N)`, for the middle
string vectors `z` of `V` and `z′` of `V′′`. -/
@[simp]
theorem middleDoubleLift_zeroPart_ι_inl_inl (a : ι ⊕ ι'') (u : Unit) :
    (middleDoubleLift Y Y' Y'' hstring hcard hs hc).zeroPart.ι a (.inl (.inl u)) =
      if a = .inl (Y.indexEquiv.symm (.inr ⟨s / 2, hstring.div_two_lt_length⟩)) then (2 * N)⁻¹
      else if a = .inr (Y''.indexEquiv.symm (.inr ⟨s'' / 2, hstring.div_two_lt_length_last hs⟩))
        then -(2 * N)⁻¹ else 0 :=
  (rfl)

/-- The second basis vector of the plane of the middle pair is `z + z′`, for the middle string
vectors `z` of `V` and `z′` of `V′′`. -/
@[simp]
theorem middleDoubleLift_zeroPart_ι_inl_inr (a : ι ⊕ ι'') (u : Unit) :
    (middleDoubleLift Y Y' Y'' hstring hcard hs hc).zeroPart.ι a (.inl (.inr u)) =
      if a = .inl (Y.indexEquiv.symm (.inr ⟨s / 2, hstring.div_two_lt_length⟩)) then 1
      else if a = .inr (Y''.indexEquiv.symm (.inr ⟨s'' / 2, hstring.div_two_lt_length_last hs⟩))
        then 1 else 0 :=
  (rfl)

/-- The middle pair includes `X` as the definite part of `V`. -/
@[simp]
theorem middleDoubleLift_zeroPart_ι_inr_inl (a : ι ⊕ ι'') (x : X) :
    (middleDoubleLift Y Y' Y'' hstring hcard hs hc).zeroPart.ι a (.inr (.inl x)) =
      if a = .inl (Y.indexEquiv.symm (.inl x)) then 1 else 0 :=
  (rfl)

/-- The middle pair includes `X′′ = X₀` as the definite part of `V′′`. -/
@[simp]
theorem middleDoubleLift_zeroPart_ι_inr_inr (a : ι ⊕ ι'') (x : X₀) :
    (middleDoubleLift Y Y' Y'' hstring hcard hs hc).zeroPart.ι a (.inr (.inr x)) =
      if a = .inr (Y''.indexEquiv.symm (.inl x)) then 1 else 0 :=
  (rfl)

/-- The homomorphism `embX` of the middle pair is the identity. -/
@[simp]
theorem middleDoubleLift_embX :
    (middleDoubleLift Y Y' Y'' hstring hcard hs hc).embX = MonoidHom.id _ :=
  (rfl)

/-- The grade-one vector of `V′` attached to the plane of the middle pair is `e′_{s′/2 - 1}`. -/
@[simp]
theorem coe_middleDoubleLift_gradeOne (u : Unit) :
    ((middleDoubleLift Y Y' Y'' hstring hcard hs hc).gradeOne u : ι') =
      Y'.indexEquiv.symm (.inr ⟨s' / 2 - 1, hstring.div_two_sub_one_lt_length_middle hs⟩) :=
  (rfl)

end MiddleDoubleLift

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
  have hodd : Odd s := ⟨0, by omega⟩
  have heven'' : Even s'' := ⟨0, by omega⟩
  have h0 : (⟨s / 2, Nat.div_lt_self hodd.pos one_lt_two⟩ : Fin s) = ⟨0, hz⟩ := by
    ext; simp [hs]
  rcases a with i | i
  · rw [Sum.elim_inl, Y.grade_eq_zero_iff_of_odd hodd, h0]
    refine ⟨?_, ?_⟩
    · rintro ⟨((e | e) | x | x | ⟨⟩), h⟩
      · exact Empty.elim e
      · exact Empty.elim e
      · simp only [lastIdx, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq] at h
        exact .inl ⟨x, h⟩
      · simp only [lastIdx, Sum.elim_inr, Sum.elim_inl, reduceCtorEq] at h
      · simp only [lastIdx, Sum.elim_inr, Sum.inl.injEq] at h
        exact .inr h
    · rintro (⟨x, rfl⟩ | rfl)
      · exact ⟨.inr (.inl x), by simp [lastIdx]⟩
      · exact ⟨.inr (.inr (.inr ())), by simp [lastIdx]⟩
  · rw [Sum.elim_inr, Y''.grade_eq_zero_iff_of_even heven'']
    refine ⟨?_, ?_⟩
    · rintro ⟨((e | e) | x | x | ⟨⟩), h⟩
      · exact Empty.elim e
      · exact Empty.elim e
      · simp only [lastIdx, Sum.elim_inr, Sum.elim_inl, reduceCtorEq] at h
      · simp only [lastIdx, Sum.elim_inr, Sum.elim_inl, Sum.inr.injEq] at h
        exact ⟨x, h⟩
      · simp only [lastIdx, Sum.elim_inr, reduceCtorEq] at h
    · rintro ⟨x, rfl⟩
      exact ⟨.inr (.inr (.inl x)), by simp [lastIdx]⟩

private def lastZeroPart (Y : V.gram.Grading X s N c) (Y'' : V''.gram.Grading X₀ s'' N c'')
    {p : E} (hp : p * star p = N) (hs : s = 1) (hs'' : s'' = 0) :
    GradeZeroPart (fromBlocks (-V.gram) 0 0 V''.gram)
      (fromBlocks (JD Empty E) 0 0
        (fromBlocks (-1 : Matrix X X E) 0 0 (1 : Matrix (X₀ ⊕ Unit) (X₀ ⊕ Unit) E)))
      (Sum.elim Y.grade Y''.grade) :=
  have hz : 0 < s := by omega
  have hN : N ≠ 0 := ((Y.isUnit_gram_iff.1 V.isUnit_gram).resolve_left
    (Nat.not_even_iff_odd.2 ⟨0, by omega⟩)).ne_zero
  have hp_ne : p ≠ 0 := fun h0 ↦ hN (by rw [← hp, h0, zero_mul])
  { ι := lastInclMat Y Y'' hz p
    nonempty_equiv := ⟨(Equiv.ofInjective _ (lastIdx_injective Y Y'' hz)).trans
      (Equiv.subtypeEquivRight (lastIdx_mem_range_iff Y Y'' hz hs hs''))⟩
    ι_apply_eq_zero := fun a b ha ↦ by
      rw [lastInclMat, of_apply, ite_eq_right fun h ↦
        ha ((lastIdx_mem_range_iff Y Y'' hz hs hs'' a).1 ⟨b, h.symm⟩)]
    gram_ιι := by
      have h0rev : (⟨0, hz⟩ : Fin s).rev = ⟨0, hz⟩ := by ext; simp [Fin.val_rev, hs]
      have hstar_ne : star p ≠ 0 := by simpa using hp_ne
      have hunit : (IsCMField.complexConj E p)⁻¹ * N * p⁻¹ = 1 := by
        rw [← IsCMField.star_eq_complexConj, ← hp]
        field_simp [hp_ne, hstar_ne]
      ext a b
      rcases a with ((e | e) | x | x | ⟨⟩) <;> rcases b with ((e' | e') | y | y | ⟨⟩)
      all_goals try exact Empty.elim e
      all_goals try exact Empty.elim e'
      all_goals
        simp [Matrix.mul_apply, Fintype.sum_sum_type, lastInclMat, lastIdx, Y.gram_apply,
          Y''.gram_apply, h0rev, Matrix.one_apply, eq_comm, apply_ite (IsCMField.complexConj E),
          hunit]
    pairsOppositeWeights :=
      (PairsOppositeWeights.of_apply_eq_zero fun _ _ ↦
        Y.gram_apply_eq_zero_of_grade_add_ne_zero).neg.fromBlocks
        (.of_apply_eq_zero fun _ _ ↦ Y''.gram_apply_eq_zero_of_grade_add_ne_zero) }

omit [Fintype X] [Fintype X₀] in
private theorem lastZeroPart_ι (Y : V.gram.Grading X s N c)
    (Y'' : V''.gram.Grading X₀ s'' N c'') {p : E} (hp : p * star p = N) (hs : s = 1)
    (hs'' : s'' = 0) :
    (lastZeroPart Y Y'' hp hs hs'').ι = lastInclMat Y Y'' (by omega) p :=
  rfl

private def lastEmbX (E X₀ : Type*) [Field E] [NumberField E] [IsCMField E]
    [Fintype X₀] [DecidableEq X₀] :
    adelicUnitaryGroup E (1 : X₀ → ℤˣ) →* adelicUnitaryGroup E (1 : X₀ ⊕ Unit → ℤˣ) :=
  (adelicUnitaryGroup.reindexEquivOfEq E (Equiv.refl (X₀ ⊕ Unit))
    (funext fun x ↦ by rcases x with x | x <;> rfl)).toMonoidHom.comp
    ((adelicUnitaryGroup.sumHom E (1 : X₀ → ℤˣ) (1 : Unit → ℤˣ)).comp
      (MonoidHom.inl (adelicUnitaryGroup E (1 : X₀ → ℤˣ))
        (adelicUnitaryGroup E (1 : Unit → ℤˣ))))

private theorem coe_lastEmbX (k : adelicUnitaryGroup E (1 : X₀ → ℤˣ)) :
    (lastEmbX E X₀ k : GL (X₀ ⊕ Unit) (InfiniteAdeleRing E) × GL (X₀ ⊕ Unit) 𝔸ᶠ[E]) =
      (fromBlocksGL ((k : GL X₀ (InfiniteAdeleRing E) × GL X₀ 𝔸ᶠ[E]).1, 1),
        fromBlocksGL ((k : GL X₀ (InfiniteAdeleRing E) × GL X₀ 𝔸ᶠ[E]).2, 1)) := by
  simp [lastEmbX]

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
      refine Subtype.ext ?_
      simp only [adelicUnitaryGroup.coe_det, coe_lastEmbX, GeneralLinearGroup.det_fromBlocksGL,
        map_one, mul_one]
    intertwines_fst := fun g k ↦ by
      rw [besselLeviSection_ratCoord_eq_fst, besselLeviSection_ratCoord_eq_fst, coe_lastEmbX,
        coe_fromBlocksGL, lastZeroPart_ι]
      exact lastInclMat_intertwines (algebraMap E (InfiniteAdeleRing E)) Y Y'' _ p _ _
    intertwines_snd := fun g k ↦ by
      rw [besselLeviSection_ratCoord_eq_snd, besselLeviSection_ratCoord_eq_snd, coe_lastEmbX,
        coe_fromBlocksGL, lastZeroPart_ι]
      exact lastInclMat_intertwines (algebraMap E 𝔸ᶠ[E]) Y Y'' _ p _ _
    gradeOne := Function.Embedding.ofIsEmpty
    stackedStringMap_apply := fun i l _ ↦ by simp [hstring.stackedStringMap_eq_zero hs] }

section LastDoubleLift

variable (Y : V.gram.Grading X s N c) (Y' : V'.gram.Grading X' s' N c)
  (Y'' : V''.gram.Grading X₀ s'' N c'') (hstring : HasConsecutiveStrings Y Y' Y'')
  (hcard : Even (Fintype.card ι + Fintype.card ι'')) {p : E} (hp : p * star p = N) (hs : s = 1)

/-- The last pair includes `X` as the definite part of `V`. -/
@[simp]
theorem lastDoubleLift_zeroPart_ι_inr_inl (a : ι ⊕ ι'') (x : X) :
    (lastDoubleLift Y Y' Y'' hstring hcard hp hs).zeroPart.ι a (.inr (.inl x)) =
      if a = .inl (Y.indexEquiv.symm (.inl x)) then 1 else 0 :=
  (rfl)

/-- The last pair includes the summand `X₀` of `X′′ = X₀ ⊕ Unit` as the definite part of `V′′`. -/
@[simp]
theorem lastDoubleLift_zeroPart_ι_inr_inr_inl (a : ι ⊕ ι'') (x : X₀) :
    (lastDoubleLift Y Y' Y'' hstring hcard hp hs).zeroPart.ι a (.inr (.inr (.inl x))) =
      if a = .inr (Y''.indexEquiv.symm (.inl x)) then 1 else 0 :=
  (rfl)

/-- The last basis vector of `X′′ = X₀ ⊕ Unit` in the last pair is `z / p`, for the string vector
`z` of `V`. -/
@[simp]
theorem lastDoubleLift_zeroPart_ι_inr_inr_inr (a : ι ⊕ ι'') (u : Unit) :
    (lastDoubleLift Y Y' Y'' hstring hcard hp hs).zeroPart.ι a (.inr (.inr (.inr u))) =
      if a = .inl (Y.indexEquiv.symm (.inr ⟨0, hstring.odd_length.pos⟩)) then p⁻¹ else 0 :=
  (rfl)

/-- The homomorphism `embX` of the last pair is `k ↦ diag(k, 1)`. -/
@[simp]
theorem coe_lastDoubleLift_embX (k : adelicUnitaryGroup E (1 : X₀ → ℤˣ)) :
    ((lastDoubleLift Y Y' Y'' hstring hcard hp hs).embX k :
        GL (X₀ ⊕ Unit) (InfiniteAdeleRing E) × GL (X₀ ⊕ Unit) 𝔸ᶠ[E]) =
      (fromBlocksGL ((k : GL X₀ (InfiniteAdeleRing E) × GL X₀ 𝔸ᶠ[E]).1, 1),
        fromBlocksGL ((k : GL X₀ (InfiniteAdeleRing E) × GL X₀ 𝔸ᶠ[E]).2, 1)) :=
  coe_lastEmbX k

end LastDoubleLift

end FramedHermitianSpace

end TauCeti
