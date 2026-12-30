/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Pentagon
import TauCeti.LinearAlgebra.Matrix.Kronecker.BlockDiagonal
import TauCeti.Data.Matrix.Block

/-!
# Gauge equivalent F-symbols have monoidally equivalent models

As a category, the model `TauCeti.FSymbols.Model P` does not depend on the F-matrices of `P`: for
any `P` and `Q` with the same fusion rules, the identity on graded bases and on matrices is an
equivalence `TauCeti.FSymbols.Model.changeEquivalence P Q : Model P ≌ Model Q`, defined in
`TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Basic`. The F-matrices
enter only in the associator.

For a normalized gauge `g` and `Q = g • P` this equivalence is monoidal. Its tensorator is diagonal
in the basis vectors of the two factors, and on the fusion channels `a ⊗ b → c` it is the transpose
of the inverse of `g^{ab}_c`; the inverse of the tensorator is the transpose of `g^{ab}_c`. The unit
comparison is the identity. The transposes appear because the matrix of a morphism `X ⟶ Y` of the
model has its rows indexed by the basis of `X`, whereas `g` acts on vectors of `Hom(a ⊗ b, c)`.

## Main definitions

* `TauCeti.FSymbols.Model.gaugeTensorator`: the tensorator, with its matrices in
  `TauCeti.FSymbols.Model.gaugeTensorator_hom_apply` and
  `TauCeti.FSymbols.Model.gaugeTensorator_inv_apply`.
* `TauCeti.FSymbols.Model.gaugeMonoidal`: the monoidal structure on `Model P ⥤ Model (g • P)`.
  Over a commutative ring this functor is also `R`-linear.
* `TauCeti.FSymbols.Model.gaugeEquivalenceMonoidal`: the same structure on the functor of the
  equivalence `Model P ≌ Model (g • P)`.
* `TauCeti.FSymbols.Model.changeMonoidal`: for equal F-symbols `P = Q`, the monoidal structure on
  `Model P ⥤ Model Q` whose unit comparison and tensorator are identities.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, equations (239)–(242), pp. 90–91, for the gauge transformations.
-/

public section

noncomputable section

open CategoryTheory Matrix
open scoped MonoidalCategory Kronecker

namespace TauCeti.FSymbols.Model

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι}

section ChannelMatrix

/-- Multiplying on the left by a matrix that acts by `G a b` on the last factor of the block of `a`
and `b`. -/
private theorem blockDiagonal'_one_kronecker_one_kronecker_mul_apply {α β l : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] {m : α → Type*} {n : β → Type*} {p : α → β → Type*}
    [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    [∀ a b, Fintype (p a b)] (G : ∀ a b, Matrix (p a b) (p a b) R)
    (M : Matrix (Σ a, Σ b, m a × n b × p a b) l R) (a : α) (b : β) (x : m a) (y : n b) (i : p a b)
    (w : l) :
    ((blockDiagonal' fun a ↦ blockDiagonal' fun b ↦ (1 : Matrix (m a) (m a) R) ⊗ₖ
      ((1 : Matrix (n b) (n b) R) ⊗ₖ G a b)) * M) ⟨a, b, x, y, i⟩ w =
      ∑ j, G a b i j * M ⟨a, b, x, y, j⟩ w := by
  refine (congr_fun₂ (submatrix_blockDiagonal'_mul (fun a ↦ blockDiagonal' fun b ↦
    (1 : Matrix (m a) (m a) R) ⊗ₖ ((1 : Matrix (n b) (n b) R) ⊗ₖ G a b)) M a id)
    ⟨b, x, y, i⟩ w).trans ?_
  rw [blockDiagonal'_one_kronecker_mul_apply, Fintype.sum_prod_type,
    Fintype.sum_eq_single y fun y' hy ↦ by simp [hy.symm]]
  simp

/-- Multiplying on the right by a matrix that acts by `G a b` on the last factor of the block of `a`
and `b`. -/
private theorem mul_blockDiagonal'_one_kronecker_one_kronecker_apply {α β l : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] {m : α → Type*} {n : β → Type*} {p : α → β → Type*}
    [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    [∀ a b, Fintype (p a b)] (G : ∀ a b, Matrix (p a b) (p a b) R)
    (M : Matrix l (Σ a, Σ b, m a × n b × p a b) R) (w : l) (a : α) (b : β) (x : m a) (y : n b)
    (i : p a b) :
    (M * blockDiagonal' fun a ↦ blockDiagonal' fun b ↦ (1 : Matrix (m a) (m a) R) ⊗ₖ
      ((1 : Matrix (n b) (n b) R) ⊗ₖ G a b)) w ⟨a, b, x, y, i⟩ =
      ∑ j, M w ⟨a, b, x, y, j⟩ * G a b j i := by
  refine (congr_fun₂ (submatrix_mul_blockDiagonal' M (fun a ↦ blockDiagonal' fun b ↦
    (1 : Matrix (m a) (m a) R) ⊗ₖ ((1 : Matrix (n b) (n b) R) ⊗ₖ G a b)) id a)
    w ⟨b, x, y, i⟩).trans ?_
  rw [mul_blockDiagonal'_one_kronecker_apply, Fintype.sum_prod_type,
    Fintype.sum_eq_single y fun y' hy ↦ by simp [hy]]
  simp

variable {P : PreFSymbols R N}

/-- The matrix on the basis of `X ⊗ Y` in grade `c` that keeps the basis vectors of `X` and `Y` and
acts on the fusion channels `a ⊗ b → c` by `G a b c`. -/
def channelMatrix (G : ∀ a b c, Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R)
    (X Y : Model P) (c : ι) : Matrix ((tensorObj X Y).basis c) ((tensorObj X Y).basis c) R :=
  blockDiagonal' fun a ↦ blockDiagonal' fun b ↦
    (1 : Matrix (X.basis a) (X.basis a) R) ⊗ₖ ((1 : Matrix (Y.basis b) (Y.basis b) R) ⊗ₖ G a b c)

variable (G H : ∀ a b c, Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R) (X Y Z : Model P)

/-- A channel matrix as a block diagonal matrix, with one block for each pair of grades. -/
theorem channelMatrix_eq_blockDiagonal' (c : ι) :
    channelMatrix G X Y c = blockDiagonal' fun a ↦ blockDiagonal' fun b ↦
      (1 : Matrix (X.basis a) (X.basis a) R) ⊗ₖ
        ((1 : Matrix (Y.basis b) (Y.basis b) R) ⊗ₖ G a b c) :=
  (rfl)

/-- The entries of a channel matrix in the block of the grades `a` and `b`: those of `G a b c` on
equal basis vectors of `X` and `Y`, and zero otherwise. -/
@[simp]
theorem channelMatrix_apply {a b c : ι} (x x' : X.basis a) (y y' : Y.basis b)
    (i j : Fin (N.N a b c)) :
    channelMatrix G X Y c ⟨a, b, x, y, i⟩ ⟨a, b, x', y', j⟩ =
      if x = x' ∧ y = y' then G a b c i j else 0 := by
  simp [channelMatrix, kroneckerMap_apply, Matrix.one_apply, ← ite_and, and_comm]

/-- The entries of a channel matrix between basis vectors in different grades vanish. -/
theorem channelMatrix_apply_of_grade_ne {a b c a' b' : ι} (x : X.basis a) (x' : X.basis a')
    (y : Y.basis b) (y' : Y.basis b') (i : Fin (N.N a b c)) (j : Fin (N.N a' b' c))
    (h : a ≠ a' ∨ b ≠ b') :
    channelMatrix G X Y c ⟨a, b, x, y, i⟩ ⟨a', b', x', y', j⟩ = 0 := by
  rw [channelMatrix_eq_blockDiagonal']
  obtain rfl | ha := eq_or_ne a a'
  · rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_ne _ _ _ (h.resolve_left (· rfl))]
  · rw [blockDiagonal'_apply_ne _ _ _ ha]

/-- Multiplying by a channel matrix on the left acts on the fusion channel of the row. -/
theorem channelMatrix_mul_apply {m : Type*} {a b c : ι} (M : Matrix ((tensorObj X Y).basis c) m R)
    (x : X.basis a) (y : Y.basis b) (i : Fin (N.N a b c)) (w : m) :
    (channelMatrix G X Y c * M) ⟨a, b, x, y, i⟩ w = ∑ j, G a b c i j * M ⟨a, b, x, y, j⟩ w := by
  rw [channelMatrix_eq_blockDiagonal']
  exact blockDiagonal'_one_kronecker_one_kronecker_mul_apply (fun a b ↦ G a b c) M a b x y i w

/-- Multiplying by a channel matrix on the right acts on the fusion channel of the column. -/
theorem mul_channelMatrix_apply {m : Type*} {a b c : ι} (M : Matrix m ((tensorObj X Y).basis c) R)
    (w : m) (x : X.basis a) (y : Y.basis b) (i : Fin (N.N a b c)) :
    (M * channelMatrix G X Y c) w ⟨a, b, x, y, i⟩ = ∑ j, M w ⟨a, b, x, y, j⟩ * G a b c j i := by
  rw [channelMatrix_eq_blockDiagonal']
  exact mul_blockDiagonal'_one_kronecker_one_kronecker_apply (fun a b ↦ G a b c) M w a b x y i

/-- Channel matrices multiply channel by channel. -/
@[simp]
theorem channelMatrix_mul_channelMatrix (c : ι) :
    channelMatrix G X Y c * channelMatrix H X Y c =
      channelMatrix (fun a b c ↦ G a b c * H a b c) X Y c := by
  simp only [channelMatrix, ← blockDiagonal'_mul, ← mul_kronecker_mul, Matrix.one_mul]

/-- The identity on every channel gives the identity matrix. -/
@[simp]
theorem channelMatrix_one (c : ι) :
    channelMatrix (fun a b c ↦ (1 : Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R)) X Y c = 1 := by
  simp only [channelMatrix, one_kronecker_one, ← Pi.one_def, blockDiagonal'_one]

/-- Acting on the channels of `X ⊗ Y` and then on those of `(X ⊗ Y) ⊗ Z` is, after regrouping, one
matrix on the row indices of the F-matrices. -/
theorem mul_channelMatrix_tensorObj_left_eq_submatrix (d : ι) :
    (blockDiagonal' fun e ↦ blockDiagonal' fun c ↦ channelMatrix G X Y e ⊗ₖ
      ((1 : Matrix (Z.basis c) (Z.basis c) R) ⊗ₖ
        (1 : Matrix (Fin (N.N e c d)) (Fin (N.N e c d)) R))) *
        channelMatrix G (tensorObj X Y) Z d =
      (blockDiagonal' fun t : ι × ι × ι ↦
        (1 : Matrix (X.basis t.1 × Y.basis t.2.1 × Z.basis t.2.2) _ R) ⊗ₖ
          blockDiagonal' fun e ↦ G t.1 t.2.1 e ⊗ₖ G e t.2.2 d).submatrix
        (leftEquiv X Y Z d) (leftEquiv X Y Z d) := by
  rw [channelMatrix.eq_def G (tensorObj X Y) Z d]
  simp only [← blockDiagonal'_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  ext ⟨e, c, ⟨a, b, x, y, i⟩, z, j⟩ ⟨e', c', ⟨a', b', x', y', i'⟩, z', j'⟩
  rw [submatrix_apply]
  refine Eq.trans ?_ (congrArg₂ _ (leftEquiv_apply X Y Z x y z i j)
    (leftEquiv_apply X Y Z x' y' z' i' j')).symm
  obtain rfl | he := eq_or_ne e e' <;> obtain rfl | hc := eq_or_ne c c' <;>
    obtain rfl | ha := eq_or_ne a a' <;> obtain rfl | hb := eq_or_ne b b'
  · simp [channelMatrix, kroneckerMap_apply, Matrix.one_apply, ← ite_and, and_comm, and_assoc]
  all_goals simp [channelMatrix, blockDiagonal'_apply_ne, *]

/-- Acting on the channels of `Y ⊗ Z` and then on those of `X ⊗ (Y ⊗ Z)` is, after regrouping, one
matrix on the column indices of the F-matrices. -/
theorem mul_channelMatrix_tensorObj_right_eq_submatrix (d : ι) :
    (blockDiagonal' fun a ↦ blockDiagonal' fun f ↦ (1 : Matrix (X.basis a) (X.basis a) R) ⊗ₖ
      (channelMatrix G Y Z f ⊗ₖ (1 : Matrix (Fin (N.N a f d)) (Fin (N.N a f d)) R))) *
        channelMatrix G X (tensorObj Y Z) d =
      (blockDiagonal' fun t : ι × ι × ι ↦
        (1 : Matrix (X.basis t.1 × Y.basis t.2.1 × Z.basis t.2.2) _ R) ⊗ₖ
          blockDiagonal' fun f ↦ G t.2.1 t.2.2 f ⊗ₖ G t.1 f d).submatrix
        (rightEquiv X Y Z d) (rightEquiv X Y Z d) := by
  rw [channelMatrix.eq_def G X (tensorObj Y Z) d]
  simp only [← blockDiagonal'_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  ext ⟨a, f, x, ⟨b, c, y, z, k⟩, l⟩ ⟨a', f', x', ⟨b', c', y', z', k'⟩, l'⟩
  rw [submatrix_apply]
  refine Eq.trans ?_ (congrArg₂ _ (rightEquiv_apply X Y Z x y z k l)
    (rightEquiv_apply X Y Z x' y' z' k' l')).symm
  obtain rfl | ha := eq_or_ne a a' <;> obtain rfl | hf := eq_or_ne f f' <;>
    obtain rfl | hb := eq_or_ne b b' <;> obtain rfl | hc := eq_or_ne c c'
  · simp [channelMatrix, kroneckerMap_apply, Matrix.one_apply, ← ite_and, and_comm]
  all_goals simp [channelMatrix, blockDiagonal'_apply_ne, *]

/-- If `G` is the identity on the channel `u ⊗ c → c`, its channel matrix on `𝟙 ⊗ X` is the
identity in grade `c`, since this is the only channel to `c`. -/
theorem channelMatrix_unit_left {c : ι} (hG : G N.unit c c = 1) :
    channelMatrix G (simple P N.unit) X c = 1 := by
  rw [channelMatrix, ← blockDiagonal'_one]
  refine congrArg _ (funext fun a ↦ ?_)
  by_cases ha : a = N.unit
  · subst ha
    refine Eq.trans ?_ blockDiagonal'_one
    refine congrArg _ (funext fun b ↦ ?_)
    by_cases hb : b = c
    · subst hb
      simp [hG]
    · ext ⟨_, _, i⟩
      exact absurd (N.eq_of_unit_left i) hb
  · ext ⟨_, s, _⟩
    exact absurd (eq_of_simple_basis s) ha

/-- If `G` is the identity on the channel `c ⊗ u → c`, its channel matrix on `X ⊗ 𝟙` is the
identity in grade `c`, since this is the only channel to `c`. -/
theorem channelMatrix_unit_right {c : ι} (hG : G c N.unit c = 1) :
    channelMatrix G X (simple P N.unit) c = 1 := by
  rw [channelMatrix, ← blockDiagonal'_one]
  refine congrArg _ (funext fun a ↦ ?_)
  refine Eq.trans ?_ blockDiagonal'_one
  refine congrArg _ (funext fun b ↦ ?_)
  by_cases hb : b = N.unit
  · subst hb
    by_cases ha : a = c
    · subst ha
      simp [hG]
    · ext ⟨_, _, i⟩
      exact absurd (N.eq_of_unit_right i) ha
  · ext ⟨_, s, _⟩
    exact absurd (eq_of_simple_basis s) hb

/-- Matrices that do not act on the channels commute with a channel matrix. -/
theorem channelMatrix_comm {X X' Y Y' : Model P} (f : ∀ a, Matrix (X.basis a) (X'.basis a) R)
    (h : ∀ b, Matrix (Y.basis b) (Y'.basis b) R) (c : ι) :
    (blockDiagonal' fun a ↦ blockDiagonal' fun b ↦
        f a ⊗ₖ (h b ⊗ₖ (1 : Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R))) *
        channelMatrix G X' Y' c =
      channelMatrix G X Y c * blockDiagonal' fun a ↦ blockDiagonal' fun b ↦
        f a ⊗ₖ (h b ⊗ₖ (1 : Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R)) := by
  simp only [channelMatrix, ← blockDiagonal'_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

end ChannelMatrix

variable (g : N.gaugeGroup R) (P : FSymbols R N)

/-- The tensorator of `Model P ⥤ Model (g • P)`. -/
def gaugeTensorator (X Y : Model P.toPreFSymbols) :
    (changeFunctor P.toPreFSymbols (g • P).toPreFSymbols).obj X ⊗
        (changeFunctor P.toPreFSymbols (g • P).toPreFSymbols).obj Y ≅
      (changeFunctor P.toPreFSymbols (g • P).toPreFSymbols).obj (X ⊗ Y) where
  hom c := channelMatrix (fun a b c ↦ (g.val a b c).invᵀ) X Y c
  inv c := channelMatrix (fun a b c ↦ (g.val a b c).valᵀ) X Y c
  hom_inv_id := by
    funext c
    refine (channelMatrix_mul_channelMatrix _ _ X Y c).trans ?_
    simp only [← transpose_mul, Units.val_inv, transpose_one]
    exact channelMatrix_one X Y c
  inv_hom_id := by
    funext c
    refine (channelMatrix_mul_channelMatrix _ _ X Y c).trans ?_
    simp only [← transpose_mul, Units.inv_val, transpose_one]
    exact channelMatrix_one X Y c

/-- After regrouping, the F-matrices of `g • P` and of `P` are related by the tensorators. -/
private theorem gauge_Finv (a b c d : ι) :
    (blockDiagonal' fun e ↦ (g.val a b e).invᵀ ⊗ₖ (g.val e c d).invᵀ) * (P.Finv a b c d)ᵀ =
      ((g • P).Finv a b c d)ᵀ *
        blockDiagonal' fun f ↦ (g.val b c f).invᵀ ⊗ₖ (g.val a f d).invᵀ := by
  have hL : (blockDiagonal' fun e ↦ (g.val a b e).invᵀ ⊗ₖ (g.val e c d).invᵀ) =
      ((FusionRules.gaugeGroup.left g a b c d)⁻¹).valᵀ := by
    rw [FusionRules.gaugeGroup.left_inv_val, blockDiagonal'_transpose]
    simp only [kroneckerMap_transpose]
  have hR : (blockDiagonal' fun f ↦ (g.val b c f).invᵀ ⊗ₖ (g.val a f d).invᵀ) =
      ((FusionRules.gaugeGroup.right g a b c d)⁻¹).valᵀ := by
    rw [FusionRules.gaugeGroup.right_inv_val, blockDiagonal'_transpose]
    simp only [kroneckerMap_transpose]
  rw [hL, hR, FusionRules.gaugeGroup.smul_fSymbols_toPreFSymbols,
    FusionRules.gaugeGroup.smul_preFSymbols_Finv, ← transpose_mul, ← transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ (FusionRules.gaugeGroup.right g a b c d).val,
    Units.inv_mul, Matrix.one_mul]

/-- The tensorator is compatible with the associators, as matrices. -/
private theorem gaugeTensorator_associativity (X Y Z : Model P.toPreFSymbols) (d : ι) :
    letI G := fun a b c ↦ (g.val a b c).invᵀ
    ((blockDiagonal' fun e ↦ blockDiagonal' fun c ↦ channelMatrix G X Y e ⊗ₖ
      ((1 : Matrix (Z.basis c) (Z.basis c) R) ⊗ₖ
        (1 : Matrix (Fin (N.N e c d)) (Fin (N.N e c d)) R))) *
        (channelMatrix G (tensorObj X Y) Z d *
      (blockDiagonal' fun t : ι × ι × ι ↦
        (1 : Matrix (X.basis t.1 × Y.basis t.2.1 × Z.basis t.2.2) _ R) ⊗ₖ
          (P.Finv t.1 t.2.1 t.2.2 d)ᵀ).submatrix (leftEquiv X Y Z d) (rightEquiv X Y Z d))) =
    (blockDiagonal' fun t : ι × ι × ι ↦
        (1 : Matrix (X.basis t.1 × Y.basis t.2.1 × Z.basis t.2.2) _ R) ⊗ₖ
          ((g • P).Finv t.1 t.2.1 t.2.2 d)ᵀ).submatrix
            (leftEquiv (⟨X.basis⟩ : Model (g • P).toPreFSymbols) ⟨Y.basis⟩ ⟨Z.basis⟩ d)
            (rightEquiv (⟨X.basis⟩ : Model (g • P).toPreFSymbols) ⟨Y.basis⟩ ⟨Z.basis⟩ d) *
      ((blockDiagonal' fun a ↦ blockDiagonal' fun f ↦ (1 : Matrix (X.basis a) (X.basis a) R) ⊗ₖ
        (channelMatrix G Y Z f ⊗ₖ (1 : Matrix (Fin (N.N a f d)) (Fin (N.N a f d)) R))) *
          channelMatrix G X (tensorObj Y Z) d) := by
  rw [leftEquiv_mk_basis (g • P).toPreFSymbols, rightEquiv_mk_basis (g • P).toPreFSymbols,
    ← Matrix.mul_assoc, mul_channelMatrix_tensorObj_left_eq_submatrix,
    mul_channelMatrix_tensorObj_right_eq_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  simp only [← mul_kronecker_mul, Matrix.one_mul, gauge_Finv]

/-- The matrices of the tensorator are the transposes of the inverses of those of `g`. -/
@[simp]
theorem gaugeTensorator_hom_apply (X Y : Model P.toPreFSymbols) (c : ι) :
    (gaugeTensorator g P X Y).hom c = channelMatrix (fun a b c ↦ (g.val a b c).invᵀ) X Y c :=
  (rfl)

/-- The matrices of the inverse of the tensorator are the transposes of those of `g`. -/
@[simp]
theorem gaugeTensorator_inv_apply (X Y : Model P.toPreFSymbols) (c : ι) :
    (gaugeTensorator g P X Y).inv c = channelMatrix (fun a b c ↦ (g.val a b c).valᵀ) X Y c :=
  (rfl)

/-- The data of the monoidal structure on `Model P ⥤ Model (g • P)`: the unit comparison is the
identity and the tensorator is `TauCeti.FSymbols.Model.gaugeTensorator`. -/
def gaugeCoreMonoidal :
    (changeFunctor P.toPreFSymbols (g • P).toPreFSymbols).CoreMonoidal where
  εIso := Iso.refl (simple (g • P).toPreFSymbols N.unit)
  μIso := gaugeTensorator g P
  μIso_hom_natural_left {X Y} f Z := by
    funext c
    rw [comp_apply, comp_apply, changeFunctor_map, whiskerRight_apply, whiskerRight_apply,
      gaugeTensorator_hom_apply, gaugeTensorator_hom_apply]
    simp only [changeFunctor_map]
    exact channelMatrix_comm _ f (fun _ ↦ 1) c
  μIso_hom_natural_right {X Y} Z f := by
    funext c
    rw [comp_apply, comp_apply, changeFunctor_map, whiskerLeft_apply, whiskerLeft_apply,
      gaugeTensorator_hom_apply, gaugeTensorator_hom_apply]
    simp only [changeFunctor_map]
    exact channelMatrix_comm _ (fun _ ↦ 1) f c
  associativity X Y Z := by
    funext d
    simp only [comp_apply, changeFunctor_map, whiskerRight_apply, whiskerLeft_apply,
      associator_hom_apply, gaugeTensorator_hom_apply]
    -- `X ⊗ Y` is `tensorObj X Y`, and `changeFunctor` sends `X` to `⟨X.basis⟩`, by definition.
    exact gaugeTensorator_associativity g P X Y Z d
  left_unitality X := by
    -- The unit comparison is the identity, since `changeFunctor` keeps `𝟙_` by definition.
    change _ = 𝟙 (𝟙_ (Model (g • P).toPreFSymbols)) ▷ _ ≫ _
    rw [MonoidalCategory.id_whiskerRight]
    refine Eq.trans ?_ (Category.id_comp _).symm
    funext c
    rw [comp_apply, changeFunctor_map, gaugeTensorator_hom_apply, leftUnitor_hom_apply,
      leftUnitor_hom_apply, ← leftUnitorEquiv_mk_basis (g • P).toPreFSymbols X c]
    have h := channelMatrix_unit_left (fun a b c ↦ (g.val a b c).invᵀ) X (c := c) (by
      rw [FusionRules.gaugeGroup.unit_left]
      exact transpose_one)
    -- `𝟙_` is `simple _ N.unit`, and `changeFunctor` sends `X` to `⟨X.basis⟩`, by definition.
    exact ((congrArg (· * _) h).trans (Matrix.one_mul _)).symm
  right_unitality X := by
    -- The unit comparison is the identity, since `changeFunctor` keeps `𝟙_` by definition.
    change _ = _ ◁ 𝟙 (𝟙_ (Model (g • P).toPreFSymbols)) ≫ _
    rw [MonoidalCategory.whiskerLeft_id]
    refine Eq.trans ?_ (Category.id_comp _).symm
    funext c
    rw [comp_apply, changeFunctor_map, gaugeTensorator_hom_apply, rightUnitor_hom_apply,
      rightUnitor_hom_apply, ← rightUnitorEquiv_mk_basis (g • P).toPreFSymbols X c]
    have h := channelMatrix_unit_right (fun a b c ↦ (g.val a b c).invᵀ) X (c := c) (by
      rw [FusionRules.gaugeGroup.unit_right]
      exact transpose_one)
    -- `𝟙_` is `simple _ N.unit`, and `changeFunctor` sends `X` to `⟨X.basis⟩`, by definition.
    exact ((congrArg (· * _) h).trans (Matrix.one_mul _)).symm

/-- The monoidal structure on the functor `Model P ⥤ Model (g • P)` that is the identity on graded
bases and matrices: the unit comparison is the identity and the tensorator is
`TauCeti.FSymbols.Model.gaugeTensorator`. -/
@[instance_reducible]
def gaugeMonoidal : (changeFunctor P.toPreFSymbols (g • P).toPreFSymbols).Monoidal :=
  (gaugeCoreMonoidal g P).toMonoidal

/-- **Gauge equivalent F-symbols have monoidally equivalent models.** The equivalence
`Model P ≌ Model (g • P)` is monoidal: this is `TauCeti.FSymbols.Model.gaugeMonoidal`, as a
structure on the functor of the equivalence. Mathlib's `CategoryTheory.Equivalence.inverseMonoidal`
then makes the inverse functor monoidal, compatibly with the unit and the counit. -/
@[instance_reducible]
def gaugeEquivalenceMonoidal :
    (changeEquivalence P.toPreFSymbols (g • P).toPreFSymbols).functor.Monoidal :=
  gaugeMonoidal g P

/-- The monoidal structure on the functor of the equivalence is that of the functor
`Model P ⥤ Model (g • P)`. -/
theorem gaugeEquivalenceMonoidal_eq : gaugeEquivalenceMonoidal g P = gaugeMonoidal g P :=
  (rfl)

/-- The unit comparison of `TauCeti.FSymbols.Model.gaugeMonoidal` is the identity matrix in every
grade. -/
@[simp]
theorem gaugeMonoidal_ε_apply (c : ι) :
    letI := gaugeMonoidal g P
    Functor.LaxMonoidal.ε (changeFunctor P.toPreFSymbols (g • P).toPreFSymbols) c =
      (1 : Matrix ((simple P.toPreFSymbols N.unit).basis c)
        ((simple P.toPreFSymbols N.unit).basis c) R) :=
  (rfl)

/-- The inverse of the unit comparison of `TauCeti.FSymbols.Model.gaugeMonoidal` is the identity
matrix in every grade. -/
@[simp]
theorem gaugeMonoidal_η_apply (c : ι) :
    letI := gaugeMonoidal g P
    Functor.OplaxMonoidal.η (changeFunctor P.toPreFSymbols (g • P).toPreFSymbols) c =
      (1 : Matrix ((simple P.toPreFSymbols N.unit).basis c)
        ((simple P.toPreFSymbols N.unit).basis c) R) :=
  (rfl)

/-- The tensorator of `TauCeti.FSymbols.Model.gaugeMonoidal`. -/
@[simp]
theorem gaugeMonoidal_μ (X Y : Model P.toPreFSymbols) :
    letI := gaugeMonoidal g P
    Functor.LaxMonoidal.μ (changeFunctor P.toPreFSymbols (g • P).toPreFSymbols) X Y =
      (gaugeTensorator g P X Y).hom :=
  (rfl)

/-- The inverse of the tensorator of `TauCeti.FSymbols.Model.gaugeMonoidal`. -/
@[simp]
theorem gaugeMonoidal_δ (X Y : Model P.toPreFSymbols) :
    letI := gaugeMonoidal g P
    Functor.OplaxMonoidal.δ (changeFunctor P.toPreFSymbols (g • P).toPreFSymbols) X Y =
      (gaugeTensorator g P X Y).inv :=
  (rfl)

/-- The unit comparison of `TauCeti.FSymbols.Model.gaugeEquivalenceMonoidal` is the identity
matrix in every grade. -/
@[simp]
theorem gaugeEquivalenceMonoidal_ε_apply (c : ι) :
    letI := gaugeEquivalenceMonoidal g P
    Functor.LaxMonoidal.ε (changeEquivalence P.toPreFSymbols (g • P).toPreFSymbols).functor c =
      (1 : Matrix ((simple P.toPreFSymbols N.unit).basis c)
        ((simple P.toPreFSymbols N.unit).basis c) R) :=
  (rfl)

/-- The inverse of the unit comparison of `TauCeti.FSymbols.Model.gaugeEquivalenceMonoidal` is the
identity matrix in every grade. -/
@[simp]
theorem gaugeEquivalenceMonoidal_η_apply (c : ι) :
    letI := gaugeEquivalenceMonoidal g P
    Functor.OplaxMonoidal.η (changeEquivalence P.toPreFSymbols (g • P).toPreFSymbols).functor c =
      (1 : Matrix ((simple P.toPreFSymbols N.unit).basis c)
        ((simple P.toPreFSymbols N.unit).basis c) R) :=
  (rfl)

/-- The tensorator of `TauCeti.FSymbols.Model.gaugeEquivalenceMonoidal`. -/
@[simp]
theorem gaugeEquivalenceMonoidal_μ (X Y : Model P.toPreFSymbols) :
    letI := gaugeEquivalenceMonoidal g P
    Functor.LaxMonoidal.μ (changeEquivalence P.toPreFSymbols (g • P).toPreFSymbols).functor X Y =
      (gaugeTensorator g P X Y).hom :=
  (rfl)

/-- The inverse of the tensorator of `TauCeti.FSymbols.Model.gaugeEquivalenceMonoidal`. -/
@[simp]
theorem gaugeEquivalenceMonoidal_δ (X Y : Model P.toPreFSymbols) :
    letI := gaugeEquivalenceMonoidal g P
    Functor.OplaxMonoidal.δ (changeEquivalence P.toPreFSymbols (g • P).toPreFSymbols).functor X Y =
      (gaugeTensorator g P X Y).inv :=
  (rfl)

section Change

variable {P Q : FSymbols R N}

/-- The monoidal structure on the functor `Model P ⥤ Model Q` keeping graded bases and matrices,
for equal F-symbols `P` and `Q`: the unit comparison and the tensorator are identities. -/
@[instance_reducible]
def changeMonoidal (h : P = Q) : (changeFunctor P.toPreFSymbols Q.toPreFSymbols).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (Model Q.toPreFSymbols))
      μIso X Y := Iso.refl ((changeFunctor _ _).obj X ⊗ (changeFunctor _ _).obj Y)
      μIso_hom_natural_left f Z := by
        subst h
        simp [changeFunctor_self]
      μIso_hom_natural_right Z f := by
        subst h
        simp [changeFunctor_self]
      associativity X Y Z := by
        subst h
        simp [changeFunctor_self]
      left_unitality X := by
        subst h
        simp [changeFunctor_self]
      right_unitality X := by
        subst h
        simp [changeFunctor_self] }

/-- The unit comparison of `TauCeti.FSymbols.Model.changeMonoidal` is the identity. -/
@[simp]
theorem changeMonoidal_ε (h : P = Q) :
    letI := changeMonoidal h
    Functor.LaxMonoidal.ε (changeFunctor P.toPreFSymbols Q.toPreFSymbols) =
      𝟙 (simple Q.toPreFSymbols N.unit) :=
  (rfl)

/-- The inverse of the unit comparison of `TauCeti.FSymbols.Model.changeMonoidal` is the
identity. -/
@[simp]
theorem changeMonoidal_η (h : P = Q) :
    letI := changeMonoidal h
    Functor.OplaxMonoidal.η (changeFunctor P.toPreFSymbols Q.toPreFSymbols) =
      𝟙 (simple Q.toPreFSymbols N.unit) :=
  (rfl)

/-- The tensorator of `TauCeti.FSymbols.Model.changeMonoidal` is the identity. -/
@[simp]
theorem changeMonoidal_μ (h : P = Q) (X Y : Model P.toPreFSymbols) :
    letI := changeMonoidal h
    Functor.LaxMonoidal.μ (changeFunctor P.toPreFSymbols Q.toPreFSymbols) X Y =
      𝟙 ((changeFunctor P.toPreFSymbols Q.toPreFSymbols).obj (X ⊗ Y)) :=
  (rfl)

/-- The inverse of the tensorator of `TauCeti.FSymbols.Model.changeMonoidal` is the identity. -/
@[simp]
theorem changeMonoidal_δ (h : P = Q) (X Y : Model P.toPreFSymbols) :
    letI := changeMonoidal h
    Functor.OplaxMonoidal.δ (changeFunctor P.toPreFSymbols Q.toPreFSymbols) X Y =
      𝟙 ((changeFunctor P.toPreFSymbols Q.toPreFSymbols).obj (X ⊗ Y)) :=
  (rfl)

end Change

end TauCeti.FSymbols.Model
