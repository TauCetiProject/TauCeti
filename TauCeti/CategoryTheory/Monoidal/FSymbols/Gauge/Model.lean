/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Pentagon

/-!
# Gauge equivalent F-symbols have monoidally equivalent models

As a category, the model `TauCeti.FSymbols.Model P` does not depend on the F-matrices of `P`: for
any `P` and `Q` with the same fusion rules, the identity on graded bases and on matrices is an
equivalence `TauCeti.FSymbols.Model.changeEquivalence P Q : Model P ≌ Model Q`. The F-matrices
enter only in the associator.

For a normalized gauge `g` and `Q = g • P` this equivalence is monoidal. Its tensorator is diagonal
in the basis vectors of the two factors, and on the fusion channels `a ⊗ b → c` it is the transpose
of the inverse of `g^{ab}_c`; the inverse of the tensorator is the transpose of `g^{ab}_c`. The unit
comparison is the identity. The transposes appear because the matrix of a morphism `X ⟶ Y` of the
model has its rows indexed by the basis of `X`, whereas `g` acts on vectors of `Hom(a ⊗ b, c)`.

## Main definitions

* `TauCeti.FSymbols.Model.changeEquivalence`: the models of two systems of pre-F-symbols with the
  same fusion rules are equivalent categories.
* `TauCeti.FSymbols.Model.gaugeTensorator`: the tensorator, with its matrices in
  `TauCeti.FSymbols.Model.gaugeTensorator_hom_apply` and
  `TauCeti.FSymbols.Model.gaugeTensorator_inv_apply`.
* `TauCeti.FSymbols.Model.gaugeMonoidal`: the monoidal structure on `Model P ⥤ Model (g • P)`.
  Over a commutative ring this functor is also `R`-linear.
* `TauCeti.FSymbols.Model.gaugeEquivalenceMonoidal`: the same structure on the functor of the
  equivalence `Model P ≌ Model (g • P)`.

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

section Change

variable (P Q : PreFSymbols R N)

/-- The functor between the models of two systems of pre-F-symbols with the same fusion rules that
keeps the graded bases and the matrices. -/
@[expose, simps]
def changeFunctor : Model P ⥤ Model Q where
  obj X := ⟨X.basis⟩
  map f := f

/-- The models of two systems of pre-F-symbols with the same fusion rules are equivalent as
categories, by the identity on graded bases and matrices. -/
@[expose, simps]
def changeEquivalence : Model P ≌ Model Q where
  functor := changeFunctor P Q
  inverse := changeFunctor Q P
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := Category.id_comp (𝟙 ((changeFunctor P Q).obj X))

end Change

section ChannelMatrix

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
theorem channelMatrix_apply {a b c : ι} (x x' : X.basis a) (y y' : Y.basis b)
    (i j : Fin (N.N a b c)) :
    channelMatrix G X Y c ⟨a, b, x, y, i⟩ ⟨a, b, x', y', j⟩ =
      if x = x' ∧ y = y' then G a b c i j else 0 := by
  simp [channelMatrix, kroneckerMap_apply, Matrix.one_apply, ← ite_and, and_comm]

/-- Channel matrices multiply channel by channel. -/
theorem channelMatrix_mul (c : ι) :
    channelMatrix G X Y c * channelMatrix H X Y c =
      channelMatrix (fun a b c ↦ G a b c * H a b c) X Y c := by
  simp only [channelMatrix, ← blockDiagonal'_mul, ← mul_kronecker_mul, Matrix.one_mul]

/-- The identity on every channel gives the identity matrix. -/
theorem channelMatrix_one (c : ι) :
    channelMatrix (fun a b c ↦ (1 : Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R)) X Y c = 1 := by
  simp only [channelMatrix, one_kronecker_one, ← Pi.one_def, blockDiagonal'_one]

/-- Acting on the channels of `X ⊗ Y` and then on those of `(X ⊗ Y) ⊗ Z` is, after regrouping, one
matrix on the row indices of the F-matrices. -/
theorem channelMatrix_left (d : ι) :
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
theorem channelMatrix_right (d : ι) :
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

/-- If `G` is the identity on the channels `u ⊗ a → a`, its channel matrix on `𝟙 ⊗ X` is the
identity, since these are the only channels. -/
theorem channelMatrix_unit_left (hG : ∀ a, G N.unit a a = 1) (c : ι) :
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

/-- If `G` is the identity on the channels `a ⊗ u → a`, its channel matrix on `X ⊗ 𝟙` is the
identity, since these are the only channels. -/
theorem channelMatrix_unit_right (hG : ∀ a, G a N.unit a = 1) (c : ι) :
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
    refine (channelMatrix_mul _ _ X Y c).trans ?_
    simp only [← transpose_mul, Units.val_inv, transpose_one]
    exact channelMatrix_one X Y c
  inv_hom_id := by
    funext c
    refine (channelMatrix_mul _ _ X Y c).trans ?_
    simp only [← transpose_mul, Units.inv_val, transpose_one]
    exact channelMatrix_one X Y c

section Regrouping

variable (P Q : PreFSymbols R N) (X Y Z : Model P)

private theorem leftEquiv_change (d : ι) :
    leftEquiv ((changeFunctor P Q).obj X) ((changeFunctor P Q).obj Y) ((changeFunctor P Q).obj Z)
      d = leftEquiv X Y Z d :=
  Equiv.ext fun ⟨_, _, ⟨_, _, x, y, i⟩, z, j⟩ ↦
    (leftEquiv_apply (P := Q) ((changeFunctor P Q).obj X) ((changeFunctor P Q).obj Y)
      ((changeFunctor P Q).obj Z) x y z i j).trans (leftEquiv_apply X Y Z x y z i j).symm

private theorem rightEquiv_change (d : ι) :
    rightEquiv ((changeFunctor P Q).obj X) ((changeFunctor P Q).obj Y) ((changeFunctor P Q).obj Z)
      d = rightEquiv X Y Z d :=
  Equiv.ext fun ⟨_, _, x, ⟨_, _, y, z, k⟩, l⟩ ↦
    (rightEquiv_apply (P := Q) ((changeFunctor P Q).obj X) ((changeFunctor P Q).obj Y)
      ((changeFunctor P Q).obj Z) x y z k l).trans (rightEquiv_apply X Y Z x y z k l).symm

private theorem leftUnitorEquiv_change (c : ι) :
    leftUnitorEquiv ((changeFunctor P Q).obj X) c = leftUnitorEquiv X c := by
  refine Equiv.symm_bijective.injective (Equiv.ext fun x ↦ ?_)
  refine (leftUnitorEquiv_symm_apply ((changeFunctor P Q).obj X) c x).trans
    (Eq.trans ?_ (leftUnitorEquiv_symm_apply X c x).symm)
  exact congrArg (fun s ↦ (⟨N.unit, c, s, x, N.unitLeft c⟩ : (𝟙_ (Model P) ⊗ X).basis c))
    (Subsingleton.elim (α := (simple P N.unit).basis N.unit) _ _)

private theorem rightUnitorEquiv_change (c : ι) :
    rightUnitorEquiv ((changeFunctor P Q).obj X) c = rightUnitorEquiv X c := by
  refine Equiv.symm_bijective.injective (Equiv.ext fun x ↦ ?_)
  refine (rightUnitorEquiv_symm_apply ((changeFunctor P Q).obj X) c x).trans
    (Eq.trans ?_ (rightUnitorEquiv_symm_apply X c x).symm)
  exact congrArg (fun s ↦ (⟨c, N.unit, x, s, N.unitRight c⟩ : (X ⊗ 𝟙_ (Model P)).basis c))
    (Subsingleton.elim (α := (simple P N.unit).basis N.unit) _ _)

end Regrouping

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
          ((g • P).Finv t.1 t.2.1 t.2.2 d)ᵀ).submatrix (leftEquiv X Y Z d) (rightEquiv X Y Z d) *
      ((blockDiagonal' fun a ↦ blockDiagonal' fun f ↦ (1 : Matrix (X.basis a) (X.basis a) R) ⊗ₖ
        (channelMatrix G Y Z f ⊗ₖ (1 : Matrix (Fin (N.N a f d)) (Fin (N.N a f d)) R))) *
          channelMatrix G X (tensorObj Y Z) d) := by
  rw [← Matrix.mul_assoc, channelMatrix_left, channelMatrix_right, submatrix_mul_equiv,
    submatrix_mul_equiv, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  simp only [← mul_kronecker_mul, Matrix.one_mul, gauge_Finv]

/-- The matrices of the tensorator are the transposes of the inverses of those of `g`. -/
theorem gaugeTensorator_hom_apply (X Y : Model P.toPreFSymbols) (c : ι) :
    (gaugeTensorator g P X Y).hom c = channelMatrix (fun a b c ↦ (g.val a b c).invᵀ) X Y c :=
  (rfl)

/-- The matrices of the inverse of the tensorator are the transposes of those of `g`. -/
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
    rw [comp_apply, comp_apply, whiskerRight_apply, gaugeTensorator_hom_apply,
      gaugeTensorator_hom_apply]
    refine (channelMatrix_comm _ f (fun _ ↦ 1) c).trans (congrArg (_ * ·) ?_)
    exact (whiskerRight_apply f Z c).symm
  μIso_hom_natural_right {X Y} Z f := by
    funext c
    rw [comp_apply, comp_apply, whiskerLeft_apply, gaugeTensorator_hom_apply,
      gaugeTensorator_hom_apply]
    refine (channelMatrix_comm _ (fun _ ↦ 1) f c).trans (congrArg (_ * ·) ?_)
    exact (whiskerLeft_apply Z f c).symm
  associativity X Y Z := by
    funext d
    have h := gaugeTensorator_associativity g P X Y Z d
    rw [← associator_hom_apply] at h
    rw [comp_apply, comp_apply, comp_apply, comp_apply, whiskerRight_apply, whiskerLeft_apply,
      associator_hom_apply, leftEquiv_change, rightEquiv_change]
    exact h
  left_unitality X := by
    refine Eq.trans ?_ (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _).symm)
    refine Eq.trans ?_ (Category.id_comp _).symm
    funext c
    rw [comp_apply, gaugeTensorator_hom_apply, leftUnitor_hom_apply, leftUnitorEquiv_change]
    refine Eq.trans (Matrix.one_mul _).symm (congrArg₂ (· * ·) ?_ (leftUnitor_hom_apply X c).symm)
    exact (channelMatrix_unit_left _ X (fun a ↦ by
      rw [FusionRules.gaugeGroup.unit_left]; exact transpose_one) c).symm
  right_unitality X := by
    refine Eq.trans ?_ (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _).symm)
    refine Eq.trans ?_ (Category.id_comp _).symm
    funext c
    rw [comp_apply, gaugeTensorator_hom_apply, rightUnitor_hom_apply, rightUnitorEquiv_change]
    refine Eq.trans (Matrix.one_mul _).symm
      (congrArg₂ (· * ·) ?_ (rightUnitor_hom_apply X c).symm)
    exact (channelMatrix_unit_right _ X (fun a ↦ by
      rw [FusionRules.gaugeGroup.unit_right]; exact transpose_one) c).symm

/-- **Gauge equivalent F-symbols have monoidally equivalent models.** The identity on graded bases
and matrices is a monoidal functor `Model P ⥤ Model (g • P)`, with tensorator given by `g`. -/
@[instance_reducible]
def gaugeMonoidal : (changeFunctor P.toPreFSymbols (g • P).toPreFSymbols).Monoidal :=
  (gaugeCoreMonoidal g P).toMonoidal

/-- The equivalence `Model P ≌ Model (g • P)` is monoidal: this is
`TauCeti.FSymbols.Model.gaugeMonoidal`, as a structure on the functor of the equivalence. Mathlib's
`CategoryTheory.Equivalence.inverseMonoidal` then makes the inverse functor monoidal, compatibly
with the unit and the counit. -/
@[instance_reducible]
def gaugeEquivalenceMonoidal :
    (changeEquivalence P.toPreFSymbols (g • P).toPreFSymbols).functor.Monoidal :=
  gaugeMonoidal g P

/-- The unit comparison of `TauCeti.FSymbols.Model.gaugeMonoidal` is the identity matrix in every
grade. -/
theorem gaugeMonoidal_ε_apply (c : ι) :
    letI := gaugeMonoidal g P
    Functor.LaxMonoidal.ε (changeFunctor P.toPreFSymbols (g • P).toPreFSymbols) c =
      (1 : Matrix ((simple P.toPreFSymbols N.unit).basis c)
        ((simple P.toPreFSymbols N.unit).basis c) R) :=
  (rfl)

/-- The tensorator of `TauCeti.FSymbols.Model.gaugeMonoidal`. -/
theorem gaugeMonoidal_μ (X Y : Model P.toPreFSymbols) :
    letI := gaugeMonoidal g P
    Functor.LaxMonoidal.μ (changeFunctor P.toPreFSymbols (g • P).toPreFSymbols) X Y =
      (gaugeTensorator g P X Y).hom :=
  (rfl)

/-- The inverse of the tensorator of `TauCeti.FSymbols.Model.gaugeMonoidal`. -/
theorem gaugeMonoidal_δ (X Y : Model P.toPreFSymbols) :
    letI := gaugeMonoidal g P
    Functor.OplaxMonoidal.δ (changeFunctor P.toPreFSymbols (g • P).toPreFSymbols) X Y =
      (gaugeTensorator g P X Y).inv :=
  (rfl)

section Linear

variable {R : Type v} [CommRing R] (P Q : PreFSymbols R N)

instance : (changeFunctor P Q).Additive where
  map_add := rfl

instance : (changeFunctor P Q).Linear R where
  map_smul _ _ := rfl

instance : (changeEquivalence P Q).functor.Additive := inferInstanceAs (changeFunctor P Q).Additive

instance : (changeEquivalence P Q).functor.Linear R :=
  inferInstanceAs ((changeFunctor P Q).Linear R)

end Linear

end TauCeti.FSymbols.Model
