/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Hexagon
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Pentagon
import TauCeti.LinearAlgebra.Matrix.Kronecker.BlockDiagonal
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# The braiding of the F-symbol model

Let `P` be F-symbols and `X` pre-R-symbols for `P`: invertible R-matrices, for which no hexagon is
assumed. They define a natural isomorphism `V ⊗ W ≅ W ⊗ V` in the model category
`TauCeti.FSymbols.Model P`: it exchanges the two basis vectors, and its inverse acts on the fusion
channels by the R-matrices. The two hexagons for this isomorphism, at three objects of the model,
are equivalent to the hexagon equations of the R-matrices at the grades in which the three objects
have basis vectors. So R-symbols make the model a braided category, and conversely the isomorphism
built from pre-R-symbols is a braiding only if they are R-symbols.

## Main definitions

* `TauCeti.PreRSymbols.braiding`: the natural isomorphism `V ⊗ W ≅ W ⊗ V` of the model.
* `TauCeti.RSymbols.braidedCategory`: the braided category structure given by R-symbols.

## Main results

* `TauCeti.PreRSymbols.braiding_inv_entry`: the entry of `(β_ V W).inv` in the row of `(w, v, j)`
  and the column of `(v, w, i)` is `R^{ab}_c[i,j]`; `TauCeti.PreRSymbols.braiding_hom_entry` is the
  same for `(β_ V W).hom` and the inverse R-matrix.
* `TauCeti.PreRSymbols.simpleTensorBasis_eq_sum_braiding`: over a commutative ring, the R-matrices
  expand a standard fusion vector in the braided ones, without any hexagon.
* `TauCeti.PreRSymbols.braiding_naturality`: naturality in both variables, without any hexagon;
  `TauCeti.PreRSymbols.braiding_naturality_right` and
  `TauCeti.PreRSymbols.braiding_naturality_left` are the cases of one variable.
* `TauCeti.PreRSymbols.braiding_hexagon_forward_iff` and
  `TauCeti.PreRSymbols.braiding_hexagon_reverse_iff`: the hexagons of the model in terms of the
  hexagon equations.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.3, Fig. 20, p. 81, and §E.7.5, Definition E.29, p. 103.
-/

public section

noncomputable section

open CategoryTheory Matrix

open CategoryTheory.MonoidalCategory (whiskerLeftIso whiskerLeftIso_hom whiskerLeftIso_inv
  whiskerRightIso whiskerRightIso_hom whiskerRightIso_inv)

open scoped MonoidalCategory Kronecker

namespace TauCeti

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι} {P : FSymbols R N}

namespace PreRSymbols

open FSymbols

variable (X : PreRSymbols P)

/-- The basis of `W ⊗ V` in grade `c`, with the basis vector of `V` listed first. The domain is the
`Σ`-type that `(W ⊗ V).basis c` unfolds to. -/
private def swapEquiv (V W : Model P.toPreFSymbols) (c : ι) :
    (Σ b a, W.basis b × V.basis a × Fin (N.N b a c)) ≃
      Σ a b, V.basis a × W.basis b × Fin (N.N b a c) where
  toFun := fun ⟨b, a, w, v, j⟩ ↦ ⟨a, b, v, w, j⟩
  invFun := fun ⟨a, b, v, w, j⟩ ↦ ⟨b, a, w, v, j⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The natural isomorphism `V ⊗ W ≅ W ⊗ V` of the model given by pre-R-symbols. It exchanges the
two basis vectors, and acts on the fusion channels `a ⊗ b → c` by the transpose of `(R^{ab}_c)⁻¹`;
its inverse acts by the transpose of `R^{ab}_c`. -/
def braiding (V W : Model P.toPreFSymbols) : V ⊗ W ≅ W ⊗ V where
  hom c := (blockDiagonal' fun a ↦ blockDiagonal' fun b ↦
    (1 : Matrix (V.basis a) (V.basis a) R) ⊗ₖ
      ((1 : Matrix (W.basis b) (W.basis b) R) ⊗ₖ (X.Rinv a b c)ᵀ)).submatrix
        (Equiv.refl _) (swapEquiv V W c)
  inv c := (blockDiagonal' fun a ↦ blockDiagonal' fun b ↦
    (1 : Matrix (V.basis a) (V.basis a) R) ⊗ₖ
      ((1 : Matrix (W.basis b) (W.basis b) R) ⊗ₖ (X.R a b c)ᵀ)).submatrix
        (swapEquiv V W c) (Equiv.refl _)
  hom_inv_id := by
    ext1 c
    rw [Model.comp_apply, Model.id_apply, submatrix_mul_equiv]
    simp only [← blockDiagonal'_mul, ← mul_kronecker_mul, ← transpose_mul, X.R_mul_Rinv,
      Matrix.one_mul, transpose_one, one_kronecker_one, ← Pi.one_def, blockDiagonal'_one]
    rw [submatrix_one_equiv]
  inv_hom_id := by
    ext1 c
    rw [Model.comp_apply, Model.id_apply, submatrix_mul_equiv]
    simp only [← blockDiagonal'_mul, ← mul_kronecker_mul, ← transpose_mul, X.Rinv_mul_R,
      Matrix.one_mul, transpose_one, one_kronecker_one, ← Pi.one_def, blockDiagonal'_one]
    rw [submatrix_one_equiv]

private theorem braiding_hom_apply (V W : Model P.toPreFSymbols) (c : ι) :
    (X.braiding V W).hom c = (blockDiagonal' fun a ↦ blockDiagonal' fun b ↦
      (1 : Matrix (V.basis a) (V.basis a) R) ⊗ₖ
        ((1 : Matrix (W.basis b) (W.basis b) R) ⊗ₖ (X.Rinv a b c)ᵀ)).submatrix
          (Equiv.refl _) (swapEquiv V W c) := rfl

private theorem braiding_inv_apply (V W : Model P.toPreFSymbols) (c : ι) :
    (X.braiding V W).inv c = (blockDiagonal' fun a ↦ blockDiagonal' fun b ↦
      (1 : Matrix (V.basis a) (V.basis a) R) ⊗ₖ
        ((1 : Matrix (W.basis b) (W.basis b) R) ⊗ₖ (X.R a b c)ᵀ)).submatrix
          (swapEquiv V W c) (Equiv.refl _) := rfl

/-- The entry of `(X.braiding V W).inv` in the row of `(w, v, j)` and the column of `(v', w', i)`,
for basis vectors in the same grades, is `R^{ab}_c[i,j]` if the basis vectors agree. -/
@[simp]
theorem braiding_inv_entry (V W : Model P.toPreFSymbols) {a b c : ι} (v v' : V.basis a)
    (w w' : W.basis b) (j : Fin (N.N b a c)) (i : Fin (N.N a b c)) :
    (X.braiding V W).inv c ⟨b, a, w, v, j⟩ ⟨a, b, v', w', i⟩ =
      if v = v' ∧ w = w' then X.R a b c i j else 0 := by
  rw [braiding_inv_apply]
  by_cases hv : v = v' <;> by_cases hw : w = w' <;>
    simp [swapEquiv, kroneckerMap_apply, hv, hw]

/-- The entry of `(X.braiding V W).hom` in the row of `(v, w, i)` and the column of `(w', v', j)`,
for basis vectors in the same grades, is `(R^{ab}_c)⁻¹[j,i]` if the basis vectors agree. -/
@[simp]
theorem braiding_hom_entry (V W : Model P.toPreFSymbols) {a b c : ι} (v v' : V.basis a)
    (w w' : W.basis b) (i : Fin (N.N a b c)) (j : Fin (N.N b a c)) :
    (X.braiding V W).hom c ⟨a, b, v, w, i⟩ ⟨b, a, w', v', j⟩ =
      if v = v' ∧ w = w' then X.Rinv a b c j i else 0 := by
  rw [braiding_hom_apply]
  by_cases hv : v = v' <;> by_cases hw : w = w' <;>
    simp [swapEquiv, kroneckerMap_apply, hv, hw]

/-- The entries of `(X.braiding V W).inv` between basis vectors in different grades vanish. -/
theorem braiding_inv_entry_of_grade_ne (V W : Model P.toPreFSymbols) {a b a' b' c : ι}
    (v : V.basis a) (v' : V.basis a') (w : W.basis b) (w' : W.basis b') (j : Fin (N.N b a c))
    (i : Fin (N.N a' b' c)) (h : a ≠ a' ∨ b ≠ b') :
    (X.braiding V W).inv c ⟨b, a, w, v, j⟩ ⟨a', b', v', w', i⟩ = 0 := by
  rw [braiding_inv_apply]
  obtain rfl | ha := eq_or_ne a a'
  · simp [swapEquiv, blockDiagonal'_apply_ne _ _ _ (h.resolve_left (· rfl))]
  · simp [swapEquiv, blockDiagonal'_apply_ne _ _ _ ha]

/-- The entries of `(X.braiding V W).hom` between basis vectors in different grades vanish. -/
theorem braiding_hom_entry_of_grade_ne (V W : Model P.toPreFSymbols) {a b a' b' c : ι}
    (v : V.basis a) (v' : V.basis a') (w : W.basis b) (w' : W.basis b') (i : Fin (N.N a b c))
    (j : Fin (N.N b' a' c)) (h : a ≠ a' ∨ b ≠ b') :
    (X.braiding V W).hom c ⟨a, b, v, w, i⟩ ⟨b', a', w', v', j⟩ = 0 := by
  rw [braiding_hom_apply]
  obtain rfl | ha := eq_or_ne a a'
  · simp [swapEquiv, blockDiagonal'_apply_ne _ _ _ (h.resolve_left (· rfl))]
  · simp [swapEquiv, blockDiagonal'_apply_ne _ _ _ ha]

section FusionVectors

variable {R : Type v} [CommRing R] {P : FSymbols R N} (X : PreRSymbols P)

/-- In the model, the standard fusion vector `i` of `a ⊗ b → c` is the combination of the braided
standard fusion vectors of `b ⊗ a → c` with coefficients the row `i` of `R^{ab}_c`. -/
theorem simpleTensorBasis_eq_sum_braiding (a b c : ι) (i : Fin (N.N a b c)) :
    Model.simpleTensorBasis (P := P.toPreFSymbols) a b c i =
      ∑ j, X.R a b c i j •
        ((X.braiding (Model.simple _ a) (Model.simple _ b)).hom ≫
          Model.simpleTensorBasis b a c j) := by
  simp only [← Linear.comp_smul, ← Preadditive.comp_sum]
  rw [← Iso.inv_comp_eq]
  apply (Model.homSimpleEquiv _ c).injective
  rw [Model.homSimpleEquiv_comp, Model.homSimpleEquiv_simpleTensorBasis, map_sum]
  ext w
  obtain ⟨j, rfl⟩ := (Model.simpleTensorIndexEquiv (P := P.toPreFSymbols) b a c).surjective w
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Model.simpleTensorIndexEquiv_apply,
    Model.simpleTensorIndexEquiv_apply, braiding_inv_entry, Finset.sum_apply]
  simp [Model.simpleTensorBasis_apply_default]

end FusionVectors

/-- The isomorphism given by pre-R-symbols is natural in both variables. -/
theorem braiding_naturality {V V' W W' : Model P.toPreFSymbols} (f : V ⟶ V') (g : W ⟶ W') :
    (f ⊗ₘ g) ≫ (X.braiding V' W').hom = (X.braiding V W).hom ≫ (g ⊗ₘ f) := by
  ext1 c
  -- The tensor product `g ⊗ f`, with the basis vectors listed in the order of `f ⊗ g`.
  have hswap : (g ⊗ₘ f) c = (blockDiagonal' fun a ↦ blockDiagonal' fun b ↦
      (f a : Matrix (V.basis a) (V'.basis a) R) ⊗ₖ
        ((g b : Matrix (W.basis b) (W'.basis b) R) ⊗ₖ
          (1 : Matrix (Fin (N.N b a c)) (Fin (N.N b a c)) R))).submatrix
        (swapEquiv V W c) (swapEquiv V' W' c) := by
    ext ⟨b, a, w, v, j⟩ ⟨b', a', w', v', j'⟩
    obtain rfl | ha := eq_or_ne a a' <;> obtain rfl | hb := eq_or_ne b b'
    · simp [Model.tensorHom_apply, swapEquiv, kroneckerMap_apply, mul_left_comm]
    all_goals simp [Model.tensorHom_apply, swapEquiv, blockDiagonal'_apply_ne, *]
  rw [Model.comp_apply, Model.comp_apply, hswap, braiding_hom_apply, braiding_hom_apply,
    submatrix_mul_equiv, Model.tensorHom_apply, Equiv.coe_refl, Equiv.coe_refl,
    mul_submatrix_id_left]
  simp only [← blockDiagonal'_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- The isomorphism given by pre-R-symbols is natural in the second variable. -/
theorem braiding_naturality_right (V : Model P.toPreFSymbols) {W W' : Model P.toPreFSymbols}
    (g : W ⟶ W') : V ◁ g ≫ (X.braiding V W').hom = (X.braiding V W).hom ≫ g ▷ V := by
  simpa only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] using
    X.braiding_naturality (𝟙 V) g

/-- The isomorphism given by pre-R-symbols is natural in the first variable. -/
theorem braiding_naturality_left {V V' : Model P.toPreFSymbols} (f : V ⟶ V')
    (W : Model P.toPreFSymbols) :
    f ▷ W ≫ (X.braiding V' W).hom = (X.braiding V W).hom ≫ W ◁ f := by
  simpa only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] using
    X.braiding_naturality f (𝟙 W)

/-! ### The hexagons

Every map in a hexagon for `U`, `V`, `W` is, in each grade `d` and after regrouping the bases by the
grades `(a, b, c)` of the three factors, block diagonal with a matrix on fusion channels in each
block. So a hexagon in the model is a matrix identity in each block. -/

section Hexagon

/-- The block diagonal matrix with blocks `1 ⊗ M t`, for spectator index types `S t`. This is only
an abbreviation, so that the lemmas on such matrices apply. -/
private abbrev blocks (S : ι × ι × ι → Type*) [∀ t, DecidableEq (S t)] {A B : ι × ι × ι → Type*}
    (M : ∀ t, Matrix (A t) (B t) R) : Matrix (Σ t, S t × A t) (Σ t, S t × B t) R :=
  blockDiagonal' fun t ↦ (1 : Matrix (S t) (S t) R) ⊗ₖ M t

variable (U V W : Model P.toPreFSymbols) (d : ι)

/-- The basis vectors of the three factors in the grades `t`. -/
private abbrev Spec (t : ι × ι × ι) : Type _ := U.basis t.1 × V.basis t.2.1 × W.basis t.2.2

/-- The basis of `(V ⊗ U) ⊗ W`, regrouped by the grades of `U`, `V`, `W`. -/
private def leftSwap : ((V ⊗ U) ⊗ W).basis d ≃
    Σ t : ι × ι × ι, Spec U V W t × N.Left t.2.1 t.1 t.2.2 d where
  toFun := fun ⟨e, c, ⟨b, a, v, u, i⟩, w, j⟩ ↦ ⟨(a, b, c), (u, v, w), ⟨e, i, j⟩⟩
  invFun := fun ⟨(a, b, c), (u, v, w), ⟨e, i, j⟩⟩ ↦ ⟨e, c, ⟨b, a, v, u, i⟩, w, j⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The basis of `V ⊗ (U ⊗ W)`, regrouped by the grades of `U`, `V`, `W`. -/
private def rightSwap : (V ⊗ (U ⊗ W)).basis d ≃
    Σ t : ι × ι × ι, Spec U V W t × N.Right t.2.1 t.1 t.2.2 d where
  toFun := fun ⟨b, f, v, ⟨a, c, u, w, k⟩, l⟩ ↦ ⟨(a, b, c), (u, v, w), ⟨f, k, l⟩⟩
  invFun := fun ⟨(a, b, c), (u, v, w), ⟨f, k, l⟩⟩ ↦ ⟨b, f, v, ⟨a, c, u, w, k⟩, l⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The basis of `(V ⊗ W) ⊗ U`, regrouped by the grades of `U`, `V`, `W`. -/
private def leftRotate : ((V ⊗ W) ⊗ U).basis d ≃
    Σ t : ι × ι × ι, Spec U V W t × N.Left t.2.1 t.2.2 t.1 d where
  toFun := fun ⟨e, a, ⟨b, c, v, w, i⟩, u, j⟩ ↦ ⟨(a, b, c), (u, v, w), ⟨e, i, j⟩⟩
  invFun := fun ⟨(a, b, c), (u, v, w), ⟨e, i, j⟩⟩ ↦ ⟨e, a, ⟨b, c, v, w, i⟩, u, j⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The basis of `V ⊗ (W ⊗ U)`, regrouped by the grades of `U`, `V`, `W`. -/
private def rightRotate : (V ⊗ (W ⊗ U)).basis d ≃
    Σ t : ι × ι × ι, Spec U V W t × N.Right t.2.1 t.2.2 t.1 d where
  toFun := fun ⟨b, f, v, ⟨c, a, w, u, k⟩, l⟩ ↦ ⟨(a, b, c), (u, v, w), ⟨f, k, l⟩⟩
  invFun := fun ⟨(a, b, c), (u, v, w), ⟨f, k, l⟩⟩ ↦ ⟨b, f, v, ⟨c, a, w, u, k⟩, l⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The basis of `(U ⊗ W) ⊗ V`, regrouped by the grades of `U`, `V`, `W`. -/
private def leftSwapLast : ((U ⊗ W) ⊗ V).basis d ≃
    Σ t : ι × ι × ι, Spec U V W t × N.Left t.1 t.2.2 t.2.1 d where
  toFun := fun ⟨e, b, ⟨a, c, u, w, i⟩, v, j⟩ ↦ ⟨(a, b, c), (u, v, w), ⟨e, i, j⟩⟩
  invFun := fun ⟨(a, b, c), (u, v, w), ⟨e, i, j⟩⟩ ↦ ⟨e, b, ⟨a, c, u, w, i⟩, v, j⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The basis of `U ⊗ (W ⊗ V)`, regrouped by the grades of `U`, `V`, `W`. -/
private def rightSwapLast : (U ⊗ (W ⊗ V)).basis d ≃
    Σ t : ι × ι × ι, Spec U V W t × N.Right t.1 t.2.2 t.2.1 d where
  toFun := fun ⟨a, f, u, ⟨c, b, w, v, k⟩, l⟩ ↦ ⟨(a, b, c), (u, v, w), ⟨f, k, l⟩⟩
  invFun := fun ⟨(a, b, c), (u, v, w), ⟨f, k, l⟩⟩ ↦ ⟨a, f, u, ⟨c, b, w, v, k⟩, l⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The basis of `(W ⊗ U) ⊗ V`, regrouped by the grades of `U`, `V`, `W`. -/
private def leftRotateBack : ((W ⊗ U) ⊗ V).basis d ≃
    Σ t : ι × ι × ι, Spec U V W t × N.Left t.2.2 t.1 t.2.1 d where
  toFun := fun ⟨e, b, ⟨c, a, w, u, i⟩, v, j⟩ ↦ ⟨(a, b, c), (u, v, w), ⟨e, i, j⟩⟩
  invFun := fun ⟨(a, b, c), (u, v, w), ⟨e, i, j⟩⟩ ↦ ⟨e, b, ⟨c, a, w, u, i⟩, v, j⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The basis of `W ⊗ (U ⊗ V)`, regrouped by the grades of `U`, `V`, `W`. -/
private def rightRotateBack : (W ⊗ (U ⊗ V)).basis d ≃
    Σ t : ι × ι × ι, Spec U V W t × N.Right t.2.2 t.1 t.2.1 d where
  toFun := fun ⟨c, f, w, ⟨a, b, u, v, k⟩, l⟩ ↦ ⟨(a, b, c), (u, v, w), ⟨f, k, l⟩⟩
  invFun := fun ⟨(a, b, c), (u, v, w), ⟨f, k, l⟩⟩ ↦ ⟨c, f, w, ⟨a, b, u, v, k⟩, l⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The reordering `(a, b, c) ↦ (b, a, c)` of three grades. -/
private def swapGrades : ι × ι × ι ≃ ι × ι × ι where
  toFun t := (t.2.1, t.1, t.2.2)
  invFun t := (t.2.1, t.1, t.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The reordering `(a, b, c) ↦ (b, c, a)` of three grades. -/
private def rotateGrades : ι × ι × ι ≃ ι × ι × ι where
  toFun t := (t.2.1, t.2.2, t.1)
  invFun t := (t.2.2, t.1, t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The reordering `(a, b, c) ↦ (a, c, b)` of three grades. -/
private def swapLastGrades : ι × ι × ι ≃ ι × ι × ι where
  toFun t := (t.1, t.2.2, t.2.1)
  invFun t := (t.1, t.2.2, t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-! The monoidal structure of the model of F-symbols agrees with the one of the underlying
pre-F-symbols by unfolding its definition. The associator is computed for pre-F-symbols, so the next
two lemmas hold by this unfolding, and the associators in the hexagons are rewritten with them. -/

private theorem associator_inv_blocks : (α_ U V W).inv d =
    (blocks (Spec U V W) fun t ↦ (P.F t.1 t.2.1 t.2.2 d)ᵀ).submatrix
      (Model.rightEquiv U V W d) (Model.leftEquiv U V W d) :=
  Model.associator_inv_apply U V W d

private theorem associator_hom_blocks : (α_ U V W).hom d =
    (blocks (Spec U V W) fun t ↦ (P.Finv t.1 t.2.1 t.2.2 d)ᵀ).submatrix
      (Model.leftEquiv U V W d) (Model.rightEquiv U V W d) :=
  Model.associator_hom_apply U V W d

private theorem associator_inv_rotate : (α_ V W U).inv d =
    (blocks (Spec U V W) fun t ↦ (P.F t.2.1 t.2.2 t.1 d)ᵀ).submatrix
      (rightRotate U V W d) (leftRotate U V W d) := by
  rw [associator_inv_blocks]
  exact submatrix_blockDiagonal'_one_kronecker_eq (m := Spec U V W) (m' := Spec V W U)
    rotateGrades.injective (s := fun _ x ↦ (x.2.1, x.2.2, x.1))
    (fun _ ↦ Function.LeftInverse.injective (g := fun x ↦ (x.2.2, x.1, x.2.1)) fun _ ↦ rfl)
    (fun t ↦ (P.F t.1 t.2.1 t.2.2 d)ᵀ)
    (fun ⟨_, _, _, ⟨_, _, _, _, _⟩, _⟩ ↦ Model.rightEquiv_apply _ _ _ _ _ _ _ _)
    fun ⟨_, _, ⟨_, _, _, _, _⟩, _, _⟩ ↦ Model.leftEquiv_apply _ _ _ _ _ _ _ _

private theorem associator_inv_swap : (α_ V U W).inv d =
    (blocks (Spec U V W) fun t ↦ (P.F t.2.1 t.1 t.2.2 d)ᵀ).submatrix
      (rightSwap U V W d) (leftSwap U V W d) := by
  rw [associator_inv_blocks]
  exact submatrix_blockDiagonal'_one_kronecker_eq (m := Spec U V W) (m' := Spec V U W)
    swapGrades.injective (s := fun _ x ↦ (x.2.1, x.1, x.2.2))
    (fun _ ↦ Function.LeftInverse.injective (g := fun x ↦ (x.2.1, x.1, x.2.2)) fun _ ↦ rfl)
    (fun t ↦ (P.F t.1 t.2.1 t.2.2 d)ᵀ)
    (fun ⟨_, _, _, ⟨_, _, _, _, _⟩, _⟩ ↦ Model.rightEquiv_apply _ _ _ _ _ _ _ _)
    fun ⟨_, _, ⟨_, _, _, _, _⟩, _, _⟩ ↦ Model.leftEquiv_apply _ _ _ _ _ _ _ _

private theorem associator_hom_rotateBack : (α_ W U V).hom d =
    (blocks (Spec U V W) fun t ↦ (P.Finv t.2.2 t.1 t.2.1 d)ᵀ).submatrix
      (leftRotateBack U V W d) (rightRotateBack U V W d) := by
  rw [associator_hom_blocks]
  exact submatrix_blockDiagonal'_one_kronecker_eq (m := Spec U V W) (m' := Spec W U V)
    rotateGrades.symm.injective (s := fun _ x ↦ (x.2.2, x.1, x.2.1))
    (fun _ ↦ Function.LeftInverse.injective (g := fun x ↦ (x.2.1, x.2.2, x.1)) fun _ ↦ rfl)
    (fun t ↦ (P.Finv t.1 t.2.1 t.2.2 d)ᵀ)
    (fun ⟨_, _, ⟨_, _, _, _, _⟩, _, _⟩ ↦ Model.leftEquiv_apply _ _ _ _ _ _ _ _)
    fun ⟨_, _, _, ⟨_, _, _, _, _⟩, _⟩ ↦ Model.rightEquiv_apply _ _ _ _ _ _ _ _

private theorem associator_hom_swapLast : (α_ U W V).hom d =
    (blocks (Spec U V W) fun t ↦ (P.Finv t.1 t.2.2 t.2.1 d)ᵀ).submatrix
      (leftSwapLast U V W d) (rightSwapLast U V W d) := by
  rw [associator_hom_blocks]
  exact submatrix_blockDiagonal'_one_kronecker_eq (m := Spec U V W) (m' := Spec U W V)
    swapLastGrades.injective (s := fun _ x ↦ (x.1, x.2.2, x.2.1))
    (fun _ ↦ Function.LeftInverse.injective (g := fun x ↦ (x.1, x.2.2, x.2.1)) fun _ ↦ rfl)
    (fun t ↦ (P.Finv t.1 t.2.1 t.2.2 d)ᵀ)
    (fun ⟨_, _, ⟨_, _, _, _, _⟩, _, _⟩ ↦ Model.leftEquiv_apply _ _ _ _ _ _ _ _)
    fun ⟨_, _, _, ⟨_, _, _, _, _⟩, _⟩ ↦ Model.rightEquiv_apply _ _ _ _ _ _ _ _

private theorem braiding_whiskerRight_blocks : ((X.braiding U V).inv ▷ W) d =
    (blocks (Spec U V W) fun t ↦ (X.braidWhiskerRight t.1 t.2.1 t.2.2 d)ᵀ).submatrix
      (leftSwap U V W d) (Model.leftEquiv U V W d) := by
  ext ⟨e, c, ⟨b, a, v, u, i⟩, w, j⟩ ⟨e', c', ⟨a', b', u', v', i'⟩, w', j'⟩
  obtain rfl | he := eq_or_ne e e' <;> obtain rfl | hc := eq_or_ne c c' <;>
    obtain rfl | ha := eq_or_ne a a' <;> obtain rfl | hb := eq_or_ne b b'
  -- The first goal is the diagonal block. In the other goals two grades differ, and both sides
  -- vanish.
  · obtain rfl | hj := eq_or_ne j j' <;> by_cases hu : u = u' <;> by_cases hv : v = v' <;>
      by_cases hw : w = w' <;>
      simp [braiding_inv_apply, swapEquiv, blocks, leftSwap, braidWhiskerRight_eq,
        kroneckerMap_apply, Ne.symm, *]
  all_goals simp [braiding_inv_apply, swapEquiv, blocks, leftSwap, braidWhiskerRight_eq,
    blockDiagonal'_apply_ne, *]

private theorem braiding_whiskerLeft_blocks : (U ◁ (X.braiding V W).inv) d =
    (blocks (Spec U V W) fun t ↦ (X.braidWhiskerLeft t.1 t.2.1 t.2.2 d)ᵀ).submatrix
      (rightSwapLast U V W d) (Model.rightEquiv U V W d) := by
  ext ⟨a, f, u, ⟨c, b, w, v, k⟩, l⟩ ⟨a', f', u', ⟨b', c', v', w', k'⟩, l'⟩
  obtain rfl | hf := eq_or_ne f f' <;> obtain rfl | hc := eq_or_ne c c' <;>
    obtain rfl | ha := eq_or_ne a a' <;> obtain rfl | hb := eq_or_ne b b'
  · obtain rfl | hl := eq_or_ne l l' <;> by_cases hu : u = u' <;> by_cases hv : v = v' <;>
      by_cases hw : w = w' <;>
      simp [braiding_inv_apply, swapEquiv, blocks, rightSwapLast, braidWhiskerLeft_eq,
        kroneckerMap_apply, Ne.symm, *]
  all_goals simp [braiding_inv_apply, swapEquiv, blocks, rightSwapLast, braidWhiskerLeft_eq,
    blockDiagonal'_apply_ne, *]

private theorem braiding_tensorRight_blocks : (X.braiding U (V ⊗ W)).inv d =
    (blocks (Spec U V W) fun t ↦ (X.braidTensorRight t.1 t.2.1 t.2.2 d)ᵀ).submatrix
      (leftRotate U V W d) (Model.rightEquiv U V W d) := by
  ext ⟨f, a, ⟨b, c, v, w, k⟩, u, m⟩ ⟨a', f', u', ⟨b', c', v', w', k'⟩, l⟩
  obtain rfl | hf := eq_or_ne f f' <;> obtain rfl | hc := eq_or_ne c c' <;>
    obtain rfl | ha := eq_or_ne a a' <;> obtain rfl | hb := eq_or_ne b b'
  · obtain rfl | hk := eq_or_ne k k' <;> by_cases hu : u = u' <;> by_cases hv : v = v' <;>
      by_cases hw : w = w' <;>
      simp [blocks, leftRotate, braidTensorRight_eq,
        kroneckerMap_apply, Ne.symm, *]
  all_goals simp [braiding_inv_apply, swapEquiv, blocks, leftRotate, braidTensorRight_eq,
    kroneckerMap_apply, Matrix.one_apply, blockDiagonal'_apply_ne, *]

private theorem braiding_tensorLeft_blocks : (X.braiding (U ⊗ V) W).inv d =
    (blocks (Spec U V W) fun t ↦ (X.braidTensorLeft t.1 t.2.1 t.2.2 d)ᵀ).submatrix
      (rightRotateBack U V W d) (Model.leftEquiv U V W d) := by
  ext ⟨c, e, w, ⟨a, b, u, v, i⟩, m⟩ ⟨e', c', ⟨a', b', u', v', i'⟩, w', j⟩
  obtain rfl | he := eq_or_ne e e' <;> obtain rfl | hc := eq_or_ne c c' <;>
    obtain rfl | ha := eq_or_ne a a' <;> obtain rfl | hb := eq_or_ne b b'
  · obtain rfl | hi := eq_or_ne i i' <;> by_cases hu : u = u' <;> by_cases hv : v = v' <;>
      by_cases hw : w = w' <;>
      simp [blocks, rightRotateBack, braidTensorLeft_eq,
        kroneckerMap_apply, Ne.symm, *]
  all_goals simp [braiding_inv_apply, swapEquiv, blocks, rightRotateBack, braidTensorLeft_eq,
    kroneckerMap_apply, Matrix.one_apply, blockDiagonal'_apply_ne, *]

private theorem braiding_whiskerLeft_swap : (V ◁ (X.braiding U W).inv) d =
    (blocks (Spec U V W) fun t ↦ (X.braidWhiskerLeft t.2.1 t.1 t.2.2 d)ᵀ).submatrix
      (rightRotate U V W d) (rightSwap U V W d) := by
  rw [braiding_whiskerLeft_blocks]
  exact submatrix_blockDiagonal'_one_kronecker_eq (m := Spec U V W) (m' := Spec V U W)
    swapGrades.injective (s := fun _ x ↦ (x.2.1, x.1, x.2.2))
    (fun _ ↦ Function.LeftInverse.injective (g := fun x ↦ (x.2.1, x.1, x.2.2)) fun _ ↦ rfl)
    (fun t ↦ (X.braidWhiskerLeft t.1 t.2.1 t.2.2 d)ᵀ)
    (fun _ ↦ rfl)
    fun ⟨_, _, _, ⟨_, _, _, _, _⟩, _⟩ ↦ Model.rightEquiv_apply _ _ _ _ _ _ _ _

private theorem braiding_whiskerRight_swapLast : ((X.braiding U W).inv ▷ V) d =
    (blocks (Spec U V W) fun t ↦ (X.braidWhiskerRight t.1 t.2.2 t.2.1 d)ᵀ).submatrix
      (leftRotateBack U V W d) (leftSwapLast U V W d) := by
  rw [braiding_whiskerRight_blocks]
  exact submatrix_blockDiagonal'_one_kronecker_eq (m := Spec U V W) (m' := Spec U W V)
    swapLastGrades.injective (s := fun _ x ↦ (x.1, x.2.2, x.2.1))
    (fun _ ↦ Function.LeftInverse.injective (g := fun x ↦ (x.1, x.2.2, x.2.1)) fun _ ↦ rfl)
    (fun t ↦ (X.braidWhiskerRight t.1 t.2.1 t.2.2 d)ᵀ)
    (fun _ ↦ rfl)
    fun ⟨_, _, ⟨_, _, _, _, _⟩, _, _⟩ ↦ Model.leftEquiv_apply _ _ _ _ _ _ _ _

/-- **The forward hexagon in the model.** For the isomorphism given by pre-R-symbols, the hexagon
that braids `U` past `V ⊗ W` holds exactly when the R-matrices satisfy the forward hexagon equation
at all outer indices in whose grades the three objects have basis vectors. -/
theorem braiding_hexagon_forward_iff :
    (α_ U V W).hom ≫ (X.braiding U (V ⊗ W)).hom ≫ (α_ V W U).hom =
        ((X.braiding U V).hom ▷ W) ≫ (α_ V U W).hom ≫ (V ◁ (X.braiding U W).hom) ↔
      ∀ a b c, Nonempty (U.basis a) → Nonempty (V.basis b) → Nonempty (W.basis c) →
        X.HexagonForwardAt a b c := by
  have hiso := Iso.inv_eq_inv (α_ U V W ≪≫ X.braiding U (V ⊗ W) ≪≫ α_ V W U)
    (whiskerRightIso (X.braiding U V) W ≪≫ α_ V U W ≪≫ whiskerLeftIso V (X.braiding U W))
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc] at hiso
  have key (d : ι) : ((α_ V W U).inv ≫ (X.braiding U (V ⊗ W)).inv ≫ (α_ U V W).inv) d =
      ((V ◁ (X.braiding U W).inv) ≫ (α_ V U W).inv ≫ ((X.braiding U V).inv ▷ W)) d ↔
      ∀ t, Nonempty (Spec U V W t) →
        P.F t.1 t.2.1 t.2.2 d * X.braidTensorRight t.1 t.2.1 t.2.2 d * P.F t.2.1 t.2.2 t.1 d =
          X.braidWhiskerRight t.1 t.2.1 t.2.2 d * P.F t.2.1 t.1 t.2.2 d *
            X.braidWhiskerLeft t.2.1 t.1 t.2.2 d := by
    simp only [Model.comp_apply]
    rw [associator_inv_rotate, braiding_tensorRight_blocks, associator_inv_blocks,
      braiding_whiskerLeft_swap, associator_inv_swap, braiding_whiskerRight_blocks]
    simp only [submatrix_mul_equiv, blockDiagonal'_one_kronecker_mul_blockDiagonal'_one_kronecker]
    rw [(submatrix_injective (Equiv.surjective _) (Equiv.surjective _)).eq_iff,
      blockDiagonal'_one_kronecker_inj]
    simp only [← transpose_mul, transpose_inj]
  rw [← hiso]
  constructor
  · rintro h a b c ⟨u⟩ ⟨v⟩ ⟨w⟩
    exact (X.hexagonForwardAt_iff_mul a b c).mpr fun d ↦
      (key d).mp (by rw [h]) (a, b, c) ⟨(u, v, w)⟩
  · intro h
    ext1 d
    refine (key d).mpr ?_
    rintro ⟨a, b, c⟩ ⟨u, v, w⟩
    exact (X.hexagonForwardAt_iff_mul a b c).mp (h a b c ⟨u⟩ ⟨v⟩ ⟨w⟩) d

/-- **The reverse hexagon in the model.** For the isomorphism given by pre-R-symbols, the hexagon
that braids `U ⊗ V` past `W` holds exactly when the R-matrices satisfy the reverse hexagon equation
at all outer indices in whose grades the three objects have basis vectors. -/
theorem braiding_hexagon_reverse_iff :
    (α_ U V W).inv ≫ (X.braiding (U ⊗ V) W).hom ≫ (α_ W U V).inv =
        (U ◁ (X.braiding V W).hom) ≫ (α_ U W V).inv ≫ ((X.braiding U W).hom ▷ V) ↔
      ∀ a b c, Nonempty (U.basis a) → Nonempty (V.basis b) → Nonempty (W.basis c) →
        X.HexagonReverseAt a b c := by
  have hiso := Iso.inv_eq_inv ((α_ U V W).symm ≪≫ X.braiding (U ⊗ V) W ≪≫ (α_ W U V).symm)
    (whiskerLeftIso U (X.braiding V W) ≪≫ (α_ U W V).symm ≪≫ whiskerRightIso (X.braiding U W) V)
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc] at hiso
  have key (d : ι) : ((α_ W U V).hom ≫ (X.braiding (U ⊗ V) W).inv ≫ (α_ U V W).hom) d =
      (((X.braiding U W).inv ▷ V) ≫ (α_ U W V).hom ≫ (U ◁ (X.braiding V W).inv)) d ↔
      ∀ t, Nonempty (Spec U V W t) →
        P.Finv t.1 t.2.1 t.2.2 d * X.braidTensorLeft t.1 t.2.1 t.2.2 d *
            P.Finv t.2.2 t.1 t.2.1 d =
          X.braidWhiskerLeft t.1 t.2.1 t.2.2 d * P.Finv t.1 t.2.2 t.2.1 d *
            X.braidWhiskerRight t.1 t.2.2 t.2.1 d := by
    simp only [Model.comp_apply]
    rw [associator_hom_rotateBack, braiding_tensorLeft_blocks, associator_hom_blocks,
      braiding_whiskerRight_swapLast, associator_hom_swapLast, braiding_whiskerLeft_blocks]
    simp only [submatrix_mul_equiv, blockDiagonal'_one_kronecker_mul_blockDiagonal'_one_kronecker]
    rw [(submatrix_injective (Equiv.surjective _) (Equiv.surjective _)).eq_iff,
      blockDiagonal'_one_kronecker_inj]
    simp only [← transpose_mul, transpose_inj]
  rw [← hiso]
  constructor
  · rintro h a b c ⟨u⟩ ⟨v⟩ ⟨w⟩
    exact (X.hexagonReverseAt_iff_mul a b c).mpr fun d ↦
      (key d).mp (by rw [h]) (a, b, c) ⟨(u, v, w)⟩
  · intro h
    ext1 d
    refine (key d).mpr ?_
    rintro ⟨a, b, c⟩ ⟨u, v, w⟩
    exact (X.hexagonReverseAt_iff_mul a b c).mp (h a b c ⟨u⟩ ⟨v⟩ ⟨w⟩) d

end Hexagon

end PreRSymbols

namespace RSymbols

open FSymbols

/-- **The braiding of the model given by R-symbols.** The entry of `(β_ V W).inv` in the row of
`(w, v, j)` and the column of `(v, w, i)` is `R^{ab}_c[i,j]`
(`TauCeti.PreRSymbols.braiding_inv_entry`). This is not an instance, because F-symbols can carry
several systems of R-symbols. -/
@[instance_reducible]
def braidedCategory (Q : RSymbols P) : BraidedCategory (Model P.toPreFSymbols) where
  braiding := Q.toPreRSymbols.braiding
  braiding_naturality_right V _ _ g := Q.toPreRSymbols.braiding_naturality_right V g
  braiding_naturality_left f W := Q.toPreRSymbols.braiding_naturality_left f W
  hexagon_forward U V W := (Q.toPreRSymbols.braiding_hexagon_forward_iff U V W).mpr
    fun a b c _ _ _ ↦ Q.hexagon_forward a b c
  hexagon_reverse U V W := (Q.toPreRSymbols.braiding_hexagon_reverse_iff U V W).mpr
    fun a b c _ _ _ ↦ Q.hexagon_reverse a b c

/-- The braiding of the model is the isomorphism built from the R-matrices. -/
@[simp]
theorem braidedCategory_braiding (Q : RSymbols P) (V W : Model P.toPreFSymbols) :
    Q.braidedCategory.braiding V W = Q.toPreRSymbols.braiding V W := (rfl)

/-- Pre-R-symbols whose isomorphism is the braiding of a braided category structure on the model are
R-symbols. This is the converse of `TauCeti.RSymbols.braidedCategory`. -/
def ofBraidedCategory (X : PreRSymbols P) (B : BraidedCategory (Model P.toPreFSymbols))
    (h : ∀ V W, B.braiding V W = X.braiding V W) : RSymbols P where
  toPreRSymbols := X
  hexagon_forward a b c := by
    refine (X.braiding_hexagon_forward_iff (Model.simple _ a) (Model.simple _ b)
      (Model.simple _ c)).mp ?_ a b c ⟨default⟩ ⟨default⟩ ⟨default⟩
    simpa only [h] using B.hexagon_forward (Model.simple _ a) (Model.simple _ b) (Model.simple _ c)
  hexagon_reverse a b c := by
    refine (X.braiding_hexagon_reverse_iff (Model.simple _ a) (Model.simple _ b)
      (Model.simple _ c)).mp ?_ a b c ⟨default⟩ ⟨default⟩ ⟨default⟩
    simpa only [h] using B.hexagon_reverse (Model.simple _ a) (Model.simple _ b) (Model.simple _ c)

/-- The R-matrices of `TauCeti.RSymbols.ofBraidedCategory` are the given ones. -/
@[simp]
theorem ofBraidedCategory_toPreRSymbols (X : PreRSymbols P)
    (B : BraidedCategory (Model P.toPreFSymbols)) (h : ∀ V W, B.braiding V W = X.braiding V W) :
    (ofBraidedCategory X B h).toPreRSymbols = X := (rfl)

/-- The braided category structure given by the R-symbols of a braided category structure on the
model has the same braiding. -/
theorem ofBraidedCategory_braidedCategory_braiding (X : PreRSymbols P)
    (B : BraidedCategory (Model P.toPreFSymbols)) (h : ∀ V W, B.braiding V W = X.braiding V W)
    (V W : Model P.toPreFSymbols) :
    (ofBraidedCategory X B h).braidedCategory.braiding V W = B.braiding V W := by
  rw [braidedCategory_braiding, ofBraidedCategory_toPreRSymbols, h]

end RSymbols

end TauCeti

end
