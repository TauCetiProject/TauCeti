/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.DualBasis
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extraction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.CategoryTheory.Preadditive.HomOrthogonal

/-!
# Splitting bases and the splitting matrix

Let `φ` be a fusion basis of a split simple family `S` in a monoidal `R`-linear category, with
F-symbols `F^{abc}_d`. The composition pairing of `S c ⟶ S a ⊗ S b` with `S a ⊗ S b ⟶ S c` is
perfect, so the bases `φ^{ab→c}` have dual bases `ψ^{ab→c}` of the *splitting spaces*
`S c ⟶ S a ⊗ S b`. Two families are built from them:

* the *left splitting family* `ψ^{ec→d}_j ≫ (ψ^{ab→e}_i ▷ S c)` of morphisms
  `S d ⟶ (S a ⊗ S b) ⊗ S c`, and
* the *right splitting family* `ψ^{af→d}_l ≫ (S a ◁ ψ^{bc→f}_k)` of morphisms
  `S d ⟶ S a ⊗ (S b ⊗ S c)`.

They are the bases dual to the left and right families of `φ`. The associator carries the left
splitting family to combinations of the right splitting family, with a unique matrix of
coefficients, the *splitting matrix*. It is the transpose `((F^{abc}_d)⁻¹)ᵀ` of the inverse
F-matrix, and in general not `F^{abc}_d` itself. So a table of associativity matrices recorded in
splitting bases gives the F-symbols through the inverse transpose.

## Main definitions

* `TauCeti.FusionBasis.splittingBasis`: the basis of `S c ⟶ S a ⊗ S b` dual to `φ.basis a b c`.
* `TauCeti.FusionBasis.splittingLeft`, `TauCeti.FusionBasis.splittingRight`: the left and right
  splitting families, and `TauCeti.FusionBasis.splittingLeftBasis`,
  `TauCeti.FusionBasis.splittingRightBasis`: the bases they form.

## Main results

* `TauCeti.FusionBasis.splittingBasis_unitLeft` and
  `TauCeti.FusionBasis.splittingBasis_unitRight`: the splitting basis vectors of the unit laws are
  the inverse unitors, transported through `φ.unitIso : 𝟙_ C ≅ S u`.
* `TauCeti.FusionBasis.splittingLeft_comp_left` and
  `TauCeti.FusionBasis.splittingRight_comp_right`: the splitting families are dual to the left and
  right families.
* `TauCeti.FusionBasis.splittingLeft_comp_associator` and
  `TauCeti.FusionBasis.splittingRight_comp_associator_inv`: the splitting families in terms of each
  other, with coefficients the inverse F-matrix and the F-matrix.
* `TauCeti.FusionBasis.existsUnique_splittingMatrix`: the splitting matrix is unique, and
  `TauCeti.FusionBasis.eq_transpose_Finv_of_splittingLeft_comp_associator` identifies it.
* `TauCeti.FusionBasis.fSymbols_F_eq_transpose`: the F-matrix is the transpose of the inverse of
  the splitting matrix.
* `TauCeti.FusionBasis.eq_fSymbols_of_splittingLeft_comp_associator`: F-symbols whose inverse
  transposes are the splitting matrices are the extracted F-symbols.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.1, for the splitting spaces and the associativity matrices of a fusion category.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v u u'

namespace TauCeti

namespace FusionBasis

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
variable [HasFiniteBiproducts C]
variable {ι : Type u'} {S : ι → C} {N : FusionRules ι} (φ : FusionBasis R S N)
variable (hS : IsSplitSimpleFamily R S)

/-- The **splitting basis** `ψ^{ab→c}` of `S c ⟶ S a ⊗ S b`, dual to the fusion basis `φ^{ab→c}`
of `S a ⊗ S b ⟶ S c` under composition. -/
def splittingBasis (a b c : ι) : Module.Basis (Fin (N.N a b c)) R (S c ⟶ S a ⊗ S b) :=
  hS.homToDual (φ.basis a b c)

/-- The splitting basis is the dual basis `IsSplitSimpleFamily.homToDual` of the fusion basis. -/
theorem splittingBasis_eq_homToDual (a b c : ι) :
    φ.splittingBasis hS a b c = hS.homToDual (φ.basis a b c) := (rfl)

/-- The splitting basis is dual to the fusion basis. -/
@[reassoc (attr := simp)]
theorem splittingBasis_comp_basis (a b c : ι) (i j : Fin (N.N a b c)) :
    φ.splittingBasis hS a b c i ≫ φ.basis a b c j = if i = j then 𝟙 (S c) else 0 := by
  rw [splittingBasis, hS.homToDual_comp]

/-- A family dual to the fusion basis is the splitting basis. -/
theorem eq_splittingBasis {a b c : ι} {ψ : Fin (N.N a b c) → (S c ⟶ S a ⊗ S b)}
    (h : ∀ i j, ψ i ≫ φ.basis a b c j = if i = j then 𝟙 (S c) else 0) :
    ψ = φ.splittingBasis hS a b c := by
  rw [splittingBasis, ← hS.eq_homToDual h]

/-- The splitting basis vector of `S a ⟶ S u ⊗ S a` is the inverse left unitor, transported through
the identification `φ.unitIso` of the tensor unit with `S u`.
Like `FusionBasis.basis_unitLeft`, this is not a simp lemma, so that `simp` can use
`TauCeti.FusionBasis.splittingBasis_comp_basis`. -/
theorem splittingBasis_unitLeft (a : ι) :
    φ.splittingBasis hS N.unit a a (N.unitLeft a) =
      (λ_ (S a)).inv ≫ (φ.unitIso.hom ▷ S a) := by
  rw [splittingBasis_eq_homToDual, hS.homToDual_eq_inv _
    (whiskerRightIso φ.unitIso.symm (S a) ≪≫ λ_ (S a)) (by simp [φ.basis_unitLeft])]
  simp

/-- The splitting basis vector of `S a ⟶ S a ⊗ S u` is the inverse right unitor, transported through
the identification `φ.unitIso` of the tensor unit with `S u`.
Like `FusionBasis.basis_unitRight`, this is not a simp lemma, so that `simp` can use
`TauCeti.FusionBasis.splittingBasis_comp_basis`. -/
theorem splittingBasis_unitRight (a : ι) :
    φ.splittingBasis hS a N.unit a (N.unitRight a) =
      (ρ_ (S a)).inv ≫ (S a ◁ φ.unitIso.hom) := by
  rw [splittingBasis_eq_homToDual, hS.homToDual_eq_inv _
    (whiskerLeftIso (S a) φ.unitIso.symm ≪≫ ρ_ (S a)) (by simp [φ.basis_unitRight])]
  simp

section Families

/-- The **left splitting family** `ψ^{ec→d}_j ≫ (ψ^{ab→e}_i ▷ S c)` of morphisms
`S d ⟶ (S a ⊗ S b) ⊗ S c`, indexed by the row indices `(e, i, j)` of the F-matrix. -/
def splittingLeft (a b c d : ι) (x : N.Left a b c d) : S d ⟶ (S a ⊗ S b) ⊗ S c :=
  φ.splittingBasis hS x.1 c d x.2.2 ≫ (φ.splittingBasis hS a b x.1 x.2.1 ▷ S c)

@[simp]
theorem splittingLeft_mk (a b c d e : ι) (i : Fin (N.N a b e)) (j : Fin (N.N e c d)) :
    φ.splittingLeft hS a b c d ⟨e, i, j⟩ =
      φ.splittingBasis hS e c d j ≫ (φ.splittingBasis hS a b e i ▷ S c) := (rfl)

/-- The **right splitting family** `ψ^{af→d}_l ≫ (S a ◁ ψ^{bc→f}_k)` of morphisms
`S d ⟶ S a ⊗ (S b ⊗ S c)`, indexed by the column indices `(f, k, l)` of the F-matrix. -/
def splittingRight (a b c d : ι) (y : N.Right a b c d) : S d ⟶ S a ⊗ (S b ⊗ S c) :=
  φ.splittingBasis hS a y.1 d y.2.2 ≫ (S a ◁ φ.splittingBasis hS b c y.1 y.2.1)

@[simp]
theorem splittingRight_mk (a b c d f : ι) (k : Fin (N.N b c f)) (l : Fin (N.N a f d)) :
    φ.splittingRight hS a b c d ⟨f, k, l⟩ =
      φ.splittingBasis hS a f d l ≫ (S a ◁ φ.splittingBasis hS b c f k) := (rfl)

/-- The left splitting family is dual to the left family. -/
@[reassoc (attr := simp)]
theorem splittingLeft_comp_left [DecidableEq ι] (a b c d : ι)
    [(tensorRight (S c)).PreservesZeroMorphisms] (x x' : N.Left a b c d) :
    φ.splittingLeft hS a b c d x ≫ φ.left a b c d x' = if x = x' then 𝟙 (S d) else 0 := by
  obtain ⟨e, i, j⟩ := x
  obtain ⟨e', i', j'⟩ := x'
  simpa only [splittingLeft_mk, left_mk, Functor.flip_obj_map, curriedTensor_map_app] using
    hS.homOrthogonal.comp_map_comp_map_comp (tensorRight (S c))
      (φ.splittingBasis_comp_basis hS a b) (fun e ↦ φ.splittingBasis_comp_basis hS e c d)
      ⟨e, i, j⟩ ⟨e', i', j'⟩

/-- The right splitting family is dual to the right family. -/
@[reassoc (attr := simp)]
theorem splittingRight_comp_right [DecidableEq ι] (a b c d : ι)
    [(tensorLeft (S a)).PreservesZeroMorphisms] (y y' : N.Right a b c d) :
    φ.splittingRight hS a b c d y ≫ φ.right a b c d y' = if y = y' then 𝟙 (S d) else 0 := by
  obtain ⟨f, k, l⟩ := y
  obtain ⟨f', k', l'⟩ := y'
  simpa only [splittingRight_mk, right_mk, curriedTensor_obj_map] using
    hS.homOrthogonal.comp_map_comp_map_comp (tensorLeft (S a))
      (φ.splittingBasis_comp_basis hS b c) (fun f ↦ φ.splittingBasis_comp_basis hS a f d)
      ⟨f, k, l⟩ ⟨f', k', l'⟩

variable [MonoidalPreadditive C] [MonoidalLinear R C] [Fintype ι]

/-- The left splitting family is a basis of `S d ⟶ (S a ⊗ S b) ⊗ S c`, the dual basis of
`TauCeti.FusionBasis.leftBasis`. -/
def splittingLeftBasis (a b c d : ι) :
    Module.Basis (N.Left a b c d) R (S d ⟶ (S a ⊗ S b) ⊗ S c) :=
  hS.homToDual (φ.leftBasis hS a b c d)

@[simp]
theorem coe_splittingLeftBasis (a b c d : ι) :
    ⇑(φ.splittingLeftBasis hS a b c d) = φ.splittingLeft hS a b c d := by
  classical
  rw [splittingLeftBasis]
  exact (hS.eq_homToDual fun x x' ↦ by rw [coe_leftBasis, splittingLeft_comp_left]).symm

/-- The right splitting family is a basis of `S d ⟶ S a ⊗ (S b ⊗ S c)`, the dual basis of
`TauCeti.FusionBasis.rightBasis`. -/
def splittingRightBasis (a b c d : ι) :
    Module.Basis (N.Right a b c d) R (S d ⟶ S a ⊗ (S b ⊗ S c)) :=
  hS.homToDual (φ.rightBasis hS a b c d)

@[simp]
theorem coe_splittingRightBasis (a b c d : ι) :
    ⇑(φ.splittingRightBasis hS a b c d) = φ.splittingRight hS a b c d := by
  classical
  rw [splittingRightBasis]
  exact (hS.eq_homToDual fun y y' ↦ by rw [coe_rightBasis, splittingRight_comp_right]).symm

end Families

section SplittingMatrix

variable [MonoidalPreadditive C] [MonoidalLinear R C] [Fintype ι] [DecidableEq ι]

/-- **The splitting matrix is the inverse transpose of the F-matrix**: across the associator, the
left splitting family is expressed in the right splitting family by the inverse F-matrix, with the
summation over its row index. -/
theorem splittingLeft_comp_associator (a b c d : ι) (x : N.Left a b c d) :
    φ.splittingLeft hS a b c d x ≫ (α_ (S a) (S b) (S c)).hom =
      ∑ y, (φ.fSymbols hS).Finv a b c d y x • φ.splittingRight hS a b c d y := by
  rw [← coe_splittingLeftBasis, ← coe_splittingRightBasis, splittingLeftBasis, splittingRightBasis]
  exact hS.homToDual_comp_of_comp_eq_sum
    (M := fun x y ↦ (φ.fSymbols hS).Finv a b c d y x) (fun y ↦ by
      rw [coe_rightBasis, coe_leftBasis, associator_comp_right_eq_fSymbols φ hS]) x

/-- Across the inverse associator, the right splitting family is expressed in the left splitting
family by the F-matrix, with the summation over its row index. -/
theorem splittingRight_comp_associator_inv (a b c d : ι) (y : N.Right a b c d) :
    φ.splittingRight hS a b c d y ≫ (α_ (S a) (S b) (S c)).inv =
      ∑ x, (φ.fSymbols hS).F a b c d x y • φ.splittingLeft hS a b c d x := by
  rw [← coe_splittingLeftBasis, ← coe_splittingRightBasis, splittingLeftBasis, splittingRightBasis]
  exact hS.homToDual_comp_of_comp_eq_sum
    (M := fun y x ↦ (φ.fSymbols hS).F a b c d x y) (fun x ↦ by
      rw [coe_leftBasis, coe_rightBasis, φ.left_eq_fSymbols hS, Iso.inv_hom_id_assoc]) y

variable {φ hS}

/-- A matrix expressing the left splitting family in the right splitting family across the
associator is the transpose of the inverse F-matrix. -/
theorem eq_transpose_Finv_of_splittingLeft_comp_associator {a b c d : ι}
    {G : Matrix (N.Left a b c d) (N.Right a b c d) R}
    (hG : ∀ x, φ.splittingLeft hS a b c d x ≫ (α_ (S a) (S b) (S c)).hom =
      ∑ y, G x y • φ.splittingRight hS a b c d y) :
    G = ((φ.fSymbols hS).Finv a b c d).transpose := by
  ext x y
  have h := congrArg (fun f ↦ (φ.splittingRightBasis hS a b c d).repr f y)
    ((hG x).symm.trans (φ.splittingLeft_comp_associator hS a b c d x))
  rw [Matrix.transpose_apply]
  simpa only [← coe_splittingRightBasis, Module.Basis.repr_sum_self] using h

/-- The F-matrix is the transpose of the inverse of the splitting matrix. The row and column
indices of the splitting matrix `G` are different types, so its inverse is given as a left inverse
`H`. -/
theorem fSymbols_F_eq_transpose {a b c d : ι}
    {G : Matrix (N.Left a b c d) (N.Right a b c d) R}
    {H : Matrix (N.Right a b c d) (N.Left a b c d) R}
    (hG : ∀ x, φ.splittingLeft hS a b c d x ≫ (α_ (S a) (S b) (S c)).hom =
      ∑ y, G x y • φ.splittingRight hS a b c d y) (hH : H * G = 1) :
    (φ.fSymbols hS).F a b c d = H.transpose := by
  have h : (φ.fSymbols hS).Finv a b c d * H.transpose = 1 := by
    rw [← Matrix.transpose_one, ← hH, Matrix.transpose_mul,
      eq_transpose_Finv_of_splittingLeft_comp_associator hG, Matrix.transpose_transpose]
  exact (Matrix.right_inv_eq_left_inv h ((φ.fSymbols hS).F_mul_Finv a b c d)).symm

/-- **F-symbols from splitting bases**: if the transposes of the inverse F-matrices of `P` express
the left splitting family in the right splitting family across the associator, then `P` is the
system of extracted F-symbols. -/
theorem eq_fSymbols_of_splittingLeft_comp_associator {P : FSymbols R N}
    (hP : ∀ a b c d (x : N.Left a b c d),
      φ.splittingLeft hS a b c d x ≫ (α_ (S a) (S b) (S c)).hom =
        ∑ y, P.Finv a b c d y x • φ.splittingRight hS a b c d y) :
    P = φ.fSymbols hS := by
  refine FSymbols.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ funext fun d ↦ ?_
  refine ((fSymbols_F_eq_transpose (G := (P.Finv a b c d).transpose)
    (H := (P.F a b c d).transpose) (fun x ↦ ?_) ?_).trans (Matrix.transpose_transpose _)).symm
  · simpa only [Matrix.transpose_apply] using hP a b c d x
  · rw [← Matrix.transpose_mul, P.Finv_mul_F, Matrix.transpose_one]

variable (φ hS)

omit [DecidableEq ι] in
/-- **The splitting matrix.** There is exactly one matrix expressing the left splitting family in
the right splitting family across the associator. -/
theorem existsUnique_splittingMatrix (a b c d : ι) :
    ∃! G : Matrix (N.Left a b c d) (N.Right a b c d) R,
      ∀ x, φ.splittingLeft hS a b c d x ≫ (α_ (S a) (S b) (S c)).hom =
        ∑ y, G x y • φ.splittingRight hS a b c d y := by
  classical
  refine ⟨((φ.fSymbols hS).Finv a b c d).transpose, fun x ↦ ?_,
    fun _ ↦ eq_transpose_Finv_of_splittingLeft_comp_associator⟩
  simpa only [Matrix.transpose_apply] using φ.splittingLeft_comp_associator hS a b c d x

end SplittingMatrix

end FusionBasis

end TauCeti
