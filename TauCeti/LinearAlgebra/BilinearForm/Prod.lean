/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.LinearAlgebra.PerfectPairing.Prod
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.Dual.Pi

/-!
# Products of bilinear forms

The product of two bilinear forms is the block-diagonal form on the product module: each factor
carries its own form and the two factors are orthogonal to each other. It is the bilinear
counterpart of `QuadraticMap.prod`, and it is the form an orthogonal direct sum of bilinear
modules carries.

Symmetry, alternation, separation and nondegeneracy are componentwise, flipping is
componentwise, and a product of perfect pairings is a perfect pairing.

The orthogonal sum of a finite family of bilinear forms on the product of their modules is the
bilinear counterpart of `QuadraticMap.pi`: its quadratic map is the `QuadraticMap.pi` of the
quadratic maps. Symmetry, alternation, separation and nondegeneracy are again componentwise, and
flipping is componentwise. For a single form `B` on `M` it gives the orthogonal-sum form
`∑ᵢ B (x i) (y i)` on `ι → M`, for which the action of a square matrix `u` on `ι → M`
(`Matrix.Module.matrixModule`) is adjoint to the action of its transpose `uᵀ`.

## Main declarations

* `LinearMap.BilinForm.prod`: the block-diagonal form on a product module.
* `LinearMap.BilinForm.toQuadraticMap_prod`: the quadratic map of the product form is the
  product of the quadratic maps.
* `LinearMap.BilinForm.isSymm_prod_iff`, `LinearMap.BilinForm.isAlt_prod_iff`: the product form
  is symmetric (alternating) exactly when both factors are.
* `LinearMap.BilinForm.isSymm_prod_toBilin'`: the orthogonal sum `⟨c⟩ ⊕ ⟨d⟩` of two rank-one
  forms is symmetric.
* `LinearMap.BilinForm.flip_prod`: flipping the product form flips both factors.
* `LinearMap.BilinForm.separatingLeft_prod_iff`, `LinearMap.BilinForm.separatingRight_prod_iff`:
  the product form is left (right) separating exactly when both factors are.
* `LinearMap.BilinForm.nondegenerate_prod_iff`: the product form is nondegenerate exactly when
  both factors are.
* `LinearMap.BilinForm.instIsPerfPairProd`: a product of perfect pairings is a perfect pairing.
* `LinearMap.compl₁₂_fst_add_compl₁₂_snd_compl₂_prodMap`: the form `P x (j y)` of an orthogonal
  sum of pairings, with `j = j₁ × j₂`, is the product of the two forms `Pᵢ xᵢ (jᵢ yᵢ)`.
* `LinearMap.BilinForm.eq_prodMap_of_transpose`: the transpose of a left-separating product form
  is the product of the transposes of the factors.
* `LinearMap.BilinForm.pi`: the orthogonal sum of a finite family of forms on a product module.
* `LinearMap.BilinForm.instIsPerfPairPi`: a finite orthogonal sum of perfect pairings is a perfect
  pairing.
* `LinearMap.BilinForm.pi_apply_single_left`, `LinearMap.BilinForm.pi_apply_single_right`: a
  vector supported in one factor pairs through the form of that factor.
* `LinearMap.BilinForm.pi_injective`, `LinearMap.BilinForm.pi_smul`,
  `LinearMap.BilinForm.compl₁₂_pi_piMap`: the orthogonal sum determines the family, commutes with
  scalar multiplication, and precomposing it with block-diagonal maps precomposes each member.
* `LinearMap.BilinForm.pi_matrix_smul_left_eq_transpose_smul_right`: for the orthogonal-sum form
  of a single form, the action of a matrix `u` on `ι → M` is adjoint to the action of `uᵀ`.
* `LinearMap.BilinForm.toQuadraticMap_pi`: the quadratic map of the orthogonal sum is the
  `QuadraticMap.pi` of the quadratic maps.
* `LinearMap.BilinForm.isAlt_pi_iff`, `LinearMap.BilinForm.isSymm_pi_iff`,
  `LinearMap.BilinForm.nondegenerate_pi_iff`: the orthogonal sum is alternating (symmetric,
  nondegenerate) exactly when every member is.
-/

public section

namespace LinearMap.BilinForm

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The block-diagonal bilinear form on a product module: the two factors keep their own forms
and pair to zero with each other. -/
def prod (B : LinearMap.BilinForm R M) (C : LinearMap.BilinForm R N) :
    LinearMap.BilinForm R (M × N) :=
  B.comp (LinearMap.fst R M N) (LinearMap.fst R M N) +
    C.comp (LinearMap.snd R M N) (LinearMap.snd R M N)

@[simp]
theorem prod_apply (B : LinearMap.BilinForm R M) (C : LinearMap.BilinForm R N) (x y : M × N) :
    B.prod C x y = B x.1 y.1 + C x.2 y.2 :=
  (rfl)

/-- The Gram matrix in a product basis is block diagonal. -/
theorem toMatrix_prod (B : LinearMap.BilinForm R M) (C : LinearMap.BilinForm R N)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Module.Basis ι R M) (c : Module.Basis κ R N) :
    (B.prod C).toMatrix (b.prod c) = Matrix.fromBlocks (B.toMatrix b) 0 0 (C.toMatrix c) := by
  ext (i | i) (j | j) <;> simp [toMatrix_apply, prod_apply, Module.Basis.prod_apply]

/-- Adding the rank-one multiplication form adds a unit block to the Gram matrix. -/
theorem toMatrix_prod_mul (B : LinearMap.BilinForm R M) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) :
    (B.prod (LinearMap.mul R R)).toMatrix (b.prod (Module.Basis.singleton Unit R)) =
      Matrix.fromBlocks (B.toMatrix b) 0 0 1 := by
  rw [toMatrix_prod]
  congr 1
  ext i j
  simp [toMatrix_apply]

/-- Adding the rank-one multiplication form preserves the Gram determinant. -/
theorem det_toMatrix_prod_mul {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (B : LinearMap.BilinForm R M) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) :
    ((B.prod (LinearMap.mul R R)).toMatrix (b.prod (Module.Basis.singleton Unit R))).det =
      (B.toMatrix b).det := by
  rw [toMatrix_prod_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- The quadratic map of a product of bilinear forms is the product of the quadratic maps. -/
@[simp]
theorem toQuadraticMap_prod (B : LinearMap.BilinForm R M) (C : LinearMap.BilinForm R N) :
    (B.prod C).toQuadraticMap = B.toQuadraticMap.prod C.toQuadraticMap := by
  ext p
  simp

/-- A product of bilinear forms is symmetric exactly when both factors are. -/
@[simp]
theorem isSymm_prod_iff {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N} :
    (B.prod C).IsSymm ↔ B.IsSymm ∧ C.IsSymm := by
  refine ⟨fun h ↦ ⟨⟨fun x y ↦ ?_⟩, ⟨fun x y ↦ ?_⟩⟩, fun ⟨hB, hC⟩ ↦ ⟨fun x y ↦ ?_⟩⟩
  · simpa using h.eq (x, 0) (y, 0)
  · simpa using h.eq (0, x) (0, y)
  · simp [hB.eq x.1, hC.eq x.2]

/-- The orthogonal sum `⟨c⟩ ⊕ ⟨d⟩` of two rank-one forms is symmetric. -/
theorem isSymm_prod_toBilin' (c d : R) :
    ((Matrix.toBilin' !![c]).prod (Matrix.toBilin' !![d])).IsSymm :=
  isSymm_prod_iff.mpr
    ⟨Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.isDiag_of_subsingleton _).isSymm,
      Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.isDiag_of_subsingleton _).isSymm⟩

/-- A product of bilinear forms is alternating exactly when both factors are. -/
@[simp]
theorem isAlt_prod_iff {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N} :
    (B.prod C).IsAlt ↔ B.IsAlt ∧ C.IsAlt :=
  ⟨fun h ↦ ⟨fun x ↦ by simpa using h (x, 0), fun x ↦ by simpa using h (0, x)⟩,
    fun ⟨hB, hC⟩ x ↦ by simp [hB.self_eq_zero, hC.self_eq_zero]⟩

/-- An alternating form on `M × R` is determined by its values with first argument in
`M × {0}`. Alternation determines the reversed pairs and the value at `(0, 1)` twice. -/
theorem IsAlt.prod_ext {B C : LinearMap.BilinForm R (M × R)} (hB : B.IsAlt) (hC : C.IsAlt)
    (h : ∀ m y, B (m, 0) y = C (m, 0) y) : B = C := by
  refine LinearMap.prod_ext (LinearMap.ext fun m ↦ LinearMap.ext (h m)) ?_
  refine LinearMap.ext_ring (LinearMap.prod_ext (LinearMap.ext fun m ↦ ?_) ?_)
  · have hsum : B (m, 0) (0, 1) + B (0, 1) (m, 0) = 0 :=
      LinearMap.congr_fun₂ hB.add_flip_eq_zero (m, 0) (0, 1)
    rw [h] at hsum
    exact neg_unique hsum (LinearMap.congr_fun₂ hC.add_flip_eq_zero (m, 0) (0, 1))
  · exact LinearMap.ext_ring ((hB.self_eq_zero (0, 1)).trans (hC.self_eq_zero (0, 1)).symm)

/-- Curried, the product form is the product of the two curried forms followed by the
identification of a product of duals with the dual of the product. -/
private theorem prod_eq_dualProdDualEquivDual_comp_prodMap (B : LinearMap.BilinForm R M)
    (C : LinearMap.BilinForm R N) :
    B.prod C = (Module.dualProdDualEquivDual R M N).toLinearMap ∘ₗ B.prodMap C :=
  LinearMap.compl₁₂_fst_add_compl₁₂_snd_eq_dualProdDualEquivDual_comp_prodMap B C

/-- Flipping a product of bilinear forms flips each factor. -/
@[simp]
theorem flip_prod (B : LinearMap.BilinForm R M) (C : LinearMap.BilinForm R N) :
    LinearMap.flip (B.prod C) = prod (LinearMap.flip B) (LinearMap.flip C) :=
  LinearMap.flip_compl₁₂_fst_add_compl₁₂_snd B C

/-- A product of bilinear forms is left-separating exactly when both factors are. -/
@[simp]
theorem separatingLeft_prod_iff {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N} :
    (B.prod C).SeparatingLeft ↔ B.SeparatingLeft ∧ C.SeparatingLeft := by
  simp [separatingLeft_iff_ker_eq_bot, prod_eq_dualProdDualEquivDual_comp_prodMap,
    LinearMap.ker_prodMap, Submodule.prod_eq_bot_iff]

/-- A product of bilinear forms is right-separating exactly when both factors are. -/
@[simp]
theorem separatingRight_prod_iff {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N} :
    (B.prod C).SeparatingRight ↔ B.SeparatingRight ∧ C.SeparatingRight := by
  simp only [← flip_separatingLeft, flip_prod, separatingLeft_prod_iff]

/-- A product of bilinear forms is nondegenerate exactly when both factors are. -/
@[simp]
theorem nondegenerate_prod_iff {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N} :
    (B.prod C).Nondegenerate ↔ B.Nondegenerate ∧ C.Nondegenerate := by
  simp only [Nondegenerate, LinearMap.Nondegenerate, separatingLeft_prod_iff,
    separatingRight_prod_iff, and_and_and_comm]

/-- A product of perfect pairings is a perfect pairing. -/
instance instIsPerfPairProd {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N}
    [B.IsPerfPair] [C.IsPerfPair] : (B.prod C).IsPerfPair :=
  inferInstanceAs (B.compl₁₂ (LinearMap.fst R M N) (LinearMap.fst R M N) +
    C.compl₁₂ (LinearMap.snd R M N) (LinearMap.snd R M N)).IsPerfPair

/-- **The transpose of an orthogonal sum preserves both summands**: if `τ₁`, `τ₂` are transposes
of `B₁`, `B₂` (`B₁ (τ₁ x) y = B₁ y x`), the transpose of the left-separating form `B₁.prod B₂` is
`Prod.map τ₁ τ₂`. -/
theorem eq_prodMap_of_transpose {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {B₁ : LinearMap.BilinForm R M} {B₂ : LinearMap.BilinForm R N}
    (hB : (B₁.prod B₂).SeparatingLeft) {τ : M × N → M × N} {τ₁ : M → M} {τ₂ : N → N}
    (hτ : ∀ x y, B₁.prod B₂ (τ x) y = B₁.prod B₂ y x) (hτ₁ : ∀ x y, B₁ (τ₁ x) y = B₁ y x)
    (hτ₂ : ∀ x y, B₂ (τ₂ x) y = B₂ y x) : τ = Prod.map τ₁ τ₂ := by
  funext x
  refine sub_eq_zero.1 (hB _ fun y ↦ ?_)
  rw [LinearMap.map_sub₂, hτ, sub_eq_zero]
  simp [hτ₁, hτ₂]

section Pi

variable {ι : Type*} {Mᵢ : ι → Type*} [∀ i, AddCommMonoid (Mᵢ i)] [∀ i, Module R (Mᵢ i)]
  [Fintype ι]

/-- The orthogonal sum of a finite family of bilinear forms on the product module: each factor
carries its own form and distinct factors pair to zero. -/
def pi (B : ∀ i, LinearMap.BilinForm R (Mᵢ i)) : LinearMap.BilinForm R (∀ i, Mᵢ i) :=
  ∑ i, (B i).comp (LinearMap.proj i) (LinearMap.proj i)

/-- The orthogonal sum pairs two vectors factor by factor. -/
@[simp]
theorem pi_apply (B : ∀ i, LinearMap.BilinForm R (Mᵢ i)) (x y : ∀ i, Mᵢ i) :
    pi B x y = ∑ i, B i (x i) (y i) := by
  simp [pi]

/-- Pairing with a vector supported in one factor reads off the form of that factor. -/
theorem pi_apply_single_left [DecidableEq ι] (B : ∀ i, LinearMap.BilinForm R (Mᵢ i)) (i : ι)
    (x : Mᵢ i) (y : ∀ i, Mᵢ i) : pi B (Pi.single i x) y = B i x (y i) := by
  rw [pi_apply, Fintype.sum_eq_single i fun j hj ↦ by simp [Pi.single_eq_of_ne hj]]
  simp

/-- Pairing with a vector supported in one factor reads off the form of that factor. -/
theorem pi_apply_single_right [DecidableEq ι] (B : ∀ i, LinearMap.BilinForm R (Mᵢ i))
    (x : ∀ i, Mᵢ i) (i : ι) (y : Mᵢ i) : pi B x (Pi.single i y) = B i (x i) y := by
  rw [pi_apply, Fintype.sum_eq_single i fun j hj ↦ by simp [Pi.single_eq_of_ne hj]]
  simp

/-- The orthogonal sum of a family of bilinear forms determines the family. -/
theorem pi_injective :
    Function.Injective (pi : (∀ i, LinearMap.BilinForm R (Mᵢ i)) → LinearMap.BilinForm R _) := by
  classical
  intro B C h
  ext i x y
  simpa only [pi_apply_single_left, Pi.single_eq_same] using
    congr($h (Pi.single i x) (Pi.single i y))

@[simp]
theorem pi_inj {B C : ∀ i, LinearMap.BilinForm R (Mᵢ i)} : pi B = pi C ↔ B = C :=
  pi_injective.eq_iff

/-- Scaling every member of a family scales its orthogonal sum. -/
@[simp]
theorem pi_smul (c : R) (B : ∀ i, LinearMap.BilinForm R (Mᵢ i)) : pi (c • B) = c • pi B := by
  ext x y
  simp [Finset.mul_sum]

/-- Precomposing the orthogonal sum with block-diagonal maps precomposes each member with its
blocks. -/
@[simp]
theorem compl₁₂_pi_piMap {Nᵢ : ι → Type*} [∀ i, AddCommMonoid (Nᵢ i)] [∀ i, Module R (Nᵢ i)]
    (B : ∀ i, LinearMap.BilinForm R (Mᵢ i)) (g h : ∀ i, Nᵢ i →ₗ[R] Mᵢ i) :
    (pi B).compl₁₂ (LinearMap.piMap g) (LinearMap.piMap h) =
      pi fun i ↦ (B i).compl₁₂ (g i) (h i) := by
  ext x y
  simp

open scoped Matrix Matrix.Module in
/-- For the orthogonal-sum form `∑ᵢ B (x i) (y i)` on `ι → M`, the action of a matrix `u` on
`ι → M` is adjoint to the action of its transpose `uᵀ`. -/
theorem pi_matrix_smul_left_eq_transpose_smul_right {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [DecidableEq ι] (B : LinearMap.BilinForm R M) (u : Matrix ι ι R) (x y : ι → M) :
    pi (fun _ : ι ↦ B) (u • x) y = pi (fun _ : ι ↦ B) x (uᵀ • y) := by
  simp only [pi_apply, Matrix.Module.smul_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The quadratic map of the orthogonal sum of a family of bilinear forms is the orthogonal sum of
their quadratic maps. -/
@[simp]
theorem toQuadraticMap_pi (B : ∀ i, LinearMap.BilinForm R (Mᵢ i)) :
    (pi B).toQuadraticMap = QuadraticMap.pi fun i ↦ (B i).toQuadraticMap := by
  ext x
  simp

/-- The orthogonal sum of a family of bilinear forms is alternating exactly when every member
is. -/
@[simp]
theorem isAlt_pi_iff {B : ∀ i, LinearMap.BilinForm R (Mᵢ i)} :
    (pi B).IsAlt ↔ ∀ i, (B i).IsAlt := by
  classical
  exact ⟨fun h i x ↦ by
      simpa only [pi_apply_single_left, Pi.single_eq_same] using h (Pi.single i x),
    fun h x ↦ by simp [fun i ↦ (h i).self_eq_zero]⟩

/-- The orthogonal sum of a family of bilinear forms is symmetric exactly when every member
is. -/
@[simp]
theorem isSymm_pi_iff {B : ∀ i, LinearMap.BilinForm R (Mᵢ i)} :
    (pi B).IsSymm ↔ ∀ i, (B i).IsSymm := by
  classical
  exact ⟨fun h i ↦ ⟨fun x y ↦ by
      simpa only [pi_apply_single_left, Pi.single_eq_same] using
        h.eq (Pi.single i x) (Pi.single i y)⟩,
    fun h ↦ ⟨fun x y ↦ by simp [fun i ↦ (h i).eq (x i)]⟩⟩

/-- Flipping the orthogonal sum of a family of bilinear forms flips each member. -/
@[simp]
theorem flip_pi (B : ∀ i, LinearMap.BilinForm R (Mᵢ i)) :
    LinearMap.flip (pi B) = pi fun i ↦ LinearMap.flip (B i) := by
  ext x y
  simp

/-- The orthogonal sum of a family of bilinear forms is left-separating exactly when every
member is. -/
@[simp]
theorem separatingLeft_pi_iff {B : ∀ i, LinearMap.BilinForm R (Mᵢ i)} :
    (pi B).SeparatingLeft ↔ ∀ i, (B i).SeparatingLeft := by
  classical
  refine ⟨fun h i x hx ↦ ?_, fun h x hx ↦ funext fun i ↦ h i (x i) fun y ↦ ?_⟩
  · simpa using h (Pi.single i x) fun y ↦ by rw [pi_apply_single_left]; exact hx (y i)
  · rw [← pi_apply_single_right]; exact hx (Pi.single i y)

/-- The orthogonal sum of a family of bilinear forms is right-separating exactly when every
member is. -/
@[simp]
theorem separatingRight_pi_iff {B : ∀ i, LinearMap.BilinForm R (Mᵢ i)} :
    (pi B).SeparatingRight ↔ ∀ i, (B i).SeparatingRight := by
  simp only [← flip_separatingLeft, flip_pi, separatingLeft_pi_iff]

/-- The orthogonal sum of a family of bilinear forms is nondegenerate exactly when every member
is. -/
@[simp]
theorem nondegenerate_pi_iff {B : ∀ i, LinearMap.BilinForm R (Mᵢ i)} :
    (pi B).Nondegenerate ↔ ∀ i, (B i).Nondegenerate := by
  simp only [Nondegenerate, LinearMap.Nondegenerate, separatingLeft_pi_iff,
    separatingRight_pi_iff, forall_and]

/-- A finite orthogonal sum of perfect pairings is a perfect pairing. -/
instance instIsPerfPairPi (B : ∀ i, LinearMap.BilinForm R (Mᵢ i)) [∀ i, (B i).IsPerfPair] :
    (pi B).IsPerfPair where
  bijective_left :=
    TauCeti.bijective_of_sum_component_dualPairings (.refl _) (.refl R _)
      (fun i ↦ .ofBijective _ (IsPerfPair.bijective_left (B i))) _ fun x y ↦ by simp
  bijective_right :=
    TauCeti.bijective_of_sum_component_dualPairings (.refl _) (.refl R _)
      (fun i ↦ .ofBijective _ (IsPerfPair.bijective_right (B i))) _ fun x y ↦ by simp

end Pi

end LinearMap.BilinForm

namespace LinearMap

variable {R A₁ A₂ B₁ B₂ : Type*} [CommSemiring R] [AddCommMonoid A₁] [Module R A₁]
  [AddCommMonoid A₂] [Module R A₂] [AddCommMonoid B₁] [Module R B₁] [AddCommMonoid B₂]
  [Module R B₂]

/-- The form `P x (j y)` of the orthogonal sum `P₁ x₁ y₁ + P₂ x₂ y₂` of two pairings, with
`j = j₁ × j₂`, is the product of the forms `P₁ x₁ (j₁ y₁)` and `P₂ x₂ (j₂ y₂)`. -/
theorem compl₁₂_fst_add_compl₁₂_snd_compl₂_prodMap (P₁ : A₁ →ₗ[R] B₁ →ₗ[R] R)
    (P₂ : A₂ →ₗ[R] B₂ →ₗ[R] R) (j₁ : A₁ →ₗ[R] B₁) (j₂ : A₂ →ₗ[R] B₂) :
    (P₁.compl₁₂ (fst R A₁ A₂) (fst R B₁ B₂) + P₂.compl₁₂ (snd R A₁ A₂) (snd R B₁ B₂)).compl₂
      (j₁.prodMap j₂) = BilinForm.prod (P₁.compl₂ j₁) (P₂.compl₂ j₂) := by
  ext x y <;> simp

end LinearMap
