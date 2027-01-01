/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Poincare.DimensionZero
public import TauCeti.Algebra.Homology.Involution.Quadratic.Structure
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Homology.Single.Basic

/-!
# Quadratic Poincaré complexes

Let `J` be a module with involution on `M` over a ring `R`, and write `D P = Hom_R(P, M)` for the
coefficient dual of a left module. An `n`-dimensional quadratic structure on a chain complex `C` of
finitely generated projective modules is a class `ψ ∈ H_n(Hom_R(DC, DDC)_{hC₂})`, the homology of
`TauCeti.ModuleWithInvolution.quadraticPairingComplex` at `DC`. Ranicki's symmetrization `1 + T`
(`TauCeti.ModuleWithInvolution.symmetrization`) sends it to a symmetric structure, and `ψ` is a
**quadratic Poincaré structure** when its symmetrization satisfies the Poincaré condition
(`TauCeti.ModuleWithInvolution.IsQuadraticPoincare`). When the bidual map `C ⟶ DDC` is an
isomorphism these are Ranicki's quadratic Poincaré complexes, whose cobordism groups are the
quadratic L-groups in which surgery obstructions take values.

**Symmetrization.** A quadratic Poincaré complex `(C, ψ)` gives the symmetric Poincaré complex
`(C, (1 + T) ψ)`
(`TauCeti.ModuleWithInvolution.QuadraticPoincareComplex.symmetrize`), compatibly with zero objects,
negatives and orthogonal sums.

**Dimension zero.** On a module `P` in degree `0`, a quadratic class is given by a form `b` on `P`,
not necessarily symmetric, and it is Poincaré exactly when the symmetric form `b + bᵗ` is
nonsingular: `b` is a nonsingular quadratic form. The complex of such a form
(`TauCeti.ModuleWithInvolution.QuadraticPoincareComplex.ofForm`) has `P` in degree `0`, with the
quadratic structure on `DP` obtained by pulling `b` back along the inverse of `b + bᵗ`. Its
symmetrization is the symmetric Poincaré complex of `b + bᵗ`. A quadratic Poincaré complex `X` of
dimension zero is isomorphic to the complex of a form on `X_0` if and only if evaluation
`X_0 → DD(X_0)` is bijective, which holds for every `X` when the coefficient is invertible. For the
identity involution of a
commutative ring, the quadratic class of `x²`, given by the form `(x, y) ↦ x y` on the module of
rank one, is Poincaré exactly when `2` is a unit: over `ℤ` its symmetrization `⟨2⟩` is singular.

## Main definitions

* `TauCeti.ModuleWithInvolution.IsQuadraticPoincare`: the Poincaré condition for a quadratic class.
* `TauCeti.ModuleWithInvolution.QuadraticPoincareComplex`: the `n`-dimensional quadratic Poincaré
  complexes, with their zero object, negatives and orthogonal sums.
* `TauCeti.ModuleWithInvolution.QuadraticPoincareComplex.symmetrize`: the symmetric Poincaré complex
  of a quadratic one.
* `TauCeti.ModuleWithInvolution.QuadraticPoincareComplex.ofForm`: the zero-dimensional quadratic
  Poincaré complex of a nonsingular quadratic form.

## Main results

* `TauCeti.ModuleWithInvolution.isQuadraticPoincare_homologyMap_iff`: homotopy invariance.
* `TauCeti.ModuleWithInvolution.isQuadraticPoincare_orthogonalSum_iff`: an orthogonal sum is
  Poincaré if and only if both summands are.
* `TauCeti.ModuleWithInvolution.isQuadraticPoincare_singleQuadraticFormClass_iff`: the quadratic
  class of a form `b` on a module is Poincaré if and only if `b + bᵗ` is bijective.
* `TauCeti.ModuleWithInvolution.isQuadraticPoincare_singleQuadraticFormClass_smul_mul_iff`: the
  quadratic class of `u x²` over a commutative ring is Poincaré if and only if `2 u` is a unit.
* `TauCeti.ModuleWithInvolution.QuadraticPoincareComplex.symmetrize_orthogonalSum`: symmetrization
  preserves orthogonal sums.
* `TauCeti.ModuleWithInvolution.QuadraticPoincareComplex.symmetrize_ofForm`: the symmetrization of
  the complex of a quadratic form `b` is the complex of the symmetric form `b + bᵗ`.
* `TauCeti.ModuleWithInvolution.QuadraticPoincareComplex.ofForm_neg`: negatives.
* `TauCeti.ModuleWithInvolution.QuadraticPoincareComplex.exists_iso_orthogonalSum_ofForm`: the
  orthogonal sum of the complexes of two forms is isomorphic to the complex of their orthogonal sum.
* `TauCeti.ModuleWithInvolution.QuadraticPoincareComplex.exists_iso_ofForm_iff` and
  `TauCeti.ModuleWithInvolution.QuadraticPoincareComplex.exists_iso_ofForm`: the zero-dimensional
  quadratic Poincaré complexes which come from forms, and the case where all of them do.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1, pp. 96–104.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Remark 1.2.25.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} {K K' K₁ K₂ : ChainComplex (ModuleCat.{v} R) ℤ} {n : ℤ}

/-! ### The quadratic Poincaré condition -/

/-- The **Poincaré condition** for a quadratic class: a quadratic class of degree `n` on `K` is
Poincaré if its symmetrization is, so that the duality map `K ⟶ DK⟦-n⟧` of `(1 + T) ψ` is a
homotopy equivalence. For `K = DC` this is the condition for a quadratic structure on `C`. -/
def IsQuadraticPoincare (ψ : (J.quadraticPairingComplex K).homology n) : Prop :=
  IsPoincare ((homologyMap (J.symmetrization K) n).hom ψ)

/-- The quadratic Poincaré condition in terms of the symmetrization. -/
theorem isQuadraticPoincare_iff (ψ : (J.quadraticPairingComplex K).homology n) :
    IsQuadraticPoincare ψ ↔ IsPoincare ((homologyMap (J.symmetrization K) n).hom ψ) :=
  Iff.rfl

/-- A quadratic class is Poincaré if and only if its negative is. -/
@[simp]
theorem isQuadraticPoincare_neg_iff (ψ : (J.quadraticPairingComplex K).homology n) :
    IsQuadraticPoincare (-ψ) ↔ IsQuadraticPoincare ψ := by
  rw [isQuadraticPoincare_iff, map_neg, isPoincare_neg_iff, isQuadraticPoincare_iff]

/-- **Homotopy invariance of the quadratic Poincaré condition**, for the pullback along a homotopy
equivalence `K' ≃ K`. -/
theorem isQuadraticPoincare_homologyMap_iff (e : HomotopyEquiv K' K)
    (ψ : (J.quadraticPairingComplex K).homology n) :
    IsQuadraticPoincare ((homologyMap (J.quadraticPairingComplexMap e.hom) n).hom ψ) ↔
      IsQuadraticPoincare ψ := by
  rw [isQuadraticPoincare_iff, homologyMap_symmetrization_homologyMap_quadraticPairingComplexMap,
    isPoincare_homologyMap_iff, isQuadraticPoincare_iff]

/-- **Homotopy invariance of the quadratic Poincaré condition**, for the quadratic structure induced
on `L` by one on `K` along a homotopy equivalence `K ≃ L`. -/
theorem isQuadraticPoincare_homologyMap_formDualComplexMap_iff
    {L : ChainComplex (ModuleCat.{v} R) ℤ} (e : HomotopyEquiv K L)
    (ψ : (J.quadraticPairingComplex (J.formDualComplex K)).homology n) :
    IsQuadraticPoincare ((homologyMap
      (J.quadraticPairingComplexMap (J.formDualComplexMap e.hom)) n).hom ψ) ↔
        IsQuadraticPoincare ψ := by
  simpa using isQuadraticPoincare_homologyMap_iff (e.formDualComplex J) ψ

/-- **Orthogonal sums.** The orthogonal sum of two quadratic classes, on a biproduct of `K₁` and
`K₂`, is Poincaré if and only if both are. -/
theorem isQuadraticPoincare_orthogonalSum_iff {b : BinaryBicone K₁ K₂} (hb : b.IsBilimit)
    (ψ₁ : (J.quadraticPairingComplex K₁).homology n)
    (ψ₂ : (J.quadraticPairingComplex K₂).homology n) :
    IsQuadraticPoincare ((homologyMap (J.quadraticPairingComplexMap b.fst) n).hom ψ₁ +
        (homologyMap (J.quadraticPairingComplexMap b.snd) n).hom ψ₂) ↔
      IsQuadraticPoincare ψ₁ ∧ IsQuadraticPoincare ψ₂ := by
  rw [isQuadraticPoincare_iff, map_add,
    homologyMap_symmetrization_homologyMap_quadraticPairingComplexMap,
    homologyMap_symmetrization_homologyMap_quadraticPairingComplexMap,
    isPoincare_orthogonalSum_iff hb, isQuadraticPoincare_iff, isQuadraticPoincare_iff]

/-- Every quadratic class on a zero complex is Poincaré. -/
theorem isQuadraticPoincare_of_isZero (hK : IsZero K)
    (ψ : (J.quadraticPairingComplex K).homology n) : IsQuadraticPoincare ψ :=
  isPoincare_of_isZero hK _

/-! ### Quadratic forms on a module -/

/-- **The quadratic class of a form is Poincaré exactly when its symmetrization is nonsingular.**
For a form `b` on a module `P`, not necessarily symmetric, the class of `b` in
`H_0(Hom_R(K, DK)_{hC₂})`, for the complex `K` with `P` in degree `0`, is Poincaré if and only if
the symmetric form `b + bᵗ` is bijective. -/
@[simp]
theorem isQuadraticPoincare_singleQuadraticFormClass_iff {P : ModuleCat.{v} R}
    (b : P →ₗ[R] J.FormDual P) :
    IsQuadraticPoincare (J.singleQuadraticFormClass b) ↔
      Function.Bijective (b + J.formTranspose b) := by
  rw [isQuadraticPoincare_iff, homologyMap_symmetrization_singleQuadraticFormClass,
    isPoincare_singleFormClass_iff]

/-- **Rank one quadratic forms.** For the identity involution of a commutative ring `S` and `u : S`,
the quadratic class of the form `(x, y) ↦ u x y` on the module `S`, the quadratic form `u x²`, is
Poincaré exactly when `2 u` is a unit. Over `ℤ` no such class is Poincaré, while over a ring in
which `2` is a unit the class of `x²/2`, whose symmetrization is `⟨1⟩`, is. -/
theorem isQuadraticPoincare_singleQuadraticFormClass_smul_mul_iff {S : Type u} [CommRing S]
    (u : S) :
    IsQuadraticPoincare ((trivial S S).singleQuadraticFormClass (P := .of S S)
      ((formDualEquivDual S (secondAction_trivial S S)).symm.toLinearMap ∘ₗ
        (u • LinearMap.mul S S))) ↔
      IsUnit (2 * u) := by
  rw [isQuadraticPoincare_iff, homologyMap_symmetrization_singleQuadraticFormClass,
    ← isPoincare_singleFormClass_smul_mul_iff (2 * u)]
  congr!
  ext
  simp [mul_two, mul_add, mul_comm]

/-! ### Quadratic Poincaré complexes -/

variable (J) in
/-- An **`n`-dimensional quadratic Poincaré complex** with coefficients in `J`: a chain complex `C`
of finitely generated projective modules concentrated in degrees `0, …, n`, with a quadratic
structure `ψ ∈ H_n(Hom_R(DC, DDC)_{hC₂})` satisfying the Poincaré condition. -/
@[ext]
structure QuadraticPoincareComplex (n : ℕ) where
  /-- The underlying chain complex `C`. -/
  complex : ChainComplex (ModuleCat.{v} R) ℤ
  /-- `C` is concentrated in degrees `0, …, n`. -/
  isZero_X (i : ℤ) (hi : i < 0 ∨ (n : ℤ) < i) : IsZero (complex.X i)
  /-- The terms of `C` are finitely generated. -/
  finite (i : ℤ) : Module.Finite R (complex.X i)
  /-- The terms of `C` are projective. -/
  projective (i : ℤ) : Module.Projective R (complex.X i)
  /-- The quadratic structure on `C`. -/
  form : (J.quadraticPairingComplex (J.formDualComplex complex)).homology n
  /-- The duality map `DC ⟶ DDC⟦-n⟧` of the symmetrization is a homotopy equivalence. -/
  isPoincare : IsQuadraticPoincare form

namespace QuadraticPoincareComplex

attribute [instance] finite projective

variable {n : ℕ} (X Y : J.QuadraticPoincareComplex n)

/-- The **zero** quadratic Poincaré complex. -/
instance instZero : Zero (J.QuadraticPoincareComplex n) where
  zero :=
    { __ := (0 : J.SymmetricPoincareComplex n)
      form := 0
      isPoincare := by
        exact isQuadraticPoincare_of_isZero
          (isZero_formDualComplex HomologicalComplex.isZero_zero) _ }

/-- The underlying complex of the zero Poincaré complex is the zero complex. -/
@[simp]
theorem zero_complex : (0 : J.QuadraticPoincareComplex n).complex = HomologicalComplex.zero :=
  rfl

/-- The quadratic structure of the zero Poincaré complex is zero. -/
@[simp]
theorem zero_form : (0 : J.QuadraticPoincareComplex n).form = 0 :=
  rfl

/-- The **negative** `(C, -ψ)` of a quadratic Poincaré complex `(C, ψ)`. -/
instance instNeg : Neg (J.QuadraticPoincareComplex n) where
  neg X :=
    { __ := X
      form := -X.form
      isPoincare := by exact (isQuadraticPoincare_neg_iff _).2 X.isPoincare }

/-- Negation does not change the underlying complex. -/
@[simp]
theorem neg_complex : (-X).complex = X.complex :=
  rfl

/-- Negation negates the quadratic structure. -/
@[simp]
theorem neg_form : (-X).form = -X.form :=
  rfl

/-- Negating a quadratic Poincaré complex twice gives it back. -/
instance : InvolutiveNeg (J.QuadraticPoincareComplex n) where
  neg_neg X := QuadraticPoincareComplex.ext rfl (heq_of_eq (neg_neg X.form))

/-! ### Symmetrization -/

/-- The **symmetrization** `(C, (1 + T) ψ)` of a quadratic Poincaré complex `(C, ψ)`, a symmetric
Poincaré complex on the same chain complex. -/
-- The body is exposed because the type of `form` depends on `complex`: the lemma computing the
-- symmetric structure could not be stated otherwise.
@[expose, implicit_reducible] def symmetrize : J.SymmetricPoincareComplex n where
  complex := X.complex
  isZero_X := X.isZero_X
  finite := X.finite
  projective := X.projective
  form := (homologyMap (J.symmetrization _) n).hom X.form
  isPoincare := (isQuadraticPoincare_iff _).1 X.isPoincare

/-- Symmetrization does not change the underlying complex. -/
@[simp]
theorem symmetrize_complex : X.symmetrize.complex = X.complex :=
  rfl

/-- The symmetric structure of the symmetrization is the symmetrization of the quadratic
structure. -/
@[simp]
theorem symmetrize_form : X.symmetrize.form = (homologyMap (J.symmetrization _) n).hom X.form :=
  rfl

/-- The symmetrization of the zero quadratic Poincaré complex is zero. -/
@[simp]
theorem symmetrize_zero : (0 : J.QuadraticPoincareComplex n).symmetrize = 0 :=
  SymmetricPoincareComplex.ext rfl (heq_of_eq (map_zero _))

/-- Symmetrization commutes with negation. -/
@[simp]
theorem symmetrize_neg : (-X).symmetrize = -X.symmetrize :=
  SymmetricPoincareComplex.ext rfl (heq_of_eq (map_neg _ _))

/-- The **orthogonal sum** `(C ⊞ C', ψ ⊞ ψ')` of two quadratic Poincaré complexes `(C, ψ)` and
`(C', ψ')`. Its quadratic structure is the sum of the images of `ψ` and `ψ'` under the injections of
the biproduct. -/
-- The body is exposed because the type of `form` depends on `complex`: the lemma computing the
-- quadratic structure could not be stated otherwise. It is implicitly reducible so that morphisms
-- of biproducts are recognised as morphisms of the underlying complexes of orthogonal sums.
@[expose, implicit_reducible] def orthogonalSum : J.QuadraticPoincareComplex n where
  __ := X.symmetrize.orthogonalSum Y.symmetrize
  form :=
    (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap biprod.inl)) n).hom X.form +
      (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap biprod.inr)) n).hom Y.form
  isPoincare := by
    exact (isQuadraticPoincare_orthogonalSum_iff
      (J.isBilimitFormDualComplexBicone (BinaryBiproduct.isBilimit _ _)) _ _).2
        ⟨X.isPoincare, Y.isPoincare⟩

/-- The underlying complex of an orthogonal sum is the biproduct. -/
@[simp]
theorem orthogonalSum_complex : (X.orthogonalSum Y).complex = (X.complex ⊞ Y.complex) :=
  rfl

/-- The quadratic structure of an orthogonal sum is the sum of the images of the two structures. -/
@[simp]
theorem orthogonalSum_form : (X.orthogonalSum Y).form =
    (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap biprod.inl)) n).hom X.form +
      (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap biprod.inr)) n).hom Y.form :=
  rfl

/-- The pullback of the quadratic structure of an orthogonal sum along `ψ` is the sum of the
pullbacks of the two structures along the components of `ψ`. -/
theorem homologyMap_orthogonalSum_form (ψ : K ⟶ J.formDualComplex (X.complex ⊞ Y.complex)) :
    (homologyMap (J.quadraticPairingComplexMap ψ) n).hom (X.orthogonalSum Y).form =
      (homologyMap (J.quadraticPairingComplexMap
          (ψ ≫ J.formDualComplexMap biprod.inl)) n).hom X.form +
        (homologyMap (J.quadraticPairingComplexMap
          (ψ ≫ J.formDualComplexMap biprod.inr)) n).hom Y.form := by
  rw [orthogonalSum_form, map_add, homologyMap_quadraticPairingComplexMap_comp_apply,
    homologyMap_quadraticPairingComplexMap_comp_apply]

/-- The transport of the quadratic structure of an orthogonal sum along `ψ` is the sum of the
transports of the two structures along the components of `ψ`. -/
theorem homologyMap_formDualComplexMap_orthogonalSum_form
    {C : ChainComplex (ModuleCat.{v} R) ℤ} (ψ : X.complex ⊞ Y.complex ⟶ C) :
    (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap ψ)) n).hom
        (X.orthogonalSum Y).form =
      (homologyMap (J.quadraticPairingComplexMap
          (J.formDualComplexMap (biprod.inl ≫ ψ))) n).hom X.form +
        (homologyMap (J.quadraticPairingComplexMap
          (J.formDualComplexMap (biprod.inr ≫ ψ))) n).hom Y.form := by
  rw [homologyMap_orthogonalSum_form, formDualComplexMap_comp, formDualComplexMap_comp]

/-- The symmetrization of the quadratic structure of an orthogonal sum is the symmetric structure of
the orthogonal sum of the symmetrizations. -/
theorem homologyMap_symmetrization_orthogonalSum_form :
    (homologyMap (J.symmetrization _) n).hom (X.orthogonalSum Y).form =
      (X.symmetrize.orthogonalSum Y.symmetrize).form := by
  rw [orthogonalSum_form, map_add,
    homologyMap_symmetrization_homologyMap_quadraticPairingComplexMap,
    homologyMap_symmetrization_homologyMap_quadraticPairingComplexMap,
    SymmetricPoincareComplex.orthogonalSum_form, symmetrize_form, symmetrize_form]
  -- The two sides differ only in writing the underlying complexes as `X.symmetrize.complex` or as
  -- `X.complex`, which agree by definition.
  rfl

/-- Symmetrization preserves orthogonal sums. -/
@[simp]
theorem symmetrize_orthogonalSum :
    (X.orthogonalSum Y).symmetrize = X.symmetrize.orthogonalSum Y.symmetrize :=
  SymmetricPoincareComplex.ext rfl
    (heq_of_eq (X.homologyMap_symmetrization_orthogonalSum_form Y))

/-! ### The quadratic Poincaré complex of a nonsingular quadratic form -/

section OfForm

variable {P : ModuleCat.{v} R} [Module.Finite R P] [Module.Projective R P]
  {b : P →ₗ[R] J.FormDual P} (hb : Function.Bijective (b + J.formTranspose b))

variable (P b) in
/-- **The zero-dimensional quadratic Poincaré complex of a nonsingular quadratic form** on a
finitely generated projective module `P`, given by a form `b` on `P` whose symmetrization `b + bᵗ`
is bijective: the module `P` in degree `0`, whose dual complex is `DP` in degree `0`, with the
quadratic structure given by the pullback of `b` along the inverse of `b + bᵗ`. -/
-- The body is exposed because the type of `form` depends on `complex`: the lemma computing the
-- quadratic structure could not be stated otherwise. It is implicitly reducible so that lemmas
-- about quadratic classes on the complex with `P` in degree `0` apply to `form`.
@[expose, implicit_reducible] def ofForm : J.QuadraticPoincareComplex 0 where
  __ := SymmetricPoincareComplex.ofForm P _ (formTranspose_ofBijective_add_formTranspose_self hb)
  form := (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexSingleIso P).hom) 0).hom
    (J.singleQuadraticFormClass (P := .of R (J.FormDual P))
      (J.formDualMap (LinearEquiv.ofBijective _ hb).symm.toLinearMap ∘ₗ b ∘ₗ
        (LinearEquiv.ofBijective _ hb).symm.toLinearMap))
  isPoincare := by
    refine (isQuadraticPoincare_homologyMap_iff (.ofIso (J.formDualComplexSingleIso P)) _).2
      ((isQuadraticPoincare_singleQuadraticFormClass_iff _).2 ?_)
    rw [formDualMap_comp_comp_add_formTranspose_self hb]
    exact J.formDualMap_bijective_of_bijective (LinearEquiv.ofBijective _ hb).symm.bijective

/-- The underlying complex of `ofForm P b` is `P` in degree `0`. -/
@[simp]
theorem ofForm_complex : (ofForm P b hb).complex = (single (ModuleCat.{v} R) (down ℤ) 0).obj P :=
  rfl

/-- The quadratic structure of `ofForm P b` is the class of the pullback of `b` along the inverse of
`b + bᵗ`, on the complex with `DP` in degree `0`. -/
@[simp]
theorem ofForm_form :
    (ofForm P b hb).form =
      (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexSingleIso P).hom) 0).hom
        (J.singleQuadraticFormClass (P := .of R (J.FormDual P))
          (J.formDualMap (LinearEquiv.ofBijective _ hb).symm.toLinearMap ∘ₗ b ∘ₗ
            (LinearEquiv.ofBijective _ hb).symm.toLinearMap)) :=
  rfl

/-- **The symmetrization of the complex of a quadratic form** `b` is the symmetric Poincaré complex
of the nonsingular symmetric form `b + bᵗ`. -/
@[simp]
theorem symmetrize_ofForm :
    (ofForm P b hb).symmetrize =
      SymmetricPoincareComplex.ofForm P _
        (formTranspose_ofBijective_add_formTranspose_self hb) := by
  refine SymmetricPoincareComplex.ext rfl (heq_of_eq ?_)
  rw [symmetrize_form, ofForm_form, SymmetricPoincareComplex.ofForm_form]
  refine (J.homologyMap_symmetrization_homologyMap_quadraticPairingComplexMap _ _).trans
    (congrArg _ ((J.homologyMap_symmetrization_singleQuadraticFormClass _).trans ?_))
  congr 1
  rw [formDualMap_comp_comp_add_formTranspose_self hb,
    formDualMap_symm_eq_inverseForm (formTranspose_ofBijective_add_formTranspose_self hb)]

/-- The complex of the negative of a quadratic form is the negative of its complex. -/
theorem ofForm_neg (h : Function.Bijective (-b + J.formTranspose (-b))) :
    ofForm P (-b) h = -ofForm P b hb := by
  refine QuadraticPoincareComplex.ext rfl (heq_of_eq ?_)
  have hs (f : J.FormDual P) :
      (LinearEquiv.ofBijective _ h).symm f = -(LinearEquiv.ofBijective _ hb).symm f := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, map_neg, map_neg, ← neg_add,
      LinearMap.neg_apply, neg_neg]
    exact ((LinearEquiv.ofBijective _ hb).apply_symm_apply f).symm
  rw [neg_form, ofForm_form, ofForm_form, ← map_neg, ← map_neg]
  congr 2
  ext f g
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, formDualMap_apply, hs]
  simp

variable {P' : ModuleCat.{v} R} [Module.Finite R P'] [Module.Projective R P']
  {b' : P' →ₗ[R] J.FormDual P'} (hb' : Function.Bijective (b' + J.formTranspose b'))

omit [Module.Finite R P'] [Module.Projective R P'] in
/-- The image of the quadratic structure of `ofForm P b` under a linear map `g : P ⟶ P'` is the
class of the pullback, along the dual `DP' ⟶ DP` of `g`, of the form on `DP` defining it. -/
theorem homologyMap_ofForm_form (g : P ⟶ P') :
    (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap
        ((single (ModuleCat.{v} R) (down ℤ) 0).map g))) 0).hom (ofForm P b hb).form =
      (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexSingleIso P').hom) 0).hom
        (J.singleQuadraticFormClass (P := .of R (J.FormDual P'))
          (J.formDualMap (J.formDualMap g.hom) ∘ₗ
            (J.formDualMap (LinearEquiv.ofBijective _ hb).symm.toLinearMap ∘ₗ b ∘ₗ
              (LinearEquiv.ofBijective _ hb).symm.toLinearMap) ∘ₗ J.formDualMap g.hom)) := by
  rw [ofForm_form, homologyMap_quadraticPairingComplexMap_comp_apply,
    formDualComplexMap_single_map_comp_formDualComplexSingleIso_hom,
    ← homologyMap_quadraticPairingComplexMap_comp_apply,
    homologyMap_quadraticPairingComplexMap_singleQuadraticFormClass]
  simp only [ModuleCat.hom_ofHom]

/-- **Orthogonal sums.** The orthogonal sum of the quadratic Poincaré complexes of two forms `b` and
`b'` is isomorphic to the quadratic Poincaré complex of their orthogonal sum
`(x, y) ↦ b x.1 y.1 + b' x.2 y.2`. -/
theorem exists_iso_orthogonalSum_ofForm :
    ∃ e : ((ofForm P b hb).orthogonalSum (ofForm P' b' hb')).complex ≅
        (ofForm (.of R (P × P')) ((J.formDualProdEquiv P P').toLinearMap ∘ₗ b.prodMap b')
          (formDualProdEquiv_comp_prodMap_add_formTranspose_self_bijective hb hb')).complex,
      (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap e.hom)) 0).hom
          ((ofForm P b hb).orthogonalSum (ofForm P' b' hb')).form =
        (ofForm (.of R (P × P')) ((J.formDualProdEquiv P P').toLinearMap ∘ₗ b.prodMap b')
          (formDualProdEquiv_comp_prodMap_add_formTranspose_self_bijective hb hb')).form := by
  let S := single (ModuleCat.{v} R) (down ℤ) 0
  have := preservesBinaryBiproducts_of_preservesBiproducts S
  let e : (S.obj P ⊞ S.obj P') ≅ S.obj (.of R (P × P')) := S.mapBiprodIsoProd P P'
  -- The inverse of the symmetrization of the orthogonal sum is the product of the inverses.
  have hs (f : J.FormDual (P × P')) :
      (LinearEquiv.ofBijective _
          (formDualProdEquiv_comp_prodMap_add_formTranspose_self_bijective hb hb')).symm f =
        ((LinearEquiv.ofBijective _ hb).symm (J.formDualMap (LinearMap.inl R P P') f),
          (LinearEquiv.ofBijective _ hb').symm (J.formDualMap (LinearMap.inr R P P') f)) := by
    have h₁ := (LinearEquiv.ofBijective _ hb).apply_symm_apply
      (J.formDualMap (LinearMap.inl R P P') f)
    have h₂ := (LinearEquiv.ofBijective _ hb').apply_symm_apply
      (J.formDualMap (LinearMap.inr R P P') f)
    rw [LinearEquiv.ofBijective_apply] at h₁ h₂
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply,
      formTranspose_formDualProdEquiv_comp_prodMap, ← LinearMap.comp_add, ← LinearMap.prodMap_add,
      LinearMap.comp_apply, LinearMap.prodMap_apply, h₁, h₂]
    rw [LinearEquiv.coe_toLinearMap, ← formDualProdEquiv_symm_apply, LinearEquiv.apply_symm_apply]
  have key : (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap e.hom)) 0).hom
      ((homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap
          (biprod.inl : S.obj P ⟶ S.obj P ⊞ S.obj P'))) 0).hom (ofForm P b hb).form +
        (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap
          (biprod.inr : S.obj P' ⟶ S.obj P ⊞ S.obj P'))) 0).hom (ofForm P' b' hb').form) =
      (ofForm (.of R (P × P')) ((J.formDualProdEquiv P P').toLinearMap ∘ₗ b.prodMap b')
        (formDualProdEquiv_comp_prodMap_add_formTranspose_self_bijective hb hb')).form := by
    rw [map_add, homologyMap_quadraticPairingComplexMap_comp_apply,
      homologyMap_quadraticPairingComplexMap_comp_apply, ← formDualComplexMap_comp,
      ← formDualComplexMap_comp, S.inl_comp_mapBiprodIsoProd_hom,
      S.inr_comp_mapBiprodIsoProd_hom, homologyMap_ofForm_form hb, homologyMap_ofForm_form hb',
      ← map_add, ← map_add, ofForm_form]
    congr 2
    refine LinearMap.ext fun f ↦ FormDual.ext fun f' ↦ ?_
    simp [hs]
  -- The complex and the structure of an orthogonal sum are the biproduct and the sum by definition.
  exact ⟨e, key⟩

end OfForm

/-! ### The zero-dimensional quadratic Poincaré complexes which come from forms -/

/-- **Classification in dimension zero.** A zero-dimensional quadratic Poincaré complex `X` is
isomorphic, with its quadratic structure, to the complex of a nonsingular quadratic form on `X_0` if
and only if evaluation of `X_0` into its coefficient bidual is bijective. -/
theorem exists_iso_ofForm_iff (X : J.QuadraticPoincareComplex 0) :
    (∃ (b : X.complex.X 0 →ₗ[R] J.FormDual (X.complex.X 0))
        (hb : Function.Bijective (b + J.formTranspose b))
        (e : X.complex ≅ (ofForm (X.complex.X 0) b hb).complex),
      (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap e.hom)) 0).hom X.form =
        (ofForm (X.complex.X 0) b hb).form) ↔
      Function.Bijective (J.formDualEval (X.complex.X 0)) := by
  refine ⟨fun ⟨b, hb, _⟩ ↦ J.formDualEval_bijective_of_formTranspose_eq
    (J.formTranspose_add_formTranspose_self b) hb, fun h ↦ ?_⟩
  let P := X.complex.X 0
  let e : X.complex ≅ (single (ModuleCat.{v} R) (down ℤ) 0).obj P :=
    X.complex.isoSingle 0 (fun i hi ↦ X.isZero_X i (by omega)) (X.complex.shape _ _ (by simp))
  -- Transported to the complex with `DP` in degree `0`, the structure of `X` is that of a form `c`.
  let E := (J.formDualComplexSingleIso P).symm ≪≫ J.formDualComplexFunctor.mapIso e.op
  obtain ⟨c, hcX⟩ := J.singleQuadraticFormClass_surjective (P := .of R (J.FormDual P))
    ((homologyMap (J.quadraticPairingComplexMap E.hom) 0).hom X.form)
  have hc : Function.Bijective (c + J.formTranspose c) := by
    rw [← isQuadraticPoincare_singleQuadraticFormClass_iff, hcX]
    exact (isQuadraticPoincare_homologyMap_iff (.ofIso E) X.form).2 X.isPoincare
  -- The form `b` is the pullback of `c` along `β = (c + cᵗ)⁻¹ ∘ ev`, and `b + bᵗ = β`.
  let L := LinearEquiv.ofBijective _ hc
  let β : P ≃ₗ[R] J.FormDual P := (LinearEquiv.ofBijective _ h).trans L.symm
  have hL (f : J.FormDual P) (x : P) : L f (β x) = f x :=
    calc L f (β x) = J (L (β x) f) :=
          (apply_eq_apply_swap_of_formTranspose_eq
            (J.formTranspose_add_formTranspose_self c) _ _).symm
      _ = f x := by
          rw [show L (β x) = J.formDualEval P x from L.apply_symm_apply _, formDualEval_apply,
            J.apply_apply]
  let b : P →ₗ[R] J.FormDual P := J.formDualMap β.toLinearMap ∘ₗ c ∘ₗ β.toLinearMap
  have hb (x : P) : (b + J.formTranspose b) x = β x := FormDual.ext fun y ↦ by
    simpa [b, L] using hL (β x) y
  have hbij : Function.Bijective (b + J.formTranspose b) := by
    rw [show ⇑(b + J.formTranspose b) = β from funext hb]
    exact β.bijective
  have hcb : J.formDualMap (LinearEquiv.ofBijective _ hbij).symm.toLinearMap ∘ₗ b ∘ₗ
      (LinearEquiv.ofBijective _ hbij).symm.toLinearMap = c := by
    have hs (f : J.FormDual P) : β ((LinearEquiv.ofBijective _ hbij).symm f) = f := by
      rw [← hb]
      exact (LinearEquiv.ofBijective _ hbij).apply_symm_apply f
    generalize (LinearEquiv.ofBijective _ hbij).symm = e' at hs ⊢
    ext f g
    simp [b, hs]
  have hE : (J.formDualComplexSingleIso P).hom ≫ E.hom = J.formDualComplexMap e.hom := by
    simp [E]
  refine ⟨b, hbij, e, ?_⟩
  rw [ofForm_form, hcb, hcX, homologyMap_quadraticPairingComplexMap_comp_apply, hE]

/-- **Zero-dimensional quadratic Poincaré complexes are nonsingular quadratic forms.** When the
second action of `J` identifies `R` with `End_R(M)`, every zero-dimensional quadratic Poincaré
complex is isomorphic, with its quadratic structure, to the complex of a nonsingular quadratic form
on its term of degree `0`. -/
theorem exists_iso_ofForm (h : Function.Bijective J.secondAction)
    (X : J.QuadraticPoincareComplex 0) :
    ∃ (b : X.complex.X 0 →ₗ[R] J.FormDual (X.complex.X 0))
      (hb : Function.Bijective (b + J.formTranspose b))
      (e : X.complex ≅ (ofForm (X.complex.X 0) b hb).complex),
      (homologyMap (J.quadraticPairingComplexMap (J.formDualComplexMap e.hom)) 0).hom X.form =
        (ofForm (X.complex.X 0) b hb).form :=
  X.exists_iso_ofForm_iff.2 (J.formDualEval_bijective h)

end QuadraticPoincareComplex

end TauCeti.ModuleWithInvolution
