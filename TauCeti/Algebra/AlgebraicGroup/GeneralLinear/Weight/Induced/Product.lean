/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Product.Translation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Induced.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
public import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Logic.Small.Set
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.InverseTranspose
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.DominantWeight
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Expansion
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Modules induced from the lower Borel subgroup of a product of general linear groups

Let `G = ∏_τ GL(N_τ)` be a finite product of general linear groups over a commutative ring `R`,
and let `B⁻ ⊆ G` be the product of the subgroups of lower triangular matrices. A family
`d = (d_τ)` of integer vectors gives the character `χ_d(b) = ∏_τ ∏_i (b_τ)ᵢᵢ ^ (d_τ)ᵢ` of `B⁻`. The
module induced from it is the module of the regular functions `F` on `G` with

```text
F(g b) = χ_d(b)⁻¹ F(g)
```

for all points `g` of `G` and `b` of `B⁻` in commutative `R`-algebras
(`TauCeti.GeneralLinear.Product.lowerBorelInduced`), on which `G` acts by
`(a · F)(g) = F(a⁻¹ g)` (`TauCeti.GeneralLinear.Product.lowerBorelInducedRep`).

For a family `μ` of Young diagrams, `μ_τ` with at most `N_τ` rows, and integers `e_τ`, write
`(λ_μ)_τ` for the vector of row lengths of `μ_τ`. This file identifies the module induced from
`χ_{λ_μ + e}` with the multi-place dual Weyl module of `μ`, over every commutative ring, by

```text
p ↦ (g ↦ ∏_τ det(g_τ) ^ (-e_τ) · p(g⁻ᵀ)),
```

and shows that the action of `a` on the left is `p ↦ ∏_τ det(a_τ) ^ e_τ · p(aᵀ X)`. So the induced
module of a family of dominant weights is free of finite rank over every commutative ring, of rank
the product of Weyl's dimensions, on the products of standard bideterminants, and commutes with
base change. In this basis `a` acts by the transpose of the matrix by which `aᵀ` acts on the Weyl
module, and the diagonal torus acts on a basis vector through the contents of its tableaux.

For one general linear group,
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Induced.DualWeylModule` proves the comparison
for the comodule of the functions with `F(b g) = χ_d(b) F(g)`, on which `G` acts by right
translation; `F ↦ (g ↦ F(g⁻¹))` passes from one convention to the other.

## Main declarations

* `TauCeti.GeneralLinear.Product.lowerBorelInduced`: the module induced from the character `χ_d`
  of `B⁻`.
* `TauCeti.GeneralLinear.Product.lowerBorelInducedRep`: the action of `∏_τ GL(N_τ, R)` on it.
* `TauCeti.GeneralLinear.Product.multiDualWeylModuleLowerBorelInducedEquiv`: the comparison with
  the multi-place dual Weyl module, and
  `TauCeti.GeneralLinear.Product.lowerBorelInducedRep_multiDualWeylModuleLowerBorelInducedEquiv`,
  its equivariance.
* `TauCeti.GeneralLinear.Product.lowerBorelInducedBasis`: the basis of products of standard
  bideterminants, with
  `TauCeti.GeneralLinear.Product.toMatrix_lowerBorelInducedRep`, the matrices of the action, and
  `TauCeti.GeneralLinear.Product.lowerBorelInducedRep_diagonal_lowerBorelInducedBasis`, the
  weights.
* `TauCeti.GeneralLinear.Product.finrank_lowerBorelInduced`: the rank for dominant weights.
* `TauCeti.GeneralLinear.Product.isBaseChange_lowerBorelInducedBaseChangeMap`: compatibility with
  base change.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3, II.2.1 and
  Proposition II.2.6.
* J. A. Green, *Polynomial Representations of GLₙ*, Chapter 4.
* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.
-/

public section

open MvPolynomial Matrix

namespace TauCeti.GeneralLinear.Product

universe u v

variable {R : Type u} [CommRing R] {Φ : Type v} [Fintype Φ] {N : Φ → ℕ}

/-! ### The induced module -/

variable (R N) in
/-- **The module induced from a character of the lower Borel subgroup.** For a family `d` of
integer vectors, the regular functions `F` on `∏_τ GL(N_τ)` with
`F(g b) = (∏_τ ∏_i (b_τ)ᵢᵢ ^ (d_τ)ᵢ)⁻¹ F(g)` for all families `g` of invertible matrices and `b` of
invertible lower triangular matrices over every commutative `R`-algebra in the universe of the
coordinate ring. The units `t_τᵢ` are the diagonal entries `(b_τ)ᵢᵢ`. -/
def lowerBorelInduced (d : ∀ τ, Fin (N τ) → ℤ) : Submodule R (CoordinateRing R N) where
  carrier := {F | ∀ (A : Type (max u v)) [CommRing A] [Algebra R A]
    (g b : ∀ τ, GL (Fin (N τ)) A) (t : ∀ τ, Fin (N τ) → Aˣ),
    (∀ τ, (b τ).val.IsLowerTriangular) → (∀ τ i, (t τ i : A) = b τ i i) →
    eval (g * b) F = (((∏ τ, ∏ i, t τ i ^ d τ i)⁻¹ : Aˣ) : A) * eval g F}
  add_mem' hF hF' A _ _ g b t hb ht := by
    rw [map_add, map_add, hF A g b t hb ht, hF' A g b t hb ht, mul_add]
  zero_mem' A _ _ g b t _ _ := by simp
  smul_mem' r F hF A _ _ g b t hb ht := by
    rw [map_smul, map_smul, hF A g b t hb ht, mul_smul_comm]

/-- Membership in the module induced from the character `χ_d` of the lower Borel subgroup. -/
theorem mem_lowerBorelInduced_iff {d : ∀ τ, Fin (N τ) → ℤ} {F : CoordinateRing R N} :
    F ∈ lowerBorelInduced R N d ↔
      ∀ (A : Type (max u v)) [CommRing A] [Algebra R A]
        (g b : ∀ τ, GL (Fin (N τ)) A) (t : ∀ τ, Fin (N τ) → Aˣ),
        (∀ τ, (b τ).val.IsLowerTriangular) → (∀ τ i, (t τ i : A) = b τ i i) →
        eval (g * b) F = (((∏ τ, ∏ i, t τ i ^ d τ i)⁻¹ : Aˣ) : A) * eval g F :=
  Iff.rfl

/-- A family of points lifts to the small algebra given by the range of joint evaluation. -/
private theorem exists_small_point_lift {J : Type v} [Finite J] {dims : J → ℕ}
    {A : Type*} [CommRing A] [Algebra R A] (points : ∀ j, GL (Fin (dims j)) A) :
    ∃ (B : Type (max u v)) (_ : CommRing B) (_ : Algebra R B)
      (φ : B →ₐ[R] A) (_ : Function.Injective φ) (lifts : ∀ j, GL (Fin (dims j)) B),
        ∀ j, GeneralLinearGroup.map φ.toRingHom (lifts j) = points j := by
  let := Fintype.ofFinite J
  let f := eval (R := R) (N := dims) points
  have : Small.{max u v} f.range := small_range f
  let e : Shrink.{max u v} f.range ≃ₐ[R] f.range := Shrink.algEquiv R _
  let φ := (Subalgebra.val f.range).comp e.toAlgHom
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
  let lifts := pointsEquiv R dims _ (e.symm.toAlgHom.comp f.rangeRestrict)
  refine ⟨_, inferInstance, inferInstance, φ, hφ, lifts, fun j ↦ ?_⟩
  have hcomp : φ.comp (e.symm.toAlgHom.comp f.rangeRestrict) = f := by
    ext x
    simp [φ]
  have h := pointsEquiv_comp φ (e.symm.toAlgHom.comp f.rangeRestrict)
  have hf : pointsEquiv R dims A f = points := pointsEquiv_eval points
  rw [hcomp, hf] at h
  exact (congrFun h j).symm

/-- The defining identity of a lower-Borel induced function holds over a commutative
value algebra in any universe. -/
theorem eval_mul_of_mem_lowerBorelInduced {A : Type*} [CommRing A] [Algebra R A]
    {d : ∀ τ, Fin (N τ) → ℤ} {F : CoordinateRing R N} (hF : F ∈ lowerBorelInduced R N d)
    (g b : ∀ τ, GL (Fin (N τ)) A) (t : ∀ τ, Fin (N τ) → Aˣ)
    (hb : ∀ τ, (b τ).val.IsLowerTriangular) (ht : ∀ τ i, (t τ i : A) = b τ i i) :
    eval (g * b) F = (((∏ τ, ∏ i, t τ i ^ d τ i)⁻¹ : Aˣ) : A) * eval g F := by
  -- The joint evaluation algebra is small. Include a GL₁ point for each diagonal unit.
  classical
  let dims : Φ ⊕ (Φ ⊕ (Σ τ, Fin (N τ))) → ℕ :=
    Sum.elim N (Sum.elim N fun _ ↦ 1)
  let points : ∀ j, GL (Fin (dims j)) A
    | .inl τ => g τ
    | .inr (.inl τ) => b τ
    | .inr (.inr ⟨τ, i⟩) => GeneralLinearGroup.diagonal fun _ ↦ t τ i
  obtain ⟨B, _, _, φ, hφ, lifts, hlifts⟩ := exists_small_point_lift (R := R) points
  let g' (τ : Φ) : GL (Fin (N τ)) B := lifts (.inl τ)
  let b' (τ : Φ) : GL (Fin (N τ)) B := lifts (.inr (.inl τ))
  let t' (τ) (i) := GeneralLinearGroup.det (lifts (.inr (.inr ⟨τ, i⟩)))
  have hg' (τ) : GeneralLinearGroup.map (φ : _ →+* A) (g' τ) = g τ := hlifts _
  have hb' (τ) : GeneralLinearGroup.map (φ : _ →+* A) (b' τ) = b τ := hlifts _
  have hpoints (τ) (i) :
      points (.inr (.inr ⟨τ, i⟩)) = GeneralLinearGroup.diagonal (fun _ : Fin 1 ↦ t τ i) := rfl
  have ht' (τ) (i) : Units.map φ.toRingHom.toMonoidHom (t' τ i) = t τ i := by
    calc
      _ = GeneralLinearGroup.det (GeneralLinearGroup.map φ.toRingHom
          (lifts (.inr (.inr ⟨τ, i⟩)))) := (GeneralLinearGroup.map_det φ.toRingHom _).symm
      _ = GeneralLinearGroup.det (GeneralLinearGroup.diagonal fun _ : Fin 1 ↦ t τ i) :=
        congrArg GeneralLinearGroup.det ((hlifts _).trans (hpoints τ i))
      _ = _ := by rw [det_diagGL, Fin.prod_univ_one]
  have hentry (τ) (i j) : φ (b' τ i j) = b τ i j := by
    simpa using congrArg (fun x : GL (Fin (N τ)) A ↦ x i j) (hb' τ)
  have h := mem_lowerBorelInduced_iff.mp hF _ g' b' t'
    (fun τ i j hij ↦ hφ ((hentry τ i j).trans ((hb τ hij).trans (map_zero φ).symm)))
    (fun τ i ↦ hφ ((congrArg Units.val (ht' τ i)).trans ((ht τ i).trans (hentry τ i i).symm)))
  have heval := congrArg φ h
  rw [map_mul, map_eval φ (g' * b'), map_eval φ g'] at heval
  have hunit (x : Bˣ) : φ (x : B) = (Units.map φ.toRingHom.toMonoidHom x : A) :=
    (Units.coe_map φ.toRingHom.toMonoidHom x).symm
  rw [hunit] at heval
  simpa only [Pi.mul_def, map_mul, hg', hb', map_inv, map_prod, map_zpow, ht'] using heval

/-- **From the upper to the lower Borel subgroup.** The pullback of `F` along the inverse transpose
lies in the module induced from the character `χ_d` of the lower Borel subgroup exactly when `F`
has right weight `χ_d` for the upper Borel subgroup. -/
@[simp]
theorem inverseTransposeAlgEquiv_mem_lowerBorelInduced_iff {d : ∀ τ, Fin (N τ) → ℤ}
    {F : CoordinateRing R N} :
    inverseTransposeAlgEquiv R N F ∈ lowerBorelInduced R N d ↔ F ∈ rightWeightSubmodule R N d := by
  rw [mem_lowerBorelInduced_iff, mem_rightWeightSubmodule_iff]
  refine ⟨fun hF A _ _ g β ↦ ?_, fun hF A _ _ g b t hb ht ↦ ?_⟩
  · have h := hF A (fun τ ↦ GeneralLinearGroup.inverseTranspose (g τ))
      (fun τ ↦ GeneralLinearGroup.inverseTranspose (β τ : GL (Fin (N τ)) A))
      (fun τ ↦ UpperTriangularGroup.diag (β τ)⁻¹)
      (fun τ ↦ UpperTriangularGroup.isLowerTriangular_inverseTranspose (β τ))
      (fun τ i ↦ by
        rw [UpperTriangularGroup.diag_apply_val, GeneralLinearGroup.coe_inverseTranspose,
          transpose_apply, InvMemClass.coe_inv])
    simpa only [eval_inverseTransposeAlgEquiv, Pi.mul_apply, map_mul, map_inv, Pi.inv_apply,
      GeneralLinearGroup.inverseTranspose_inverseTranspose, _root_.inv_zpow,
      Finset.prod_inv_distrib, inv_inv] using h
  · choose β hβ hdiag using fun τ ↦
      GeneralLinearGroup.exists_upperTriangular_inverseTranspose_eq (hb τ) (ht τ)
    have h := hF A (fun τ ↦ GeneralLinearGroup.inverseTranspose (g τ)) β
    simp only [eval_inverseTransposeAlgEquiv, Pi.mul_apply, map_mul, ← hβ,
      GeneralLinearGroup.inverseTranspose_inverseTranspose]
    simpa only [hdiag, Pi.inv_apply, _root_.inv_zpow, Finset.prod_inv_distrib] using h

/-! ### The action by left translation -/

/-- Left translation preserves the module induced from a character of the lower Borel subgroup. -/
theorem leftTranslation_mem_lowerBorelInduced (a : ∀ τ, GL (Fin (N τ)) R)
    {d : ∀ τ, Fin (N τ) → ℤ} {F : CoordinateRing R N} (hF : F ∈ lowerBorelInduced R N d) :
    leftTranslation a F ∈ lowerBorelInduced R N d := by
  intro A _ _ g b t hb ht
  rw [eval_leftTranslation, eval_leftTranslation, ← hF A _ b t hb ht]
  simp only [Pi.mul_def, mul_assoc]

variable (R N) in
/-- **The induced representation.** The action `(a · F)(g) = F(a⁻¹ g)` of `∏_τ GL(N_τ, R)` on the
module induced from the character `χ_d` of the lower Borel subgroup. -/
noncomputable def lowerBorelInducedRep (d : ∀ τ, Fin (N τ) → ℤ) :
    Representation R (∀ τ, GL (Fin (N τ)) R) (lowerBorelInduced R N d) :=
  Representation.subrepresentation ((AlgEquiv.toLinearMapHom R _).comp leftTranslation)
    (lowerBorelInduced R N d) fun a _ hF ↦ leftTranslation_mem_lowerBorelInduced a hF

/-- The action of `a` on the induced module is left translation by `a`. -/
@[simp]
theorem coe_lowerBorelInducedRep_apply {d : ∀ τ, Fin (N τ) → ℤ} (a : ∀ τ, GL (Fin (N τ)) R)
    (F : lowerBorelInduced R N d) :
    (lowerBorelInducedRep R N d a F : CoordinateRing R N) = leftTranslation a F :=
  (rfl)

/-! ### The comparison with the multi-place dual Weyl modules -/

variable (R) in
/-- Pullback along the inverse transpose, from the functions of right weight `χ_d` for the upper
Borel subgroup to the module induced from the character `χ_d` of the lower Borel subgroup. -/
private noncomputable def rightWeightLowerBorelInducedEquiv (d : ∀ τ, Fin (N τ) → ℤ) :
    rightWeightSubmodule R N d ≃ₗ[R] lowerBorelInduced R N d :=
  (inverseTransposeAlgEquiv R N).toLinearEquiv.ofSubmodules _ _ (by
    ext F
    rw [Submodule.mem_map_equiv, ← inverseTransposeAlgEquiv_mem_lowerBorelInduced_iff,
      AlgEquiv.coe_symm_toLinearEquiv, AlgEquiv.apply_symm_apply])

private theorem coe_rightWeightLowerBorelInducedEquiv_apply
    {d : ∀ τ, Fin (N τ) → ℤ} (F : rightWeightSubmodule R N d) :
    (rightWeightLowerBorelInducedEquiv R d F : CoordinateRing R N) =
      inverseTransposeAlgEquiv R N F := by
  rw [rightWeightLowerBorelInducedEquiv, LinearEquiv.ofSubmodules_apply, AlgEquiv.coe_toLinearEquiv]

section Comparison

variable [DecidableEq Φ] {μ : Φ → YoungDiagram}

variable (R) in
/-- **The dual Weyl module is the module induced from the lower Borel subgroup.** For a family `μ`
of Young diagrams, `μ_τ` with at most `N_τ` rows, and integers `e_τ`, the multi-place dual Weyl
module of the row lengths `λ_μ` is linearly equivalent to the module induced from the character
`χ_{λ_μ + e}` of the lower Borel subgroup of `∏_τ GL(N_τ)`, by
`p ↦ (g ↦ ∏_τ det(g_τ) ^ (-e_τ) · p(g⁻ᵀ))`. -/
noncomputable def multiDualWeylModuleLowerBorelInducedEquiv (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (e : Φ → ℤ) :
    multiDualWeylModule R N (fun τ (s : Fin (N τ)) ↦ (μ τ).rowLen s) ≃ₗ[R]
      lowerBorelInduced R N (fun τ i ↦ (μ τ).rowLen i + e τ) :=
  (multiDualWeylModuleEquiv hμ e).trans (rightWeightLowerBorelInducedEquiv R _)

/-- The comparison `multiDualWeylModuleLowerBorelInducedEquiv` as an element of the coordinate
ring. -/
theorem coe_multiDualWeylModuleLowerBorelInducedEquiv_apply (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (e : Φ → ℤ) (p : multiDualWeylModule R N (fun τ (s : Fin (N τ)) ↦ (μ τ).rowLen s)) :
    (multiDualWeylModuleLowerBorelInducedEquiv R hμ e p : CoordinateRing R N) =
      inverseTransposeAlgEquiv R N (coordinateRingMap R N p) *
        (detZPow R N (-e) : CoordinateRing R N) := by
  rw [multiDualWeylModuleLowerBorelInducedEquiv, LinearEquiv.trans_apply,
    coe_rightWeightLowerBorelInducedEquiv_apply, coe_multiDualWeylModuleEquiv_apply, map_mul,
    inverseTransposeAlgEquiv_detZPow]

/-- The comparison `multiDualWeylModuleLowerBorelInducedEquiv` sends `p` to the function
`g ↦ p(g⁻ᵀ) · ∏_τ det(g_τ) ^ (-e_τ)`. -/
@[simp]
theorem eval_multiDualWeylModuleLowerBorelInducedEquiv {A : Type*} [CommRing A] [Algebra R A]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    (p : multiDualWeylModule R N (fun τ (s : Fin (N τ)) ↦ (μ τ).rowLen s))
    (g : ∀ τ, GL (Fin (N τ)) A) :
    eval g (multiDualWeylModuleLowerBorelInducedEquiv R hμ e p : CoordinateRing R N) =
      aeval (fun q : Σ τ, Fin (N τ) × Fin (N τ) ↦ (g q.1)⁻¹.val q.2.2 q.2.1)
          (p : MvPolynomial (Σ τ, Fin (N τ) × Fin (N τ)) R) *
        ((∏ τ, GeneralLinearGroup.det (g τ) ^ (-e τ) : Aˣ) : A) := by
  rw [coe_multiDualWeylModuleLowerBorelInducedEquiv_apply, map_mul, eval_detZPow,
    eval_inverseTransposeAlgEquiv, eval_coordinateRingMap]
  simp only [GeneralLinearGroup.coe_inverseTranspose, transpose_apply, Pi.neg_apply]

/-- The inverse of `multiDualWeylModuleLowerBorelInducedEquiv` sends `F` to the polynomial whose
function is `g ↦ F(g⁻ᵀ) · ∏_τ det(g_τ) ^ (-e_τ)`. -/
@[simp]
theorem coordinateRingMap_multiDualWeylModuleLowerBorelInducedEquiv_symm_apply
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    (F : lowerBorelInduced R N (fun τ i ↦ (μ τ).rowLen i + e τ)) :
    coordinateRingMap R N ((multiDualWeylModuleLowerBorelInducedEquiv R hμ e).symm F) =
      inverseTransposeAlgEquiv R N F * (detZPow R N (-e) : CoordinateRing R N) := by
  obtain ⟨p, rfl⟩ := (multiDualWeylModuleLowerBorelInducedEquiv R hμ e).surjective F
  rw [LinearEquiv.symm_apply_apply, coe_multiDualWeylModuleLowerBorelInducedEquiv_apply, map_mul,
    inverseTransposeAlgEquiv_inverseTransposeAlgEquiv, inverseTransposeAlgEquiv_detZPow, neg_neg,
    detZPow_neg, Units.mul_inv_cancel_right]

/-- **Equivariance of the comparison.** Under `multiDualWeylModuleLowerBorelInducedEquiv`, the
action of `a` on the induced module by `(a · F)(g) = F(a⁻¹ g)` is the action
`p ↦ ∏_τ det(a_τ) ^ e_τ · p(aᵀ X)` on the multi-place dual Weyl module. -/
theorem lowerBorelInducedRep_multiDualWeylModuleLowerBorelInducedEquiv
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ) (a : ∀ τ, GL (Fin (N τ)) R)
    (p : multiDualWeylModule R N (fun τ (s : Fin (N τ)) ↦ (μ τ).rowLen s)) :
    lowerBorelInducedRep R N _ a (multiDualWeylModuleLowerBorelInducedEquiv R hμ e p) =
      ((∏ τ, GeneralLinearGroup.det (a τ) ^ e τ : Rˣ) : R) •
        multiDualWeylModuleLowerBorelInducedEquiv R hμ e
          ⟨prodMvPolynomialMulLeft (fun τ ↦ (a τ).valᵀ) p,
            DualWeylModule.prodMvPolynomialMulLeft_mem_multiDualWeylModule _ p.property⟩ := by
  have key := inverseTransposeAlgEquiv_leftTranslation
    (fun τ ↦ GeneralLinearGroup.inverseTranspose (a τ)) (coordinateRingMap R N p)
  simp only [GeneralLinearGroup.inverseTranspose_inverseTranspose,
    leftTranslation_coordinateRingMap, GeneralLinearGroup.coe_inv_inverseTranspose] at key
  ext
  rw [coe_lowerBorelInducedRep_apply, Submodule.coe_smul,
    coe_multiDualWeylModuleLowerBorelInducedEquiv_apply,
    coe_multiDualWeylModuleLowerBorelInducedEquiv_apply, map_mul, ← key, leftTranslation_detZPow,
    mul_smul_comm]
  simp only [Pi.neg_apply, neg_neg]

/-! ### The basis of products of standard bideterminants -/

omit [DecidableEq Φ] in
variable (R) in
/-- **The standard basis of the module induced from the lower Borel subgroup**, over every
commutative ring: the products over the places of the standard bideterminants of the families of
bounded semistandard tableaux of shapes `μ_τ`, at `g⁻ᵀ`, times `∏_τ det(g_τ) ^ (-e_τ)`. -/
noncomputable def lowerBorelInducedBasis (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ) :
    Module.Basis (∀ τ, BoundedSSYT (N τ) (μ τ)) R
      (lowerBorelInduced R N (fun τ i ↦ (μ τ).rowLen i + e τ)) := by
  letI := Classical.decEq Φ
  exact (DualWeylModule.multiStandardBasis R N hμ).map
    (multiDualWeylModuleLowerBorelInducedEquiv R hμ e)

/-- The basis `lowerBorelInducedBasis` corresponds to the standard basis of the multi-place dual
Weyl module. -/
theorem lowerBorelInducedBasis_apply (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    lowerBorelInducedBasis R hμ e T = multiDualWeylModuleLowerBorelInducedEquiv R hμ e
      (DualWeylModule.multiStandardBasis R N hμ T) := by
  have h : Classical.decEq Φ = (inferInstance : DecidableEq Φ) := Subsingleton.elim _ _
  unfold lowerBorelInducedBasis
  rw [h]
  exact Module.Basis.map_apply _ _ _

omit [DecidableEq Φ] in
/-- The basis vector of `lowerBorelInducedBasis` at a family `T` of tableaux, as an element of the
coordinate ring. -/
@[simp]
theorem coe_lowerBorelInducedBasis (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    (lowerBorelInducedBasis R hμ e T : CoordinateRing R N) =
      inverseTransposeAlgEquiv R N (coordinateRingMap R N (∏ τ, rename (Sigma.mk τ)
        (DualWeylModule.bideterminant R (μ τ) (hμ τ) (DualWeylModule.ssytFilling (T τ))))) *
        (detZPow R N (-e) : CoordinateRing R N) := by
  classical
  rw [lowerBorelInducedBasis_apply, coe_multiDualWeylModuleLowerBorelInducedEquiv_apply,
    DualWeylModule.coe_multiStandardBasis]

variable [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]

/-- **The matrices of the induced representation.** In the standard basis, `a` acts on the module
induced from `χ_{λ_μ + e}` through the entries of the matrix by which `aᵀ` acts on the Weyl module
of highest weight `λ_μ + e`. -/
theorem lowerBorelInducedRep_lowerBorelInducedBasis (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    (a : ∀ τ, GL (Fin (N τ)) R) (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    lowerBorelInducedRep R N _ a (lowerBorelInducedBasis R hμ e T) =
      ∑ U, (DualWeylModule.prodSchurRep μ e
        fun τ ↦ (GeneralLinearGroup.transposeMulEquiv _ (a τ)).unop).val T U •
          lowerBorelInducedBasis R hμ e U := by
  rw [lowerBorelInducedBasis_apply, lowerBorelInducedRep_multiDualWeylModuleLowerBorelInducedEquiv,
    DualWeylModule.prodMvPolynomialMulLeft_multiStandardBasis, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [map_smul, smul_smul, lowerBorelInducedBasis_apply, DualWeylModule.coe_prodSchurRep_apply]
  simp only [GeneralLinearGroup.det_unop_transposeMulEquiv,
    GeneralLinearGroup.coe_unop_transposeMulEquiv, Matrix.smul_apply, smul_eq_mul, Units.coe_prod]

/-- In the standard basis, the matrix of `a` on the module induced from `χ_{λ_μ + e}` is the
transpose of the matrix of `aᵀ` on the Weyl module of highest weight `λ_μ + e`, as for a
contravariant dual. -/
theorem toMatrix_lowerBorelInducedRep (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    (a : ∀ τ, GL (Fin (N τ)) R) :
    LinearMap.toMatrix (lowerBorelInducedBasis R hμ e) (lowerBorelInducedBasis R hμ e)
        (lowerBorelInducedRep R N _ a) =
      (DualWeylModule.prodSchurRep μ e
        fun τ ↦ (GeneralLinearGroup.transposeMulEquiv _ (a τ)).unop).valᵀ := by
  ext U T
  rw [LinearMap.toMatrix_apply, lowerBorelInducedRep_lowerBorelInducedBasis, transpose_apply,
    Module.Basis.repr_sum_self]

omit [DecidableEq Φ] [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] in
/-- **The weights of the standard basis.** The diagonal matrices `diag(t_τ)` act on the basis
vector at a family `T` of tableaux by `∏_τ ∏_i t_τᵢ ^ (cᵢ(T_τ) + e_τ)`, `cᵢ(T_τ)` the number of
entries `i` of `T_τ`. -/
theorem lowerBorelInducedRep_diagonal_lowerBorelInducedBasis (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (e : Φ → ℤ) (t : ∀ τ, Fin (N τ) → Rˣ) (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    lowerBorelInducedRep R N _ (fun τ ↦ GeneralLinearGroup.diagonal (t τ))
        (lowerBorelInducedBasis R hμ e T) =
      ((∏ τ, ∏ i, t τ i ^ ((T τ).weight i + e τ) : Rˣ) : R) • lowerBorelInducedBasis R hμ e T := by
  classical
  have hdiag (τ : Φ) : (GeneralLinearGroup.transposeMulEquiv _
      (GeneralLinearGroup.diagonal (t τ))).unop.val = diagonal fun i ↦ (t τ i : R) := by
    rw [GeneralLinearGroup.coe_unop_transposeMulEquiv, GeneralLinearGroup.coe_diagonal_apply,
      diagonal_transpose]
  have hdet (τ : Φ) : GeneralLinearGroup.det (GeneralLinearGroup.transposeMulEquiv _
      (GeneralLinearGroup.diagonal (t τ))).unop = ∏ i, t τ i := by
    rw [GeneralLinearGroup.det_unop_transposeMulEquiv, det_diagGL]
  rw [lowerBorelInducedRep_lowerBorelInducedBasis, Finset.sum_eq_single T]
  · rw [DualWeylModule.coe_prodSchurRep_apply, funext hdiag,
      DualWeylModule.prodSchurMatrix_diagonal, Matrix.smul_apply, diagonal_apply_eq]
    simp only [hdet, _root_.zpow_add, zpow_natCast, Finset.prod_mul_distrib, Units.val_mul,
      Finset.prod_zpow, Units.coe_prod, Units.val_pow_eq_pow_val, smul_eq_mul]
    rw [mul_comm]
  · intro U _ hU
    rw [DualWeylModule.coe_prodSchurRep_apply, funext hdiag,
      DualWeylModule.prodSchurMatrix_diagonal, Matrix.smul_apply, diagonal_apply_ne _ hU.symm,
      smul_zero, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ T) h

end Comparison

/-! ### Dominant weights -/

section Dominant

omit [Fintype Φ] in
/-- A dominant weight is the vector of row lengths of its normalized shape plus its determinant
exponent. -/
private theorem val_eq_rowLen_add (l : ∀ τ, DominantWeight (N τ)) :
    (fun τ ↦ (l τ).val) =
      fun τ (i : Fin (N τ)) ↦ ((l τ).detShiftShape.rowLen i : ℤ) + (l τ).detShift :=
  funext fun τ ↦ funext fun i ↦ ((l τ).natCast_rowLen_detShiftShape_add_detShift i).symm

variable (R) in
/-- **The standard basis for dominant weights.** The basis `lowerBorelInducedBasis` of the module
induced from the character of the lower Borel subgroup of a family `l` of dominant weights, indexed
by the families of semistandard tableaux of the normalized shapes of the `l_τ`. -/
noncomputable def lowerBorelInducedDominantBasis (l : ∀ τ, DominantWeight (N τ)) :
    Module.Basis (∀ τ, BoundedSSYT (N τ) (l τ).detShiftShape) R
      (lowerBorelInduced R N fun τ ↦ (l τ).val) := by
  exact (lowerBorelInducedBasis R (fun τ ↦ (l τ).colLen_zero_detShiftShape_le)
    fun τ ↦ (l τ).detShift).map
      (LinearEquiv.ofEq _ _ (congrArg (lowerBorelInduced R N) (val_eq_rowLen_add l).symm))

/-- The dominant-weight basis agrees in the coordinate ring with the basis for the normalized
shape and determinant exponent. -/
theorem coe_lowerBorelInducedDominantBasis_eq (l : ∀ τ, DominantWeight (N τ))
    (T : ∀ τ, BoundedSSYT (N τ) (l τ).detShiftShape) :
    (lowerBorelInducedDominantBasis R l T : CoordinateRing R N) =
      (lowerBorelInducedBasis R (fun τ ↦ (l τ).colLen_zero_detShiftShape_le)
        (fun τ ↦ (l τ).detShift) T : CoordinateRing R N) := by
  rw [lowerBorelInducedDominantBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply]

/-- The vectors of `lowerBorelInducedDominantBasis` as elements of the coordinate ring. -/
@[simp]
theorem coe_lowerBorelInducedDominantBasis (l : ∀ τ, DominantWeight (N τ))
    (T : ∀ τ, BoundedSSYT (N τ) (l τ).detShiftShape) :
    (lowerBorelInducedDominantBasis R l T : CoordinateRing R N) =
      inverseTransposeAlgEquiv R N (coordinateRingMap R N (∏ τ, rename (Sigma.mk τ)
        (DualWeylModule.bideterminant R _ (l τ).colLen_zero_detShiftShape_le
          (DualWeylModule.ssytFilling (T τ))))) *
        (detZPow R N (-fun τ ↦ (l τ).detShift) : CoordinateRing R N) := by
  rw [coe_lowerBorelInducedDominantBasis_eq, coe_lowerBorelInducedBasis]

/-- The action in the dominant-weight basis is given by the Schur matrix for the normalized
shapes and determinant exponents, evaluated at the transposes of the acting matrices. -/
theorem lowerBorelInducedRep_lowerBorelInducedDominantBasis [DecidableEq Φ]
    (l : ∀ τ, DominantWeight (N τ))
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (l τ).detShiftShape)]
    (a : ∀ τ, GL (Fin (N τ)) R) (T : ∀ τ, BoundedSSYT (N τ) (l τ).detShiftShape) :
    lowerBorelInducedRep R N _ a (lowerBorelInducedDominantBasis R l T) =
      ∑ U, (DualWeylModule.prodSchurRep (fun τ ↦ (l τ).detShiftShape) (fun τ ↦ (l τ).detShift)
        fun τ ↦ (GeneralLinearGroup.transposeMulEquiv _ (a τ)).unop).val T U •
          lowerBorelInducedDominantBasis R l U := by
  apply Subtype.ext
  simp only [coe_lowerBorelInducedRep_apply, coe_lowerBorelInducedDominantBasis_eq,
    Submodule.coe_sum, Submodule.coe_smul]
  rw [← coe_lowerBorelInducedRep_apply, lowerBorelInducedRep_lowerBorelInducedBasis,
    Submodule.coe_sum]
  simp only [Submodule.coe_smul]

/-- The matrix in the dominant-weight basis is the transpose of the Weyl-module matrix
for the transposes of the acting matrices. -/
theorem toMatrix_lowerBorelInducedRep_dominantBasis [DecidableEq Φ]
    (l : ∀ τ, DominantWeight (N τ))
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (l τ).detShiftShape)]
    (a : ∀ τ, GL (Fin (N τ)) R) :
    LinearMap.toMatrix (lowerBorelInducedDominantBasis R l) (lowerBorelInducedDominantBasis R l)
        (lowerBorelInducedRep R N _ a) =
      (DualWeylModule.prodSchurRep (fun τ ↦ (l τ).detShiftShape) (fun τ ↦ (l τ).detShift)
        fun τ ↦ (GeneralLinearGroup.transposeMulEquiv _ (a τ)).unop).valᵀ := by
  ext U T
  rw [LinearMap.toMatrix_apply, lowerBorelInducedRep_lowerBorelInducedDominantBasis,
    transpose_apply, Module.Basis.repr_sum_self]

/-- The weights of the dominant-weight basis are the tableau contents plus the corresponding
determinant exponents. -/
theorem lowerBorelInducedRep_diagonal_lowerBorelInducedDominantBasis
    (l : ∀ τ, DominantWeight (N τ)) (t : ∀ τ, Fin (N τ) → Rˣ)
    (T : ∀ τ, BoundedSSYT (N τ) (l τ).detShiftShape) :
    lowerBorelInducedRep R N _ (fun τ ↦ GeneralLinearGroup.diagonal (t τ))
        (lowerBorelInducedDominantBasis R l T) =
      ((∏ τ, ∏ i, t τ i ^ ((T τ).weight i + (l τ).detShift) : Rˣ) : R) •
        lowerBorelInducedDominantBasis R l T := by
  apply Subtype.ext
  simp only [coe_lowerBorelInducedRep_apply, coe_lowerBorelInducedDominantBasis_eq,
    Submodule.coe_smul]
  rw [← coe_lowerBorelInducedRep_apply, lowerBorelInducedRep_diagonal_lowerBorelInducedBasis,
    Submodule.coe_smul]

variable (R) in
/-- The module induced from the character of the lower Borel subgroup of a family of dominant
weights is free over every commutative ring. -/
theorem free_lowerBorelInduced (l : ∀ τ, DominantWeight (N τ)) :
    Module.Free R (lowerBorelInduced R N fun τ ↦ (l τ).val) :=
  .of_basis (lowerBorelInducedDominantBasis R l)

variable (R) in
/-- The module induced from the character of the lower Borel subgroup of a family of dominant
weights is finitely generated over every commutative ring. -/
theorem finite_lowerBorelInduced (l : ∀ τ, DominantWeight (N τ)) :
    Module.Finite R (lowerBorelInduced R N fun τ ↦ (l τ).val) := by
  classical
  exact .of_basis (lowerBorelInducedDominantBasis R l)

/-- **The rank of the induced module.** The module induced from the character of the lower Borel
subgroup of `∏_τ GL(N_τ)` of a family `l` of dominant weights has rank the product of Weyl's
dimensions of the `l_τ`. -/
theorem finrank_lowerBorelInduced [StrongRankCondition R] (l : ∀ τ, DominantWeight (N τ)) :
    Module.finrank R (lowerBorelInduced R N fun τ ↦ (l τ).val) = ∏ τ, weylDimension (l τ) := by
  classical
  rw [Module.finrank_eq_card_basis (lowerBorelInducedDominantBasis R l), Fintype.card_pi]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [← dualWeylLattice.finrank_eq_weylDimension (R := R),
    Module.finrank_eq_card_basis (dualWeylLattice.standardBasis R (l τ))]

end Dominant

/-! ### Base change -/

section BaseChange

variable (S : Type*) [CommRing S] [Algebra R S]

/-- The base change of a function in the module induced from `χ_d` over `R` lies in the module
induced from `χ_d` over `S`. -/
theorem baseChangeMap_mem_lowerBorelInduced {d : ∀ τ, Fin (N τ) → ℤ} {F : CoordinateRing R N}
    (hF : F ∈ lowerBorelInduced R N d) : baseChangeMap R N S F ∈ lowerBorelInduced S N d := by
  intro A _ _ g b t hb ht
  let := Algebra.compHom A (algebraMap R S)
  have : IsScalarTower R S A := .of_algebraMap_eq fun _ ↦ rfl
  rw [eval_baseChangeMap, eval_baseChangeMap, eval_mul_of_mem_lowerBorelInduced hF g b t hb ht]

variable (R) in
/-- Base change of the module induced from the character `χ_d` of the lower Borel subgroup. -/
noncomputable def lowerBorelInducedBaseChangeMap (d : ∀ τ, Fin (N τ) → ℤ) :
    lowerBorelInduced R N d →ₗ[R] lowerBorelInduced S N d :=
  (baseChangeMap R N S).toLinearMap.restrict
    (q := (lowerBorelInduced S N d).restrictScalars R)
    fun _ hF ↦ baseChangeMap_mem_lowerBorelInduced S hF

/-- The map `lowerBorelInducedBaseChangeMap` is base change of regular functions. -/
@[simp]
theorem coe_lowerBorelInducedBaseChangeMap_apply {d : ∀ τ, Fin (N τ) → ℤ}
    (F : lowerBorelInduced R N d) :
    (lowerBorelInducedBaseChangeMap R S d F : CoordinateRing S N) = baseChangeMap R N S F :=
  (rfl)

/-- Base change of the induced modules is equivariant for `∏_τ GL(N_τ, R)`. -/
theorem lowerBorelInducedBaseChangeMap_lowerBorelInducedRep {d : ∀ τ, Fin (N τ) → ℤ}
    (a : ∀ τ, GL (Fin (N τ)) R) (F : lowerBorelInduced R N d) :
    lowerBorelInducedBaseChangeMap R S d (lowerBorelInducedRep R N d a F) =
      lowerBorelInducedRep S N d (fun τ ↦ GeneralLinearGroup.map (algebraMap R S) (a τ))
        (lowerBorelInducedBaseChangeMap R S d F) := by
  ext
  simp [baseChangeMap_leftTranslation]

/-- Base change carries the standard basis for shape `μ` and twist `e` over `R` to the
corresponding basis over `S`. -/
@[simp]
theorem lowerBorelInducedBaseChangeMap_lowerBorelInducedBasis {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ) (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    lowerBorelInducedBaseChangeMap R S _ (lowerBorelInducedBasis R hμ e T) =
      lowerBorelInducedBasis S hμ e T := by
  ext
  rw [coe_lowerBorelInducedBaseChangeMap_apply, coe_lowerBorelInducedBasis,
    coe_lowerBorelInducedBasis, map_mul, baseChangeMap_detZPow,
    baseChangeMap_inverseTransposeAlgEquiv, baseChangeMap_coordinateRingMap]
  simp only [map_prod, map_rename, DualWeylModule.map_bideterminant]

/-- The module induced from the character of shape `μ` and twist `e` commutes with base change. -/
theorem isBaseChange_lowerBorelInducedBaseChangeMap_rowLen_add {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ) :
    IsBaseChange S (lowerBorelInducedBaseChangeMap R S (N := N)
      fun τ i ↦ (μ τ).rowLen i + e τ) := by
  exact (lowerBorelInducedBasis R hμ e).isBaseChange_of_map_basis
    (lowerBorelInducedBasis S hμ e) _
    (lowerBorelInducedBaseChangeMap_lowerBorelInducedBasis S hμ e)

/-- Base change carries the dominant-weight basis over `R` to the corresponding basis over `S`. -/
@[simp]
theorem lowerBorelInducedBaseChangeMap_lowerBorelInducedDominantBasis
    (l : ∀ τ, DominantWeight (N τ)) (T : ∀ τ, BoundedSSYT (N τ) (l τ).detShiftShape) :
    lowerBorelInducedBaseChangeMap R S _ (lowerBorelInducedDominantBasis R l T) =
      lowerBorelInducedDominantBasis S l T := by
  apply Subtype.ext
  rw [coe_lowerBorelInducedBaseChangeMap_apply, coe_lowerBorelInducedDominantBasis_eq,
    coe_lowerBorelInducedDominantBasis_eq, ← coe_lowerBorelInducedBaseChangeMap_apply,
    lowerBorelInducedBaseChangeMap_lowerBorelInducedBasis]

/-- **The induced modules commute with base change.** For a family `l` of dominant weights, the
module induced over `S` is the base change of the module induced over `R`. -/
theorem isBaseChange_lowerBorelInducedBaseChangeMap (l : ∀ τ, DominantWeight (N τ)) :
    IsBaseChange S (lowerBorelInducedBaseChangeMap R S (N := N) fun τ ↦ (l τ).val) :=
  (lowerBorelInducedDominantBasis R l).isBaseChange_of_map_basis
    (lowerBorelInducedDominantBasis S l) _
    (lowerBorelInducedBaseChangeMap_lowerBorelInducedDominantBasis S l)

end BaseChange

end TauCeti.GeneralLinear.Product
