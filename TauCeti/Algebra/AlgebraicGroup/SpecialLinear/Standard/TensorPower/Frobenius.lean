/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Frobenius
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.TensorPower.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Pairing
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Intertwiner
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Tensor.Product
import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor

/-!
# The Frobenius twist of a tensor power of the standard representation of `SL₂`

Let `R` be a commutative ring of characteristic two, let `V = R²` be the standard representation of
`SL₂` over `R`, and let `M ↦ M⁽¹⁾` be the restriction of representations along the Frobenius
endomorphism of `SL₂`. The map

`e_r ⊗ e_s ↦ e_r ⊗ e_s ⊗ e_s + e_s ⊗ e_r ⊗ e_s + e_s ⊗ e_s ⊗ e_r`

is an embedding of representations `V ⊗ V⁽¹⁾ → V ⊗ V ⊗ V`. By induction, `V ⊗ (V^{⊗ m})⁽¹⁾` embeds
in `V^{⊗ (2m+1)}`. Together with the invariant vector `e₁ ⊗ e₀ - e₀ ⊗ e₁` of `V ⊗ V` this gives an
embedding of `(V^{⊗ m})⁽¹⁾` in `V^{⊗ (2m+2)}`. It has a linear retraction, so it stays injective
after every change of scalars.

It follows that the preimage under the Frobenius endomorphism of the stabilizer of a vector of
`V^{⊗ m}` is the stabilizer of a vector of `V^{⊗ (2m+2)}`. Here the stabilizer is the subgroup
scheme: the statement is about points with values in all commutative `R`-algebras.

## Main definitions

* `TauCeti.SpecialLinear.frobeniusTwist`: the restriction of representations of `SLₙ` along the
  Frobenius endomorphism, over a ring of prime characteristic.

## Main results

* `TauCeti.SpecialLinear.semiInvariants_frobeniusTwist`: a point fixes a vector of the twist exactly
  when its image under the Frobenius endomorphism fixes the vector.
* `TauCeti.SpecialLinear.exists_frobeniusTwist_standardTensorPow_hom`: the embedding of
  `(V^{⊗ m})⁽¹⁾` in `V^{⊗ (2m+2)}`.
* `TauCeti.SpecialLinear.exists_mem_semiInvariants_iff_comp_frobeniusBialgHom`: the preimage of the
  stabilizer of a vector is the stabilizer of a vector.

## References

* S. Doty and A. Henke, *Decomposition of tensor products of modular irreducibles for SL₂*, §1. The
  factorization there of the indecomposable tilting modules as tensor products with Frobenius twists
  is the reason to look for these embeddings. The elementary construction here does not use it.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.9.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct Kronecker

namespace TauCeti.SpecialLinear

universe u v

attribute [local instance] standardComodule Comodule.tensor

variable (R : Type u) [CommRing R]

/-- **The Frobenius twist** of the representations of `SLₙ` over a ring of prime characteristic `p`:
the restriction along the Frobenius endomorphism. -/
noncomputable abbrev frobeniusTwist (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ) :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n) ⥤
      FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n) :=
  FGComoduleCat.corestrict (frobeniusBialgHom R p n).toCoalgHom

/-- A vector of the Frobenius twist of `M` is fixed by a point `g` of `SLₙ` exactly when, as a
vector of `M`, it is fixed by the image of `g` under the Frobenius endomorphism. -/
theorem semiInvariants_frobeniusTwist (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ) {A : Type v}
    [CommRing A] [Algebra R A] (g : coordinateHopfAlgebra R n →ₐ[R] A)
    (M : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)) :
    g.toLinearMap.semiInvariants 1 ((frobeniusTwist R p n).obj M) =
      (g.comp (frobeniusBialgHom R p n).toAlgHom).toLinearMap.semiInvariants 1 M :=
  LinearMap.semiInvariants_corestrict_eq_comp (frobeniusBialgHom R p n).toCoalgHom g.toLinearMap 1 M

/-- A morphism of finitely generated comodules has a linear retraction. -/
private def HasRetraction {C : Type u} [Ring C] [Bialgebra R C] {M N : FGComoduleCat.{u, u, u} R C}
    (f : M ⟶ N) : Prop :=
  ∃ r : N →ₗ[R] M, r ∘ₗ f.hom.toLinearMap = LinearMap.id

variable {R}

namespace HasRetraction

variable {C : Type u} [Ring C] [Bialgebra R C] {M N P : FGComoduleCat.{u, u, u} R C}

private theorem comp {f : M ⟶ N} {g : N ⟶ P} (hf : HasRetraction R f) (hg : HasRetraction R g) :
    HasRetraction R (f ≫ g) := by
  obtain ⟨r, hr⟩ := hf
  obtain ⟨s, hs⟩ := hg
  refine ⟨r ∘ₗ s, ?_⟩
  rw [FGComoduleCat.toLinearMap_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ s, hs,
    LinearMap.id_comp, hr]

private theorem of_isIso (f : M ⟶ N) [IsIso f] : HasRetraction R f :=
  ⟨(inv f).hom.toLinearMap, by
    rw [← FGComoduleCat.toLinearMap_comp, IsIso.hom_inv_id, FGComoduleCat.toLinearMap_id]⟩

private theorem whiskerLeft (P : FGComoduleCat.{u, u, u} R C) {f : M ⟶ N}
    (hf : HasRetraction R f) : HasRetraction R (P ◁ f) := by
  obtain ⟨r, hr⟩ := hf
  refine ⟨r.lTensor P, ?_⟩
  rw [← id_tensorHom, FGComoduleCat.tensorHom_toLinearMap, FGComoduleCat.toLinearMap_id,
    ← LinearMap.lTensor_def]
  exact (LinearMap.lTensor_comp _ _ _).symm.trans (hr ▸ LinearMap.lTensor_id _ _)

private theorem whiskerRight {f : M ⟶ N} (hf : HasRetraction R f)
    (P : FGComoduleCat.{u, u, u} R C) : HasRetraction R (f ▷ P) := by
  obtain ⟨r, hr⟩ := hf
  refine ⟨r.rTensor P, ?_⟩
  rw [← tensorHom_id, FGComoduleCat.tensorHom_toLinearMap, FGComoduleCat.toLinearMap_id,
    ← LinearMap.rTensor_def]
  exact (LinearMap.rTensor_comp _ _ _).symm.trans (hr ▸ LinearMap.rTensor_id _ _)

end HasRetraction

section CharTwo

variable [CharP R 2]

variable (R) in
/-- The matrix of `e_r ⊗ e_s ↦ e_r ⊗ e_s ⊗ e_s + e_s ⊗ e_r ⊗ e_s + e_s ⊗ e_s ⊗ e_r`. -/
private def cubeMatrix : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  fun x y ↦ (if x = (y.1, y.2, y.2) then 1 else 0) + (if x = (y.2, y.1, y.2) then 1 else 0) +
    if x = (y.2, y.2, y.1) then 1 else 0

variable (R) in
/-- The matrix of `e_i ⊗ e_j ⊗ e_l ↦ e_i ⊗ e_j` if `j = l`, and zero otherwise. -/
private def cubeRetractionMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) R :=
  fun y x ↦ if x = (y.1, y.2, y.2) then 1 else 0

private theorem cubeRetractionMatrix_mul_cubeMatrix :
    cubeRetractionMatrix R * cubeMatrix R = 1 := by
  ext ⟨r, s⟩ ⟨r', s'⟩
  have h : (1 : R) + 1 = 0 := CharTwo.add_self_eq_zero 1
  simp only [Matrix.mul_apply, cubeRetractionMatrix, cubeMatrix, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  fin_cases r <;> fin_cases s <;> fin_cases r' <;> fin_cases s' <;> simp [h]

/-- The matrix `cubeMatrix` intertwines `x ⊗ x⁽²⁾` with `x ⊗ x ⊗ x`, where the entries of `x⁽²⁾` are
the squares of the entries of `x`. -/
private theorem kronecker_mul_cubeMatrix {A : Type*} [CommRing A] [Algebra R A]
    (x : Matrix (Fin 2) (Fin 2) A) :
    (x ⊗ₖ (x ⊗ₖ x)) * (cubeMatrix R).map (algebraMap R A) =
      (cubeMatrix R).map (algebraMap R A) * (x ⊗ₖ x.map (· ^ 2)) := by
  have h : (2 : A) = 0 := by
    rw [← map_ofNat (algebraMap R A) 2, CharTwo.two_eq_zero, map_zero]
  ext ⟨i, j, l⟩ ⟨r, s⟩
  simp only [Matrix.mul_apply, Matrix.map_apply, cubeMatrix, Matrix.kroneckerMap_apply, map_add,
    mul_add, add_mul, Finset.sum_add_distrib, apply_ite (algebraMap R A), map_one, map_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [Fintype.sum_prod_type] <;> grind

variable (R) in
/-- The standard basis of the standard representation. -/
private noncomputable def stdBasis : Module.Basis (Fin 2) R (standardRep R 2) :=
  Pi.basisFun R (Fin 2)

variable (R) in
/-- The standard basis, as a basis of the Frobenius twist of the standard representation. -/
private noncomputable def twistBasis :
    Module.Basis (Fin 2) R ((frobeniusTwist R 2 2).obj (standardRep R 2)) :=
  Pi.basisFun R (Fin 2)

private theorem coefficientMatrix_twistBasis :
    Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (twistBasis R) =
      (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (stdBasis R)).map (· ^ 2) := by
  refine (Comodule.coefficientMatrix_corestrict (stdBasis R)
    (frobeniusBialgHom R 2 2).toCoalgHom).trans ?_
  ext i j : 2
  exact frobeniusBialgHom_coefficientMatrix R 2 2 i j

variable (R) in
/-- In characteristic two, the tensor product of the standard representation with its Frobenius
twist embeds in the tensor cube of the standard representation. -/
private theorem exists_twist_to_cube :
    ∃ f : standardRep R 2 ⊗ (frobeniusTwist R 2 2).obj (standardRep R 2) ⟶
        standardRep R 2 ⊗ (standardRep R 2 ⊗ standardRep R 2),
      HasRetraction R f := by
  let b := stdBasis R
  let f : Comodule.Hom R (coordinateHopfAlgebra R 2)
      (standardRep R 2 ⊗[R] (frobeniusTwist R 2 2).obj (standardRep R 2))
      (standardRep R 2 ⊗[R] (standardRep R 2 ⊗[R] standardRep R 2)) :=
    Comodule.Hom.ofMatrix (b.tensorProduct (twistBasis R)) (b.tensorProduct (b.tensorProduct b))
      (cubeMatrix R) <| by
        rw [Comodule.coefficientMatrix_tensorProduct, Comodule.coefficientMatrix_tensorProduct,
          Comodule.coefficientMatrix_tensorProduct, coefficientMatrix_twistBasis]
        exact kronecker_mul_cubeMatrix _
  have h : Matrix.toLin (b.tensorProduct (b.tensorProduct b)) (b.tensorProduct (twistBasis R))
      (cubeRetractionMatrix R) ∘ₗ f.toLinearMap = LinearMap.id := by
    rw [Comodule.Hom.toLinearMap_ofMatrix, ← Matrix.toLin_mul, cubeRetractionMatrix_mul_cubeMatrix,
      Matrix.toLin_one]
  exact ⟨⟨f⟩, _, h⟩

variable (R) in
/-- In characteristic two, the tensor product of the standard representation with the Frobenius
twist of its `m`-th tensor power embeds in the tensor power of order `2 * m + 1`. -/
private theorem exists_twist_tensorPow_succ (m : ℕ) :
    ∃ f : standardRep R 2 ⊗ (frobeniusTwist R 2 2).obj (standardTensorPow R 2 m) ⟶
        standardTensorPow R 2 (2 * m + 1),
      HasRetraction R f := by
  induction m with
  | zero =>
    exact ⟨standardRep R 2 ◁ (Functor.Monoidal.εIso (frobeniusTwist R 2 2)).inv, .of_isIso _⟩
  | succ m ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := exists_twist_to_cube R
    exact ⟨standardRep R 2 ◁ (Functor.Monoidal.μIso (frobeniusTwist R 2 2) (standardRep R 2)
        (standardTensorPow R 2 m)).inv ≫
      (α_ _ _ _).inv ≫ g ▷ (frobeniusTwist R 2 2).obj (standardTensorPow R 2 m) ≫ (α_ _ _ _).hom ≫
      standardRep R 2 ◁ (α_ _ _ _).hom ≫ standardRep R 2 ◁ standardRep R 2 ◁ f,
      (HasRetraction.of_isIso _).comp <| (HasRetraction.of_isIso _).comp <|
      (hg.whiskerRight _).comp <| (HasRetraction.of_isIso _).comp <|
      (HasRetraction.of_isIso _).comp <| (hf.whiskerLeft _).whiskerLeft _⟩

variable (R) in
/-- **The Frobenius twist of a tensor power of the standard representation of `SL₂`, in
characteristic two.** The Frobenius twist of `V^{⊗ m}` embeds in `V^{⊗ (2 * m + 2)}`, by a morphism
of representations with a linear retraction. -/
theorem exists_frobeniusTwist_standardTensorPow_hom (m : ℕ) :
    ∃ (f : (frobeniusTwist R 2 2).obj (standardTensorPow R 2 m) ⟶
        standardTensorPow R 2 (2 * m + 2))
      (r : standardTensorPow R 2 (2 * m + 2) →ₗ[R]
        (frobeniusTwist R 2 2).obj (standardTensorPow R 2 m)),
      r ∘ₗ f.hom.toLinearMap = LinearMap.id := by
  obtain ⟨f, hf⟩ := exists_twist_tensorPow_succ R m
  let _ := standardPairing R
  have hη : HasRetraction R (η_ (standardRep R 2) (standardRep R 2)) := by
    let r : (Fin 2 → R) ⊗[R] (Fin 2 → R) →ₗ[R] R :=
      LinearMap.mul' R R ∘ₗ TensorProduct.map (LinearMap.proj 1) (LinearMap.proj 0)
    refine ⟨r, LinearMap.ext_ring ((congrArg r (standardPairing_coevaluation_apply R 1)).trans ?_)⟩
    simp [r]
  exact ⟨(λ_ _).inv ≫ η_ (standardRep R 2) (standardRep R 2) ▷ _ ≫ (α_ _ _ _).hom ≫
      standardRep R 2 ◁ f,
    (HasRetraction.of_isIso _).comp <| (hη.whiskerRight _).comp <|
      (HasRetraction.of_isIso _).comp <| hf.whiskerLeft _⟩

variable (R) in
/-- **Stabilizers and the Frobenius endomorphism, in characteristic two.** For every vector `t` of
the tensor power `V^{⊗ m}` of the standard representation of `SL₂` there is a vector of
`V^{⊗ (2 * m + 2)}` whose stabilizer is the preimage of the stabilizer of `t` under the Frobenius
endomorphism. -/
theorem exists_mem_semiInvariants_iff_comp_frobeniusBialgHom {m : ℕ} (t : standardTensorPow R 2 m) :
    ∃ t' : standardTensorPow R 2 (2 * m + 2),
      ∀ {A : Type v} [CommRing A] [Algebra R A] (g : coordinateHopfAlgebra R 2 →ₐ[R] A),
        t' ∈ g.toLinearMap.semiInvariants 1 (standardTensorPow R 2 (2 * m + 2)) ↔
          t ∈ (g.comp (frobeniusBialgHom R 2 2).toAlgHom).toLinearMap.semiInvariants 1
            (standardTensorPow R 2 m) := by
  obtain ⟨f, r, hr⟩ := exists_frobeniusTwist_standardTensorPow_hom R m
  refine ⟨f t, fun {A} _ _ g ↦ (f.hom.map_mem_semiInvariants_iff ?_).trans <|
    Iff.of_eq <| congrArg (t ∈ ·) (semiInvariants_frobeniusTwist R 2 2 g _)⟩
  have h : r.rTensor A ∘ₗ f.hom.toLinearMap.rTensor A = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id]
  exact Function.LeftInverse.injective (LinearMap.congr_fun h)

end CharTwo

end TauCeti.SpecialLinear
