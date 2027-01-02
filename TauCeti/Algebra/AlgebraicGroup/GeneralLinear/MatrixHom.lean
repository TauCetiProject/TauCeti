/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.Dominant
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Homomorphisms between general linear groups on invertible matrices

A homomorphism `GLₙ → GLₘ` of group schemes over a commutative ring `R`, that is a representation of
`GLₙ` on `Rᵐ`, is a morphism `φ : O(GLₘ) → O(GLₙ)` of coordinate Hopf algebras. This file reads it
on invertible matrices: for every commutative `R`-algebra `A` it is a group homomorphism
`GLₙ(A) → GLₘ(A)`, natural in `A`, and continuous when `A` is a topological ring.

Over a field `k`, the diagonal torus of `GLₙ` acts on `kᵐ` through characters in a suitable basis.
So there are `p` in `GLₘ(k)` and integers `d i j` such that the homomorphism sends the diagonal
matrix with entries `t j` to `p * diag (∏ j, t j ^ d i j) * p⁻¹`, for units `t j` of any commutative
`k`-algebra.

## Main declarations

* `TauCeti.GeneralLinear.matrixHom`: the homomorphism `GLₙ(A) → GLₘ(A)` of
  `φ : O(GLₘ) → O(GLₙ)`.
* `TauCeti.GeneralLinear.matrixHom_apply_apply`: the entries of its values.
* `TauCeti.GeneralLinear.map_matrixHom`, `TauCeti.GeneralLinear.map_algebraMap_matrixHom`: it is
  natural in `A`, in particular compatible with extension of scalars.
* `TauCeti.GeneralLinear.comp_matrixHom_mulVec`: so is its action on vectors; in particular an
  equality `g • v = w` with `v` and `w` over `R` is preserved by homomorphisms of `R`-algebras
  (`TauCeti.GeneralLinear.matrixHom_map_mulVec_algebraMap_comp_eq`).
* `TauCeti.GeneralLinear.mem_map_conj_iff_matrixHom_mulVec_eq`: if a subgroup `S` of `GLₙ(A)` is the
  stabilizer of a vector `v` of `Aᵐ`, then `a S a⁻¹` is the stabilizer of `a • v`.
* `TauCeti.GeneralLinear.matrixHom_baseChange`: it does not change when `φ` is replaced by its base
  change to an `R`-algebra `S`, on `S`-algebras.
* `TauCeti.GeneralLinear.piScalarRight_endOfPoint_eq_matrixHom_mulVec`: its values are the
  matrices by which the points of `GLₙ` act on the representation `Rᵐ` given by `φ`.
* `TauCeti.GeneralLinear.matrixHom_id`, `TauCeti.GeneralLinear.matrixHom_comp`: it is functorial in
  `φ`.
* `TauCeti.GeneralLinear.continuous_matrixHom`: it is continuous over a topological ring.
* `TauCeti.GeneralLinear.exists_matrixHom_diagonal_eq`: over a field, it is diagonal on diagonal
  matrices up to a change of basis over the field, with monomials as entries.

## References

* J. S. Milne, *Algebraic Groups* (2017), §4.a and §12.c.
-/

public section

open Matrix Module WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u v w

section CommRing

variable {R : Type u} [CommRing R] {l m n : ℕ}

/-- The homomorphism `GLₙ(A) → GLₘ(A)` on invertible matrices over a commutative `R`-algebra `A`
given by a morphism `φ : O(GLₘ) → O(GLₙ)` of coordinate Hopf algebras over `R`. -/
noncomputable def matrixHom (φ : coordinateHopfAlgebra R m →ₐc[R] coordinateHopfAlgebra R n)
    (A : Type v) [CommRing A] [Algebra R A] : GL (Fin n) A →* GL (Fin m) A :=
  (pointsMulEquiv (R := R) m).toMonoidHom.comp
    ((BialgHom.mapDomain φ).comp (pointsMulEquiv n).symm.toMonoidHom)

variable (φ : coordinateHopfAlgebra R m →ₐc[R] coordinateHopfAlgebra R n)
variable {A : Type v} [CommRing A] [Algebra R A]

/-- `matrixHom φ A` is precomposition of points with `φ`, read on invertible matrices. -/
theorem matrixHom_apply (g : GL (Fin n) A) :
    matrixHom φ A g = pointsMulEquiv m (BialgHom.mapDomain φ ((pointsMulEquiv n).symm g)) :=
  (rfl)

/-- `matrixHom φ A` sends the matrix of a point `x` of `GLₙ` to the matrix of `x ∘ φ`. -/
theorem matrixHom_pointsMulEquiv (x : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    matrixHom φ A (pointsMulEquiv n x) = pointsMulEquiv m (BialgHom.mapDomain φ x) := by
  rw [matrixHom_apply, MulEquiv.symm_apply_apply]

/-- The entries of `matrixHom φ A g` are the values at `g` of the images under `φ` of the coordinate
functions of `GLₘ`. -/
@[simp]
theorem matrixHom_apply_apply (g : GL (Fin n) A) (i j : Fin m) :
    matrixHom φ A g i j = (generalLinearToPoint (R := R) n g).ofConv
      (φ (coordinateHopfAlgebraAlgEquiv R m (coordinateRingMap R m (MvPolynomial.X (i, j))))) := by
  simp [matrixHom_apply]

/-- The homomorphism of the identity is the identity. -/
@[simp]
theorem matrixHom_id : matrixHom (BialgHom.id R (coordinateHopfAlgebra R n)) A = .id _ := by
  ext1 g
  rw [matrixHom_apply, BialgHom.mapDomain_id, MonoidHom.id_apply, MulEquiv.apply_symm_apply,
    MonoidHom.id_apply]

/-- The homomorphism of a composite is the composite of the homomorphisms, in the opposite
order. -/
@[simp]
theorem matrixHom_comp (ψ : coordinateHopfAlgebra R l →ₐc[R] coordinateHopfAlgebra R m) :
    matrixHom (φ.comp ψ) A = (matrixHom ψ A).comp (matrixHom φ A) := by
  ext1 g
  rw [MonoidHom.comp_apply, matrixHom_apply φ, matrixHom_pointsMulEquiv, matrixHom_apply,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- `matrixHom φ A` is natural in the `R`-algebra `A`. -/
theorem map_matrixHom {B : Type*} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (g : GL (Fin n) A) :
    GeneralLinearGroup.map (f : A →+* B) (matrixHom φ A g) =
      matrixHom φ B (GeneralLinearGroup.map (f : A →+* B) g) := by
  obtain ⟨x, rfl⟩ := (pointsMulEquiv (R := R) n).surjective g
  rw [matrixHom_pointsMulEquiv, ← pointsMulEquiv_mapValue, ← pointsMulEquiv_mapValue,
    matrixHom_pointsMulEquiv, BialgHom.mapDomain_mapValue_apply]

/-- `matrixHom φ` is compatible with extension of scalars from `A` to an `A`-algebra `B`. -/
theorem map_algebraMap_matrixHom {B : Type*} [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] (g : GL (Fin n) A) :
    GeneralLinearGroup.map (algebraMap A B) (matrixHom φ A g) =
      matrixHom φ B (GeneralLinearGroup.map (algebraMap A B) g) := by
  rw [← IsScalarTower.coe_toAlgHom R A B, map_matrixHom]

/-- The action of `GLₙ(A)` on `Aᵐ` through `matrixHom φ A` is natural in the `R`-algebra `A`. -/
theorem comp_matrixHom_mulVec {B : Type*} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (g : GL (Fin n) A) (v : Fin m → A) :
    f ∘ ((matrixHom φ A g : Matrix (Fin m) (Fin m) A) *ᵥ v) =
      (matrixHom φ B (GeneralLinearGroup.map (f : A →+* B) g) : Matrix (Fin m) (Fin m) B) *ᵥ
        (f ∘ v) := by
  rw [← map_matrixHom]
  exact funext ((f : A →+* B).map_mulVec _ v)

/-- Let `g` in `GLₙ(A)` carry a vector `v` over `R` to a vector `w` over `R`, for the action on `Aᵐ`
through `matrixHom φ A`. Then the image of `g` under a homomorphism `A → B` of `R`-algebras carries
`v` to `w` as well. -/
theorem matrixHom_map_mulVec_algebraMap_comp_eq {B : Type*} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) {g : GL (Fin n) A} {v w : Fin m → R}
    (h : (matrixHom φ A g : Matrix (Fin m) (Fin m) A) *ᵥ (algebraMap R A ∘ v) =
      algebraMap R A ∘ w) :
    (matrixHom φ B (GeneralLinearGroup.map (f : A →+* B) g) : Matrix (Fin m) (Fin m) B) *ᵥ
      (algebraMap R B ∘ v) = algebraMap R B ∘ w := by
  have hf (u : Fin m → R) : f ∘ algebraMap R A ∘ u = algebraMap R B ∘ u :=
    funext fun i ↦ f.commutes (u i)
  rw [← hf, ← hf, ← comp_matrixHom_mulVec, h]

/-- Let `GLₙ(A)` act on `Aᵐ` through `matrixHom φ A`, and let the subgroup `S` be the stabilizer of a
vector `v`. Then the conjugate `a S a⁻¹` is the stabilizer of the translate of `v` by `a`. -/
theorem mem_map_conj_iff_matrixHom_mulVec_eq {S : Subgroup (GL (Fin n) A)} {v : Fin m → A}
    (hS : ∀ g, g ∈ S ↔ (matrixHom φ A g : Matrix (Fin m) (Fin m) A) *ᵥ v = v)
    (a g : GL (Fin n) A) :
    g ∈ S.map (MulAut.conj a).toMonoidHom ↔
      (matrixHom φ A g : Matrix (Fin m) (Fin m) A) *ᵥ
          (matrixHom φ A a : Matrix (Fin m) (Fin m) A) *ᵥ v =
        (matrixHom φ A a : Matrix (Fin m) (Fin m) A) *ᵥ v := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, hS]
  simp only [map_mul, map_inv, Units.val_mul, ← mulVec_mulVec]
  exact ⟨fun h ↦ by rw [← GeneralLinearGroup.mulVec_inv_mulVec (matrixHom φ A a) (_ *ᵥ _), h],
    fun h ↦ by rw [h, GeneralLinearGroup.inv_mulVec_mulVec]⟩

/-- **Base change does not change `matrixHom`.** Let `S` be a commutative `R`-algebra. The base
change of `φ` to `S`, read as a morphism of the coordinate Hopf algebras over `S`, induces the same
homomorphism `GLₙ(A) → GLₘ(A)` as `φ` for every commutative `S`-algebra `A`. -/
theorem matrixHom_baseChange (S : Type w) [CommRing S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] :
    matrixHom (((coordinateHopfAlgebraBaseChangeBialgEquiv R S n).toBialgHom.comp
      (Bialgebra.TensorProduct.map (.id S S) φ)).comp
        (coordinateHopfAlgebraBaseChangeBialgEquiv R S m).symm.toBialgHom) A = matrixHom φ A := by
  ext g i j
  have hX := coordinateHopfAlgebraBaseChangeBialgEquiv_symm_coordinateRingMap R S m
    (MvPolynomial.X (i, j))
  rw [MvPolynomial.map_X] at hX
  rw [matrixHom_apply_apply, matrixHom_apply_apply]
  simpa [hX] using generalLinearToPoint_coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul (K := S)
    n g (φ (coordinateHopfAlgebraAlgEquiv R m (coordinateRingMap R m (MvPolynomial.X (i, j)))))

/-- **The action on a representation, on matrices.** Let `Rᵐ` be the representation of `GLₙ` given
by `φ`. In the coordinates `A ⊗[R] Rᵐ ≃ Aᵐ` the point of `GLₙ` named by `g` acts by the matrix
`matrixHom φ A g`. -/
theorem piScalarRight_endOfPoint_eq_matrixHom_mulVec (g : GL (Fin n) A)
    (x : A ⊗[R] (Fin m → R)) :
    letI := corestrictStandardComodule R m φ
    TensorProduct.piScalarRight R A A (Fin m)
        (Comodule.endOfPoint (Fin m → R) (generalLinearToPoint (R := R) n g).ofConv x) =
      (matrixHom φ A g : Matrix (Fin m) (Fin m) A) *ᵥ
        TensorProduct.piScalarRight R A A (Fin m) x := by
  rw [piScalarRight_endOfPoint_corestrictStandardComodule, matrixHom_apply,
    pointsMulEquiv_symm_apply, BialgHom.mapDomain_apply, pointsMulEquiv_apply]

open PointTopology in
/-- Over a topological ring `matrixHom φ A` is continuous. -/
@[continuity, fun_prop]
theorem continuous_matrixHom [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (matrixHom φ A) :=
  ((map_continuous (pointsContinuousMulEquiv m)).comp <|
    (BialgHom.continuous_mapDomain φ).comp (map_continuous (pointsContinuousMulEquiv n).symm)).congr
      fun g ↦ by
        rw [Function.comp_apply, Function.comp_apply, pointsContinuousMulEquiv_apply,
          pointsContinuousMulEquiv_symm_apply, matrixHom_apply]

end CommRing

section Field

variable {k : Type u} [Field k] {m n : ℕ}

/-- **The diagonal torus acts through characters.** Let `φ : O(GLₘ) → O(GLₙ)` be a morphism of
coordinate Hopf algebras over a field `k`. There are `p` in `GLₘ(k)` and integers `d i j` such that,
over every commutative `k`-algebra `A`, the homomorphism `GLₙ(A) → GLₘ(A)` of `φ` sends the diagonal
matrix with entries `t j` to `p * diag (∏ j, t j ^ d i j) * p⁻¹`. -/
theorem exists_matrixHom_diagonal_eq
    (φ : coordinateHopfAlgebra k m →ₐc[k] coordinateHopfAlgebra k n) :
    ∃ (p : GL (Fin m) k) (d : Fin m → Fin n → ℤ),
      ∀ (A : Type v) [CommRing A] [Algebra k A] (t : Fin n → Aˣ),
        matrixHom φ A (GeneralLinearGroup.diagonal t) =
          GeneralLinearGroup.map (algebraMap k A) p *
            GeneralLinearGroup.diagonal (fun i ↦ ∏ j, t j ^ d i j) *
              (GeneralLinearGroup.map (algebraMap k A) p)⁻¹ := by
  let _ := corestrictStandardComodule k m φ
  obtain ⟨κ, _, b', wt, hb'⟩ := DiagonalizableGroup.exists_basis_mem_weightSpace (Fin m → k)
    (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
  let e : κ ≃ Fin m := b'.indexEquiv (Pi.basisFun k (Fin m))
  let b := b'.reindex e
  let _ := (Pi.basisFun k (Fin m)).invertibleToMatrix b
  refine ⟨unitOfInvertible ((Pi.basisFun k (Fin m)).toMatrix b),
    fun i j ↦ Multiplicative.toAdd (wt (e.symm i)) (ULift.up j), fun A _ _ t ↦ ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  ext i j
  -- The `j`-th column says that `diag t` multiplies the weight vector `b j` by its character.
  have h := piScalarRight_endOfPoint_eq_matrixHom_mulVec φ (GeneralLinearGroup.diagonal t)
    (1 ⊗ₜ[k] b j)
  rw [← pointsMulEquiv_symm_apply, ← diagonalPoint_def,
    endOfPoint_diagonalPoint_tmul_of_mem_weightSpace (by simpa [b] using hb' (e.symm j))] at h
  have hcol (x : A) : TensorProduct.piScalarRight k A A (Fin m) (x ⊗ₜ[k] b j) = fun l ↦
      (GeneralLinearGroup.map (algebraMap k A)
        (unitOfInvertible ((Pi.basisFun k (Fin m)).toMatrix b)) : Matrix _ _ A) l j * x := by
    ext l
    simp [Module.Basis.toMatrix_apply, Algebra.smul_def]
  rw [hcol, hcol, one_mul] at h
  simp only [mul_one] at h
  rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, mul_diagonal,
    Matrix.mul_apply, ← mulVec_apply_eq_sum]
  exact (congrFun h i).symm

end Field

end TauCeti.GeneralLinear
