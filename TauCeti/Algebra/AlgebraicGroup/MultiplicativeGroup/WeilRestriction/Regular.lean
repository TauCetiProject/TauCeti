/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Representation.WeilRestriction
public import TauCeti.Algebra.Coalgebra.Comodule.End
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction

/-!
# The regular representation of `Res_{B/A} 𝔾ₘ`

Let `B` be a commutative `A`-algebra that is finitely generated and projective as an `A`-module.
The group `Res_{B/A} 𝔾ₘ` acts on the `A`-module `B` by multiplication: its points over a commutative
`A`-algebra `R` are the units of `B ⊗[A] R`, and these act on `R ⊗[A] B ≃ B ⊗[A] R` by
multiplication. As a comodule, this representation is the Weil restriction
(`TauCeti.Algebra.WeilRestriction.comodule`) of the character of `𝔾ₘ` over `B` on `B`, with coaction
`x ↦ x ⊗ T`.

Let `B` be free over `A` with a basis of `n` elements. Then the representation is a homomorphism
`Res_{B/A} 𝔾ₘ → GL_n`. Its composite with the determinant is the norm: the matrix of the point with
unit `u` has determinant `N(u)`.

For `ℂ / ℝ` this is the tautological representation of the Deligne torus.

## Main definitions

* `TauCeti.Algebra.WeilRestriction.multiplicativeGroupComodule`: the comodule structure on `B`.

## Main results

* `TauCeti.Algebra.WeilRestriction.isIndecomposableModule_multiplicativeGroupComodule`: if `0` and
  `1` are the only idempotents of `B` and `B` is nonzero, then the regular representation is
  indecomposable as a module over its endomorphism ring.
* `TauCeti.Algebra.WeilRestriction.comm_endOfPoint_multiplicativeGroupComodule`: points act by
  multiplication by their units.
* `TauCeti.Algebra.WeilRestriction.det_pointsMulEquiv_multiplicativeGroupComodule`: the
  determinant of the matrix of a point is the norm of its unit.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

open WithConv
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.Algebra.WeilRestriction

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
  [Module.Projective A B]

/-- **The regular representation of `Res_{B/A} 𝔾ₘ`**: the `A`-module `B`, on which a unit of
`B ⊗[A] R` acts by multiplication. It is the Weil restriction of the comodule `B` over `B[T;T⁻¹]`
with coaction `x ↦ x ⊗ T`. -/
@[implicit_reducible]
noncomputable def multiplicativeGroupComodule :
    Comodule A (WeilRestriction A B B[T;T⁻¹]) B :=
  letI := Comodule.groupLike (R := B) (C := B[T;T⁻¹]) (M := B) (MultiplicativeGroup.groupLikeT B)
  comodule A B B[T;T⁻¹] B

/-- The regular representation of `Res_{B/A} 𝔾ₘ` is the Weil restriction of the comodule `B` over
`B[T;T⁻¹]` with coaction `x ↦ x ⊗ T`. -/
theorem multiplicativeGroupComodule_def :
    multiplicativeGroupComodule A B =
      letI := Comodule.groupLike (R := B) (C := B[T;T⁻¹]) (M := B)
        (MultiplicativeGroup.groupLikeT B)
      comodule A B B[T;T⁻¹] B :=
  (rfl)

variable {A B}

/-- The coaction of the regular representation is `x ↦ x ⊗ u` for the universal point `u`, read in
`B ⊗[A] Res_{B/A} 𝔾ₘ` through `B ⊗[B] (B ⊗[A] Res_{B/A} 𝔾ₘ) ≃ B ⊗[A] Res_{B/A} 𝔾ₘ`. -/
theorem multiplicativeGroupComodule_coact_apply (x : B) :
    (multiplicativeGroupComodule A B).coact x =
      TensorProduct.AlgebraTensorModule.cancelBaseChange A B B B (WeilRestriction A B B[T;T⁻¹])
        (x ⊗ₜ[B] (multiplicativeGroupPoints A B _
          (toConv (AlgHom.id A (WeilRestriction A B B[T;T⁻¹]))) :
            B ⊗[A] WeilRestriction A B B[T;T⁻¹])) := by
  let _ := Comodule.groupLike (R := B) (C := B[T;T⁻¹]) (M := B) (MultiplicativeGroup.groupLikeT B)
  rw [multiplicativeGroupComodule, comodule_coact_apply, Comodule.groupLike_coact_apply]
  simp [MultiplicativeGroup.groupLikeT_val, homEquiv_apply]

variable (A) in
/-- **Multiplication by an element of `B` is an endomorphism of the regular representation.** -/
noncomputable def multiplicativeGroupMulLeft (x : B) :
    letI := multiplicativeGroupComodule A B
    Comodule.Hom A (WeilRestriction A B B[T;T⁻¹]) B B :=
  letI := Comodule.groupLike (R := B) (C := B[T;T⁻¹]) (M := B) (MultiplicativeGroup.groupLikeT B)
  lsmulHom A B[T;T⁻¹] B x

variable (A) in
/-- The linear map underlying `multiplicativeGroupMulLeft A x` is multiplication by `x`. -/
@[simp]
theorem multiplicativeGroupMulLeft_toLinearMap (x : B) :
    letI := multiplicativeGroupComodule A B
    (multiplicativeGroupMulLeft A x).toLinearMap = LinearMap.mulLeft A x :=
  letI := Comodule.groupLike (R := B) (C := B[T;T⁻¹]) (M := B) (MultiplicativeGroup.groupLikeT B)
  (lsmulHom_toLinearMap A B[T;T⁻¹] B x).trans (LinearMap.ext fun y ↦ by simp)

/-- The endomorphism `multiplicativeGroupMulLeft A x` sends `y` to `x * y`. -/
@[simp]
theorem multiplicativeGroupMulLeft_apply (x y : B) :
    letI := multiplicativeGroupComodule A B
    multiplicativeGroupMulLeft A x y = x * y :=
  letI := Comodule.groupLike (R := B) (C := B[T;T⁻¹]) (M := B) (MultiplicativeGroup.groupLikeT B)
  lsmulHom_apply A B[T;T⁻¹] B x y

/-- **The regular representation of `Res_{B/A} 𝔾ₘ` is indecomposable as a module over its
endomorphism ring** if `B` is indecomposable as a module over itself, that is, if `B` is nonzero and
`0` and `1` are its only idempotents. -/
theorem isIndecomposableModule_multiplicativeGroupComodule (hB : IsIndecomposableModule B B) :
    letI := multiplicativeGroupComodule A B
    IsIndecomposableModule (Comodule.Hom A (WeilRestriction A B B[T;T⁻¹]) B B) B := by
  let _ := multiplicativeGroupComodule A B
  have := hB.nontrivial
  -- A submodule which is stable under all endomorphisms is an ideal.
  let I (N : Submodule (Comodule.Hom A (WeilRestriction A B B[T;T⁻¹]) B B) B) : Ideal B :=
    { N with smul_mem' x y hy := by simpa using N.smul_mem (multiplicativeGroupMulLeft A x) hy }
  have hI (N) : (I N).restrictScalars A = N.restrictScalars A := Submodule.ext fun _ ↦ .rfl
  have hbot (N) (hN : I N = ⊥) : N = ⊥ := by
    rw [← Submodule.restrictScalars_eq_bot_iff A, ← hI, hN, Submodule.restrictScalars_bot]
  refine isIndecomposableModule_of_forall_isCompl fun N P hNP ↦ ?_
  refine (hB.eq_bot_or_eq_bot ((Submodule.isCompl_restrictScalars_iff A).1 ?_)).imp
    (hbot N) (hbot P)
  rwa [hI, hI, Submodule.isCompl_restrictScalars_iff]

variable {R : Type*} [CommRing R] [Algebra A R]

/-- **A point of `Res_{B/A} 𝔾ₘ` acts on the regular representation by multiplication**: a point `g`
with values in `R` acts on `R ⊗[A] B ≃ B ⊗[A] R` by multiplication by its unit. -/
theorem comm_endOfPoint_multiplicativeGroupComodule
    (g : WithConv (WeilRestriction A B B[T;T⁻¹] →ₐ[A] R)) (y : R ⊗[A] B) :
    letI := multiplicativeGroupComodule A B
    Algebra.TensorProduct.comm A R B (Comodule.endOfPoint B g.ofConv y) =
      multiplicativeGroupPoints A B R g * Algebra.TensorProduct.comm A R B y := by
  let _ := Comodule.groupLike (R := B) (C := B[T;T⁻¹]) (M := B) (MultiplicativeGroup.groupLikeT B)
  -- In `B ⊗[A] R ≃ (B ⊗[A] R) ⊗[B] B`, the point `g` acts on the character `x ↦ x ⊗ T` of `𝔾ₘ`.
  have key (z : (B ⊗[A] R) ⊗[B] B) :
      Algebra.TensorProduct.comm A R B (TensorProduct.cancelBaseChangeLeft A B R B z) =
        TensorProduct.AlgebraTensorModule.rid B (B ⊗[A] R) (B ⊗[A] R) z := by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul w x =>
      induction w using TensorProduct.inductionOn with
      | add w w' hw hw' => simp only [TensorProduct.add_tmul, map_add, hw, hw']
      | tmul c r => simp [TensorProduct.smul_tmul', mul_comm]
  obtain ⟨z, rfl⟩ := (TensorProduct.cancelBaseChangeLeft A B R B).surjective y
  rw [multiplicativeGroupComodule_def, ← cancelBaseChangeLeft_endOfPoint, key, key,
    Comodule.endOfPoint_groupLike, LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul,
    multiplicativeGroupPoints_apply, MultiplicativeGroup.groupLikeT_val]

/-- The endomorphism of `R ⊗[A] B` by which a point `g` of `Res_{B/A} 𝔾ₘ` acts is multiplication by
the unit of `g`. -/
theorem endOfPoint_multiplicativeGroupComodule
    (g : WithConv (WeilRestriction A B B[T;T⁻¹] →ₐ[A] R)) :
    letI := multiplicativeGroupComodule A B
    Comodule.endOfPoint B g.ofConv = Algebra.lmul R (R ⊗[A] B)
      ((Algebra.TensorProduct.comm A R B).symm (multiplicativeGroupPoints A B R g)) := by
  let _ := multiplicativeGroupComodule A B
  refine LinearMap.ext fun y ↦ (Algebra.TensorProduct.comm A R B).injective ?_
  rw [comm_endOfPoint_multiplicativeGroupComodule, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
    map_mul, AlgEquiv.apply_symm_apply]

/-- **The determinant of the regular representation is the norm.** Let `b` be a basis of `B` over
`A` with `n` elements. The point `g` of `Res_{B/A} 𝔾ₘ` with values in `R` acts on the regular
representation by an invertible `n × n` matrix. Its determinant is the norm over `R` of the unit
attached to `g`, regarded as an element of `R ⊗[A] B`. -/
theorem det_pointsMulEquiv_multiplicativeGroupComodule {n : ℕ} (b : Module.Basis (Fin n) A B)
    (g : WithConv (WeilRestriction A B B[T;T⁻¹] →ₐ[A] R)) :
    letI := multiplicativeGroupComodule A B
    (GeneralLinear.pointsMulEquiv n (BialgHom.mapDomain (Comodule.coordinateBialgHom b) g) :
      Matrix (Fin n) (Fin n) R).det = Algebra.norm R
        ((Algebra.TensorProduct.comm A R B).symm (multiplicativeGroupPoints A B R g)) := by
  let _ := multiplicativeGroupComodule A B
  rw [BialgHom.mapDomain_apply, AlgHom.pointsMulEquiv_comp_coordinateBialgHom,
    ← Comodule.toMatrix_endOfPoint, LinearMap.det_toMatrix,
    endOfPoint_multiplicativeGroupComodule, Algebra.norm_apply]

end TauCeti.Algebra.WeilRestriction
