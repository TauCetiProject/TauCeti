/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Scalar

/-!
# Scalar-equivariant natural transformations of linear point functors

The functor `S ↦ (M →ₗ[R] S)` on commutative `R`-algebras is the functor of points of
`Spec (Sym_R M)`. A natural transformation from the points of `M` to the points of `N`
that commutes with multiplication by elements of every test algebra comes from a unique
linear map `N →ₗ[R] M`. Thus scalar equivariance already forces additivity. There is no
reducedness or characteristic assumption on the base ring, and no freeness or finiteness
assumption on the modules.

It suffices to check one equality. Extend the universal point `ι : M → Sym_R M` to the
point `p = C ∘ ι` with values in `(Sym_R M)[X]`. The condition `PreservesUniversalSMul` asks
that the transformation send `X • p` to `X` times the image of `p` (`preservesUniversalSMul_iff`).
By naturality this puts its value at `ι` in degree one. The criterion
`SymmetricAlgebra.existsUnique_map_eq_iff` then recovers the unique linear map. Thus this single
identity characterizes full scalar equivariance (`preservesUniversalSMul_iff_linearPoints_smul`).

Testing only scalars in `R` can fail. For example, over `𝔽_p` the Frobenius `x ↦ x^p` on points
of the affine line commutes with all base scalars but fails to commute with multiplication
by `X` in `𝔽_p[X]`.

## References

* The Stacks Project, Tag 01M1 (vector bundles).
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §1.7.
-/

public section

open CategoryTheory
open SymmetricAlgebra (ι ι_injective lift lift_comp_ι lift_ι_apply scalarCoaction
  scalarCoaction_ι scalarCoaction_apply)

namespace TauCeti.SymmetricAlgebra

universe u v

/-! ## Linear points and precomposition -/

variable (R : Type u) [CommRing R]
variable (M : Type v) [AddCommMonoid M] [Module R M]

/-- The functor of points of the affine linear spectrum of `M`: its points over a commutative
`R`-algebra `S` are the `R`-linear maps `M → S`. -/
-- An abbreviation so that scalar actions on components use the usual linear-map instances.
abbrev linearPoints : CommAlgCat.{max u v} R ⥤ Type (max u v) where
  obj S := M →ₗ[R] S
  map h := TypeCat.ofHom fun g ↦ h.hom.toLinearMap.comp g
  map_id _ := ConcreteCategory.ext_apply fun g ↦ LinearMap.id_comp g
  map_comp h k :=
    ConcreteCategory.ext_apply fun g ↦ LinearMap.comp_assoc g h.hom.toLinearMap k.hom.toLinearMap

/-- The points of a linear spectrum over `S` are linear functionals with values in `S`. -/
@[simp]
theorem linearPoints_obj (S : CommAlgCat.{max u v} R) :
    (linearPoints R M).obj S = (M →ₗ[R] S) := (rfl)

/-- A test-algebra morphism postcomposes the corresponding linear functionals. -/
@[simp]
theorem linearPoints_map_apply {S T : CommAlgCat.{max u v} R} (h : S ⟶ T)
    (g : M →ₗ[R] S) :
    (linearPoints R M).map h g = h.hom.toLinearMap.comp g := (rfl)

variable {M} {N : Type v} [AddCommMonoid N] [Module R N]

/-- A linear map induces a transformation of linear point functors by precomposition. -/
def linearPointsMap (f : N →ₗ[R] M) : linearPoints R M ⟶ linearPoints R N where
  app _ := TypeCat.ofHom fun g ↦ g.comp f
  naturality _ _ h :=
    ConcreteCategory.ext_apply fun g ↦ LinearMap.comp_assoc f g h.hom.toLinearMap

/-- The transformation induced by `f` precomposes every test-algebra-valued functional with `f`. -/
@[simp]
theorem linearPointsMap_app_apply (f : N →ₗ[R] M)
    (S : CommAlgCat.{max u v} R) (g : M →ₗ[R] S) :
    (linearPointsMap R f).app S g = g.comp f := (rfl)

/-- Precomposition with the identity is the identity transformation. -/
@[simp]
theorem linearPointsMap_id : linearPointsMap R (LinearMap.id : M →ₗ[R] M) = 𝟙 _ :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.ext_apply fun g ↦ LinearMap.comp_id g)

/-- Precomposition reverses composition of linear maps. -/
@[simp]
theorem linearPointsMap_comp {P : Type v} [AddCommMonoid P] [Module R P]
    (f : N →ₗ[R] M) (g : P →ₗ[R] N) :
    linearPointsMap R (f.comp g) = linearPointsMap R f ≫ linearPointsMap R g :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.ext_apply fun h ↦
    (LinearMap.comp_assoc g f h).symm)

/-- Precomposition commutes with scalars in every test algebra. -/
@[simp]
theorem linearPointsMap_app_smul (f : N →ₗ[R] M)
    (S : CommAlgCat.{max u v} R) (c : S) (g : M →ₗ[R] S) :
    (linearPointsMap R f).app S (c • g) = c • (linearPointsMap R f).app S g :=
  LinearMap.smul_comp c g f

/-! ## Evaluation at the universal point -/

variable (τ : linearPoints R M ⟶ linearPoints R N)

/-- The value of a transformation at the universal point `M → Sym_R M`. -/
def linearPointsUniversalValue : N →ₗ[R] SymmetricAlgebra R M :=
  τ.app (.of R (SymmetricAlgebra R M)) (ι R M)

/-- The universal value is evaluation at the canonical map into the symmetric algebra. -/
@[simp]
theorem linearPointsUniversalValue_eq :
    linearPointsUniversalValue R τ =
      τ.app (.of R (SymmetricAlgebra R M)) (ι R M) := (rfl)

/-- Naturality at an algebra homomorphism out of the symmetric algebra expresses the
transformation on the images of the generators in terms of its universal value. -/
theorem linearPoints_app_comp_ι (S : CommAlgCat.{max u v} R)
    (φ : SymmetricAlgebra R M →ₐ[R] S) :
    τ.app S (φ.toLinearMap.comp (ι R M)) =
      φ.toLinearMap.comp (linearPointsUniversalValue R τ) :=
  τ.naturality_apply (CommAlgCat.ofHom φ) (ι R M)

/-- Every component is obtained by postcomposing the universal value with the lift of its
argument. -/
theorem linearPoints_app_eq_lift_comp_universalValue (S : CommAlgCat.{max u v} R)
    (g : M →ₗ[R] S) :
    τ.app S g = (lift g).toLinearMap.comp (linearPointsUniversalValue R τ) := by
  simpa only [AlgHom.toLinearMap_eq_coe, lift_comp_ι] using linearPoints_app_comp_ι R τ S (lift g)

/-- A transformation of linear point functors is determined by its universal value. -/
theorem linearPointsUniversalValue_injective :
    Function.Injective (linearPointsUniversalValue R (M := M) (N := N)) := by
  intro σ ρ h
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.ext_apply fun g ↦ ?_)
  rw [linearPoints_app_eq_lift_comp_universalValue, h,
    ← linearPoints_app_eq_lift_comp_universalValue]

/-- A linear map is determined by its transformation on linear point functors. -/
theorem linearPointsMap_injective :
    Function.Injective (linearPointsMap R : (N →ₗ[R] M) → _) := by
  intro f g h
  apply (LinearMap.cancel_left (ι_injective R M)).mp
  simpa only [linearPointsUniversalValue_eq, linearPointsMap_app_apply R f,
    linearPointsMap_app_apply R g] using congrArg (linearPointsUniversalValue R) h

/-! ## Recognition by scalar equivariance -/

section ScalarEquivariance

open Polynomial

/-- The transformation `τ` commutes with multiplication by `X` at the constant extension
of the universal point to `(Sym_R M)[X]`. -/
def PreservesUniversalSMul : Prop :=
  let A := SymmetricAlgebra R M
  let S := CommAlgCat.of R A[X]
  let i : A →ₐ[R] A[X] := CAlgHom
  let p := i.toLinearMap.comp (ι R M)
  τ.app S ((X : A[X]) • p) = (X : A[X]) • (τ.app S p : N →ₗ[R] A[X])

/-- The universal scalar test is the equality at the point `C ∘ ι` over `(Sym_R M)[X]`. -/
theorem preservesUniversalSMul_iff :
    PreservesUniversalSMul R τ ↔
      τ.app (.of R (SymmetricAlgebra R M)[X])
          ((X : (SymmetricAlgebra R M)[X]) • CAlgHom.toLinearMap.comp (ι R M)) =
        (X : (SymmetricAlgebra R M)[X]) •
          τ.app (.of R (SymmetricAlgebra R M)[X]) (CAlgHom.toLinearMap.comp (ι R M)) :=
  Iff.rfl

variable (hτ : PreservesUniversalSMul R τ)

include hτ

private theorem linearPointsUniversalValue_mem_homogeneousSubmodule (n : N) :
    linearPointsUniversalValue R τ n ∈ homogeneousSubmodule R M 1 := by
  let A := SymmetricAlgebra R M
  let i : A →ₐ[R] A[X] := CAlgHom
  -- The scalar coaction sends the universal point to X times its constant extension.
  have hi : (scalarCoaction R M).toLinearMap.comp (ι R M) =
      (X : A[X]) • i.toLinearMap.comp (ι R M) := by
    ext m : 1
    simp only [i, LinearMap.comp_apply, AlgHom.toLinearMap_apply, scalarCoaction_ι,
      LinearMap.smul_apply, CAlgHom_apply, smul_eq_mul]
    rw [mul_comm, C_mul_X_eq_monomial]
  have hs := linearPoints_app_comp_ι R τ (.of R A[X]) (scalarCoaction R M)
  rw [hi, (preservesUniversalSMul_iff R τ).mp hτ, linearPoints_app_comp_ι] at hs
  apply GradedAlgebra.toPolynomial_eq_monomial_iff.mp
  rw [← scalarCoaction_apply, ← C_mul_X_eq_monomial, mul_comm]
  simpa only [i, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply,
    CAlgHom_apply, smul_eq_mul] using LinearMap.congr_fun hs.symm n

/-- Commuting with multiplication by `X` at the constant extension of the universal point
suffices for a transformation to be precomposition with a unique linear map. -/
theorem existsUnique_linearMap_of_preservesUniversalSMul :
    ∃! f : N →ₗ[R] M, τ = linearPointsMap R f := by
  have h := (SymmetricAlgebra.existsUnique_map_eq_iff R
    (lift (linearPointsUniversalValue R τ))).mpr (by
      intro n
      rw [lift_ι_apply]
      exact linearPointsUniversalValue_mem_homogeneousSubmodule R τ hτ n)
  refine (existsUnique_congr ?_).mp h
  intro f
  rw [eq_comm, ← SymmetricAlgebra.map_unique, ← (linearPointsUniversalValue_injective R).eq_iff]
  simp only [lift_ι_apply, linearPointsUniversalValue_eq, linearPointsMap_app_apply R f,
    LinearMap.ext_iff, LinearMap.comp_apply]

/-- The single scalar identity at the universal point forces additivity on every test algebra. -/
theorem linearPoints_add_of_preservesUniversalSMul
    (S : CommAlgCat.{max u v} R) (p q : M →ₗ[R] S) :
    τ.app S (p + q) = τ.app S p + τ.app S q := by
  obtain ⟨f, rfl⟩ := (existsUnique_linearMap_of_preservesUniversalSMul R τ hτ).exists
  simp only [linearPointsMap_app_apply R f, LinearMap.add_comp]

end ScalarEquivariance

/-- Commuting with `X` at the constant extension of the universal point is equivalent to
commuting with every scalar at every point over every test algebra. -/
theorem preservesUniversalSMul_iff_linearPoints_smul :
    PreservesUniversalSMul R τ ↔
      ∀ (S : CommAlgCat.{max u v} R) (c : S) (g : M →ₗ[R] S),
        τ.app S (c • g) = c • (τ.app S g : N →ₗ[R] S) := by
  constructor
  · intro h
    obtain ⟨f, rfl⟩ := (existsUnique_linearMap_of_preservesUniversalSMul R τ h).exists
    exact linearPointsMap_app_smul R f
  · intro h
    exact (preservesUniversalSMul_iff R τ).mpr (h _ _ _)

/-- A transformation of linear point functors commutes with every test-algebra scalar exactly
when it is induced by a linear map. -/
theorem linearPoints_smul_iff_exists_linearMap :
    (∀ (S : CommAlgCat.{max u v} R) (c : S) (g : M →ₗ[R] S),
      τ.app S (c • g) = c • (τ.app S g : N →ₗ[R] S)) ↔
      ∃ f : N →ₗ[R] M, τ = linearPointsMap R f := by
  constructor
  · intro hτ
    exact (existsUnique_linearMap_of_preservesUniversalSMul R τ
      ((preservesUniversalSMul_iff_linearPoints_smul R τ).mpr hτ)).exists
  · rintro ⟨f, rfl⟩ S c g
    exact linearPointsMap_app_smul R f S c g

end TauCeti.SymmetricAlgebra
