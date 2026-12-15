/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.Cross.Product
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic

import TauCeti.Algebra.Ring.Basic

/-!
# The middle cup pairing of a product of two spheres

The pullbacks of the normalized top class of `Sⁿ` along the first and second projections
form a basis of `Hⁿ(Sⁿ × Sⁿ; k)` for `n > 0`, over any commutative ring. Their squares
vanish, and their ordered cup product evaluates on a cross product `u × v` to the product
`⟨θ, u⟩ ⟨θ, v⟩` of the values of the dual `θ` of the native homology generator
(`TauCeti.singularCupPairing_sphereSelfProd_basis_zero_one_singularHomologyCross`), so to one
on the cross product of the native homology generators. The reverse order contributes the sign
`(-1)^(n*n)`. On the image `g_* x` of a class under a map `g` to the product, each factor class
evaluates as `θ` does on the image of `x` under the corresponding component of `g`
(`TauCeti.singularKronecker_sphereSelfProdBasis_zero_map`,
`TauCeti.singularKronecker_sphereSelfProdBasis_one_map`).

In even dimension the matrix is the hyperbolic plane. In particular this computes the
integral cup pairing of `S² × S²`, with the factor classes and their signs retained.
The homology class used here is explicitly the cross product of the standard generators;
no identification with a manifold orientation class is part of this file.

In even dimension the cup squares of the factor classes vanish and the square of a class with
coordinates `(x₀, x₁)` is `2 x₀ x₁` times the top class. By naturality of the cup product, the
pullback along a continuous self-map preserves these squares, so over a ring without zero divisors
in which `2 ≠ 0` a self-map whose pullback fixes the diagonal class `c (a₀ + a₁)`, `c ≠ 0`, acts
as the identity or as the factor swap
(`TauCeti.singularCohomologyMap_smul_add_sphereSelfProdBasis_eq_iff`). On `S² × S²` this is the
constraint on the action of the symplectomorphisms of an equal-area split symplectic form, whose
class is a nonzero multiple of `a₀ + a₁` in real cohomology.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.2, the cup product and the cohomology of
  products of spheres.
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347, §2.4 (the symplectomorphism group of `S² × S²`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

universe w

namespace TauCeti

variable (k : Type w) [CommRing k]

/-- The middle cohomology basis of `Sᵈ⁺¹ × Sᵈ⁺¹`, ordered by the first and second factor.
The sphere classes evaluate to one on the native standard homology generators. -/
def singularCohomologySphereSelfProdBasis (d : ℕ) :
    Module.Basis (Fin 2) k
      ((TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)).singularCohomology
        (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (d + 1)) :=
  (Module.Basis.finTwoProd k).map
    (((LinearEquiv.prodComm k k k).trans
      ((singularCohomologyTopCatSphereEquiv k (𝟙_ (ModuleCat.{w} k)) d).symm.prodCongr
        (singularCohomologyZeroEvalEquiv (k := k) (sphereBasePoint d)).symm)).trans
      (TopCat.singularCohomologySphereProdEquiv (TopCat.sphere.{w} (d + 1)) d 0 (d + 1)
        (by omega)))

/-- The first basis class is pulled back along the first projection. -/
@[simp]
lemma singularCohomologySphereSelfProdBasis_zero (d : ℕ) :
    singularCohomologySphereSelfProdBasis k d 0 =
      TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst _ _) (d + 1)
        (singularCohomologyTopCatSphereGenerator k d) := by
  simp only [singularCohomologySphereSelfProdBasis, Module.Basis.map_apply,
    Module.Basis.finTwoProd_zero, LinearEquiv.trans_apply, LinearEquiv.prodComm_apply,
    LinearEquiv.prodCongr_apply]
  rw [TopCat.singularCohomologySphereProdEquiv_apply]
  simp [singularCohomologyTopCatSphereEquiv_symm_eq_smul]

/-- The second basis class is pulled back along the second projection. -/
@[simp]
lemma singularCohomologySphereSelfProdBasis_one (d : ℕ) :
    singularCohomologySphereSelfProdBasis k d 1 =
      TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ _) (d + 1)
        (singularCohomologyTopCatSphereGenerator k d) := by
  simp only [singularCohomologySphereSelfProdBasis, Module.Basis.map_apply,
    Module.Basis.finTwoProd_one, LinearEquiv.trans_apply, LinearEquiv.prodComm_apply,
    LinearEquiv.prodCongr_apply]
  rw [TopCat.singularCohomologySphereProdEquiv_apply]
  simp [singularCohomologyTopCatSphereEquiv_symm_eq_smul]

/-- The first factor class evaluates on the image `g_* x` of a class under a map `g` to the product
as the dual `θ` of the standard generator evaluates on the image of `x` under the first component
`g ≫ pr₁` of `g`. -/
lemma singularKronecker_sphereSelfProdBasis_zero_map (d : ℕ) {P : TopCat.{w}}
    (g : P ⟶ TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1))
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) (d + 1)).obj (𝟙_ (ModuleCat.{w} k))).obj P) :
    (TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)).singularKronecker k (d + 1)
        (singularCohomologySphereSelfProdBasis k d 0)
        ((((singularHomologyFunctor (ModuleCat.{w} k) (d + 1)).obj (𝟙_ (ModuleCat.{w} k))).map
          g) x) =
      (TopCat.sphere.{w} (d + 1)).singularKronecker k (d + 1)
        (singularCohomologyTopCatSphereGenerator k d)
        ((((singularHomologyFunctor (ModuleCat.{w} k) (d + 1)).obj (𝟙_ (ModuleCat.{w} k))).map
          (g ≫ CartesianMonoidalCategory.fst _ _)) x) := by
  rw [singularCohomologySphereSelfProdBasis_zero, TopCat.singularKronecker_naturality,
    Functor.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply]

/-- The second factor class evaluates on the image `g_* x` of a class under a map `g` to the
product as the dual `θ` of the standard generator evaluates on the image of `x` under the second
component `g ≫ pr₂` of `g`. -/
lemma singularKronecker_sphereSelfProdBasis_one_map (d : ℕ) {P : TopCat.{w}}
    (g : P ⟶ TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1))
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) (d + 1)).obj (𝟙_ (ModuleCat.{w} k))).obj P) :
    (TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)).singularKronecker k (d + 1)
        (singularCohomologySphereSelfProdBasis k d 1)
        ((((singularHomologyFunctor (ModuleCat.{w} k) (d + 1)).obj (𝟙_ (ModuleCat.{w} k))).map
          g) x) =
      (TopCat.sphere.{w} (d + 1)).singularKronecker k (d + 1)
        (singularCohomologyTopCatSphereGenerator k d)
        ((((singularHomologyFunctor (ModuleCat.{w} k) (d + 1)).obj (𝟙_ (ModuleCat.{w} k))).map
          (g ≫ CartesianMonoidalCategory.snd _ _)) x) := by
  rw [singularCohomologySphereSelfProdBasis_one, TopCat.singularKronecker_naturality,
    Functor.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply]

/-- The cross product of the two standard sphere homology generators, with coefficients
transported from `k ⊗ k` to `k` by the left unitor. -/
def singularHomologySphereSelfProdClass (d : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{w} k) (d + 1 + (d + 1))).obj
      (𝟙_ (ModuleCat.{w} k))).obj (TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)) :=
  (((singularHomologyFunctor (ModuleCat.{w} k) (d + 1 + (d + 1))).map
    (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app _)
      (TopCat.singularHomologyCross _ _ (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
        (d + 1) (d + 1) (d + 1 + (d + 1)) rfl
        (singularHomologyTopCatSphereGenerator k d ⊗ₜ singularHomologyTopCatSphereGenerator k d))

/-- The product class is the homology cross product, transported along the left unitor. -/
lemma singularHomologySphereSelfProdClass_def (d : ℕ) :
    singularHomologySphereSelfProdClass k d =
      (((singularHomologyFunctor (ModuleCat.{w} k) (d + 1 + (d + 1))).map
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app _)
        (TopCat.singularHomologyCross _ _ (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
          (d + 1) (d + 1) (d + 1 + (d + 1)) rfl
          (singularHomologyTopCatSphereGenerator k d ⊗ₜ
            singularHomologyTopCatSphereGenerator k d)) :=
  (rfl)

/-- Each factor class has cup square zero. -/
@[simp]
lemma singularCup_sphereSelfProd_basis_self (d : ℕ) (i : Fin 2) :
    (TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)).singularCup k
      (λ_ _).inv (λ_ _).hom (d + 1) (d + 1) (d + 1 + (d + 1)) rfl
      (singularCohomologySphereSelfProdBasis k d i)
      (singularCohomologySphereSelfProdBasis k d i) = 0 := by
  fin_cases i <;>
    simp [singularCohomologySphereSelfProdBasis_zero,
      singularCohomologySphereSelfProdBasis_one, TopCat.singularCup_naturality,
      TopCat.singularCup_singularCohomologyTopCatSphereGenerator_self, map_zero]

/-- The ordered product of the factor classes evaluates on a cross product `u × v` to
`⟨θ, u⟩ ⟨θ, v⟩`, where `θ` is the dual of the standard generator of `H_{d+1}(Sᵈ⁺¹; k)`. -/
lemma singularCupPairing_sphereSelfProd_basis_zero_one_singularHomologyCross (d : ℕ)
    (u v : ((singularHomologyFunctor (ModuleCat.{w} k) (d + 1)).obj
      (𝟙_ (ModuleCat.{w} k))).obj (TopCat.sphere.{w} (d + 1))) :
    (TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)).singularCupPairing k rfl
      (((singularHomologyFunctor (ModuleCat.{w} k) (d + 1 + (d + 1))).map
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app _
        (TopCat.singularHomologyCross _ _ (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
          (d + 1) (d + 1) (d + 1 + (d + 1)) rfl (u ⊗ₜ v)))
      (singularCohomologySphereSelfProdBasis k d 0)
      (singularCohomologySphereSelfProdBasis k d 1) =
      (TopCat.sphere.{w} (d + 1)).singularKronecker k (d + 1)
          (singularCohomologyTopCatSphereGenerator k d) u *
        (TopCat.sphere.{w} (d + 1)).singularKronecker k (d + 1)
          (singularCohomologyTopCatSphereGenerator k d) v := by
  rw [singularCohomologySphereSelfProdBasis_zero, singularCohomologySphereSelfProdBasis_one,
    TopCat.singularCupPairing_apply,
    TopCat.singularKronecker_singularCup_fst_snd_singularHomologyCross]

/-- The ordered product of the factor classes evaluates to one on the cross product
of the standard homology generators. -/
lemma singularCupPairing_sphereSelfProd_basis_zero_one (d : ℕ) :
    (TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)).singularCupPairing k rfl
      (singularHomologySphereSelfProdClass k d)
      (singularCohomologySphereSelfProdBasis k d 0)
      (singularCohomologySphereSelfProdBasis k d 1) = 1 := by
  rw [singularHomologySphereSelfProdClass_def,
    singularCupPairing_sphereSelfProd_basis_zero_one_singularHomologyCross]
  simp

/-- Reversing the order of the factor classes gives the middle-degree commutativity sign. -/
lemma singularCupPairing_sphereSelfProd_basis_one_zero (d : ℕ) :
    (TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)).singularCupPairing k rfl
      (singularHomologySphereSelfProdClass k d)
      (singularCohomologySphereSelfProdBasis k d 1)
      (singularCohomologySphereSelfProdBasis k d 0) = (-1 : k) ^ ((d + 1) * (d + 1)) := by
  rw [TopCat.singularCupPairing_gradedComm _ k rfl rfl _
    (singularCohomologySphereSelfProdBasis k d 0) (singularCohomologySphereSelfProdBasis k d 1),
    singularCupPairing_sphereSelfProd_basis_zero_one, mul_one]

/-- In the factor basis the middle cup pairing has zero diagonal and off-diagonal
entries one and the middle-degree commutativity sign. This also retains odd-dimensional
spheres, where the pairing is skew-symmetric. -/
theorem toMatrix_singularCupPairing_sphereSelfProd (d : ℕ) :
    LinearMap.BilinForm.toMatrix (singularCohomologySphereSelfProdBasis k d)
      ((TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)).singularCupPairing k rfl
        (singularHomologySphereSelfProdClass k d)) =
      !![0, 1; (-1 : k) ^ ((d + 1) * (d + 1)), 0] := by
  ext i j
  simp only [LinearMap.BilinForm.toMatrix_apply]
  fin_cases i <;> fin_cases j
  · rw [TopCat.singularCupPairing_apply, singularCup_sphereSelfProd_basis_self]
    simp
  · exact singularCupPairing_sphereSelfProd_basis_zero_one k d
  · exact singularCupPairing_sphereSelfProd_basis_one_zero k d
  · rw [TopCat.singularCupPairing_apply, singularCup_sphereSelfProd_basis_self]
    simp

/-- For even-dimensional spheres the middle cup pairing is the hyperbolic plane,
with the first and second factor classes as its displayed basis. -/
theorem toMatrix_singularCupPairing_sphereSelfProd_of_even (d : ℕ) (hd : Even (d + 1)) :
    LinearMap.BilinForm.toMatrix (singularCohomologySphereSelfProdBasis k d)
      ((TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)).singularCupPairing k rfl
        (singularHomologySphereSelfProdClass k d)) = !![0, 1; 1, 0] := by
  rw [toMatrix_singularCupPairing_sphereSelfProd, (hd.mul_right (d + 1)).neg_one_pow]

/-- The middle cup pairing in factor coordinates. In even dimension this is
`a₀ b₁ + a₁ b₀`, and a class of coordinates `(a₀,a₁)` has square `2 a₀ a₁`. -/
theorem singularCupPairing_sphereSelfProd_eq (d : ℕ)
    (α β : (TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (d + 1)) :
    (TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)).singularCupPairing k rfl
      (singularHomologySphereSelfProdClass k d) α β =
      (singularCohomologySphereSelfProdBasis k d).repr α 0 *
          (singularCohomologySphereSelfProdBasis k d).repr β 1 +
        (-1 : k) ^ ((d + 1) * (d + 1)) *
          (singularCohomologySphereSelfProdBasis k d).repr α 1 *
          (singularCohomologySphereSelfProdBasis k d).repr β 0 := by
  rw [LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec
    (singularCohomologySphereSelfProdBasis k d), toMatrix_singularCupPairing_sphereSelfProd]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, mul_assoc, mul_left_comm]

/-- The even-dimensional middle cup matrix has determinant `-1`, in particular for the
integral pairing of `S² × S²`. -/
theorem det_toMatrix_singularCupPairing_sphereSelfProd_of_even (d : ℕ) (hd : Even (d + 1)) :
    (LinearMap.BilinForm.toMatrix (singularCohomologySphereSelfProdBasis k d)
      ((TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)).singularCupPairing k rfl
        (singularHomologySphereSelfProdClass k d))).det = -1 := by
  rw [toMatrix_singularCupPairing_sphereSelfProd_of_even k d hd]
  simp [Matrix.det_fin_two]

/-! ### Self-maps fixing the diagonal class -/

section SelfMap

variable {k}

/-- The factor swap of `Sᵈ⁺¹ × Sᵈ⁺¹` pulls the first factor class back to the second. -/
lemma singularCohomologyMap_braiding_sphereSelfProdBasis_zero (d : ℕ) :
    TopCat.singularCohomologyMap (β_ (TopCat.sphere.{w} (d + 1)) (TopCat.sphere.{w} (d + 1))).hom
        (d + 1) (singularCohomologySphereSelfProdBasis k d 0) =
      singularCohomologySphereSelfProdBasis k d 1 := by
  rw [singularCohomologySphereSelfProdBasis_zero, singularCohomologySphereSelfProdBasis_one,
    ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
    CartesianMonoidalCategory.braiding_hom_fst]

/-- The factor swap of `Sᵈ⁺¹ × Sᵈ⁺¹` pulls the second factor class back to the first. -/
lemma singularCohomologyMap_braiding_sphereSelfProdBasis_one (d : ℕ) :
    TopCat.singularCohomologyMap (β_ (TopCat.sphere.{w} (d + 1)) (TopCat.sphere.{w} (d + 1))).hom
        (d + 1) (singularCohomologySphereSelfProdBasis k d 1) =
      singularCohomologySphereSelfProdBasis k d 0 := by
  rw [singularCohomologySphereSelfProdBasis_zero, singularCohomologySphereSelfProdBasis_one,
    ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
    CartesianMonoidalCategory.braiding_hom_snd]

/-- In even dimension, the factor coordinates `(a₀, a₁)` of a class of `Sᵈ⁺¹ × Sᵈ⁺¹` whose cup
square vanishes satisfy `2 a₀ a₁ = 0`. -/
private lemma two_mul_repr_mul_repr_eq_zero_of_singularCup_self_eq_zero {d : ℕ}
    (hd : Even (d + 1))
    {α : (TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (d + 1)}
    (hα : (TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)).singularCup k
      (λ_ _).inv (λ_ _).hom (d + 1) (d + 1) (d + 1 + (d + 1)) rfl α α = 0) :
    2 * ((singularCohomologySphereSelfProdBasis k d).repr α 0 *
      (singularCohomologySphereSelfProdBasis k d).repr α 1) = 0 := by
  have h := singularCupPairing_sphereSelfProd_eq k d α α
  rw [TopCat.singularCupPairing_apply, hα, (hd.mul_right (d + 1)).neg_one_pow] at h
  simp only [map_zero, ModuleCat.hom_zero, LinearMap.zero_apply, one_mul] at h
  linear_combination -h

/-- **Self-maps of `Sᵈ⁺¹ × Sᵈ⁺¹` fixing the diagonal class.** Let `d + 1` be even, `k` a ring
without zero divisors in which `2 ≠ 0`, such as `ℤ` or `ℝ`, and `c ≠ 0`. A continuous self-map `f`
of `Sᵈ⁺¹ × Sᵈ⁺¹` whose pullback fixes `c (a₀ + a₁)`, for the factor classes `a₀` and `a₁` of
`Hᵈ⁺¹(Sᵈ⁺¹ × Sᵈ⁺¹; k)`, acts on `Hᵈ⁺¹` as the identity or as the factor swap; conversely both of
these fix `c (a₀ + a₁)`.

No hypothesis on the intersection form is needed: the cup product is natural, so the pullback
preserves the vanishing of the cup squares `a₀ ⌣ a₀` and `a₁ ⌣ a₁`, and in the hyperbolic plane
the only classes with vanishing square are the multiples of `a₀` and of `a₁`. In odd dimension the
cup square of every middle class vanishes, and the statement fails: on the torus `S¹ × S¹` the
linear map of matrix `[[2, -1], [-1, 2]]` fixes `a₀ + a₁`.

For `d + 1 = 2` and `k = ℝ`, the class of a split symplectic form on `S² × S²` with equal areas on
the two factors is, under the de Rham isomorphism, of the form `c (a₀ + a₁)` with `c ≠ 0`. So the
pullback of a symplectomorphism of such a form acts on `H²(S² × S²; ℝ)` as the identity or as the
factor swap. -/
theorem singularCohomologyMap_smul_add_sphereSelfProdBasis_eq_iff {d : ℕ} [NoZeroDivisors k]
    (h2 : (2 : k) ≠ 0) (hd : Even (d + 1))
    (f : TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1) ⟶
      TopCat.sphere.{w} (d + 1) ⊗ TopCat.sphere.{w} (d + 1)) {c : k} (hc : c ≠ 0) :
    TopCat.singularCohomologyMap f (d + 1)
        (c • (singularCohomologySphereSelfProdBasis k d 0 +
          singularCohomologySphereSelfProdBasis k d 1)) =
        c • (singularCohomologySphereSelfProdBasis k d 0 +
          singularCohomologySphereSelfProdBasis k d 1) ↔
      TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
          (M := 𝟙_ (ModuleCat.{w} k)) f (d + 1) = 𝟙 _ ∨
        TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
          (M := 𝟙_ (ModuleCat.{w} k)) f (d + 1) =
          TopCat.singularCohomologyMap
            (β_ (TopCat.sphere.{w} (d + 1)) (TopCat.sphere.{w} (d + 1))).hom (d + 1) := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  swap
  · rintro (hf | hf) <;> rw [hf]
    · exact CategoryTheory.id_apply _
    · rw [map_smul, map_add, singularCohomologyMap_braiding_sphereSelfProdBasis_zero,
        singularCohomologyMap_braiding_sphereSelfProdBasis_one]
      exact congrArg (c • ·) (add_comm _ _)
  have : Nontrivial k := ⟨⟨2, 0, h2⟩⟩
  have := NoZeroDivisors.to_isDomain k
  set b := singularCohomologySphereSelfProdBasis k d
  -- The pullbacks of `a₀` and `a₁` have vanishing cup squares, by naturality of the cup product.
  have hsq (i : Fin 2) : b.repr (TopCat.singularCohomologyMap f (d + 1) (b i)) 0 *
      b.repr (TopCat.singularCohomologyMap f (d + 1) (b i)) 1 = 0 :=
    (mul_eq_zero.1 (two_mul_repr_mul_repr_eq_zero_of_singularCup_self_eq_zero hd (by
      rw [TopCat.singularCup_naturality, singularCup_sphereSelfProd_basis_self,
        map_zero]))).resolve_left h2
  -- Their coordinates add up to those of `a₀ + a₁`.
  have hsum (j : Fin 2) : b.repr (TopCat.singularCohomologyMap f (d + 1) (b 0)) j +
      b.repr (TopCat.singularCohomologyMap f (d + 1) (b 1)) j = 1 := by
    have := congrArg (fun x ↦ b.repr x j) hf
    simp only [map_smul, map_add, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at this
    refine mul_left_cancel₀ hc (this.trans ?_)
    fin_cases j <;> simp only [b.repr_self, Finsupp.single_apply] <;> norm_num
  have hext {x : _} {y₀ y₁ : k} (h₀ : b.repr x 0 = y₀) (h₁ : b.repr x 1 = y₁) :
      x = y₀ • b 0 + y₁ • b 1 := by
    rw [b.ext_elem_iff, Fin.forall_fin_two]
    simp only [map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, h₀, h₁]
    norm_num
  rcases eq_one_and_eq_zero_or_eq_zero_and_eq_one_of_mul_eq_zero (hsq 0) (hsq 1) (hsum 0)
    (hsum 1) with ⟨hp₀, hp₁, hq₀, hq₁⟩ | ⟨hp₀, hp₁, hq₀, hq₁⟩
  · left
    ext1
    refine b.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp only [hext hp₀ hp₁, zero_smul, one_smul, add_zero, ModuleCat.hom_id, LinearMap.id_apply]
    · simp only [hext hq₀ hq₁, zero_smul, one_smul, zero_add, ModuleCat.hom_id, LinearMap.id_apply]
  · right
    ext1
    refine b.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [hext hp₀ hp₁, zero_smul, one_smul, zero_add]
      exact (singularCohomologyMap_braiding_sphereSelfProdBasis_zero d).symm
    · rw [hext hq₀ hq₁, zero_smul, one_smul, add_zero]
      exact (singularCohomologyMap_braiding_sphereSelfProdBasis_one d).symm

end SelfMap

end TauCeti
