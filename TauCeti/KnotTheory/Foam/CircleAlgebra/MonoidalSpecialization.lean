/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.GradedSpecialization

/-!
# Scalar extension of the graded circle algebra as a monoid object

The specialized Chern presentation is a commutative monoid object in the unsigned
symmetric monoidal category of modules over its graded coefficient ring. Its unit is
the coefficient-algebra map and its product is balanced multiplication in the quotient.
The graded base-change comparison preserves both operations, and hence is an
isomorphism of commutative monoid objects, rather than only of graded modules.

Scalar extension uses the strong symmetric monoidal functor
`GradedModuleCat.extendScalars`. Its tensor comparison multiplies the two scalar
factors; consequently the product is balanced over the entire specialized coefficient
ring. No flatness, finiteness or characteristic restriction is needed, and the
coefficient map is required to preserve degrees.

The Chern presentation follows H. Wu, *Equivariant colored sl(N)-homology for links*,
arXiv:1002.2662v2, §2.3. The constructions use Mathlib's `Functor.mapCommMon` and
the existing algebra equivalence `Specialization.baseChangeEquiv`.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra.Specialization

open MvPolynomial TensorProduct CategoryTheory MonoidalCategory
open scoped MonObj CategoryTheory.Obj

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {N a : ℕ} [Algebra (MvPolynomial (Fin N) R) S]
  [IsScalarTower R (MvPolynomial (Fin N) R) S]
  (𝒮 : ℤ → Submodule R S) [GradedAlgebra 𝒮]
  (hf : ∀ ⦃d : ℤ⦄ ⦃p : MvPolynomial (Fin N) R⦄,
    p ∈ coefficientGrading R N d → algebraMap (MvPolynomial (Fin N) R) S p ∈ 𝒮 d)

/-- The specialized circle algebra has its canonical graded unit and multiplication. -/
instance instMonObjGradedModule : MonObj (gradedModule (a := a) 𝒮 hf) := by
  exact MonObj.ofIso (M := GradedModuleCat.ofGradedAlgebra 𝒮 (grading 𝒮 hf).piece)
    (GradedModuleCat.isoMk (LinearEquiv.refl S _) fun _ _ ↦ by
      simp only [GradedModuleCat.ofGradedAlgebra, InternalGrading.ofDecomposition_piece,
        LinearEquiv.refl_apply, gradedModule])

/-- The monoid-object unit is the scalar-algebra map into the specialized quotient. -/
@[simp] theorem gradedModule_one_apply (s : S) :
    (η[gradedModule (a := a) 𝒮 hf]).hom s = algebraMap S _ s := by
  simp only [MonObj.ofIso_one, GradedModuleCat.hom_comp,
    GradedModuleCat.isoMk_hom_hom, LinearMap.comp_apply, LinearEquiv.refl_apply,
    LinearEquiv.coe_coe, GradedModuleCat.ofGradedAlgebra_one]
  exact GradedModuleCat.algebraUnit_apply 𝒮 (grading (a := a) 𝒮 hf).piece s

/-- The monoid-object product is multiplication of specialized circle classes. -/
@[simp] theorem gradedModule_mul_tmul
    (x y : Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i))) :
    (μ[gradedModule (a := a) 𝒮 hf]).hom (x ⊗ₜ[S] y) = x * y := by
  simp only [MonObj.ofIso_mul, GradedModuleCat.hom_comp,
    GradedModuleCat.isoMk_hom_hom, GradedModuleCat.isoMk_inv_hom,
    GradedModuleCat.tensorHom_hom, LinearMap.comp_apply,
    LinearEquiv.refl_apply, LinearEquiv.coe_coe,
    GradedModuleCat.ofGradedAlgebra_mul]
  exact GradedModuleCat.algebraMul_tmul 𝒮 (grading (a := a) 𝒮 hf).piece x y

/-- The specialized circle algebra is commutative for the unsigned symmetry. -/
instance : IsCommMonObj (gradedModule (a := a) 𝒮 hf) where
  mul_comm := GradedModuleCat.tensor_ext fun x y ↦ by
    simp [GradedModuleCat.hom_comp,
      GradedModuleCat.braiding_hom_tmul (gradedModule 𝒮 hf) (gradedModule 𝒮 hf),
      gradedModule_mul_tmul 𝒮 hf, mul_comm]

/-- The graded base-change comparison preserves the canonical unit and balanced product. -/
instance : IsMonHom (gradedBaseChangeIso (a := a) 𝒮 hf).hom where
  one_hom := by
    apply GradedModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    simp only [Functor.obj.η_def, GradedModuleCat.hom_comp, LinearMap.comp_apply,
      GradedModuleCat.extendScalars_ε, GradedModuleCat.extendScalarsUnitIso_inv_apply]
    rw [GradedModuleCat.extendScalars_map_tmul hf
        η[CircleAlgebra.gradedModule R N a] s (1 : MvPolynomial (Fin N) R),
      GradedModuleCat.ofGradedAlgebra_one, GradedModuleCat.algebraUnit_apply,
      map_one, gradedBaseChangeIso_hom_apply,
      gradedModule_one_apply 𝒮 hf]
    exact (baseChangeEquiv (R := R) (S := S) (N := N) (a := a)).commutes s
  mul_hom := by
    apply GradedModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    induction x using TensorProduct.inductionOn with
    | tmul s z =>
      induction y using TensorProduct.inductionOn with
      | tmul t w =>
        simp only [Functor.obj.μ_def, GradedModuleCat.hom_comp, LinearMap.comp_apply,
          GradedModuleCat.extendScalars_μ, GradedModuleCat.tensorHom_hom]
        -- First evaluate the scalar-extension product and the two tensor factors.
        rw [GradedModuleCat.extendScalarsTensorIso_inv_tmul hf _ _ s t z w,
          GradedModuleCat.extendScalars_map_tmul hf
            μ[CircleAlgebra.gradedModule R N a] (s * t) (z ⊗ₜ[MvPolynomial (Fin N) R] w),
          GradedModuleCat.ofGradedAlgebra_mul, GradedModuleCat.algebraMul_tmul,
          gradedBaseChangeIso_hom_apply, TensorProduct.map_tmul]
        -- The Chern-presentation equivalence already preserves algebra multiplication.
        simp only [gradedBaseChangeIso_hom_apply 𝒮 hf]
        rw [gradedModule_mul_tmul 𝒮 hf, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
      | add y y' hy hy' => simp_all [tmul_add]
    | add x x' hx hx' => simp_all [add_tmul]

/-- Graded scalar extension of the equivariant circle algebra is its specialized
Chern presentation as a commutative monoid object. -/
def monoidalBaseChangeIso :
    (GradedModuleCat.extendScalars hf).mapCommMon.obj
        (CommMon.mk (CircleAlgebra.gradedModule R N a)) ≅
      CommMon.mk (gradedModule (a := a) 𝒮 hf) :=
  CommMon.mkIso' (gradedBaseChangeIso 𝒮 hf)

/-- Forgetting the commutative monoid structure recovers the graded module comparison. -/
@[simp] theorem monoidalBaseChangeIso_hom_hom_hom :
    (monoidalBaseChangeIso (a := a) 𝒮 hf).hom.hom.hom = (gradedBaseChangeIso 𝒮 hf).hom := (rfl)

/-- The inverse comparison also has the existing graded base-change map as its underlying map. -/
@[simp] theorem monoidalBaseChangeIso_inv_hom_hom :
    (monoidalBaseChangeIso (a := a) 𝒮 hf).inv.hom.hom = (gradedBaseChangeIso 𝒮 hf).inv := (rfl)

end TauCeti.CircleAlgebra.Specialization
