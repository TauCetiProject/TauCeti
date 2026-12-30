/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.LinearAlgebra.End.DiagonalAction
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Tensor gradings of scalar extension

Let `H` be a bialgebra over a commutative semiring `R` and `A` a commutative `R`-algebra. A
**tensor grading** of scalar extension `ω_A : M ↦ A ⊗[R] M` on the finite `H`-comodules is a
`ℤ`-grading of every `A ⊗[R] M` by `A`-submodules, which morphisms of comodules preserve and which
is additive in tensor products: under the comparison `(A ⊗ M) ⊗[A] (A ⊗ N) ≃ A ⊗ (M ⊗ N)`, the
tensor product of vectors of degrees `i` and `j` has degree `i + j`. In other words, `ω_A` factors
through the graded `A`-modules as a tensor functor.

The pieces are submodules of the scalar extensions and need not be defined over `R`. For example,
when `H` is commutative, a cocharacter of the base change of `Spec H` to `A` gives a tensor grading
by weight spaces, and it need not come from a cocharacter over `R`.

For a morphism of value algebras `f : A →ₐ[R] B`, a unit `t` of `B` acts on `B ⊗[R] M` by `tⁿ` on
the image of the piece of degree `n`. This is a tensor automorphism of scalar extension to `B`, and
a homomorphism in `t` (`TauCeti.TensorGrading.torusAut`): the multiplicative group acts on `ω_A` by
tensor automorphisms. For `B = A[T;T⁻¹]` and the unit `T`, this action determines the degree of a
vector, and it is trivial on the tensor unit, which is therefore homogeneous of degree `0`.

## Main declarations

* `TauCeti.TensorGrading`: the tensor gradings of scalar extension to `A` on finite comodules.
* `TauCeti.TensorGrading.ext_of_le`: comparing pieces in one direction suffices for equality.
* `TauCeti.TensorGrading.linearMap_ext`: linear maps out of `B ⊗[R] M` are determined by their
  values on the images of homogeneous vectors.
* `TauCeti.TensorGrading.torusAut`: the action of the units of `B` by tensor automorphisms, with its
  values on homogeneous vectors (`TauCeti.TensorGrading.scalarExtensionComponent_torusAut_rTensor`)
  and its naturality in `B` (`TauCeti.TensorGrading.tensorAutMapValue_torusAut`).
* `TauCeti.TensorGrading.piece_tensorUnit_zero` and
  `TauCeti.TensorGrading.piece_tensorUnit_eq_bot`: the tensor unit is homogeneous of degree `0`.

## References

* N. Saavedra Rivano, *Catégories Tannakiennes*, Lecture Notes in Mathematics 265 (1972), Chapter
  IV, for gradings of fiber functors.
* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, arXiv:1111.1981.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct LaurentPolynomial
open TensorProduct

namespace TauCeti

universe u v

variable (R : Type u) [CommSemiring R] (H : Type v) [Semiring H] [Bialgebra R H]
  (A : Type u) [CommSemiring A] [Algebra R A]

/-- A **tensor grading** of scalar extension to `A` on the finite `H`-comodules: a `ℤ`-grading of
`A ⊗[R] M` by `A`-submodules for every finite comodule `M`, preserved by morphisms of comodules and
additive in tensor products.

The degree of the tensor unit is not a separate condition: it is `0`, by
`TauCeti.TensorGrading.piece_tensorUnit_zero`. -/
@[ext]
structure TensorGrading where
  /-- The piece of degree `n` of the scalar extension of a finite comodule `M`. -/
  piece (M : FGComoduleCat.{u, v, u} R H) (n : ℤ) : Submodule A (A ⊗[R] M)
  /-- The scalar extension of a finite comodule is the direct sum of its pieces. -/
  isInternal (M : FGComoduleCat.{u, v, u} R H) : DirectSum.IsInternal (piece M)
  /-- Morphisms preserve the degree. -/
  map_mem {M N : FGComoduleCat.{u, v, u} R H} (g : M ⟶ N) {n : ℤ} {x : A ⊗[R] M}
    (hx : x ∈ piece M n) : g.hom.toLinearMap.baseChange A x ∈ piece N n
  /-- Degrees add up in tensor products. -/
  tmul_mem {M N : FGComoduleCat.{u, v, u} R H} {i j : ℤ} {x : A ⊗[R] M} {y : A ⊗[R] N}
    (hx : x ∈ piece M i) (hy : y ∈ piece N j) :
    (AlgebraTensorModule.distribBaseChange R A M N).symm (x ⊗ₜ[A] y) ∈
      piece (M ⊗ N : FGComoduleCat R H) (i + j)

namespace TensorGrading

variable {R H A}
variable (G : TensorGrading.{u, v} R H A)

/-- Two tensor gradings are equal if each piece of the first is contained in the piece of the
second of the same degree. -/
theorem ext_of_le {G G' : TensorGrading.{u, v} R H A} (h : ∀ M n, G.piece M n ≤ G'.piece M n) :
    G = G' := by
  ext1
  funext M
  let _ := (G.isInternal M).chooseDecomposition
  let _ := (G'.isInternal M).chooseDecomposition
  exact DirectSum.Decomposition.eq_of_subset _ _ fun n _ hx ↦ h M n hx

variable {B : Type u} [CommSemiring B] [Algebra R B]

/-- The units of `B` acting on `B ⊗[R] M`, a unit `t` multiplying the image of the piece of degree
`n` by `tⁿ`: the diagonal action for the scalar extension of the grading along `f`. -/
private noncomputable def scale (f : A →ₐ[R] B) (M : FGComoduleCat.{u, v, u} R H) :
    Bˣ →* Module.End B (B ⊗[R] M) :=
  letI := f.toAlgebra
  haveI : IsScalarTower R A B := .of_algebraMap_eq' f.comp_algebraMap.symm
  (((G.isInternal M).baseChange (S := B) _).map_linearEquiv
      (AlgebraTensorModule.cancelBaseChange R A B B M)).diagonalAlgHom.toMonoidHom.comp
    (MonoidHom.pi fun n : ℤ ↦ (Units.coeHom B).comp (zpowGroupHom n))

private theorem scale_rTensor_of_mem (f : A →ₐ[R] B) (t : Bˣ) {M : FGComoduleCat.{u, v, u} R H}
    {n : ℤ} {x : A ⊗[R] M} (hx : x ∈ G.piece M n) :
    scale G f M t (f.toLinearMap.rTensor M x) =
      ((t ^ n : Bˣ) : B) • f.toLinearMap.rTensor M x := by
  let _ := f.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' f.comp_algebraMap.symm
  have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  refine DirectSum.IsInternal.diagonalAlgHom_apply_of_mem _ _ (i := n)
    (Submodule.mem_map.2 ⟨1 ⊗ₜ x, Submodule.tmul_mem_baseChange_of_mem 1 hx, ?_⟩)
  exact (AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor (1 : B) x).trans
    (by rw [one_smul, hf])

/-- Two `B`-linear maps from `B ⊗[R] M` to a `B`-module agree if they agree on the images of the
pieces of a tensor grading. -/
theorem linearMap_ext (f : A →ₐ[R] B) {M : FGComoduleCat.{u, v, u} R H} {P : Type*}
    [AddCommMonoid P] [Module B P] {φ ψ : B ⊗[R] M →ₗ[B] P}
    (h : ∀ n, ∀ x ∈ G.piece M n,
      φ (f.toLinearMap.rTensor M x) = ψ (f.toLinearMap.rTensor M x)) : φ = ψ :=
  LinearMap.ext_of_comp_rTensor f fun x ↦ by
    induction x using (G.isInternal M).induction with
    | mem n x hx => exact h n x hx
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- `scale` as a homomorphism to the general linear group. -/
private noncomputable def scaleGL (f : A →ₐ[R] B) (M : FGComoduleCat.{u, v, u} R H) :
    Bˣ →* LinearMap.GeneralLinearGroup B (B ⊗[R] M) :=
  (scale G f M).toHomUnits

private theorem coe_scaleGL (f : A →ₐ[R] B) (t : Bˣ) (M : FGComoduleCat.{u, v, u} R H) :
    (scaleGL G f M t : Module.End B (B ⊗[R] M)) = scale G f M t := rfl

private theorem scaleGL_natural (f : A →ₐ[R] B) (t : Bˣ) {M N : FGComoduleCat.{u, v, u} R H}
    (g : M ⟶ N) :
    g.hom.toLinearMap.baseChange B ∘ₗ (scaleGL G f M t : Module.End B (B ⊗[R] M)) =
      (scaleGL G f N t : Module.End B (B ⊗[R] N)) ∘ₗ g.hom.toLinearMap.baseChange B := by
  refine G.linearMap_ext f fun n x hx ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_scaleGL, coe_scaleGL,
    scale_rTensor_of_mem G f t hx, map_smul, ← LinearMap.rTensor_baseChange,
    scale_rTensor_of_mem G f t (G.map_mem g hx)]

private theorem scaleGL_tensor (f : A →ₐ[R] B) (t : Bˣ) (M N : FGComoduleCat.{u, v, u} R H) :
    (AlgebraTensorModule.distribBaseChange R B M N).symm.toLinearMap.comp
        (TensorProduct.map (scaleGL G f M t : Module.End B (B ⊗[R] M))
          (scaleGL G f N t : Module.End B (B ⊗[R] N))) =
      (scaleGL G f (M ⊗ N : FGComoduleCat R H) t :
        Module.End B (B ⊗[R] ((M ⊗ N : FGComoduleCat R H) : Type u))).comp
          (AlgebraTensorModule.distribBaseChange R B M N).symm.toLinearMap := by
  refine TensorProduct.curry_injective (G.linearMap_ext f fun i x hx ↦
    G.linearMap_ext f fun j y hy ↦ ?_)
  have h := scale_rTensor_of_mem G f t (G.tmul_mem hx hy)
  simp only [TensorProduct.curry_apply, LinearMap.comp_apply, TensorProduct.map_tmul, coe_scaleGL,
    LinearEquiv.coe_toLinearMap, scale_rTensor_of_mem G f t hx, scale_rTensor_of_mem G f t hy,
    TensorProduct.smul_tmul_smul, map_smul]
  rw [AlgHom.distribBaseChange_symm_rTensor_tmul]
  refine Eq.trans ?_ h.symm
  rw [zpow_add, Units.val_mul]
  -- The two sides differ only in writing the carrier of `M ⊗ N` as `M ⊗[R] N`.
  rfl

variable (B) in
/-- The action of the units of `B` on scalar extension to `B` attached to a tensor grading over `A`
and a morphism `f : A →ₐ[R] B`: the unit `t` multiplies the image of the piece of degree `n` by
`tⁿ`. -/
noncomputable def torusAut (f : A →ₐ[R] B) :
    Bˣ →* Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H B) where
  toFun t := Tannaka.monoidalAutOfComponents R H B (fun M ↦ scaleGL G f M t)
    (scaleGL_natural G f t) (scaleGL_tensor G f t)
  map_one' := Tannaka.scalarExtensionComponent_ext _ _ _ _ _ fun M ↦ by
    simp [Module.End.one_eq_id]
  map_mul' s t := Tannaka.scalarExtensionComponent_ext _ _ _ _ _ fun M ↦
    (Tannaka.scalarExtensionComponent_monoidalAutOfComponents ..).trans <| by
      simp [Module.End.mul_eq_comp]

/-- The unit `t` acts on the image in `B ⊗[R] M` of a vector of degree `n` as multiplication by
`tⁿ`. -/
theorem scalarExtensionComponent_torusAut_rTensor (f : A →ₐ[R] B) (t : Bˣ)
    {M : FGComoduleCat.{u, v, u} R H} {n : ℤ} {x : A ⊗[R] M} (hx : x ∈ G.piece M n) :
    Tannaka.scalarExtensionComponent R H B (G.torusAut B f t) M (f.toLinearMap.rTensor M x) =
      ((t ^ n : Bˣ) : B) • f.toLinearMap.rTensor M x := by
  have h : Tannaka.scalarExtensionComponent R H B (G.torusAut B f t) M = scale G f M t :=
    Tannaka.scalarExtensionComponent_monoidalAutOfComponents ..
  rw [h, scale_rTensor_of_mem G f t hx]

/-- The action of units is natural in the value algebra: base change along `g : B →ₐ[R] C` sends the
tensor automorphism of the unit `t` to that of `g t`. -/
theorem tensorAutMapValue_torusAut {C : Type u} [CommSemiring C] [Algebra R C] (f : A →ₐ[R] B)
    (g : B →ₐ[R] C) (t : Bˣ) :
    Tannaka.tensorAutMapValue R H B C g (G.torusAut B f t) =
      G.torusAut C (g.comp f) (Units.map (g : B →* C) t) :=
  Tannaka.scalarExtensionComponent_ext _ _ _ _ _ fun M ↦
    G.linearMap_ext (g.comp f) fun n x hx ↦ by
      have hg : ((Units.map (g : B →* C) t ^ n : Cˣ) : C) = g ((t ^ n : Bˣ) : B) := by
        rw [← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
      rw [G.scalarExtensionComponent_torusAut_rTensor _ _ hx, hg]
      simp only [Tannaka.scalarExtensionComponent_tensorAutMapValue, AlgHom.comp_toLinearMap,
        LinearMap.rTensor_comp_apply, Module.End.mapValue_rTensor_apply,
        G.scalarExtensionComponent_torusAut_rTensor _ _ hx, AlgHom.rTensor_toLinearMap_apply_smul]

/-- The tensor unit has no vectors of nonzero degree. -/
@[simp]
theorem piece_tensorUnit_eq_bot {n : ℤ} (hn : n ≠ 0) :
    G.piece (𝟙_ (FGComoduleCat.{u, v, u} R H)) n = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  have h := G.scalarExtensionComponent_torusAut_rTensor
    (IsScalarTower.toAlgHom R A A[T;T⁻¹]) (LaurentPolynomial.genericUnit A) hx
  rw [Tannaka.scalarExtensionComponent_tensorUnit, LinearMap.id_apply,
    LaurentPolynomial.genericUnit_zpow_val] at h
  -- Read in `A[T;T⁻¹]`, this says `C a = T n * C a` for the scalar `a` corresponding to `x`.
  obtain ⟨a, rfl⟩ := (TensorProduct.rid R A).symm.surjective x
  have ha : LaurentPolynomial.C a = LaurentPolynomial.C a * LaurentPolynomial.T n := by
    simpa [TensorProduct.smul_tmul', LaurentPolynomial.T_mul] using
      congrArg (TensorProduct.rid R A[T;T⁻¹]) h
  have ha0 : a = 0 := by
    simpa [LaurentPolynomial.coeff_C_mul_T, hn.symm] using
      congrArg (fun p : A[T;T⁻¹] ↦ p.coeff 0) ha
  simp [ha0]

/-- The tensor unit is homogeneous of degree `0`. -/
@[simp]
theorem piece_tensorUnit_zero :
    G.piece (𝟙_ (FGComoduleCat.{u, v, u} R H)) 0 = ⊤ :=
  (G.isInternal _).submodule_eq_top_of_forall_ne fun _ hn ↦ G.piece_tensorUnit_eq_bot hn

end TensorGrading

end TauCeti
