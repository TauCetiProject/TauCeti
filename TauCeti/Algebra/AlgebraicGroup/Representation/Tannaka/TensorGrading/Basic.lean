/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.BaseChange
import TauCeti.Algebra.DirectSum.Internal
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
a cocharacter of the base change of `Spec H` to `A` gives a tensor grading by weight spaces, and it
need not come from a cocharacter over `R`.

For a morphism of value algebras `f : A →ₐ[R] B`, a unit `t` of `B` acts on `B ⊗[R] M` by `tⁿ` on
the image of the piece of degree `n`. This is a tensor automorphism of scalar extension to `B`, and
a homomorphism in `t` (`TauCeti.TensorGrading.torusAut`): the multiplicative group acts on `ω_A` by
tensor automorphisms.

## Main declarations

* `TauCeti.TensorGrading`: the tensor gradings of scalar extension to `A` on finite comodules.
* `TauCeti.TensorGrading.ext_of_le`: comparing pieces in one direction suffices for equality.
* `TauCeti.TensorGrading.linearMap_ext`: linear maps out of `B ⊗[R] M` are determined by their
  values on the images of homogeneous vectors.
* `TauCeti.TensorGrading.torusAut`: the action of the units of `B` by tensor automorphisms, with its
  values on homogeneous vectors (`TauCeti.TensorGrading.scalarExtensionComponent_torusAut_rTensor`)
  and its naturality in `B` (`TauCeti.TensorGrading.tensorAutMapValue_torusAut`).

## References

* N. Saavedra Rivano, *Catégories Tannakiennes*, Lecture Notes in Mathematics 265 (1972), Chapter
  IV, for gradings of fiber functors.
* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, arXiv:1111.1981.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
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

/-- The map `x ↦ ∑ₙ tⁿ • f(xₙ)` from `A ⊗[R] M` to `B ⊗[R] M`. -/
private noncomputable def scaleAux (f : A →ₐ[R] B) (t : Bˣ) (M : FGComoduleCat.{u, v, u} R H) :
    A ⊗[R] M →ₗ[R] B ⊗[R] M :=
  (DirectSum.toModule R ℤ (B ⊗[R] M) fun n ↦
      (LinearMap.lsmul B (B ⊗[R] M) ((t ^ n : Bˣ) : B)).restrictScalars R ∘ₗ
        f.toLinearMap.rTensor M ∘ₗ (G.piece M n).subtype.restrictScalars R) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (G.piece M))
      (G.isInternal M)).symm.toLinearMap.restrictScalars R

private theorem scaleAux_apply_of_mem (f : A →ₐ[R] B) (t : Bˣ) {M : FGComoduleCat.{u, v, u} R H}
    {n : ℤ} {x : A ⊗[R] M} (hx : x ∈ G.piece M n) :
    scaleAux G f t M x = ((t ^ n : Bˣ) : B) • f.toLinearMap.rTensor M x := by
  rw [scaleAux, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
    (G.isInternal M).ofBijective_coeLinearMap_symm_eq_lof hx, DirectSum.lof_eq_of]
  exact DirectSum.toModule_lof R n _

/-- The endomorphism of `B ⊗[R] M` that multiplies the image of the piece of degree `n` by `tⁿ`. -/
private noncomputable def scale (f : A →ₐ[R] B) (t : Bˣ) (M : FGComoduleCat.{u, v, u} R H) :
    Module.End B (B ⊗[R] M) :=
  LinearMap.liftBaseChange B (scaleAux G f t M ∘ₗ TensorProduct.mk R A M 1)

private theorem scale_rTensor_of_mem (f : A →ₐ[R] B) (t : Bˣ) {M : FGComoduleCat.{u, v, u} R H}
    {n : ℤ} {x : A ⊗[R] M} (hx : x ∈ G.piece M n) :
    scale G f t M (f.toLinearMap.rTensor M x) =
      ((t ^ n : Bˣ) : B) • f.toLinearMap.rTensor M x := by
  have hsmul (a : A) (y : A ⊗[R] M) : scaleAux G f t M (a • y) = f a • scaleAux G f t M y := by
    induction y using (G.isInternal M).induction with
    | mem n y hy =>
      rw [scaleAux_apply_of_mem G f t hy, scaleAux_apply_of_mem G f t (Submodule.smul_mem _ a hy),
        AlgHom.rTensor_toLinearMap_apply_smul, smul_comm]
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  rw [← scaleAux_apply_of_mem G f t hx]
  clear hx
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    have h := hsmul a ((1 : A) ⊗ₜ[R] m)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
    simp [scale, h]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Two endomorphisms of `B ⊗[R] M` agree if they agree on the images of the pieces of a tensor
grading. -/
theorem linearMap_ext (f : A →ₐ[R] B) {M : FGComoduleCat.{u, v, u} R H} {P : Type*}
    [AddCommMonoid P] [Module B P] {φ ψ : B ⊗[R] M →ₗ[B] P}
    (h : ∀ n, ∀ x ∈ G.piece M n,
      φ (f.toLinearMap.rTensor M x) = ψ (f.toLinearMap.rTensor M x)) : φ = ψ :=
  LinearMap.ext_of_comp_rTensor f fun x ↦ by
    induction x using (G.isInternal M).induction with
    | mem n x hx => exact h n x hx
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private theorem scale_one (f : A →ₐ[R] B) (M : FGComoduleCat.{u, v, u} R H) :
    scale G f 1 M = 1 :=
  G.linearMap_ext f fun n x hx ↦ by rw [scale_rTensor_of_mem G f 1 hx]; simp

private theorem scale_mul (f : A →ₐ[R] B) (s t : Bˣ) (M : FGComoduleCat.{u, v, u} R H) :
    scale G f (s * t) M = scale G f s M * scale G f t M :=
  G.linearMap_ext f fun n x hx ↦ by
    rw [mul_apply_eq_comp, scale_rTensor_of_mem G f _ hx, scale_rTensor_of_mem G f _ hx,
      map_smul, scale_rTensor_of_mem G f _ hx, smul_smul, mul_zpow, Units.val_mul, mul_comm]

/-- `scale` as a homomorphism to the general linear group. -/
private noncomputable def scaleGL (f : A →ₐ[R] B) (M : FGComoduleCat.{u, v, u} R H) :
    Bˣ →* LinearMap.GeneralLinearGroup B (B ⊗[R] M) :=
  MonoidHom.toHomUnits
    { toFun t := scale G f t M
      map_one' := scale_one G f M
      map_mul' s t := scale_mul G f s t M }

private theorem coe_scaleGL (f : A →ₐ[R] B) (t : Bˣ) (M : FGComoduleCat.{u, v, u} R H) :
    (scaleGL G f M t : Module.End B (B ⊗[R] M)) = scale G f t M := rfl

private theorem scaleGL_natural (f : A →ₐ[R] B) (t : Bˣ) {M N : FGComoduleCat.{u, v, u} R H}
    (g : M ⟶ N) :
    g.hom.toLinearMap.baseChange B ∘ₗ (scaleGL G f M t : Module.End B (B ⊗[R] M)) =
      (scaleGL G f N t : Module.End B (B ⊗[R] N)) ∘ₗ g.hom.toLinearMap.baseChange B := by
  have hg (x : A ⊗[R] M) : g.hom.toLinearMap.baseChange B (f.toLinearMap.rTensor M x) =
      f.toLinearMap.rTensor N (g.hom.toLinearMap.baseChange A x) := by
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  refine G.linearMap_ext f fun n x hx ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_scaleGL, coe_scaleGL,
    scale_rTensor_of_mem G f t hx, map_smul, hg, scale_rTensor_of_mem G f t (G.map_mem g hx)]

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
  have h : Tannaka.scalarExtensionComponent R H B (G.torusAut B f t) M = scale G f t M :=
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
      rw [G.scalarExtensionComponent_torusAut_rTensor _ _ hx,
        Tannaka.scalarExtensionComponent_tensorAutMapValue, AlgHom.comp_toLinearMap,
        LinearMap.rTensor_comp_apply, Module.End.mapValue_rTensor_apply,
        G.scalarExtensionComponent_torusAut_rTensor _ _ hx, AlgHom.rTensor_toLinearMap_apply_smul,
        ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]

end TensorGrading

end TauCeti
