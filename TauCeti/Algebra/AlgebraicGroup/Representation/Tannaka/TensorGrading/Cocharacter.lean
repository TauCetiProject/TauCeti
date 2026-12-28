/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.TensorGrading.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Equivalence
import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# Tensor gradings and cocharacters

Let `H` be a bialgebra over a commutative semiring `R` and `A` a commutative `R`-algebra. In this
file a **cocharacter** over `A` is a morphism of bialgebras `μ : A ⊗[R] H →ₐc[A] A[T;T⁻¹]`. When `H`
is commutative, this is the coordinate map of a homomorphism from the multiplicative group to the
base change of `Spec H` to `A`; the statements below do not need `H` to be commutative. A
cocharacter decomposes every scalar extension `A ⊗[R] M` of a finite comodule into weight spaces.
These form a tensor grading, `BialgHom.toTensorGrading μ`.

If `H` is a flat Hopf algebra over a noetherian ring, every tensor grading arises in this way from a
unique cocharacter (`TauCeti.TensorGrading.cocharacterEquiv`). The unit `T` of `A[T;T⁻¹]` acts on
scalar extension to `A[T;T⁻¹]` by multiplication by `Tⁿ` in degree `n`. By Tannakian reconstruction
this tensor automorphism is the action of a morphism of algebras `H →ₐ[k] A[T;T⁻¹]`, whose
`A`-linear extension to `A ⊗[k] H` is the cocharacter. It respects comultiplication because the
action of units attached to a tensor grading is multiplicative and natural.

## Main declarations

* `BialgHom.toTensorGrading`: the tensor grading by the weight spaces of a cocharacter, with
  `BialgHom.mem_piece_toTensorGrading_iff`: a vector has degree `n` exactly when the cocharacter
  acts on it by `Tⁿ`.
* `TauCeti.TensorGrading.toCocharacter`: the cocharacter of a tensor grading, whose weight spaces
  are the pieces (`TauCeti.TensorGrading.cocharacterWeightSpace_toCocharacter`).
* `TauCeti.TensorGrading.cocharacterEquiv`: tensor gradings correspond to cocharacters.

## References

* N. Saavedra Rivano, *Catégories Tannakiennes*, Lecture Notes in Mathematics 265 (1972), Chapter
  IV.
* P. Deligne and J. S. Milne, *Tannakian categories*, §5, for graded Tannakian categories.
* J. S. Milne, *Algebraic Groups* (2017), §9.4, for the reconstruction of points.
-/

public section

open CategoryTheory MonoidalCategory WithConv
open scoped TensorProduct LaurentPolynomial
open TensorProduct

namespace TauCeti

namespace TensorGrading

universe u v

section OfCocharacter

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H]
  {A : Type u} [CommSemiring A] [Algebra R A]

/-- A vector of the base-changed comodule has weight `n` exactly when the morphism of algebras
`H →ₐ[R] A[T;T⁻¹]` given by the cocharacter acts on its image by `Tⁿ`. -/
private theorem mem_weightSpace_iff (μ : A ⊗[R] H →ₐc[A] A[T;T⁻¹])
    {M : FGComoduleCat.{u, v, u} R H} {n : ℤ} {x : A ⊗[R] M} :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) A
    x ∈ μ.cocharacterWeightSpace (A ⊗[R] M) n ↔
      Comodule.endOfPoint M ((AlgHom.liftEquiv R A H A[T;T⁻¹]).symm μ.toAlgHom)
          ((IsScalarTower.toAlgHom R A A[T;T⁻¹]).toLinearMap.rTensor M x) =
        LaurentPolynomial.T (R := A) n •
          (IsScalarTower.toAlgHom R A A[T;T⁻¹]).toLinearMap.rTensor M x := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := M) A
  rw [μ.mem_cocharacterWeightSpace_iff_endOfPoint,
    ← Comodule.endOfPoint_liftEquiv_one_tmul_eq_tmul_iff, Equiv.apply_symm_apply]

/-- The tensor grading of scalar extension to `A` by the weight spaces of a cocharacter
`μ : A ⊗[R] H →ₐc[A] A[T;T⁻¹]`. -/
noncomputable def _root_.BialgHom.toTensorGrading (μ : A ⊗[R] H →ₐc[A] A[T;T⁻¹]) :
    TensorGrading.{u, v} R H A where
  piece M n :=
    letI := Comodule.baseChange (R := R) (H := H) (M := M) A
    μ.cocharacterWeightSpace (A ⊗[R] M) n
  isInternal M :=
    letI := Comodule.baseChange (R := R) (H := H) (M := M) A
    μ.isInternal_cocharacterWeightSpace (A ⊗[R] M)
  map_mem {M N} g _ _ hx := by
    let _ := Comodule.baseChange (R := R) (H := H) (M := M) A
    let _ := Comodule.baseChange (R := R) (H := H) (M := N) A
    have h := μ.map_mem_cocharacterWeightSpace (Comodule.Hom.baseChange A g.hom) hx
    rwa [← Comodule.Hom.coe_toLinearMap, Comodule.Hom.baseChange_toLinearMap] at h
  tmul_mem {M N i j x y} hx hy := by
    rw [mem_weightSpace_iff] at hx hy ⊢
    let _ : Comodule R H (M ⊗[R] N) := Comodule.tensor R H M N
    have h := LinearMap.congr_fun (Comodule.endOfPoint_tensor (V := M) (W := N)
      ((AlgHom.liftEquiv R A H A[T;T⁻¹]).symm μ.toAlgHom))
      ((IsScalarTower.toAlgHom R A A[T;T⁻¹]).toLinearMap.rTensor M x ⊗ₜ
        (IsScalarTower.toAlgHom R A A[T;T⁻¹]).toLinearMap.rTensor N y)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, hx, hy,
      TensorProduct.smul_tmul_smul, map_smul, ← LaurentPolynomial.T_add,
      LinearEquiv.coe_toLinearMap, AlgHom.distribBaseChange_symm_rTensor_tmul] at h
    exact h.symm

/-- A vector has degree `n` for the tensor grading of `μ` exactly when the morphism of algebras
`H →ₐ[R] A[T;T⁻¹]` given by `μ` acts on its image in `A[T;T⁻¹] ⊗[R] M` as multiplication by `Tⁿ`. -/
theorem _root_.BialgHom.mem_piece_toTensorGrading_iff (μ : A ⊗[R] H →ₐc[A] A[T;T⁻¹])
    {M : FGComoduleCat.{u, v, u} R H} {n : ℤ} {x : A ⊗[R] M} :
    x ∈ μ.toTensorGrading.piece M n ↔
      Comodule.endOfPoint M ((AlgHom.liftEquiv R A H A[T;T⁻¹]).symm μ.toAlgHom)
          ((IsScalarTower.toAlgHom R A A[T;T⁻¹]).toLinearMap.rTensor M x) =
        LaurentPolynomial.T (R := A) n •
          (IsScalarTower.toAlgHom R A A[T;T⁻¹]).toLinearMap.rTensor M x :=
  mem_weightSpace_iff μ

/-- The pieces of the tensor grading of `μ` are the weight spaces of `μ` on the base-changed
comodules. -/
@[simp]
theorem _root_.BialgHom.piece_toTensorGrading (μ : A ⊗[R] H →ₐc[A] A[T;T⁻¹])
    (M : FGComoduleCat.{u, v, u} R H) (n : ℤ) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) A
    μ.toTensorGrading.piece M n = μ.cocharacterWeightSpace (A ⊗[R] M) n :=
  (rfl)

end OfCocharacter

section Equivalence

variable {k H A : Type u} [CommRing k] [IsNoetherianRing k] [Semiring H] [HopfAlgebra k H]
  [Module.Flat k H] [CommSemiring A] [Algebra k A]

/-- The morphism of algebras `H →ₐ[k] A[T;T⁻¹]` that acts in degree `n` as multiplication by
`Tⁿ`. -/
private noncomputable def point (G : TensorGrading.{u, u} k H A) : WithConv (H →ₐ[k] A[T;T⁻¹]) :=
  Tannaka.reconstructedPoint k H A[T;T⁻¹]
    (G.torusAut A[T;T⁻¹] (IsScalarTower.toAlgHom k A A[T;T⁻¹]) (LaurentPolynomial.genericUnit A))

/-- The image of the point of `G` along `g` acts as the unit `g T`. -/
private theorem fgPointTensorIso_mapValue_point (G : TensorGrading.{u, u} k H A) {B : Type u}
    [CommSemiring B] [Algebra k B] (g : A[T;T⁻¹] →ₐ[k] B) :
    Tannaka.fgPointTensorIsoEquiv k H B (AlgHom.mapValue g G.point) =
      G.torusAut B (g.comp (IsScalarTower.toAlgHom k A A[T;T⁻¹]))
        (Units.map (g : A[T;T⁻¹] →* B) (LaurentPolynomial.genericUnit A)) := by
  rw [Tannaka.fgPointTensorIsoEquiv_apply, ← Tannaka.tensorAutMapValue_fgPointTensorIso, point,
    Tannaka.fgPointTensorIso_reconstructedPoint, tensorAutMapValue_torusAut]

private theorem mapValue_counit_point (G : TensorGrading.{u, u} k H A) :
    AlgHom.mapValue ((Bialgebra.counitAlgHom A A[T;T⁻¹]).restrictScalars k) G.point = 1 := by
  apply (Tannaka.fgPointTensorIsoEquiv k H A).injective
  rw [fgPointTensorIso_mapValue_point, map_one]
  convert map_one (G.torusAut A _)
  ext
  simp

private theorem mapValue_comul_point (G : TensorGrading.{u, u} k H A) :
    AlgHom.mapValue ((Bialgebra.comulAlgHom A A[T;T⁻¹]).restrictScalars k) G.point =
      AlgHom.mapValue ((Algebra.TensorProduct.includeLeft :
          A[T;T⁻¹] →ₐ[A] A[T;T⁻¹] ⊗[A] A[T;T⁻¹]).restrictScalars k) G.point *
        AlgHom.mapValue ((Algebra.TensorProduct.includeRight :
          A[T;T⁻¹] →ₐ[A] A[T;T⁻¹] ⊗[A] A[T;T⁻¹]).restrictScalars k) G.point := by
  apply (Tannaka.fgPointTensorIsoEquiv k H _).injective
  have hc (g : A[T;T⁻¹] →ₐ[A] A[T;T⁻¹] ⊗[A] A[T;T⁻¹]) :
      (g.restrictScalars k).comp (IsScalarTower.toAlgHom k A A[T;T⁻¹]) =
        IsScalarTower.toAlgHom k A (A[T;T⁻¹] ⊗[A] A[T;T⁻¹]) :=
    AlgHom.ext fun a ↦ g.commutes a
  rw [map_mul]
  simp only [fgPointTensorIso_mapValue_point, hc]
  rw [← map_mul]
  congr 1
  ext
  simp

/-- The cocharacter of a tensor grading of scalar extension to `A`: it acts on vectors of degree `n`
through `t ↦ tⁿ`. -/
noncomputable def toCocharacter (G : TensorGrading.{u, u} k H A) : A ⊗[k] H →ₐc[A] A[T;T⁻¹] :=
  BialgHom.ofAlgHom (AlgHom.liftEquiv k A H A[T;T⁻¹] G.point.ofConv)
    (WithConv.toConv_injective <| by
      rw [← AlgHom.baseChangePointsMulEquiv_apply_ofConv, ← AlgHom.mapValue_apply,
        AlgHom.mapValue_baseChangePointsMulEquiv, mapValue_counit_point, map_one,
        Bialgebra.toConv_counitAlgHom])
    (WithConv.toConv_injective <| by
      rw [AlgHom.toConv_comp_comulAlgHom, Algebra.TensorProduct.map_comp_includeLeft,
        Algebra.TensorProduct.map_comp_includeRight]
      simp only [← AlgHom.baseChangePointsMulEquiv_apply_ofConv, ← AlgHom.mapValue_apply,
        AlgHom.mapValue_baseChangePointsMulEquiv]
      rw [mapValue_comul_point, map_mul])

private theorem liftEquiv_symm_toCocharacter (G : TensorGrading.{u, u} k H A) :
    (AlgHom.liftEquiv k A H A[T;T⁻¹]).symm G.toCocharacter.toAlgHom = G.point.ofConv :=
  (AlgHom.liftEquiv k A H A[T;T⁻¹]).symm_apply_apply _

/-- A tensor grading is the grading by the weight spaces of its cocharacter. -/
@[simp]
theorem toTensorGrading_toCocharacter (G : TensorGrading.{u, u} k H A) :
    G.toCocharacter.toTensorGrading = G := by
  refine (ext_of_le fun M n x hx ↦ ?_).symm
  rw [BialgHom.mem_piece_toTensorGrading_iff, liftEquiv_symm_toCocharacter, point,
    Tannaka.endOfPoint_reconstructedPoint, G.scalarExtensionComponent_torusAut_rTensor _ _ hx,
    LaurentPolynomial.genericUnit_zpow_val]

/-- A cocharacter is recovered from the tensor grading by its weight spaces. -/
@[simp]
theorem _root_.BialgHom.toCocharacter_toTensorGrading (μ : A ⊗[k] H →ₐc[A] A[T;T⁻¹]) :
    μ.toTensorGrading.toCocharacter = μ := by
  suffices h : toConv ((AlgHom.liftEquiv k A H A[T;T⁻¹]).symm μ.toAlgHom) =
      μ.toTensorGrading.point from
    BialgHom.coe_toAlgHom_injective <| (AlgHom.liftEquiv k A H A[T;T⁻¹]).symm.injective <| by
      rw [liftEquiv_symm_toCocharacter, ← h, ofConv_toConv]
  apply (Tannaka.fgPointTensorIsoEquiv k H _).injective
  rw [point, ← Tannaka.fgPointTensorIsoEquiv_symm_apply, MulEquiv.apply_symm_apply]
  refine Tannaka.scalarExtensionComponent_ext _ _ _ _ _ fun M ↦
    μ.toTensorGrading.linearMap_ext (IsScalarTower.toAlgHom k A A[T;T⁻¹]) fun n x hx ↦ ?_
  rw [scalarExtensionComponent_torusAut_rTensor _ _ _ hx, LaurentPolynomial.genericUnit_zpow_val,
    Tannaka.fgPointTensorIsoEquiv_apply, Tannaka.scalarExtensionComponent_fgPointTensorIso,
    Comodule.pointsAction_toLinearMap, ofConv_toConv]
  exact μ.mem_piece_toTensorGrading_iff.1 hx

/-- **Tensor gradings are cocharacters.** For a flat Hopf algebra `H` over a noetherian ring `k`
and a commutative `k`-algebra `A`, the tensor gradings of scalar extension to `A` on the finite
`H`-comodules correspond to the cocharacters `A ⊗[k] H →ₐc[A] A[T;T⁻¹]`. When `H` is commutative,
these are the cocharacters of the base change of `Spec H` to `A`. -/
noncomputable def cocharacterEquiv :
    TensorGrading.{u, u} k H A ≃ (A ⊗[k] H →ₐc[A] A[T;T⁻¹]) where
  toFun := toCocharacter
  invFun := BialgHom.toTensorGrading
  left_inv := toTensorGrading_toCocharacter
  right_inv := BialgHom.toCocharacter_toTensorGrading

/-- The correspondence sends a tensor grading to its cocharacter. -/
@[simp]
theorem cocharacterEquiv_apply (G : TensorGrading.{u, u} k H A) :
    cocharacterEquiv G = G.toCocharacter :=
  (rfl)

/-- The inverse correspondence sends a cocharacter to the grading by its weight spaces. -/
@[simp]
theorem cocharacterEquiv_symm_apply (μ : A ⊗[k] H →ₐc[A] A[T;T⁻¹]) :
    cocharacterEquiv.symm μ = μ.toTensorGrading :=
  (rfl)

/-- The weight spaces of the cocharacter of a tensor grading are the pieces of the grading. -/
@[simp]
theorem cocharacterWeightSpace_toCocharacter (G : TensorGrading.{u, u} k H A)
    (M : FGComoduleCat.{u, u, u} k H) (n : ℤ) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) A
    G.toCocharacter.cocharacterWeightSpace (A ⊗[k] M) n = G.piece M n := by
  rw [← BialgHom.piece_toTensorGrading, toTensorGrading_toCocharacter]

end Equivalence

end TensorGrading

end TauCeti
