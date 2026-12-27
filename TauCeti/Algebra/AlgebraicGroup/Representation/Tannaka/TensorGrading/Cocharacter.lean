/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.TensorGrading.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Equivalence

/-!
# Tensor gradings and cocharacters

Let `H` be a bialgebra over a commutative semiring `R` and `A` a commutative `R`-algebra. A
cocharacter of the base change of `Spec H` to `A`, given by a morphism of bialgebras
`μ : A ⊗[R] H →ₐc[A] A[T;T⁻¹]`, decomposes every scalar extension `A ⊗[R] M` of a finite comodule
into weight spaces. These form a tensor grading, `TauCeti.TensorGrading.ofCocharacter μ`.

If `H` is a flat Hopf algebra over a noetherian ring, every tensor grading arises in this way from a
unique cocharacter (`TauCeti.TensorGrading.cocharacterEquiv`). The unit `T` of `A[T;T⁻¹]` acts on
scalar extension to `A[T;T⁻¹]` by multiplication by `Tⁿ` in degree `n`. By Tannakian reconstruction
this tensor automorphism is the action of an `A[T;T⁻¹]`-valued point of `Spec H`, which is the
cocharacter as a morphism of schemes. It is a homomorphism because the action of units attached to a
tensor grading is multiplicative and natural.

## Main declarations

* `TauCeti.TensorGrading.piece_tensorUnit_zero` and
  `TauCeti.TensorGrading.piece_tensorUnit_eq_bot`: the tensor unit is homogeneous of degree `0`.
* `TauCeti.TensorGrading.ofCocharacter`: the tensor grading by the weight spaces of a cocharacter,
  with `TauCeti.TensorGrading.mem_piece_ofCocharacter_iff`: a vector has degree `n` exactly when the
  cocharacter acts on it by `Tⁿ`.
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

section Unit

variable {A : Type u} [CommSemiring A]

/-- The unit `T` of the ring of Laurent polynomials. -/
private noncomputable def tUnit (A : Type u) [CommSemiring A] : A[T;T⁻¹]ˣ :=
  (AddMonoidAlgebra.of A ℤ).toHomUnits (Multiplicative.ofAdd 1)

private theorem coe_tUnit_zpow (n : ℤ) :
    ((tUnit A ^ n : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) = LaurentPolynomial.T n := by
  rw [tUnit, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, MonoidHom.coe_toHomUnits,
    AddMonoidAlgebra.of_apply, toAdd_ofAdd, LaurentPolynomial.T]

private theorem coe_tUnit : (tUnit A : A[T;T⁻¹]) = LaurentPolynomial.T 1 := by
  simpa using coe_tUnit_zpow (A := A) 1

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H] [Algebra R A]

/-- The tensor unit has no vectors of nonzero degree. -/
theorem piece_tensorUnit_eq_bot (G : TensorGrading.{u, v} R H A) {n : ℤ} (hn : n ≠ 0) :
    G.piece (𝟙_ (FGComoduleCat.{u, v, u} R H)) n = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  have h := G.scalarExtensionComponent_torusAut_rTensor
    (IsScalarTower.toAlgHom R A A[T;T⁻¹]) (tUnit A) hx
  rw [Tannaka.scalarExtensionComponent_tensorUnit, LinearMap.id_apply, coe_tUnit_zpow] at h
  -- Read in `A[T;T⁻¹]`, this says `C a = T n * C a` for the scalar `a` corresponding to `x`.
  obtain ⟨a, rfl⟩ := (TensorProduct.rid R A).symm.surjective x
  have ha : LaurentPolynomial.C a = LaurentPolynomial.C a * LaurentPolynomial.T n := by
    simpa [TensorProduct.smul_tmul', LaurentPolynomial.T_mul] using
      congrArg (TensorProduct.rid R A[T;T⁻¹]) h
  have ha0 : a = 0 := by
    simpa [← LaurentPolynomial.single_eq_C_mul_T, Finsupp.single_apply, hn] using
      congrArg (fun p : A[T;T⁻¹] ↦ p.coeff 0) ha
  simp [ha0]

/-- The tensor unit is homogeneous of degree `0`. -/
theorem piece_tensorUnit_zero (G : TensorGrading.{u, v} R H A) :
    G.piece (𝟙_ (FGComoduleCat.{u, v, u} R H)) 0 = ⊤ := by
  rw [← (G.isInternal _).submodule_iSup_eq_top]
  exact le_antisymm (le_iSup (G.piece _) 0) <| iSup_le fun n ↦ by
    obtain rfl | hn := eq_or_ne n 0
    · exact le_rfl
    · exact (G.piece_tensorUnit_eq_bot hn).trans_le bot_le

end Unit

section OfCocharacter

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H]
  {A : Type u} [CommSemiring A] [Algebra R A]

/-- A vector of the base-changed comodule has weight `n` exactly when the point of `Spec H` given by
the cocharacter acts on its image by `Tⁿ`. -/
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
noncomputable def ofCocharacter (μ : A ⊗[R] H →ₐc[A] A[T;T⁻¹]) : TensorGrading.{u, v} R H A where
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

/-- A vector has degree `n` for the tensor grading of `μ` exactly when the `A[T;T⁻¹]`-valued point
of `Spec H` given by `μ` acts on its image in `A[T;T⁻¹] ⊗[R] M` as multiplication by `Tⁿ`. -/
theorem mem_piece_ofCocharacter_iff (μ : A ⊗[R] H →ₐc[A] A[T;T⁻¹])
    {M : FGComoduleCat.{u, v, u} R H} {n : ℤ} {x : A ⊗[R] M} :
    x ∈ (ofCocharacter μ).piece M n ↔
      Comodule.endOfPoint M ((AlgHom.liftEquiv R A H A[T;T⁻¹]).symm μ.toAlgHom)
          ((IsScalarTower.toAlgHom R A A[T;T⁻¹]).toLinearMap.rTensor M x) =
        LaurentPolynomial.T (R := A) n •
          (IsScalarTower.toAlgHom R A A[T;T⁻¹]).toLinearMap.rTensor M x :=
  mem_weightSpace_iff μ

/-- The pieces of the tensor grading of `μ` are the weight spaces of `μ` on the base-changed
comodules. -/
theorem piece_ofCocharacter (μ : A ⊗[R] H →ₐc[A] A[T;T⁻¹])
    (M : FGComoduleCat.{u, v, u} R H) (n : ℤ) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) A
    (ofCocharacter μ).piece M n = μ.cocharacterWeightSpace (A ⊗[R] M) n :=
  (rfl)

end OfCocharacter

section Equivalence

variable {k H A : Type u} [CommRing k] [IsNoetherianRing k] [Semiring H] [HopfAlgebra k H]
  [Module.Flat k H] [CommSemiring A] [Algebra k A]

/-- The `A[T;T⁻¹]`-valued point of `Spec H` that acts in degree `n` as multiplication by `Tⁿ`. -/
private noncomputable def point (G : TensorGrading.{u, u} k H A) : WithConv (H →ₐ[k] A[T;T⁻¹]) :=
  Tannaka.reconstructedPoint k H A[T;T⁻¹]
    (G.torusAut A[T;T⁻¹] (IsScalarTower.toAlgHom k A A[T;T⁻¹]) (tUnit A))

/-- The image of the point of `G` along `g` acts as the unit `g T`. -/
private theorem fgPointTensorIso_mapValue_point (G : TensorGrading.{u, u} k H A) {B : Type u}
    [CommSemiring B] [Algebra k B] (g : A[T;T⁻¹] →ₐ[k] B) :
    Tannaka.fgPointTensorIsoEquiv k H B (AlgHom.mapValue g G.point) =
      G.torusAut B (g.comp (IsScalarTower.toAlgHom k A A[T;T⁻¹]))
        (Units.map (g : A[T;T⁻¹] →* B) (tUnit A)) := by
  rw [Tannaka.fgPointTensorIsoEquiv_apply, ← Tannaka.tensorAutMapValue_fgPointTensorIso, point,
    Tannaka.fgPointTensorIso_reconstructedPoint, tensorAutMapValue_torusAut]

private theorem mapValue_counit_point (G : TensorGrading.{u, u} k H A) :
    AlgHom.mapValue ((Bialgebra.counitAlgHom A A[T;T⁻¹]).restrictScalars k) G.point = 1 := by
  apply (Tannaka.fgPointTensorIsoEquiv k H A).injective
  rw [fgPointTensorIso_mapValue_point, map_one]
  convert map_one (G.torusAut A _)
  ext
  simp [coe_tUnit]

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
  rw [map_mul, fgPointTensorIso_mapValue_point, fgPointTensorIso_mapValue_point,
    fgPointTensorIso_mapValue_point, hc, hc, hc, ← map_mul]
  congr 1
  ext
  simp [coe_tUnit]

omit [IsNoetherianRing k] [Module.Flat k H] in
private theorem toConv_comp_liftEquiv {B : Type u} [CommSemiring B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] (g : A[T;T⁻¹] →ₐ[A] B) (p : WithConv (H →ₐ[k] A[T;T⁻¹])) :
    toConv (g.comp (AlgHom.liftEquiv k A H A[T;T⁻¹] p.ofConv)) =
      AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (g.restrictScalars k) p) := by
  apply WithConv.ofConv_injective
  apply (AlgHom.liftEquiv k A H B).symm.injective
  ext x
  simp

/-- The cocharacter of a tensor grading of scalar extension to `A`: it acts on vectors of degree `n`
through `t ↦ tⁿ`. -/
noncomputable def toCocharacter (G : TensorGrading.{u, u} k H A) : A ⊗[k] H →ₐc[A] A[T;T⁻¹] :=
  BialgHom.ofAlgHom (AlgHom.liftEquiv k A H A[T;T⁻¹] G.point.ofConv)
    (WithConv.toConv_injective <| by
      rw [toConv_comp_liftEquiv, mapValue_counit_point, map_one, Bialgebra.toConv_counitAlgHom])
    (WithConv.toConv_injective <| by
      rw [AlgHom.toConv_comp_comulAlgHom, Algebra.TensorProduct.map_comp_includeLeft,
        Algebra.TensorProduct.map_comp_includeRight, toConv_comp_liftEquiv, toConv_comp_liftEquiv,
        toConv_comp_liftEquiv, mapValue_comul_point, map_mul])

private theorem liftEquiv_symm_toCocharacter (G : TensorGrading.{u, u} k H A) :
    (AlgHom.liftEquiv k A H A[T;T⁻¹]).symm G.toCocharacter.toAlgHom = G.point.ofConv :=
  (AlgHom.liftEquiv k A H A[T;T⁻¹]).symm_apply_apply _

/-- A tensor grading is the grading by the weight spaces of its cocharacter. -/
@[simp]
theorem ofCocharacter_toCocharacter (G : TensorGrading.{u, u} k H A) :
    ofCocharacter G.toCocharacter = G := by
  refine (ext_of_le fun M n x hx ↦ ?_).symm
  rw [mem_piece_ofCocharacter_iff, liftEquiv_symm_toCocharacter, point,
    Tannaka.endOfPoint_reconstructedPoint, G.scalarExtensionComponent_torusAut_rTensor _ _ hx,
    coe_tUnit_zpow]

/-- A cocharacter is recovered from the tensor grading by its weight spaces. -/
@[simp]
theorem toCocharacter_ofCocharacter (μ : A ⊗[k] H →ₐc[A] A[T;T⁻¹]) :
    (ofCocharacter μ).toCocharacter = μ := by
  suffices h : toConv ((AlgHom.liftEquiv k A H A[T;T⁻¹]).symm μ.toAlgHom) =
      (ofCocharacter μ).point from
    BialgHom.coe_toAlgHom_injective <| (AlgHom.liftEquiv k A H A[T;T⁻¹]).symm.injective <| by
      rw [liftEquiv_symm_toCocharacter, ← h, ofConv_toConv]
  apply (Tannaka.fgPointTensorIsoEquiv k H _).injective
  rw [point, ← Tannaka.fgPointTensorIsoEquiv_symm_apply, MulEquiv.apply_symm_apply]
  refine Tannaka.scalarExtensionComponent_ext _ _ _ _ _ fun M ↦
    (ofCocharacter μ).linearMap_ext (IsScalarTower.toAlgHom k A A[T;T⁻¹]) fun n x hx ↦ ?_
  rw [scalarExtensionComponent_torusAut_rTensor _ _ _ hx, coe_tUnit_zpow,
    Tannaka.fgPointTensorIsoEquiv_apply, Tannaka.scalarExtensionComponent_fgPointTensorIso,
    Comodule.pointsAction_toLinearMap, ofConv_toConv]
  exact (mem_piece_ofCocharacter_iff μ).1 hx

/-- **Tensor gradings are cocharacters.** For a flat Hopf algebra `H` over a noetherian ring `k`
and a commutative `k`-algebra `A`, the tensor gradings of scalar extension to `A` on the finite
`H`-comodules correspond to the cocharacters of the base change of `Spec H` to `A`. -/
noncomputable def cocharacterEquiv :
    TensorGrading.{u, u} k H A ≃ (A ⊗[k] H →ₐc[A] A[T;T⁻¹]) where
  toFun := toCocharacter
  invFun := ofCocharacter
  left_inv := ofCocharacter_toCocharacter
  right_inv := toCocharacter_ofCocharacter

/-- The correspondence sends a tensor grading to its cocharacter. -/
@[simp]
theorem cocharacterEquiv_apply (G : TensorGrading.{u, u} k H A) :
    cocharacterEquiv G = G.toCocharacter :=
  (rfl)

/-- The inverse correspondence sends a cocharacter to the grading by its weight spaces. -/
@[simp]
theorem cocharacterEquiv_symm_apply (μ : A ⊗[k] H →ₐc[A] A[T;T⁻¹]) :
    cocharacterEquiv.symm μ = ofCocharacter μ :=
  (rfl)

/-- The weight spaces of the cocharacter of a tensor grading are the pieces of the grading. -/
theorem cocharacterWeightSpace_toCocharacter (G : TensorGrading.{u, u} k H A)
    (M : FGComoduleCat.{u, u, u} k H) (n : ℤ) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) A
    G.toCocharacter.cocharacterWeightSpace (A ⊗[k] M) n = G.piece M n := by
  rw [← piece_ofCocharacter, ofCocharacter_toCocharacter]

end Equivalence

end TensorGrading

end TauCeti
