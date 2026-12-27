/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Prod.Map
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Induced
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Unit
import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Lift

/-!
# Unitaries between interior tensor products

Let `E`, `E'` be right Hilbert `B`-modules and `(F, φ)` a Hilbert `A`-module with a left action of
`B`. This file constructs three natural module unitaries:

* `U ⊗ 1 : E ⊗_B F ≅ E' ⊗_B F` for a module unitary `U : E ≅ E'`;
* the distributivity `(E ⊕ E') ⊗_B F ≅ (E ⊗_B F) ⊕ (E' ⊗_B F)`;
* the composition of changes of coefficients `(E ⊗_B C) ⊗_C F ≅ E ⊗_B F`, `x ⊗ c ⊗ y ↦ x ⊗ χ(c) y`,
  for a `⋆`-homomorphism `ψ : B → C` and a left action `χ` of `C` on `F`, where `B` acts on `C`
  through `ψ` and on `F` through `χ ∘ ψ`. Neither `ψ` nor `χ` need be nondegenerate.

## Main declarations

* `TauCeti.InteriorTensorProduct.rTensorUnitary`, `TauCeti.InteriorTensorProduct.prodUnitary` and
  `TauCeti.InteriorTensorProduct.compUnitary`, with their values on elementary tensors, their
  inverses and their conjugation action on the operators `T ⊗ 1`.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct WithCStarModule
open scoped CStarAlgebra WithCStarModule

namespace TauCeti.InteriorTensorProduct

open InteriorTensor

variable {A B E E' F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [CompleteSpace E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-! ### Unitaries of the first factor -/

section RTensor

variable (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

/-- The module unitary `U ⊗ 1 : E ⊗_B F ≅ E' ⊗_B F` of a module unitary `U : E ≅ E'`. -/
noncomputable def rTensorUnitary (U : CStarModuleUnitary Bᵐᵒᵖ E E') :
    CStarModuleUnitary A (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ) :=
  .ofAdjointableMap (rTensor φ U.toAdjointableMap)
    (by rw [adjoint_rTensor, ← rTensor_comp, U.adjoint_toAdjointableMap_comp_self,
      ← AdjointableMap.one_def, rTensor_one, AdjointableMap.one_def])
    (by rw [adjoint_rTensor, ← rTensor_comp, U.toAdjointableMap_comp_adjoint,
      ← AdjointableMap.one_def, rTensor_one, AdjointableMap.one_def])

@[simp]
theorem toAdjointableMap_rTensorUnitary (U : CStarModuleUnitary Bᵐᵒᵖ E E') :
    (rTensorUnitary φ U).toAdjointableMap = rTensor φ U.toAdjointableMap :=
  CStarModuleUnitary.toAdjointableMap_ofAdjointableMap ..

@[simp]
theorem rTensorUnitary_tmul (U : CStarModuleUnitary Bᵐᵒᵖ E E') (x : E) (y : F) :
    rTensorUnitary φ U (tmul E φ x y) = tmul E' φ (U x) y := by
  rw [← CStarModuleUnitary.toAdjointableMap_apply, toAdjointableMap_rTensorUnitary, rTensor_tmul,
    CStarModuleUnitary.toAdjointableMap_apply]

@[simp]
theorem symm_rTensorUnitary (U : CStarModuleUnitary Bᵐᵒᵖ E E') :
    (rTensorUnitary φ U).symm = rTensorUnitary φ U.symm :=
  CStarModuleUnitary.toAdjointableMap_injective <| by
    rw [← CStarModuleUnitary.adjoint_toAdjointableMap, toAdjointableMap_rTensorUnitary,
      toAdjointableMap_rTensorUnitary, adjoint_rTensor, U.adjoint_toAdjointableMap]

/-- Conjugation by `U ⊗ 1` is `T ⊗ 1 ↦ (U T U⁻¹) ⊗ 1`. -/
@[simp]
theorem conjStarAlgEquiv_rTensorUnitary (U : CStarModuleUnitary Bᵐᵒᵖ E E')
    (T : AdjointableMap Bᵐᵒᵖ E E) :
    (rTensorUnitary φ U).conjStarAlgEquiv (rTensor φ T) = rTensor φ (U.conjStarAlgEquiv T) := by
  rw [CStarModuleUnitary.conjStarAlgEquiv_apply, CStarModuleUnitary.conjStarAlgEquiv_apply,
    symm_rTensorUnitary, toAdjointableMap_rTensorUnitary, toAdjointableMap_rTensorUnitary,
    rTensor_comp, rTensor_comp]

end RTensor

/-! ### Distributivity over direct sums -/

section Prod

variable (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

variable (E E') in
/-- The map underlying `prodUnitary`: `z ↦ ((p₁ ⊗ 1) z, (p₂ ⊗ 1) z)` for the coordinate
projections `p₁`, `p₂`. -/
private noncomputable def prodFun : AdjointableMap A (InteriorTensorProduct C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E × E') φ)
    C⋆ᵐᵒᵈ(A, InteriorTensorProduct E φ × InteriorTensorProduct E' φ) :=
  (AdjointableMap.inl A _ _).comp (rTensor φ (AdjointableMap.inl Bᵐᵒᵖ E E').adjoint) +
    (AdjointableMap.inr A _ _).comp (rTensor φ (AdjointableMap.inr Bᵐᵒᵖ E E').adjoint)

private theorem adjoint_prodFun : (prodFun E E' φ).adjoint =
    (rTensor φ (AdjointableMap.inl Bᵐᵒᵖ E E')).comp (AdjointableMap.inl A _ _).adjoint +
      (rTensor φ (AdjointableMap.inr Bᵐᵒᵖ E E')).comp (AdjointableMap.inr A _ _).adjoint := by
  simp [prodFun, AdjointableMap.adjoint_comp]

private theorem prodFun_apply (z : InteriorTensorProduct C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E × E') φ) :
    prodFun E E' φ z = (equiv A _).symm (rTensor φ (AdjointableMap.inl Bᵐᵒᵖ E E').adjoint z,
      rTensor φ (AdjointableMap.inr Bᵐᵒᵖ E E').adjoint z) :=
  (equiv A _).injective <| Prod.ext (by simp [prodFun]) (by simp [prodFun])

variable (E E') in
/-- The distributivity unitary `(E ⊕ E') ⊗_B F ≅ (E ⊗_B F) ⊕ (E' ⊗_B F)`,
`(x, x') ⊗ y ↦ (x ⊗ y, x' ⊗ y)`. -/
noncomputable def prodUnitary : CStarModuleUnitary A (InteriorTensorProduct C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E × E') φ)
    C⋆ᵐᵒᵈ(A, InteriorTensorProduct E φ × InteriorTensorProduct E' φ) :=
  .ofAdjointableMap (prodFun E E' φ)
    (by
      have h : (rTensor φ (AdjointableMap.inl Bᵐᵒᵖ E E')).comp
          (rTensor φ (AdjointableMap.inl Bᵐᵒᵖ E E').adjoint) +
          (rTensor φ (AdjointableMap.inr Bᵐᵒᵖ E E')).comp
            (rTensor φ (AdjointableMap.inr Bᵐᵒᵖ E E').adjoint) = 1 := by
        rw [← rTensor_comp, ← rTensor_comp, ← rTensor_add,
          AdjointableMap.inl_comp_adjoint_add_inr_comp_adjoint, ← AdjointableMap.one_def,
          rTensor_one]
      refine AdjointableMap.ext fun z ↦ ?_
      simpa [adjoint_prodFun, prodFun_apply] using DFunLike.congr_fun h z)
    (by
      have h₁ : (rTensor φ (AdjointableMap.inl Bᵐᵒᵖ E E').adjoint).comp
          (rTensor φ (AdjointableMap.inl Bᵐᵒᵖ E E')) = 1 := by
        rw [← rTensor_comp, AdjointableMap.adjoint_inl_comp_inl, ← AdjointableMap.one_def,
          rTensor_one]
      have h₂ : (rTensor φ (AdjointableMap.inr Bᵐᵒᵖ E E').adjoint).comp
          (rTensor φ (AdjointableMap.inr Bᵐᵒᵖ E E')) = 1 := by
        rw [← rTensor_comp, AdjointableMap.adjoint_inr_comp_inr, ← AdjointableMap.one_def,
          rTensor_one]
      have h₃ : (rTensor φ (AdjointableMap.inr Bᵐᵒᵖ E E').adjoint).comp
          (rTensor φ (AdjointableMap.inl Bᵐᵒᵖ E E')) = 0 := by
        rw [← rTensor_comp, AdjointableMap.adjoint_inr_comp_inl, rTensor_zero]
      have h₄ : (rTensor φ (AdjointableMap.inl Bᵐᵒᵖ E E').adjoint).comp
          (rTensor φ (AdjointableMap.inr Bᵐᵒᵖ E E')) = 0 := by
        rw [← rTensor_comp, AdjointableMap.adjoint_inl_comp_inr, rTensor_zero]
      refine AdjointableMap.ext fun z ↦ (equiv A _).injective <| Prod.ext ?_ ?_
      · simpa [adjoint_prodFun, prodFun_apply] using congr($(DFunLike.congr_fun h₁ z.1) +
          $(DFunLike.congr_fun h₄ z.2))
      · simpa [adjoint_prodFun, prodFun_apply] using congr($(DFunLike.congr_fun h₃ z.1) +
          $(DFunLike.congr_fun h₂ z.2)))

/-- The coordinates of the distributivity unitary are `p₁ ⊗ 1` and `p₂ ⊗ 1`, for the coordinate
projections `p₁`, `p₂`. -/
theorem prodUnitary_apply (z : InteriorTensorProduct C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E × E') φ) :
    prodUnitary E E' φ z = (equiv A _).symm (rTensor φ (AdjointableMap.inl Bᵐᵒᵖ E E').adjoint z,
      rTensor φ (AdjointableMap.inr Bᵐᵒᵖ E E').adjoint z) :=
  (CStarModuleUnitary.ofAdjointableMap_apply ..).trans (prodFun_apply φ z)

@[simp]
theorem prodUnitary_tmul (x : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, E × E')) (y : F) :
    prodUnitary E E' φ (tmul _ φ x y) = (equiv A _).symm (tmul E φ x.1 y, tmul E' φ x.2 y) := by
  simp [prodUnitary_apply]

/-- The inverse of the distributivity unitary is `(z, z') ↦ (i₁ ⊗ 1) z + (i₂ ⊗ 1) z'`, for the
coordinate inclusions `i₁`, `i₂`. -/
theorem symm_prodUnitary_apply
    (z : C⋆ᵐᵒᵈ(A, InteriorTensorProduct E φ × InteriorTensorProduct E' φ)) :
    (prodUnitary E E' φ).symm z = rTensor φ (AdjointableMap.inl Bᵐᵒᵖ E E') z.1 +
      rTensor φ (AdjointableMap.inr Bᵐᵒᵖ E E') z.2 := by
  simp [prodUnitary, adjoint_prodFun]

/-- Conjugation by the distributivity unitary carries `(T ⊕ T') ⊗ 1` to `(T ⊗ 1) ⊕ (T' ⊗ 1)`. -/
@[simp]
theorem conjStarAlgEquiv_prodUnitary_rTensor_prodMap (T : AdjointableMap Bᵐᵒᵖ E E)
    (T' : AdjointableMap Bᵐᵒᵖ E' E') :
    (prodUnitary E E' φ).conjStarAlgEquiv (rTensor φ (.prodMap T T')) =
      .prodMap (rTensor φ T) (rTensor φ T') := by
  have h : (prodUnitary E E' φ).toAdjointableMap.comp (rTensor φ (.prodMap T T')) =
      (AdjointableMap.prodMap (rTensor φ T) (rTensor φ T')).comp
        (prodUnitary E E' φ).toAdjointableMap :=
    AdjointableMap.toContinuousLinearMap_injective <| ext fun x y ↦ by simp
  exact AdjointableMap.ext fun z ↦ by
    simpa using DFunLike.congr_fun h ((prodUnitary E E' φ).symm z)

end Prod

/-! ### Composition of changes of coefficients -/

section Comp

omit [CompleteSpace E] [CompleteSpace E']

variable {C : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  (ψ : B →⋆ₙₐ[ℂ] C) (χ : C →⋆ₙₐ[ℂ] AdjointableMap A F F)

variable (E) in
/-- The bilinear map `(x, c) ↦ x ⊗ χ(c) y`, for a fixed `y : F`. -/
private noncomputable def compAux (y : F) :
    E →ₗ[ℂ] C →ₗ[ℂ] InteriorTensorProduct E (χ.comp ψ) :=
  LinearMap.mk₂ ℂ (fun x c ↦ tmul E (χ.comp ψ) x (χ c y))
    (fun _ _ _ ↦ add_tmul _ _ _) (fun _ _ _ ↦ (smul_tmul' _ _ _).symm)
    (fun x c c' ↦ by rw [map_add, _root_.add_apply, tmul_add])
    (fun a x c ↦ by rw [map_smul, _root_.smul_apply, tmul_smul])

omit [PartialOrder C] [StarOrderedRing C] in
private theorem compAux_apply (y : F) (x : E) (c : C) :
    compAux E ψ χ y x c = tmul E (χ.comp ψ) x (χ c y) := by
  simp [compAux]

/-- `⟨x ⊗ χ(c) y, x' ⊗ χ(c') y'⟩ = ⟨y, χ(⟨x ⊗ c, x' ⊗ c'⟩) y'⟩`. -/
private theorem inner_compAux (y y' : F) (t t' : E ⊗[ℂ] C) :
    inner A (TensorProduct.lift (compAux E ψ χ y) t) (TensorProduct.lift (compAux E ψ χ y') t') =
      inner A y (χ (unop (innerForm ((AdjointableMap.mulLeftStarHom C).comp ψ) t t')) y') := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, PosSemidefCStarModule.inner_add_left, LinearMap.add_apply, unop_add,
      _root_.add_apply, PosSemidefCStarModule.inner_add_right, h₁, h₂]
  | tmul x c =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add, unop_add, _root_.add_apply, PosSemidefCStarModule.inner_add_right,
        h₁, h₂]
    | tmul x' c' =>
      rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, compAux_apply, compAux_apply,
        inner_tmul_tmul, innerForm_tmul_tmul, AdjointableMap.inner_map_apply_left]
      simp [map_mul, map_star, mul_apply_eq_comp, CStarModule.inner_mulOpposite]

variable [CompleteSpace F]

private theorem norm_compAux_le (y : F) (t : E ⊗[ℂ] C) : ‖TensorProduct.lift (compAux E ψ χ y) t‖ ≤
    ‖y‖ * ‖ofTensor E ((AdjointableMap.mulLeftStarHom C).comp ψ) t‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [CStarModule.norm_sq_eq A, inner_compAux, mul_pow,
    CStarModule.norm_sq_eq Cᵐᵒᵖ (x := ofTensor E _ t),
    inner_ofTensor_ofTensor]
  refine (CStarModule.norm_inner_le F).trans ?_
  refine (mul_le_mul_of_nonneg_left (AdjointableMap.le_opNorm _ _) (norm_nonneg _)).trans ?_
  have h := NonUnitalStarAlgHom.norm_apply_le χ
    (unop (innerForm ((AdjointableMap.mulLeftStarHom C).comp ψ) t t))
  rw [norm_unop] at h
  calc _ ≤ ‖y‖ * (‖innerForm ((AdjointableMap.mulLeftStarHom C).comp ψ) t t‖ * ‖y‖) := by
        gcongr
    _ = _ := by ring

variable (E) in
/-- The map `z ↦ z ⊗ y`, `x ⊗ c ↦ x ⊗ χ(c) y`, on `E ⊗_B C`, for a fixed `y : F`. -/
private noncomputable def compMap (y : F) :
    InteriorTensorProduct E ((AdjointableMap.mulLeftStarHom C).comp ψ) →L[ℂ]
      InteriorTensorProduct E (χ.comp ψ) :=
  lift (compAux E ψ χ y) ‖y‖ (norm_compAux_le ψ χ y)

private theorem compMap_ofTensor (y : F) (t : E ⊗[ℂ] C) :
    compMap E ψ χ y (ofTensor E _ t) = TensorProduct.lift (compAux E ψ χ y) t :=
  lift_ofTensor ..

private theorem compMap_tmul (y : F) (x : E) (c : C) :
    compMap E ψ χ y (tmul E _ x c) = tmul E (χ.comp ψ) x (χ c y) := by
  rw [compMap, lift_tmul, compAux_apply]

private theorem inner_compMap (y y' : F)
    (z z' : InteriorTensorProduct E ((AdjointableMap.mulLeftStarHom C).comp ψ)) :
    inner A (compMap E ψ χ y z) (compMap E ψ χ y' z') =
      inner A y (χ (unop (inner Cᵐᵒᵖ z z')) y') := by
  have hχ : Continuous fun c : C ↦ χ c y' := (continuous_eval_const y').comp (map_continuous χ)
  refine induction_on z (isClosed_eq ?_ ?_) fun t ↦ induction_on z' (isClosed_eq ?_ ?_) fun t' ↦ ?_
  · exact CStarModule.continuous_inner.comp ((compMap E ψ χ y).continuous.prodMk continuous_const)
  · exact CStarModule.continuous_inner.comp (continuous_const.prodMk (hχ.comp
      (continuous_unop.comp (CStarModule.continuous_inner.comp
        (continuous_id.prodMk continuous_const)))))
  · exact CStarModule.continuous_inner.comp (continuous_const.prodMk (compMap E ψ χ y').continuous)
  · exact CStarModule.continuous_inner.comp (continuous_const.prodMk (hχ.comp
      (continuous_unop.comp (CStarModule.continuous_inner.comp
        (continuous_const.prodMk continuous_id)))))
  · rw [compMap_ofTensor, compMap_ofTensor, inner_compAux, inner_ofTensor_ofTensor]

variable (E) in
/-- The map underlying `compUnitary`: `z ⊗ y ↦ compMap y z` on the algebraic tensor product. -/
private noncomputable def compPre :
    Pre (InteriorTensorProduct E ((AdjointableMap.mulLeftStarHom C).comp ψ)) χ →ₗ[ℂ]
      InteriorTensorProduct E (χ.comp ψ) :=
  (TensorProduct.lift <| LinearMap.mk₂ ℂ (fun z y ↦ compMap E ψ χ y z)
    (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)
    (fun z y y' ↦ by
      have h : compMap E ψ χ (y + y') = compMap E ψ χ y + compMap E ψ χ y' :=
        ext fun x c ↦ by
          simp only [compMap_tmul, _root_.add_apply, map_add, tmul_add]
      exact DFunLike.congr_fun h z)
    (fun a z y ↦ by
      have h : compMap E ψ χ (a • y) = a • compMap E ψ χ y :=
        ext fun x c ↦ by
          simp only [compMap_tmul, _root_.smul_apply, map_smul, tmul_smul]
      exact DFunLike.congr_fun h z)) ∘ₗ (Pre.linearEquivTensor _ χ).toLinearMap

private theorem compPre_tmul
    (z : InteriorTensorProduct E ((AdjointableMap.mulLeftStarHom C).comp ψ)) (y : F) :
    compPre E ψ χ (Pre.ofTensor (z ⊗ₜ y)) = compMap E ψ χ y z := by
  simp [compPre]

private theorem inner_compPre
    (t t' : Pre (InteriorTensorProduct E ((AdjointableMap.mulLeftStarHom C).comp ψ)) χ) :
    inner A (compPre E ψ χ t) (compPre E ψ χ t') = inner A t t' := by
  obtain ⟨t⟩ := t
  obtain ⟨t'⟩ := t'
  rw [Pre.inner_def]
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    simp only [Pre.ofTensor_add, map_add, PosSemidefCStarModule.inner_add_left,
      LinearMap.add_apply, h₁, h₂]
  | tmul z y =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      simp only [Pre.ofTensor_add, map_add, PosSemidefCStarModule.inner_add_right, h₁, h₂]
    | tmul z' y' => rw [compPre_tmul, compPre_tmul, inner_compMap, innerForm_tmul_tmul]

/-- The map underlying `compUnitary` has dense range, since `x b ⊗ y = x ⊗ χ(ψ(b)) y` is in the
range and `x e → x` along an approximate unit `e` of `B`. -/
private theorem denseRange_compPre : DenseRange (compPre E ψ χ) := by
  rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff,
    ← topologicalClosure_span_range_tmul E (χ.comp ψ)]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have hl := CStarAlgebra.increasingApproximateUnit B
  have := hl.neBot
  refine mem_closure_of_tendsto (((continuous_tmul_left (φ := χ.comp ψ) y).tendsto x).comp
    (CStarModule.tendsto_op_smul (fun b ↦ hl.tendsto_mul_left b) x))
    (Filter.Eventually.of_forall fun e ↦ ?_)
  refine ⟨Pre.ofTensor (tmul E _ x (ψ e) ⊗ₜ y), ?_⟩
  rw [compPre_tmul, compMap_tmul, Function.comp_apply, op_smul_tmul, NonUnitalStarAlgHom.comp_apply]

variable (E) in
/-- The composition unitary `(E ⊗_B C) ⊗_C F ≅ E ⊗_B F`, `x ⊗ c ⊗ y ↦ x ⊗ χ(c) y`, for a
`⋆`-homomorphism `ψ : B → C` and a left action `χ` of `C` on `F`. -/
noncomputable def compUnitary : CStarModuleUnitary A
    (InteriorTensorProduct (InteriorTensorProduct E ((AdjointableMap.mulLeftStarHom C).comp ψ)) χ)
    (InteriorTensorProduct E (χ.comp ψ)) :=
  unitaryOfInner (compPre E ψ χ) (inner_compPre ψ χ) (denseRange_compPre ψ χ)

@[simp]
theorem compUnitary_tmul_tmul (x : E) (c : C) (y : F) :
    compUnitary E ψ χ (tmul _ χ (tmul E _ x c) y) = tmul E (χ.comp ψ) x (χ c y) := by
  rw [compUnitary, unitaryOfInner_tmul, compPre_tmul, compMap_tmul]

/-- The inverse of the composition unitary sends `x ⊗ χ(c) y` to `x ⊗ c ⊗ y`. -/
theorem symm_compUnitary_tmul (x : E) (c : C) (y : F) :
    (compUnitary E ψ χ).symm (tmul E (χ.comp ψ) x (χ c y)) = tmul _ χ (tmul E _ x c) y :=
  (compUnitary E ψ χ).symm_apply_eq.2 (compUnitary_tmul_tmul ψ χ x c y).symm

/-- Conjugation by the composition unitary carries `(T ⊗ 1) ⊗ 1` to `T ⊗ 1`. -/
@[simp]
theorem conjStarAlgEquiv_compUnitary_rTensor_rTensor [CompleteSpace E]
    (T : AdjointableMap Bᵐᵒᵖ E E) :
    (compUnitary E ψ χ).conjStarAlgEquiv
        (rTensor χ (rTensor ((AdjointableMap.mulLeftStarHom C).comp ψ) T)) =
      rTensor (χ.comp ψ) T := by
  have h : (compUnitary E ψ χ).toAdjointableMap.comp
        (rTensor χ (rTensor ((AdjointableMap.mulLeftStarHom C).comp ψ) T)) =
      (rTensor (χ.comp ψ) T).comp (compUnitary E ψ χ).toAdjointableMap :=
    AdjointableMap.toContinuousLinearMap_injective <| ext_tmul_tmul fun x c y ↦ by simp
  exact AdjointableMap.ext fun z ↦ by
    simpa using DFunLike.congr_fun h ((compUnitary E ψ χ).symm z)

end Comp

end TauCeti.InteriorTensorProduct
