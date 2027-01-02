/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Linking
public import TauCeti.Analysis.CStarAlgebra.Module.ExternalTensor.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Extension
import TauCeti.Algebra.TensorProduct.Module
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.Quotient
import TauCeti.Analysis.CStarAlgebra.TensorProduct.Order

/-!
# Adjointable operators on external tensor products

Adjointable maps `S : E → F` and `T : E' → F'` induce an adjointable map
`S ⊗ T : E ⊗ E' → F ⊗ F'` of external tensor products, and the endomorphisms assemble into a star
homomorphism `L_B(E) ⊗min L_B'(E') → L_(B ⊗min B')(E ⊗ E')`.

The bound `‖S ⊗ T‖ ≤ ‖S‖ ‖T‖` compares Gram matrices: for `t = ∑ i, x i ⊗ y i`, Paschke's
inequality gives `gram (S x) ≤ ‖S‖ ^ 2 gram x`, so no completeness is needed. The bound for the
star homomorphism on `L_B(E) ⊗min L_B'(E')` is obtained by realising `x ⊗ x'` in the multiplier
linking algebras `L(B ⊕ E) ⊗min L(B' ⊕ E')`, where an operator acts by multiplication.

## Main declarations

* `TauCeti.ExternalTensorProduct.mapOfAdjointPair`: a bounded linear map on the algebraic tensor
  products with a formal adjoint induces an adjointable map. The forward bound gives the bound
  on the formal adjoint. `adjoint_mapOfAdjointPair` exchanges the two maps.
* `TauCeti.ExternalTensorProduct.endStarHom`: the star homomorphism
  `L_B(E) ⊗min L_B'(E') → L_(B ⊗min B')(E ⊗ E')`.
* `TauCeti.ExternalTensorProduct.map`: the adjointable map `S ⊗ T`, with `map_tmul`,
  `adjoint_map`, `map_comp` and `norm_map_le`.
* `TauCeti.ExternalTensorProduct.leftAction φ φ'`: the left action of `B ⊗min B'` on `F ⊗ F'` for
  correspondences `(F, φ)` and `(F', φ')`, with `leftAction_of_tmul`.
* `TauCeti.ExternalTensorProduct.compactStarAlgEquiv`: the compatibility
  `K_B(E) ⊗min K_B'(E') ≃ K_(B ⊗min B')(E ⊗ E')` with module-compact operators.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 4.
* For linking algebras see the references in
  `TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Linking`.
-/

public section

open MulOpposite
open scoped TensorProduct ComplexOrder WithCStarModule

namespace TauCeti

namespace ExternalTensorProduct

open ExternalTensor AdjointableMap

section AdjointPair

variable {B B' E E' F F' : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B'ᵐᵒᵖ E'] [CStarModule B'ᵐᵒᵖ E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul B'ᵐᵒᵖ F'] [CStarModule B'ᵐᵒᵖ F']
  [PartialOrder (MinTensorProduct B B')] [StarOrderedRing (MinTensorProduct B B')]

/-- The adjointable map on external tensor products extending `f`, with adjoint extending `g`,
when `f` is bounded in the external tensor norm and `g` is its formal adjoint.
No bound on `g` is required. -/
noncomputable def mapOfAdjointPair (f : E ⊗[ℂ] E' →ₗ[ℂ] F ⊗[ℂ] F')
    (g : F ⊗[ℂ] F' →ₗ[ℂ] E ⊗[ℂ] E')
    (hfg : ∀ t t', innerTensor B B' F F' (f t) t' = innerTensor B B' E E' t (g t'))
    (hf : ∃ c : ℝ, ∀ t, ‖ofTensor B B' F F' (f t)‖ ≤ c * ‖ofTensor B B' E E' t‖) :
    AdjointableMap (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E')
      (ExternalTensorProduct B B' F F') :=
  extendOfAdjointPair (f := f) (g := g)
    (denseRange_ofTensor B B' E E') (denseRange_ofTensor B B' F F')
    (fun t t' => by rw [inner_ofTensor_ofTensor, inner_ofTensor_ofTensor, hfg]) hf

variable {f : E ⊗[ℂ] E' →ₗ[ℂ] F ⊗[ℂ] F'} {g : F ⊗[ℂ] F' →ₗ[ℂ] E ⊗[ℂ] E'}
  {hfg : ∀ t t', innerTensor B B' F F' (f t) t' = innerTensor B B' E E' t (g t')}
  {hf : ∃ c : ℝ, ∀ t, ‖ofTensor B B' F F' (f t)‖ ≤ c * ‖ofTensor B B' E E' t‖}

@[simp] theorem mapOfAdjointPair_ofTensor (t : E ⊗[ℂ] E') :
    mapOfAdjointPair f g hfg hf (ofTensor B B' E E' t) = ofTensor B B' F F' (f t) :=
  extendOfAdjointPair_apply t

/-- The adjoint on external tensor products is the extension of the formal adjoint. -/
@[simp] theorem adjoint_mapOfAdjointPair :
    (mapOfAdjointPair f g hfg hf).adjoint = mapOfAdjointPair g f
      (fun t' t => by rw [← star_innerTensor, ← hfg, star_innerTensor])
      (CStarModule.exists_bound_of_inner_eq (A := (MinTensorProduct B B')ᵐᵒᵖ) (f := f) (g := g)
        (ι := ofTensor B B' E E') (κ := ofTensor B B' F F')
        (fun t t' => by rw [inner_ofTensor_ofTensor, inner_ofTensor_ofTensor, hfg]) hf) := by
  unfold mapOfAdjointPair
  rw [adjoint_extendOfAdjointPair]

/-- A bound `c` for `f` in the external tensor norm bounds the norm of its extension. -/
theorem norm_mapOfAdjointPair_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, ‖ofTensor B B' F F' (f t)‖ ≤ c * ‖ofTensor B B' E E' t‖) :
    ‖mapOfAdjointPair f g hfg hf‖ ≤ c :=
  norm_extendOfAdjointPair_le hc h

/-- Two adjointable maps out of an external tensor product agree once they agree on the
elementary tensors. -/
@[ext] theorem adjointableMap_ext {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [SMul (MinTensorProduct B B')ᵐᵒᵖ G] [CStarModule (MinTensorProduct B B')ᵐᵒᵖ G]
    {S T : AdjointableMap (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E') G}
    (h : ∀ x x', S (tmul B B' x x') = T (tmul B B' x x')) : S = T := by
  have := ext (f := S.toContinuousLinearMap) (g := T.toContinuousLinearMap) h
  exact AdjointableMap.ext fun z => DFunLike.congr_fun this z

omit [StarOrderedRing B] [StarOrderedRing B'] [PartialOrder (MinTensorProduct B B')]
  [StarOrderedRing (MinTensorProduct B B')] in
private theorem innerTensor_map_left (S : AdjointableMap Bᵐᵒᵖ E F)
    (T : AdjointableMap B'ᵐᵒᵖ E' F') (t : E ⊗[ℂ] E') (t' : F ⊗[ℂ] F') :
    innerTensor B B' F F'
        (TensorProduct.map S.toContinuousLinearMap.toLinearMap
          T.toContinuousLinearMap.toLinearMap t) t' =
      innerTensor B B' E E' t
        (TensorProduct.map S.adjoint.toContinuousLinearMap.toLinearMap
          T.adjoint.toContinuousLinearMap.toLinearMap t') := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul x x' =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul y y' => simp [adjoint_inner_right]

end AdjointPair

section Endomorphisms

variable {B B' E E' : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B'ᵐᵒᵖ E'] [CStarModule B'ᵐᵒᵖ E']

omit [StarOrderedRing B] [StarOrderedRing B'] in
private theorem innerTensor_tensorPairAction_left
    (U : AdjointableMap Bᵐᵒᵖ E E ⊗[ℂ] AdjointableMap B'ᵐᵒᵖ E' E') (t t' : E ⊗[ℂ] E') :
    innerTensor B B' E E' (BialgebraModule.tensorPairAction ℂ E E' U t) t' =
      innerTensor B B' E E' t (BialgebraModule.tensorPairAction ℂ E E' (star U) t') := by
  induction U using TensorProduct.inductionOn with
  | add U₁ U₂ h₁ h₂ => simp only [star_add, map_add, LinearMap.add_apply, h₁, h₂]
  | tmul S T =>
    rw [TensorProduct.star_tmul, BialgebraModule.tensorPairAction_tmul_eq_map,
      BialgebraModule.tensorPairAction_tmul_eq_map]
    simp only [AdjointableMap.lsmul_eq_toLinearMap, star_eq_adjoint]
    exact innerTensor_map_left S T t t'

end Endomorphisms

section Bound

variable {B B' E E' : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B'ᵐᵒᵖ E'] [CStarModule B'ᵐᵒᵖ E']
  [CompleteSpace E']
  [PartialOrder (MinTensorProduct B B')] [StarOrderedRing (MinTensorProduct B B')]

variable (B B' E E') in
/-- The elementary tensors `x ⊗ x'` realised in the tensor product of the linking algebras. -/
private noncomputable def linkMap :
    E ⊗[ℂ] E' →ₗ[ℂ] MinTensorProduct
      (AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E) C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E))
      (AdjointableMap B'ᵐᵒᵖ C⋆ᵐᵒᵈ(B'ᵐᵒᵖ, B' × E') C⋆ᵐᵒᵈ(B'ᵐᵒᵖ, B' × E')) :=
  LinearMap.ofClass (CStarTensorProduct.of (minCStarTensorNorm
    (AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E) C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E))
    (AdjointableMap B'ᵐᵒᵖ C⋆ᵐᵒᵈ(B'ᵐᵒᵖ, B' × E') C⋆ᵐᵒᵈ(B'ᵐᵒᵖ, B' × E')))) ∘ₗ
    TensorProduct.map (column B E) (column B' E')

omit [PartialOrder (MinTensorProduct B B')] [StarOrderedRing (MinTensorProduct B B')] in
private theorem linkMap_tmul (x : E) (x' : E') :
    linkMap B B' E E' (x ⊗ₜ x') =
      CStarTensorProduct.of (minCStarTensorNorm _ _) (column B E x ⊗ₜ column B' E' x') :=
  (rfl)

omit [PartialOrder (MinTensorProduct B B')] [StarOrderedRing (MinTensorProduct B B')] in
private theorem star_linkMap_mul (s s' : E ⊗[ℂ] E') :
    star (linkMap B B' E E' s) * linkMap B B' E E' s' =
      MinTensorProduct.map (coeffCorner B E) (coeffCorner B' E')
        (CStarTensorProduct.of (minCStarTensorNorm B B') (innerTensor B B' E E' s s')) := by
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ => simp only [map_add, star_add, add_mul, LinearMap.add_apply, h₁, h₂]
  | tmul x x' =>
    induction s' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | tmul y y' =>
      simp only [linkMap_tmul, innerTensor_tmul_tmul, MinTensorProduct.map_of_tmul]
      rw [← map_star, ← map_mul]
      simp only [TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        star_column_mul_column]

private theorem norm_linkMap (s : E ⊗[ℂ] E') :
    ‖linkMap B B' E E' s‖ = ‖ofTensor B B' E E' s‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq, ← CStarRing.norm_star_mul_self, star_linkMap_mul,
    CStarModule.norm_sq_eq (MinTensorProduct B B')ᵐᵒᵖ, inner_ofTensor_ofTensor, norm_op]
  exact MinTensorProduct.norm_map (coeffCorner_injective B E) (coeffCorner_injective B' E') _

omit [PartialOrder (MinTensorProduct B B')] [StarOrderedRing (MinTensorProduct B B')] in
private theorem linkMap_tensorPairAction
    (V : AdjointableMap Bᵐᵒᵖ E E ⊗[ℂ] AdjointableMap B'ᵐᵒᵖ E' E') (s : E ⊗[ℂ] E') :
    linkMap B B' E E' (BialgebraModule.tensorPairAction ℂ E E' V s) =
      MinTensorProduct.map (endCorner B E) (endCorner B' E')
          (CStarTensorProduct.of (minCStarTensorNorm _ _) V) *
        linkMap B B' E E' s := by
  have h := BialgebraModule.map_tensorPairAction ℂ
    (φ := LinearMap.ofClass (endCorner B E)) (ψ := LinearMap.ofClass (endCorner B' E'))
    (f := column B E) (g := column B' E')
    (fun S x => (endCorner_mul_column B E S x).symm)
    (fun T y => (endCorner_mul_column B' E' T y).symm) V s
  rw [BialgebraModule.tensorPairAction_eq_mulLeft, LinearMap.mulLeft_apply] at h
  simp only [linkMap, LinearMap.comp_apply, LinearMap.coe_ofClass, h, MinTensorProduct.map_of,
    Algebra.TensorProduct.coe_mapNonUnitalStarAlgHom, map_mul]

private theorem norm_ofTensor_tensorPairAction_le
    (U : AdjointableMap Bᵐᵒᵖ E E ⊗[ℂ] AdjointableMap B'ᵐᵒᵖ E' E') (t : E ⊗[ℂ] E') :
    ‖ofTensor B B' E E' (BialgebraModule.tensorPairAction ℂ E E' U t)‖ ≤
      minCStarTensorNorm _ _ U * ‖ofTensor B B' E E' t‖ := by
  rw [← norm_linkMap, ← norm_linkMap, linkMap_tensorPairAction]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (NonUnitalStarAlgHom.norm_apply_le (MinTensorProduct.map (endCorner B E)
      (endCorner B' E')) _).trans_eq
    (CStarTensorProduct.norm_of (N := minCStarTensorNorm _ _) U)

/-- The action of `L_B(E) ⊗[ℂ] L_B'(E')` on the external tensor product. -/
private noncomputable def endPairHom :
    AdjointableMap Bᵐᵒᵖ E E ⊗[ℂ] AdjointableMap B'ᵐᵒᵖ E' E' →
      AdjointableMap (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E')
        (ExternalTensorProduct B B' E E') := fun U =>
  mapOfAdjointPair (BialgebraModule.tensorPairAction ℂ E E' U)
    (BialgebraModule.tensorPairAction ℂ E E' (star U)) (innerTensor_tensorPairAction_left U)
    ⟨_, norm_ofTensor_tensorPairAction_le U⟩

private theorem endPairHom_ofTensor
    (U : AdjointableMap Bᵐᵒᵖ E E ⊗[ℂ] AdjointableMap B'ᵐᵒᵖ E' E') (t : E ⊗[ℂ] E') :
    endPairHom (B := B) (B' := B') U (ofTensor B B' E E' t) =
      ofTensor B B' E E' (BialgebraModule.tensorPairAction ℂ E E' U t) :=
  mapOfAdjointPair_ofTensor t

omit [CompleteSpace E] [CompleteSpace E'] in
private theorem endPairHom_ext
    {S T : AdjointableMap (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E')
      (ExternalTensorProduct B B' E E')}
    (h : ∀ t, S (ofTensor B B' E E' t) = T (ofTensor B B' E E' t)) : S = T :=
  adjointableMap_ext fun x x' => by rw [← ofTensor_tmul]; exact h _

variable (B B' E E') in
/-- The action of `L_B(E) ⊗[ℂ] L_B'(E')` on the external tensor product as a star
homomorphism. -/
private noncomputable def endAlgHom :
    AdjointableMap Bᵐᵒᵖ E E ⊗[ℂ] AdjointableMap B'ᵐᵒᵖ E' E' →⋆ₙₐ[ℂ]
      AdjointableMap (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E')
        (ExternalTensorProduct B B' E E') where
  toFun := endPairHom
  map_smul' c U := endPairHom_ext fun t => by
    rw [MonoidHom.id_apply, smul_apply, endPairHom_ofTensor, endPairHom_ofTensor,
      map_smul, LinearMap.smul_apply, map_smul]
  map_zero' := endPairHom_ext fun t => by
    rw [endPairHom_ofTensor, map_zero, LinearMap.zero_apply, map_zero,
      zero_apply]
  map_add' U V := endPairHom_ext fun t => by
    rw [add_apply, endPairHom_ofTensor, endPairHom_ofTensor, endPairHom_ofTensor,
      map_add, LinearMap.add_apply, map_add]
  map_mul' U V := endPairHom_ext fun t => by
    rw [AdjointableMap.mul_def, comp_apply, endPairHom_ofTensor,
      endPairHom_ofTensor, endPairHom_ofTensor, map_mul, mul_apply_eq_comp]
  map_star' U := endPairHom_ext fun t => by
    rw [star_eq_adjoint, endPairHom_ofTensor]
    rw [endPairHom, adjoint_mapOfAdjointPair, mapOfAdjointPair_ofTensor]

private theorem endAlgHom_apply
    (U : AdjointableMap Bᵐᵒᵖ E E ⊗[ℂ] AdjointableMap B'ᵐᵒᵖ E' E') :
    endAlgHom B B' E E' U = endPairHom U := (rfl)

private theorem endAlgHom_ofTensor
    (U : AdjointableMap Bᵐᵒᵖ E E ⊗[ℂ] AdjointableMap B'ᵐᵒᵖ E' E') (t : E ⊗[ℂ] E') :
    endAlgHom B B' E E' U (ofTensor B B' E E' t) =
      ofTensor B B' E E' (BialgebraModule.tensorPairAction ℂ E E' U t) := by
  rw [endAlgHom_apply, endPairHom_ofTensor]

private theorem norm_endAlgHom_le
    (U : AdjointableMap Bᵐᵒᵖ E E ⊗[ℂ] AdjointableMap B'ᵐᵒᵖ E' E') :
    ‖endAlgHom B B' E E' U‖ ≤ minCStarTensorNorm _ _ U := by
  rw [endAlgHom_apply]
  unfold endPairHom
  exact norm_mapOfAdjointPair_le (hfg := innerTensor_tensorPairAction_left U)
    (hf := ⟨_, norm_ofTensor_tensorPairAction_le U⟩)
    (apply_nonneg (minCStarTensorNorm _ _) U)
    (norm_ofTensor_tensorPairAction_le U)

variable (B B' E E') in
/-- The star homomorphism `L_B(E) ⊗min L_B'(E') → L_(B ⊗min B')(E ⊗ E')`. -/
noncomputable def endStarHom :
    MinTensorProduct (AdjointableMap Bᵐᵒᵖ E E) (AdjointableMap B'ᵐᵒᵖ E' E') →⋆ₙₐ[ℂ]
      AdjointableMap (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E')
        (ExternalTensorProduct B B' E E') :=
  CStarTensorProduct.extend (endAlgHom B B' E E') norm_endAlgHom_le

variable (B B' E E') in
/-- The isometric embedding of the external tensor product into the tensor product of the linking
algebras. -/
private noncomputable def linkCLM :
    ExternalTensorProduct B B' E E' →L[ℂ] MinTensorProduct
      (AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E) C⋆ᵐᵒᵈ(Bᵐᵒᵖ, B × E))
      (AdjointableMap B'ᵐᵒᵖ C⋆ᵐᵒᵈ(B'ᵐᵒᵖ, B' × E') C⋆ᵐᵒᵈ(B'ᵐᵒᵖ, B' × E')) :=
  (linkMap B B' E E').extendOfNorm (ofTensor B B' E E')

private theorem linkCLM_ofTensor (t : E ⊗[ℂ] E') :
    linkCLM B B' E E' (ofTensor B B' E E' t) = linkMap B B' E E' t :=
  LinearMap.extendOfNorm_eq (denseRange_ofTensor B B' E E')
    ⟨1, fun s => by rw [one_mul, norm_linkMap]⟩ t

private theorem linkCLM_endStarHom
    (a : MinTensorProduct (AdjointableMap Bᵐᵒᵖ E E) (AdjointableMap B'ᵐᵒᵖ E' E'))
    (z : ExternalTensorProduct B B' E E') :
    linkCLM B B' E E' (endStarHom B B' E E' a z) =
      MinTensorProduct.map (endCorner B E) (endCorner B' E') a * linkCLM B B' E E' z := by
  refine induction_on z (isClosed_eq ((linkCLM B B' E E').continuous.comp
    (ContinuousLinearMap.continuous (endStarHom B B' E E' a).toContinuousLinearMap))
    (continuous_const.mul (linkCLM B B' E E').continuous)) fun t => ?_
  have happ : Continuous fun b => endStarHom B B' E E' b (ofTensor B B' E E' t) :=
    (by simpa using (endStarHom B B' E E').toContinuousLinearMap.continuous :
      Continuous (endStarHom B B' E E')).eval_const (ofTensor B B' E E' t)
  have hk : Continuous (MinTensorProduct.map (endCorner B E) (endCorner B' E')) := by
    simpa using
      (MinTensorProduct.map (endCorner B E) (endCorner B' E')).toContinuousLinearMap.continuous
  refine CStarTensorProduct.induction_on a (isClosed_eq ((linkCLM B B' E E').continuous.comp happ)
    (hk.mul continuous_const)) fun V => ?_
  have h : endStarHom B B' E E' (CStarTensorProduct.of (minCStarTensorNorm _ _) V)
      (ofTensor B B' E E' t) =
        ofTensor B B' E E' (BialgebraModule.tensorPairAction ℂ E E' V t) := by
    rw [endStarHom, CStarTensorProduct.extend_of, endAlgHom_ofTensor]
  rw [h, linkCLM_ofTensor, linkCLM_ofTensor, linkMap_tensorPairAction]

end Bound

section Map

variable {B B' E E' F F' G G' : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B'ᵐᵒᵖ E'] [CStarModule B'ᵐᵒᵖ E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul B'ᵐᵒᵖ F'] [CStarModule B'ᵐᵒᵖ F']
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [SMul B'ᵐᵒᵖ G'] [CStarModule B'ᵐᵒᵖ G']
  [PartialOrder (MinTensorProduct B B')] [StarOrderedRing (MinTensorProduct B B')]

/-- The bound `‖(S ⊗ T) t‖ ≤ ‖S‖ ‖T‖ ‖t‖` for algebraic tensors `t` and bounded maps `S`, `T`
commuting with the coefficient actions. -/
private theorem norm_ofTensor_map_le (S : E →L[ℂ] F)
    (hS : ∀ (b : Bᵐᵒᵖ) (x : E), S (b • x) = b • S x) (T : E' →L[ℂ] F')
    (hT : ∀ (b : B'ᵐᵒᵖ) (x : E'), T (b • x) = b • T x) (t : E ⊗[ℂ] E') :
    ‖ofTensor B B' F F' (TensorProduct.map S.toLinearMap T.toLinearMap t)‖ ≤
      ‖S‖ * ‖T‖ * ‖ofTensor B B' E E' t‖ := by
  -- For `t = ∑ i, x i ⊗ y i`, combine `CStarMatrix.gram_map_le` for `S` and `T` with
  -- `CStarTensorProduct.of_sum_tmul_le_smul`.
  obtain ⟨n, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
  have hle := CStarTensorProduct.of_sum_tmul_le_smul (minCStarTensorNorm B B')
    (CStarMatrix.gram_nonneg (A := B) fun i => S (x i))
    (CStarMatrix.gram_nonneg (A := B') fun i => T (y i)) (CStarMatrix.gram_map_le S hS x)
    (CStarMatrix.gram_map_le T hT y)
  have hsq : ‖ofTensor B B' F F' (TensorProduct.map S.toLinearMap T.toLinearMap
        (∑ i, x i ⊗ₜ y i))‖ ^ 2 ≤
      (‖S‖ * ‖T‖ * ‖ofTensor B B' E E' (∑ i, x i ⊗ₜ y i)‖) ^ 2 := by
    rw [mul_pow, mul_pow, CStarModule.norm_sq_eq (MinTensorProduct B B')ᵐᵒᵖ
        (x := ofTensor B B' E E' _), CStarModule.norm_sq_eq (MinTensorProduct B B')ᵐᵒᵖ,
      inner_ofTensor_ofTensor, inner_ofTensor_ofTensor, MulOpposite.norm_op,
      MulOpposite.norm_op, map_sum]
    simp only [TensorProduct.map_tmul, ContinuousLinearMap.coe_coe, innerTensor_sum_tmul]
    refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
      (CStarTensorProduct.of_sum_tmul_nonneg _ (CStarMatrix.gram_nonneg _)
        (CStarMatrix.gram_nonneg _))).trans_eq ?_
    rw [norm_smul, norm_mul, Complex.norm_of_nonneg (sq_nonneg _),
      Complex.norm_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- `norm_ofTensor_map_le` for adjointable maps. -/
private theorem norm_ofTensor_adjointableMap_le (S : AdjointableMap Bᵐᵒᵖ E F)
    (T : AdjointableMap B'ᵐᵒᵖ E' F') (t : E ⊗[ℂ] E') :
    ‖ofTensor B B' F F' (TensorProduct.map S.toContinuousLinearMap.toLinearMap
        T.toContinuousLinearMap.toLinearMap t)‖ ≤ ‖S‖ * ‖T‖ * ‖ofTensor B B' E E' t‖ := by
  simpa only [norm_toContinuousLinearMap] using norm_ofTensor_map_le S.toContinuousLinearMap
    (fun b x => by simpa only [toContinuousLinearMap_apply] using S.map_smul_coeff b x)
    T.toContinuousLinearMap
    (fun b x => by simpa only [toContinuousLinearMap_apply] using T.map_smul_coeff b x) t

/-- The adjointable map `S ⊗ T : E ⊗ E' → F ⊗ F'` of external tensor products induced by
adjointable maps `S : E → F` and `T : E' → F'`. -/
noncomputable def map (S : AdjointableMap Bᵐᵒᵖ E F) (T : AdjointableMap B'ᵐᵒᵖ E' F') :
    AdjointableMap (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E')
      (ExternalTensorProduct B B' F F') :=
  mapOfAdjointPair
    (TensorProduct.map S.toContinuousLinearMap.toLinearMap T.toContinuousLinearMap.toLinearMap)
    (TensorProduct.map S.adjoint.toContinuousLinearMap.toLinearMap
      T.adjoint.toContinuousLinearMap.toLinearMap)
    (innerTensor_map_left S T)
    ⟨_, norm_ofTensor_adjointableMap_le S T⟩

@[simp] theorem map_ofTensor (S : AdjointableMap Bᵐᵒᵖ E F) (T : AdjointableMap B'ᵐᵒᵖ E' F')
    (t : E ⊗[ℂ] E') :
    map (B := B) (B' := B') S T (ofTensor B B' E E' t) =
      ofTensor B B' F F' (TensorProduct.map S.toContinuousLinearMap.toLinearMap
        T.toContinuousLinearMap.toLinearMap t) :=
  mapOfAdjointPair_ofTensor t

/-- On elementary tensors, `(S ⊗ T)(x ⊗ y) = Sx ⊗ Ty`. -/
@[simp] theorem map_tmul (S : AdjointableMap Bᵐᵒᵖ E F) (T : AdjointableMap B'ᵐᵒᵖ E' F') (x : E)
    (x' : E') : map (B := B) (B' := B') S T (tmul B B' x x') = tmul B B' (S x) (T x') := by
  rw [← ofTensor_tmul, map_ofTensor, TensorProduct.map_tmul]
  exact ofTensor_tmul _ _

@[simp] theorem map_zero_left (T : AdjointableMap B'ᵐᵒᵖ E' F') :
    map (B := B) (B' := B') (0 : AdjointableMap Bᵐᵒᵖ E F) T = 0 :=
  adjointableMap_ext fun x x' => by simp

@[simp] theorem map_zero_right (S : AdjointableMap Bᵐᵒᵖ E F) :
    map (B := B) (B' := B') S (0 : AdjointableMap B'ᵐᵒᵖ E' F') = 0 :=
  adjointableMap_ext fun x x' => by simp

@[simp] theorem map_add_left (S R : AdjointableMap Bᵐᵒᵖ E F) (T : AdjointableMap B'ᵐᵒᵖ E' F') :
    map (B := B) (B' := B') (S + R) T = map S T + map R T :=
  adjointableMap_ext fun x x' => by simp [add_tmul]

@[simp] theorem map_add_right (S : AdjointableMap Bᵐᵒᵖ E F) (T R : AdjointableMap B'ᵐᵒᵖ E' F') :
    map (B := B) (B' := B') S (T + R) = map S T + map S R :=
  adjointableMap_ext fun x x' => by simp [tmul_add]

@[simp] theorem map_neg_left (S : AdjointableMap Bᵐᵒᵖ E F) (T : AdjointableMap B'ᵐᵒᵖ E' F') :
    map (B := B) (B' := B') (-S) T = -map S T :=
  adjointableMap_ext fun x x' => by simp

@[simp] theorem map_neg_right (S : AdjointableMap Bᵐᵒᵖ E F) (T : AdjointableMap B'ᵐᵒᵖ E' F') :
    map (B := B) (B' := B') S (-T) = -map S T :=
  adjointableMap_ext fun x x' => by simp

@[simp] theorem map_sub_left (S R : AdjointableMap Bᵐᵒᵖ E F) (T : AdjointableMap B'ᵐᵒᵖ E' F') :
    map (B := B) (B' := B') (S - R) T = map S T - map R T :=
  adjointableMap_ext fun x x' => by simp [sub_tmul]

@[simp] theorem map_sub_right (S : AdjointableMap Bᵐᵒᵖ E F) (T R : AdjointableMap B'ᵐᵒᵖ E' F') :
    map (B := B) (B' := B') S (T - R) = map S T - map S R :=
  adjointableMap_ext fun x x' => by simp [tmul_sub]

@[simp] theorem map_smul_left (c : ℂ) (S : AdjointableMap Bᵐᵒᵖ E F)
    (T : AdjointableMap B'ᵐᵒᵖ E' F') :
    map (B := B) (B' := B') (c • S) T = c • map S T :=
  adjointableMap_ext fun x x' => by simp [smul_tmul']

@[simp] theorem map_smul_right (c : ℂ) (S : AdjointableMap Bᵐᵒᵖ E F)
    (T : AdjointableMap B'ᵐᵒᵖ E' F') :
    map (B := B) (B' := B') S (c • T) = c • map S T :=
  adjointableMap_ext fun x x' => by simp

/-- The tensor product of operators satisfies `‖S ⊗ T‖ ≤ ‖S‖ ‖T‖`. -/
theorem norm_map_le (S : AdjointableMap Bᵐᵒᵖ E F) (T : AdjointableMap B'ᵐᵒᵖ E' F') :
    ‖map (B := B) (B' := B') S T‖ ≤ ‖S‖ * ‖T‖ :=
  norm_mapOfAdjointPair_le (by positivity) (norm_ofTensor_adjointableMap_le S T)

/-- Taking the adjoint acts on both tensor factors: `(S ⊗ T)* = S* ⊗ T*`. -/
@[simp] theorem adjoint_map (S : AdjointableMap Bᵐᵒᵖ E F) (T : AdjointableMap B'ᵐᵒᵖ E' F') :
    (map (B := B) (B' := B') S T).adjoint = map S.adjoint T.adjoint :=
  adjointableMap_ext fun y y' => by
    rw [map_tmul, ← ofTensor_tmul, map, adjoint_mapOfAdjointPair,
      mapOfAdjointPair_ofTensor, TensorProduct.map_tmul]
    exact ofTensor_tmul _ _

/-- Tensoring adjointable operators commutes with composition. -/
theorem map_comp (S₂ : AdjointableMap Bᵐᵒᵖ F G) (S₁ : AdjointableMap Bᵐᵒᵖ E F)
    (T₂ : AdjointableMap B'ᵐᵒᵖ F' G') (T₁ : AdjointableMap B'ᵐᵒᵖ E' F') :
    map (B := B) (B' := B') (S₂.comp S₁) (T₂.comp T₁) = (map S₂ T₂).comp (map S₁ T₁) :=
  adjointableMap_ext fun x x' => by simp

@[simp] theorem map_id :
    map (B := B) (B' := B') (.id Bᵐᵒᵖ E) (.id B'ᵐᵒᵖ E') =
      .id (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E') :=
  adjointableMap_ext fun x x' => by simp

/-- The external tensor product of rank-one operators is the rank-one operator of the
elementary tensors. -/
@[simp] theorem map_rankOne (x : F) (y : E) (x' : F') (y' : E') :
    map (B := B) (B' := B') (rankOne Bᵐᵒᵖ x y) (rankOne B'ᵐᵒᵖ x' y') =
      rankOne (MinTensorProduct B B')ᵐᵒᵖ (tmul B B' x x') (tmul B B' y y') :=
  adjointableMap_ext fun u u' => by
    rw [map_tmul, rankOne_apply, rankOne_apply, rankOne_apply, inner_tmul_tmul,
      op_smul_tmul_tmul, op_unop, op_unop]

variable [CompleteSpace E] [CompleteSpace E'] in
/-- The image of an elementary tensor of endomorphisms is their external tensor map. -/
@[simp] theorem endStarHom_of_tmul (S : AdjointableMap Bᵐᵒᵖ E E) (T : AdjointableMap B'ᵐᵒᵖ E' E') :
    endStarHom B B' E E' (CStarTensorProduct.of (minCStarTensorNorm _ _) (S ⊗ₜ T)) = map S T :=
  adjointableMap_ext fun x x' => by
    rw [map_tmul, endStarHom, CStarTensorProduct.extend_of, ← ofTensor_tmul,
      endAlgHom_ofTensor, BialgebraModule.tensorPairAction_tmul, AdjointableMap.smul_def,
      AdjointableMap.smul_def, ofTensor_tmul]

end Map

section LeftAction

variable {B B' C C' F F' : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B']
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NonUnitalCStarAlgebra C'] [PartialOrder C'] [StarOrderedRing C']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul C'ᵐᵒᵖ F'] [CStarModule C'ᵐᵒᵖ F']
  [CompleteSpace F'] [PartialOrder (MinTensorProduct C C')]
  [StarOrderedRing (MinTensorProduct C C')]

/-- The left action of `B ⊗min B'` on the external tensor product `F ⊗ F'` of a `B`–`C`
correspondence `(F, φ)` and a `B'`–`C'` correspondence `(F', φ')`: the external tensor map of
`φ ⊗ φ'`. It is reducible, so that it unfolds to this composite. -/
noncomputable abbrev leftAction (φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F)
    (φ' : B' →⋆ₙₐ[ℂ] AdjointableMap C'ᵐᵒᵖ F' F') :
    MinTensorProduct B B' →⋆ₙₐ[ℂ] AdjointableMap (MinTensorProduct C C')ᵐᵒᵖ
      (ExternalTensorProduct C C' F F') (ExternalTensorProduct C C' F F') :=
  (endStarHom C C' F F').comp (MinTensorProduct.map φ φ')

/-- Elementary tensors of coefficients act componentwise: `b ⊗ b'` acts on `F ⊗ F'` as the
external tensor map `φ b ⊗ φ' b'`. It is not `@[simp]`: `simp` unfolds the reducible
`leftAction` through `NonUnitalStarAlgHom.comp_apply`. -/
theorem leftAction_of_tmul (φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F)
    (φ' : B' →⋆ₙₐ[ℂ] AdjointableMap C'ᵐᵒᵖ F' F') (b : B) (b' : B') :
    leftAction φ φ' (CStarTensorProduct.of (minCStarTensorNorm B B') (b ⊗ₜ b')) =
      map (φ b) (φ' b') := by
  rw [leftAction, NonUnitalStarAlgHom.comp_apply, MinTensorProduct.map_of_tmul,
    endStarHom_of_tmul]

end LeftAction

section Compact

variable {B B' E E' : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B'ᵐᵒᵖ E'] [CStarModule B'ᵐᵒᵖ E']
  [CompleteSpace E']
  [PartialOrder (MinTensorProduct B B')] [StarOrderedRing (MinTensorProduct B B')]

/-- A shortcut instance, which keeps instance search on compact operator ideals fast. -/
noncomputable local instance : NonUnitalCStarAlgebra (compactOperatorIdeal Bᵐᵒᵖ E) :=
  TwoSidedIdeal.nonUnitalCStarAlgebra _

/-- A shortcut instance, which keeps instance search on compact operator ideals fast. -/
noncomputable local instance : NonUnitalCStarAlgebra (compactOperatorIdeal B'ᵐᵒᵖ E') :=
  TwoSidedIdeal.nonUnitalCStarAlgebra _

omit [PartialOrder (MinTensorProduct B B')] [StarOrderedRing (MinTensorProduct B B')] in
variable (B E B' E') in
private theorem dense_span_rankOneIdeal_tmul :
    Dense (Submodule.span ℂ (Set.range fun p : (E × E) × (E' × E') =>
      CStarTensorProduct.of (minCStarTensorNorm _ _)
        (rankOneIdeal Bᵐᵒᵖ p.1.1 p.1.2 ⊗ₜ rankOneIdeal B'ᵐᵒᵖ p.2.1 p.2.2)) :
      Set (MinTensorProduct (compactOperatorIdeal Bᵐᵒᵖ E) (compactOperatorIdeal B'ᵐᵒᵖ E'))) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  refine eq_top_iff.mpr fun a _ => ?_
  refine CStarTensorProduct.apply_mem_of_forall_tmul_mem
    (fun k k' => minCStarTensorNorm_tmul_le k k') (ContinuousLinearMap.id ℂ _)
    (Submodule.isClosed_topologicalClosure _)
    (dense_span_range_rankOneIdeal Bᵐᵒᵖ E) (dense_span_range_rankOneIdeal B'ᵐᵒᵖ E') ?_ a
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(p, q), rfl⟩)

variable (B B' E E') in
/-- The action of `K_B(E) ⊗min K_B'(E')` on the external tensor product: `leftAction` of the
inclusions of the compact operators. -/
private noncomputable def compactHom :
    MinTensorProduct (compactOperatorIdeal Bᵐᵒᵖ E) (compactOperatorIdeal B'ᵐᵒᵖ E') →⋆ₙₐ[ℂ]
      AdjointableMap (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E')
        (ExternalTensorProduct B B' E E') :=
  leftAction (compactOperatorIdeal Bᵐᵒᵖ E).starAlgHom (compactOperatorIdeal B'ᵐᵒᵖ E').starAlgHom

private theorem compactHom_of_tmul (k : compactOperatorIdeal Bᵐᵒᵖ E)
    (k' : compactOperatorIdeal B'ᵐᵒᵖ E') :
    compactHom B B' E E' (CStarTensorProduct.of (minCStarTensorNorm _ _) (k ⊗ₜ k')) =
      map (k : AdjointableMap Bᵐᵒᵖ E E) (k' : AdjointableMap B'ᵐᵒᵖ E' E') := by
  rw [compactHom, leftAction_of_tmul, TwoSidedIdeal.starAlgHom_apply,
    TwoSidedIdeal.starAlgHom_apply]

private theorem compactHom_mem_compactOperator
    (a : MinTensorProduct (compactOperatorIdeal Bᵐᵒᵖ E) (compactOperatorIdeal B'ᵐᵒᵖ E')) :
    compactHom B B' E E' a ∈ AdjointableMap.compactOperator (MinTensorProduct B B')ᵐᵒᵖ
      (ExternalTensorProduct B B' E E') (ExternalTensorProduct B B' E E') := by
  have hc (z) : (compactHom B B' E E').toContinuousLinearMap z = compactHom B B' E E' z := by
    simp
  rw [← hc]
  refine CStarTensorProduct.apply_mem_of_forall_tmul_mem
    (fun k k' => minCStarTensorNorm_tmul_le k k') (compactHom B B' E E').toContinuousLinearMap
    isClosed_compactOperator (dense_span_range_rankOneIdeal Bᵐᵒᵖ E)
    (dense_span_range_rankOneIdeal B'ᵐᵒᵖ E') ?_ a
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  simp only [hc, compactHom_of_tmul,
    coe_rankOneIdeal, map_rankOne]
  exact rankOne_mem_compactOperator _ _

omit [PartialOrder (MinTensorProduct B B')] [StarOrderedRing (MinTensorProduct B B')] in
private theorem linkMap_mul_star (x y : E) (x' y' : E') :
    ((MinTensorProduct.map (endCorner B E) (endCorner B' E')).comp
      (MinTensorProduct.map (compactOperatorIdeal Bᵐᵒᵖ E).starAlgHom
        (compactOperatorIdeal B'ᵐᵒᵖ E').starAlgHom))
      (CStarTensorProduct.of (minCStarTensorNorm _ _)
        (rankOneIdeal Bᵐᵒᵖ x y ⊗ₜ rankOneIdeal B'ᵐᵒᵖ x' y')) =
      linkMap B B' E E' (x ⊗ₜ x') * star (linkMap B B' E E' (y ⊗ₜ y')) := by
  simp only [NonUnitalStarAlgHom.comp_apply, MinTensorProduct.map_of_tmul, linkMap_tmul,
    TwoSidedIdeal.starAlgHom_apply, coe_rankOneIdeal]
  rw [← map_star, ← map_mul]
  simp only [TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul, column_mul_star_column]

private theorem compactHom_injective : Function.Injective (compactHom B B' E E') := by
  refine (injective_iff_map_eq_zero (compactHom B B' E E')).mpr fun a ha => ?_
  set k := (MinTensorProduct.map (endCorner B E) (endCorner B' E')).comp
    (MinTensorProduct.map (compactOperatorIdeal Bᵐᵒᵖ E).starAlgHom
      (compactOperatorIdeal B'ᵐᵒᵖ E').starAlgHom) with hk
  have hkinj : Function.Injective k :=
    (MinTensorProduct.map_injective (endCorner_injective B E) (endCorner_injective B' E')).comp
      (MinTensorProduct.map_injective (TwoSidedIdeal.starAlgHom_injective _)
        (TwoSidedIdeal.starAlgHom_injective _))
  have hka (z : ExternalTensorProduct B B' E E') : k a * linkCLM B B' E E' z = 0 := by
    have h := linkCLM_endStarHom (MinTensorProduct.map
      (compactOperatorIdeal Bᵐᵒᵖ E).starAlgHom (compactOperatorIdeal B'ᵐᵒᵖ E').starAlgHom a) z
    have h0 : endStarHom B B' E E' (MinTensorProduct.map
        (compactOperatorIdeal Bᵐᵒᵖ E).starAlgHom
        (compactOperatorIdeal B'ᵐᵒᵖ E').starAlgHom a) = 0 := by
      rwa [compactHom, NonUnitalStarAlgHom.comp_apply] at ha
    rw [h0, zero_apply, map_zero] at h
    exact h.symm
  refine TauCeti.eq_zero_of_mul_eq_zero_of_dense_span
    (dense_span_rankOneIdeal_tmul B B' E E') ?_
  rintro _ ⟨⟨⟨x, y⟩, x', y'⟩, rfl⟩
  apply hkinj
  rw [map_mul, map_zero, hk, linkMap_mul_star, ← hk, ← mul_assoc, ← linkCLM_ofTensor,
    hka, zero_mul]

/-- A shortcut instance, which keeps instance search on compact operator ideals fast. -/
noncomputable local instance : NonUnitalCStarAlgebra
    (compactOperatorIdeal (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E')) :=
  TwoSidedIdeal.nonUnitalCStarAlgebra _

/-- A shortcut instance, which keeps instance search on compact operator ideals fast. -/
noncomputable local instance : Module ℂ
    (compactOperatorIdeal (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E')) :=
  TwoSidedIdeal.instModuleComplex _

private theorem rankOne_mem_range_compactHom (u v : ExternalTensorProduct B B' E E') :
    rankOne (MinTensorProduct B B')ᵐᵒᵖ u v ∈
      LinearMap.range (LinearMap.ofClass (compactHom B B' E E')) := by
  set R := LinearMap.range (LinearMap.ofClass (compactHom B B' E E'))
  have hRc : IsClosed (R : Set (AdjointableMap (MinTensorProduct B B')ᵐᵒᵖ
      (ExternalTensorProduct B B' E E') (ExternalTensorProduct B B' E E'))) :=
    (compactHom B B' E E').isClosed_setRange
  have hstar : ∀ S ∈ R, star S ∈ R := by
    rintro _ ⟨a, rfl⟩
    exact ⟨star a, map_star (compactHom B B' E E') a⟩
  have hd : Dense (Submodule.span ℂ (Set.range fun p : E × E' ↦ tmul B B' p.1 p.2) :
      Set (ExternalTensorProduct B B' E E')) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 (topologicalClosure_span_range_tmul B B' E E')
  have h₂ (w : ExternalTensorProduct B B' E E') (y : E) (y' : E') :
      rankOne (MinTensorProduct B B')ᵐᵒᵖ w (tmul B B' y y') ∈ R := by
    refine rankOne_mem_of_dense_span hRc hd _ ?_ w
    rintro _ ⟨⟨x, x'⟩, rfl⟩
    refine ⟨CStarTensorProduct.of (minCStarTensorNorm _ _)
      (rankOneIdeal Bᵐᵒᵖ x y ⊗ₜ rankOneIdeal B'ᵐᵒᵖ x' y'), ?_⟩
    rw [LinearMap.coe_ofClass, compactHom_of_tmul, coe_rankOneIdeal, coe_rankOneIdeal, map_rankOne]
  -- `u ↦ θ_{u,v}` is continuous and linear, so it suffices to treat elementary tensors `u`
  refine rankOne_mem_of_dense_span hRc hd v ?_ u
  rintro _ ⟨⟨x, x'⟩, rfl⟩
  rw [← adjoint_rankOne, ← star_eq_adjoint]
  exact hstar _ (h₂ v x x')

variable (B B' E E') in
/-- **Compatibility of the external tensor product with module-compact operators**:
`K_B(E) ⊗min K_B'(E') ≃ K_(B ⊗min B')(E ⊗ E')`. -/
noncomputable def compactStarAlgEquiv :
    MinTensorProduct (compactOperatorIdeal Bᵐᵒᵖ E) (compactOperatorIdeal B'ᵐᵒᵖ E') ≃⋆ₐ[ℂ]
      compactOperatorIdeal (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E') :=
  (compactOperatorIdeal (MinTensorProduct B B')ᵐᵒᵖ
      (ExternalTensorProduct B B' E E')).equivOfInjective (compactHom B B' E E')
    compactHom_injective fun T => by
      rw [mem_compactOperatorIdeal]
      constructor
      · exact fun h => (compactOperator_le_iff
          (compactHom B B' E E').isClosed_setRange).mpr rankOne_mem_range_compactHom h
      · rintro ⟨a, rfl⟩
        exact compactHom_mem_compactOperator a

/-- The compact-operator isomorphism is the restriction of the endomorphism homomorphism. -/
theorem coe_compactStarAlgEquiv_apply
    (a : MinTensorProduct (compactOperatorIdeal Bᵐᵒᵖ E) (compactOperatorIdeal B'ᵐᵒᵖ E')) :
    (compactStarAlgEquiv B B' E E' a :
      AdjointableMap (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E')
        (ExternalTensorProduct B B' E E')) =
      endStarHom B B' E E' (MinTensorProduct.map (compactOperatorIdeal Bᵐᵒᵖ E).starAlgHom
        (compactOperatorIdeal B'ᵐᵒᵖ E').starAlgHom a) := by
  rw [compactStarAlgEquiv, TwoSidedIdeal.coe_equivOfInjective_apply, compactHom,
    NonUnitalStarAlgHom.comp_apply]

/-- The compact-operator isomorphism sends `k ⊗ k’` to the tensor of the two operators. -/
@[simp] theorem coe_compactStarAlgEquiv_of_tmul (k : compactOperatorIdeal Bᵐᵒᵖ E)
    (k' : compactOperatorIdeal B'ᵐᵒᵖ E') :
    (compactStarAlgEquiv B B' E E'
        (CStarTensorProduct.of (minCStarTensorNorm _ _) (k ⊗ₜ k')) :
      AdjointableMap (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E')
        (ExternalTensorProduct B B' E E')) =
      map (k : AdjointableMap Bᵐᵒᵖ E E) (k' : AdjointableMap B'ᵐᵒᵖ E' E') := by
  rw [coe_compactStarAlgEquiv_apply, MinTensorProduct.map_of_tmul, endStarHom_of_tmul,
    TwoSidedIdeal.starAlgHom_apply, TwoSidedIdeal.starAlgHom_apply]

/-- A tensor of rank-one compacts is the rank-one compact on the paired tensors. -/
@[simp] theorem compactStarAlgEquiv_rankOneIdeal (x y : E) (x' y' : E') :
    compactStarAlgEquiv B B' E E' (CStarTensorProduct.of (minCStarTensorNorm _ _)
      (rankOneIdeal Bᵐᵒᵖ x y ⊗ₜ rankOneIdeal B'ᵐᵒᵖ x' y')) =
        rankOneIdeal (MinTensorProduct B B')ᵐᵒᵖ (tmul B B' x x') (tmul B B' y y') := by
  apply Subtype.ext
  rw [coe_compactStarAlgEquiv_of_tmul, coe_rankOneIdeal, coe_rankOneIdeal, map_rankOne,
    coe_rankOneIdeal]

/-- The inverse isomorphism splits rank-one compacts on elementary tensors. -/
@[simp] theorem compactStarAlgEquiv_symm_rankOneIdeal (x y : E) (x' y' : E') :
    (compactStarAlgEquiv B B' E E').symm
      (rankOneIdeal (MinTensorProduct B B')ᵐᵒᵖ (tmul B B' x x') (tmul B B' y y')) =
        CStarTensorProduct.of (minCStarTensorNorm _ _)
          (rankOneIdeal Bᵐᵒᵖ x y ⊗ₜ rankOneIdeal B'ᵐᵒᵖ x' y') :=
  (compactStarAlgEquiv B B' E E').symm_apply_eq.mpr
    (compactStarAlgEquiv_rankOneIdeal x y x' y').symm

end Compact

end ExternalTensorProduct

end TauCeti
