/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion

/-!
# Structural equivalences of completed Hilbert tensor products

This file constructs the canonical linear isometric equivalences for completed Hilbert tensor
products `Completion (E ⊗[𝕜] F)`, and the amplifications of isomorphisms of the factors, and
records how operator tensor products and amplifications interact with them:

* **Partial completions**: completing one factor first does not change the completed tensor
  product (`TensorProduct.denseRange_rTensor_toComplₗᵢ`), yielding unitaries
  `E ⊗̂ F ≃ Ê ⊗̂ F` and `E ⊗̂ F ≃ E ⊗̂ F̂` (`TensorProduct.completionLeftIsometry`,
  `TensorProduct.completionRightIsometry`).
* **Associator**: `TensorProduct.assocIsometryCompletion` extends `TensorProduct.assocIsometry`
  to `(E ⊗̂ F) ⊗̂ G ≃ E ⊗̂ (F ⊗̂ G)`, is uniquely determined on triple pure tensors
  (`TensorProduct.completion_ext₃`, `TensorProduct.eq_assocIsometryCompletion_iff`), is natural in
  each factor (`TensorProduct.mapLCompletion_mapLCompletion_assocIsometryCompletion`), and
  intertwines iterated amplifications and their `conjStarAlgEquiv` images.
* **Scalar units**: `TensorProduct.lidIsometryCompletion` and
  `TensorProduct.ridIsometryCompletion` identify `𝕜 ⊗̂ E` and `E ⊗̂ 𝕜` with `E` when `E` is
  complete, intertwining amplifications with the identity.
* **Flip conjugation**: `TensorProduct.conjStarAlgEquiv_commIsometry_completion_rTensorCompletion`
  and `TensorProduct.conjStarAlgEquiv_commIsometry_completion_lTensorCompletion`.
* **Amplified isomorphisms**: an isomorphism `S : E ≃ E'` of inner product spaces, not necessarily
  isometric, amplifies to an isomorphism `S ⊗ 1 : E ⊗̂ F ≃ E' ⊗̂ F` with inverse `S⁻¹ ⊗ 1`
  (`ContinuousLinearEquiv.rTensorCompletion`), and symmetrically to `1 ⊗ S`
  (`ContinuousLinearEquiv.lTensorCompletion`). So precomposing a bounded operator `f` with `S`
  does not change the range of its amplification
  (`ContinuousLinearMap.range_rTensorCompletion_comp_continuousLinearEquiv`,
  `ContinuousLinearMap.range_lTensorCompletion_comp_continuousLinearEquiv`): for instance the
  image of `G_A ⊗̂ F` in `E ⊗̂ F` for the graph space `G_A` of an operator `A` does not change when
  `G_A` is replaced by an isomorphic space, such as a Sobolev space.

## References

* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vol. I,
  Academic Press, 1983, §2.6.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, Chapter IV, §1.
-/

public section

noncomputable section

open UniformSpace TensorProduct
open scoped InnerProductSpace

variable {𝕜 E E' F F' G G' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [NormedAddCommGroup G'] [InnerProductSpace 𝕜 G']

namespace TensorProduct

section Associator

variable (𝕜 E F) in
/-- The pure tensors `x ⊗ₜ y` with `x` in `E` have dense span in `Completion E ⊗[𝕜] F`, so the
algebraic tensor product `E ⊗[𝕜] F` is dense there. -/
theorem denseRange_rTensor_toComplₗᵢ :
    DenseRange ((Completion.toComplₗᵢ (𝕜 := 𝕜) (E := E)).rTensor F) := by
  have := ContinuousLinearMap.denseRange_rTensor F
    (f := (Completion.toComplₗᵢ (𝕜 := 𝕜) (E := E)).toContinuousLinearMap) Completion.denseRange_coe
  rwa [← LinearIsometry.toContinuousLinearMap_rTensor,
    LinearIsometry.coe_toContinuousLinearMap] at this

variable (𝕜 E F) in
/-- Completing the left factor does not change the completed tensor product:
`E ⊗̂ F ≃ Ê ⊗̂ F`, sending `x ⊗ₜ y` to `x ⊗ₜ y`. -/
def completionLeftIsometry :
    Completion (E ⊗[𝕜] F) ≃ₗᵢ[𝕜] Completion (Completion E ⊗[𝕜] F) :=
  LinearIsometry.completionEquivOfDenseRange _ (denseRange_rTensor_toComplₗᵢ 𝕜 E F)

variable (𝕜 E F) in
/-- Completing the right factor does not change the completed tensor product:
`E ⊗̂ F ≃ E ⊗̂ F̂`, sending `x ⊗ₜ y` to `x ⊗ₜ y`. -/
def completionRightIsometry :
    Completion (E ⊗[𝕜] F) ≃ₗᵢ[𝕜] Completion (E ⊗[𝕜] Completion F) :=
  (commIsometry 𝕜 E F).completion.trans <| (completionLeftIsometry 𝕜 F E).trans
    (commIsometry 𝕜 (Completion F) E).completion

/-- On the algebraic tensor product, completing the left factor is
`LinearIsometry.rTensor` of the inclusion `E → Ê`. -/
@[simp]
theorem completionLeftIsometry_coe (u : E ⊗[𝕜] F) :
    completionLeftIsometry 𝕜 E F u =
      ((Completion.toComplₗᵢ.rTensor F u : Completion E ⊗[𝕜] F) :
        Completion (Completion E ⊗[𝕜] F)) :=
  LinearIsometry.completionEquivOfDenseRange_coe _ _ u

theorem completionLeftIsometry_coe_tmul (x : E) (y : F) :
    completionLeftIsometry 𝕜 E F (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) =
      ((x : Completion E) ⊗ₜ[𝕜] y : Completion E ⊗[𝕜] F) := by
  simp

theorem completionRightIsometry_coe_tmul (x : E) (y : F) :
    completionRightIsometry 𝕜 E F (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) =
      (x ⊗ₜ[𝕜] (y : Completion F) : E ⊗[𝕜] Completion F) := by
  simp [completionRightIsometry]

/-- On the algebraic tensor product, completing the right factor is
`LinearIsometry.lTensor` of the inclusion `F → F̂`. -/
@[simp]
theorem completionRightIsometry_coe (u : E ⊗[𝕜] F) :
    completionRightIsometry 𝕜 E F u =
      ((Completion.toComplₗᵢ.lTensor E u : E ⊗[𝕜] Completion F) :
        Completion (E ⊗[𝕜] Completion F)) := by
  induction u using TensorProduct.inductionOn with
  | tmul x y => simpa using completionRightIsometry_coe_tmul x y
  | add u v hu hv => simp only [Completion.coe_add, map_add, hu, hv]

@[simp]
theorem completionLeftIsometry_symm_coe_tmul (x : E) (y : F) :
    (completionLeftIsometry 𝕜 E F).symm ((x : Completion E) ⊗ₜ[𝕜] y : Completion E ⊗[𝕜] F) =
      (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) :=
  (LinearIsometryEquiv.symm_apply_eq _).2 (completionLeftIsometry_coe_tmul x y).symm

@[simp]
theorem completionRightIsometry_symm_coe_tmul (x : E) (y : F) :
    (completionRightIsometry 𝕜 E F).symm (x ⊗ₜ[𝕜] (y : Completion F) : E ⊗[𝕜] Completion F) =
      (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) :=
  (LinearIsometryEquiv.symm_apply_eq _).2 (completionRightIsometry_coe_tmul x y).symm

variable (𝕜 E F G) in
/-- The associator `(E ⊗̂ F) ⊗̂ G ≃ E ⊗̂ (F ⊗̂ G)` of completed tensor products, extending
`TensorProduct.assocIsometry`. -/
def assocIsometryCompletion :
    Completion (Completion (E ⊗[𝕜] F) ⊗[𝕜] G) ≃ₗᵢ[𝕜] Completion (E ⊗[𝕜] Completion (F ⊗[𝕜] G)) :=
  (completionLeftIsometry 𝕜 (E ⊗[𝕜] F) G).symm.trans <|
    (assocIsometry 𝕜 E F G).completion.trans (completionRightIsometry 𝕜 E (F ⊗[𝕜] G))

/-- The associator sends `(x ⊗ₜ y) ⊗ₜ z` to `x ⊗ₜ (y ⊗ₜ z)`. -/
@[simp]
theorem assocIsometryCompletion_coe_tmul (x : E) (y : F) (z : G) :
    assocIsometryCompletion 𝕜 E F G
        (((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) ⊗ₜ[𝕜] z :
          Completion (E ⊗[𝕜] F) ⊗[𝕜] G) =
      (x ⊗ₜ[𝕜] ((y ⊗ₜ[𝕜] z : F ⊗[𝕜] G) : Completion (F ⊗[𝕜] G)) :
        E ⊗[𝕜] Completion (F ⊗[𝕜] G)) := by
  simp [assocIsometryCompletion]

/-- The inverse associator sends `x ⊗ₜ (y ⊗ₜ z)` to `(x ⊗ₜ y) ⊗ₜ z`. -/
@[simp]
theorem assocIsometryCompletion_symm_coe_tmul (x : E) (y : F) (z : G) :
    (assocIsometryCompletion 𝕜 E F G).symm
        (x ⊗ₜ[𝕜] ((y ⊗ₜ[𝕜] z : F ⊗[𝕜] G) : Completion (F ⊗[𝕜] G)) :
          E ⊗[𝕜] Completion (F ⊗[𝕜] G)) =
      (((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) ⊗ₜ[𝕜] z :
        Completion (E ⊗[𝕜] F) ⊗[𝕜] G) :=
  (LinearIsometryEquiv.symm_apply_eq _).2 (assocIsometryCompletion_coe_tmul x y z).symm

/-- Two bounded operators from the completed tensor product of `E ⊗̂ F` and `G` to a Hausdorff
space agree when they agree on the triple pure tensors `(x ⊗ₜ y) ⊗ₜ z`. -/
theorem completion_ext₃ {M : Type*} [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    [T2Space M] {l l' : Completion (Completion (E ⊗[𝕜] F) ⊗[𝕜] G) →L[𝕜] M}
    (h : ∀ x y z, l (((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) ⊗ₜ[𝕜] z :
        Completion (E ⊗[𝕜] F) ⊗[𝕜] G) =
      l' (((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) ⊗ₜ[𝕜] z :
        Completion (E ⊗[𝕜] F) ⊗[𝕜] G)) :
    l = l' :=
  completion_ext fun c z ↦ by
    -- For fixed `z`, both sides are bounded operators in `c`, agreeing on pure tensors `x ⊗ₜ y`.
    have hz : l ∘L Completion.toComplL ∘L (mkL 𝕜 (Completion (E ⊗[𝕜] F)) G).flip z =
        l' ∘L Completion.toComplL ∘L (mkL 𝕜 (Completion (E ⊗[𝕜] F)) G).flip z :=
      completion_ext fun x y ↦ by simpa using h x y z
    simpa using congr($hz c)

/-- The associator is the only bounded operator sending `(x ⊗ₜ y) ⊗ₜ z` to `x ⊗ₜ (y ⊗ₜ z)`. -/
theorem eq_assocIsometryCompletion_iff
    {T : Completion (Completion (E ⊗[𝕜] F) ⊗[𝕜] G) →L[𝕜]
      Completion (E ⊗[𝕜] Completion (F ⊗[𝕜] G))} :
    T = (assocIsometryCompletion 𝕜 E F G : _ →L[𝕜] _) ↔
      ∀ x y z, T (((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) ⊗ₜ[𝕜] z :
          Completion (E ⊗[𝕜] F) ⊗[𝕜] G) =
        (x ⊗ₜ[𝕜] ((y ⊗ₜ[𝕜] z : F ⊗[𝕜] G) : Completion (F ⊗[𝕜] G)) :
          E ⊗[𝕜] Completion (F ⊗[𝕜] G)) :=
  ⟨fun h x y z ↦ by simp [h], fun h ↦ completion_ext₃ fun x y z ↦ by simp [h]⟩

/-- The associator of completed tensor products is natural in each factor:
`(f ⊗ (g ⊗ h)) ∘ assoc = assoc ∘ ((f ⊗ g) ⊗ h)`. -/
theorem mapLCompletion_mapLCompletion_assocIsometryCompletion (f : E →L[𝕜] E')
    (g : F →L[𝕜] F') (h : G →L[𝕜] G') (u : Completion (Completion (E ⊗[𝕜] F) ⊗[𝕜] G)) :
    mapLCompletion f (mapLCompletion g h) (assocIsometryCompletion 𝕜 E F G u) =
      assocIsometryCompletion 𝕜 E' F' G' (mapLCompletion (mapLCompletion f g) h u) := by
  have key : mapLCompletion f (mapLCompletion g h) ∘L
      (assocIsometryCompletion 𝕜 E F G : _ →L[𝕜] _) =
        (assocIsometryCompletion 𝕜 E' F' G' : _ →L[𝕜] _) ∘L
          mapLCompletion (mapLCompletion f g) h :=
    completion_ext₃ fun x y z ↦ by simp
  exact congr($key u)

end Associator

/-! ### Conjugation along flip, scalar units, partial completions, and the associator -/

@[simp]
theorem conjStarAlgEquiv_commIsometry_completion_rTensorCompletion (f : E →L[𝕜] E) :
    (commIsometry 𝕜 E F).completion.conjStarAlgEquiv (f.rTensorCompletion F) =
      f.lTensorCompletion F :=
  completion_ext fun _ _ ↦ by
    simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.completion_apply_coe]

@[simp]
theorem conjStarAlgEquiv_commIsometry_completion_lTensorCompletion (g : F →L[𝕜] F) :
    (commIsometry 𝕜 E F).completion.conjStarAlgEquiv (g.lTensorCompletion E) =
      g.rTensorCompletion E :=
  completion_ext fun _ _ ↦ by
    simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.completion_apply_coe]

variable (𝕜 E) in
/-- Left scalar unit identification `Completion (𝕜 ⊗[𝕜] E) ≃ₗᵢ[𝕜] E` for complete `E`, extending
`TensorProduct.lidIsometry`. -/
def lidIsometryCompletion [CompleteSpace E] : Completion (𝕜 ⊗[𝕜] E) ≃ₗᵢ[𝕜] E :=
  (lidIsometry 𝕜 E).toLinearEquiv.extendOfIsometry Completion.toComplₗᵢ.toLinearMap LinearMap.id
    Completion.denseRange_coe Function.surjective_id.denseRange fun _ ↦ by simp

@[simp]
theorem lidIsometryCompletion_tmul [CompleteSpace E] (c : 𝕜) (x : E) :
    lidIsometryCompletion 𝕜 E (c ⊗ₜ[𝕜] x : 𝕜 ⊗[𝕜] E) = c • x :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ (c ⊗ₜ[𝕜] x)

@[simp]
theorem lidIsometryCompletion_symm_apply [CompleteSpace E] (x : E) :
    (lidIsometryCompletion 𝕜 E).symm x = ((1 : 𝕜) ⊗ₜ[𝕜] x : 𝕜 ⊗[𝕜] E) :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ x

theorem lidIsometryCompletion_comp_lTensorCompletion [CompleteSpace E] [CompleteSpace F]
    (f : E →L[𝕜] F) : (lidIsometryCompletion 𝕜 F : _ →L[𝕜] F) ∘L f.lTensorCompletion 𝕜 =
      f ∘L (lidIsometryCompletion 𝕜 E : _ →L[𝕜] E) :=
  completion_ext fun _ _ ↦ by simp

@[simp]
theorem conjStarAlgEquiv_lidIsometryCompletion_lTensorCompletion [CompleteSpace E]
    (f : E →L[𝕜] E) :
    (lidIsometryCompletion 𝕜 E).conjStarAlgEquiv (f.lTensorCompletion 𝕜) = f := by
  ext; simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

variable (𝕜 E) in
/-- Right scalar unit identification `Completion (E ⊗[𝕜] 𝕜) ≃ₗᵢ[𝕜] E` for complete `E`, extending
`TensorProduct.ridIsometry`. -/
def ridIsometryCompletion [CompleteSpace E] : Completion (E ⊗[𝕜] 𝕜) ≃ₗᵢ[𝕜] E :=
  (ridIsometry 𝕜 E).toLinearEquiv.extendOfIsometry Completion.toComplₗᵢ.toLinearMap LinearMap.id
    Completion.denseRange_coe Function.surjective_id.denseRange fun _ ↦ by simp

@[simp]
theorem ridIsometryCompletion_tmul [CompleteSpace E] (x : E) (c : 𝕜) :
    ridIsometryCompletion 𝕜 E (x ⊗ₜ[𝕜] c : E ⊗[𝕜] 𝕜) = c • x :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ (x ⊗ₜ[𝕜] c)

@[simp]
theorem ridIsometryCompletion_symm_apply [CompleteSpace E] (x : E) :
    (ridIsometryCompletion 𝕜 E).symm x = (x ⊗ₜ[𝕜] (1 : 𝕜) : E ⊗[𝕜] 𝕜) :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ x

theorem ridIsometryCompletion_comp_rTensorCompletion [CompleteSpace E] [CompleteSpace F]
    (f : E →L[𝕜] F) : (ridIsometryCompletion 𝕜 F : _ →L[𝕜] F) ∘L f.rTensorCompletion 𝕜 =
      f ∘L (ridIsometryCompletion 𝕜 E : _ →L[𝕜] E) :=
  completion_ext fun _ _ ↦ by simp

@[simp]
theorem conjStarAlgEquiv_ridIsometryCompletion_rTensorCompletion [CompleteSpace E]
    (f : E →L[𝕜] E) :
    (ridIsometryCompletion 𝕜 E).conjStarAlgEquiv (f.rTensorCompletion 𝕜) = f := by
  ext; simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

theorem completionLeftIsometry_comp_lTensorCompletion (g : F →L[𝕜] F') :
    (completionLeftIsometry 𝕜 E F' : _ →L[𝕜] _) ∘L g.lTensorCompletion E =
      g.lTensorCompletion (Completion E) ∘L (completionLeftIsometry 𝕜 E F : _ →L[𝕜] _) :=
  completion_ext fun _ _ ↦ by simp

theorem completionRightIsometry_comp_rTensorCompletion (f : E →L[𝕜] E') :
    (completionRightIsometry 𝕜 E' F : _ →L[𝕜] _) ∘L f.rTensorCompletion F =
      f.rTensorCompletion (Completion F) ∘L (completionRightIsometry 𝕜 E F : _ →L[𝕜] _) :=
  completion_ext fun _ _ ↦ by simp

theorem assocIsometryCompletion_comp_rTensorCompletion_rTensorCompletion (f : E →L[𝕜] E') :
    (assocIsometryCompletion 𝕜 E' F G : _ →L[𝕜] _) ∘L (f.rTensorCompletion F).rTensorCompletion G =
      f.rTensorCompletion (Completion (F ⊗[𝕜] G)) ∘L
        (assocIsometryCompletion 𝕜 E F G : _ →L[𝕜] _) :=
  completion_ext₃ fun _ _ _ ↦ by simp

theorem assocIsometryCompletion_comp_lTensorCompletion_rTensorCompletion (g : F →L[𝕜] F') :
    (assocIsometryCompletion 𝕜 E F' G : _ →L[𝕜] _) ∘L (g.lTensorCompletion E).rTensorCompletion G =
      (g.rTensorCompletion G).lTensorCompletion E ∘L
        (assocIsometryCompletion 𝕜 E F G : _ →L[𝕜] _) :=
  completion_ext₃ fun _ _ _ ↦ by simp

theorem assocIsometryCompletion_comp_lTensorCompletion (h : G →L[𝕜] G') :
    (assocIsometryCompletion 𝕜 E F G' : _ →L[𝕜] _) ∘L h.lTensorCompletion (Completion (E ⊗[𝕜] F)) =
      (h.lTensorCompletion F).lTensorCompletion E ∘L
        (assocIsometryCompletion 𝕜 E F G : _ →L[𝕜] _) :=
  completion_ext₃ fun _ _ _ ↦ by simp

@[simp]
theorem conjStarAlgEquiv_assocIsometryCompletion_rTensorCompletion_rTensorCompletion
    (f : E →L[𝕜] E) : (assocIsometryCompletion 𝕜 E F G).conjStarAlgEquiv
      ((f.rTensorCompletion F).rTensorCompletion G) =
      f.rTensorCompletion (Completion (F ⊗[𝕜] G)) := by
  ext w
  simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using
    congr($(assocIsometryCompletion_comp_rTensorCompletion_rTensorCompletion f)
      ((assocIsometryCompletion 𝕜 E F G).symm w))

@[simp]
theorem conjStarAlgEquiv_assocIsometryCompletion_lTensorCompletion_rTensorCompletion
    (g : F →L[𝕜] F) : (assocIsometryCompletion 𝕜 E F G).conjStarAlgEquiv
      ((g.lTensorCompletion E).rTensorCompletion G) =
      (g.rTensorCompletion G).lTensorCompletion E := by
  ext w
  simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using
    congr($(assocIsometryCompletion_comp_lTensorCompletion_rTensorCompletion g)
      ((assocIsometryCompletion 𝕜 E F G).symm w))

@[simp]
theorem conjStarAlgEquiv_assocIsometryCompletion_lTensorCompletion (h : G →L[𝕜] G) :
    (assocIsometryCompletion 𝕜 E F G).conjStarAlgEquiv
      (h.lTensorCompletion (Completion (E ⊗[𝕜] F))) =
      (h.lTensorCompletion F).lTensorCompletion E := by
  ext w
  simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using
    congr($(assocIsometryCompletion_comp_lTensorCompletion h)
      ((assocIsometryCompletion 𝕜 E F G).symm w))

end TensorProduct

/-! ### Amplifications of isomorphisms -/

namespace ContinuousLinearEquiv

variable (F) in
/-- The **left amplification** `S ⊗ 1 : E ⊗̂ F ≃ E' ⊗̂ F` of an isomorphism `S : E ≃ E'`, with
inverse `S⁻¹ ⊗ 1`. -/
def rTensorCompletion (S : E ≃L[𝕜] E') : Completion (E ⊗[𝕜] F) ≃L[𝕜] Completion (E' ⊗[𝕜] F) :=
  .ofContinuousLinearMap ((S : E →L[𝕜] E').rTensorCompletion F)
    ((S.symm : E' →L[𝕜] E).rTensorCompletion F)
    (by rw [← ContinuousLinearMap.rTensorCompletion_comp, S.coe_comp_coe_symm,
      ContinuousLinearMap.rTensorCompletion_id])
    (by rw [← ContinuousLinearMap.rTensorCompletion_comp, S.coe_symm_comp_coe,
      ContinuousLinearMap.rTensorCompletion_id])

variable (F) in
@[simp]
theorem coe_rTensorCompletion (S : E ≃L[𝕜] E') :
    (S.rTensorCompletion F : Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E' ⊗[𝕜] F)) =
      (S : E →L[𝕜] E').rTensorCompletion F :=
  (rfl)

variable (F) in
@[simp]
theorem rTensorCompletion_apply (S : E ≃L[𝕜] E') (x : Completion (E ⊗[𝕜] F)) :
    S.rTensorCompletion F x = (S : E →L[𝕜] E').rTensorCompletion F x :=
  (rfl)

variable (F) in
@[simp]
theorem symm_rTensorCompletion (S : E ≃L[𝕜] E') :
    (S.rTensorCompletion F).symm = S.symm.rTensorCompletion F :=
  (rfl)

variable (E) in
/-- The **right amplification** `1 ⊗ S : E ⊗̂ F ≃ E ⊗̂ F'` of an isomorphism `S : F ≃ F'`, with
inverse `1 ⊗ S⁻¹`. -/
def lTensorCompletion (S : F ≃L[𝕜] F') : Completion (E ⊗[𝕜] F) ≃L[𝕜] Completion (E ⊗[𝕜] F') :=
  .ofContinuousLinearMap ((S : F →L[𝕜] F').lTensorCompletion E)
    ((S.symm : F' →L[𝕜] F).lTensorCompletion E)
    (by rw [← ContinuousLinearMap.lTensorCompletion_comp, S.coe_comp_coe_symm,
      ContinuousLinearMap.lTensorCompletion_id])
    (by rw [← ContinuousLinearMap.lTensorCompletion_comp, S.coe_symm_comp_coe,
      ContinuousLinearMap.lTensorCompletion_id])

variable (E) in
@[simp]
theorem coe_lTensorCompletion (S : F ≃L[𝕜] F') :
    (S.lTensorCompletion E : Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F')) =
      (S : F →L[𝕜] F').lTensorCompletion E :=
  (rfl)

variable (E) in
@[simp]
theorem lTensorCompletion_apply (S : F ≃L[𝕜] F') (x : Completion (E ⊗[𝕜] F)) :
    S.lTensorCompletion E x = (S : F →L[𝕜] F').lTensorCompletion E x :=
  (rfl)

variable (E) in
@[simp]
theorem symm_lTensorCompletion (S : F ≃L[𝕜] F') :
    (S.lTensorCompletion E).symm = S.symm.lTensorCompletion E :=
  (rfl)

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable (F) in
/-- Precomposing with an isomorphism does not change the range of a left amplification:
`range ((f ∘ S) ⊗ 1) = range (f ⊗ 1)`. -/
theorem range_rTensorCompletion_comp_continuousLinearEquiv (f : E' →L[𝕜] G) (S : E ≃L[𝕜] E') :
    Set.range ((f ∘L (S : E →L[𝕜] E')).rTensorCompletion F) =
      Set.range (f.rTensorCompletion F) := by
  rw [rTensorCompletion_comp, coe_comp, ← S.coe_rTensorCompletion F,
    ContinuousLinearEquiv.coe_coe, (S.rTensorCompletion F).surjective.range_comp]

variable (E) in
/-- Precomposing with an isomorphism does not change the range of a right amplification:
`range (1 ⊗ (g ∘ S)) = range (1 ⊗ g)`. -/
theorem range_lTensorCompletion_comp_continuousLinearEquiv (g : F' →L[𝕜] G) (S : F ≃L[𝕜] F') :
    Set.range ((g ∘L (S : F →L[𝕜] F')).lTensorCompletion E) =
      Set.range (g.lTensorCompletion E) := by
  rw [lTensorCompletion_comp, coe_comp, ← S.coe_lTensorCompletion E,
    ContinuousLinearEquiv.coe_coe, (S.lTensorCompletion E).surjective.range_comp]

end ContinuousLinearMap
