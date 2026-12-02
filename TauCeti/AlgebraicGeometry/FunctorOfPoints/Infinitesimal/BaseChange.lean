/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.InfinitesimallyLinear

/-!
# Base change of tangent spaces along the test algebra

For a presheaf `F` on the algebraic affine site, an algebra map `φ : A ⟶ A'` and a point
`x : F(A)` with image `x' = F(φ) x`, the map `A[ε] → A'[ε]`, `a + bε ↦ φ a + φ b ε`, sends tangent
vectors at `x` to tangent vectors at `x'`. For infinitesimally linear `F` this map is
`φ`-semilinear for the intrinsic module structures, so the tangent module is functorial in the
point `x`.

## Main declarations

* `CommAlgCat.dualNumberBaseChange φ`: the morphism `A[ε] ⟶ A'[ε]` induced by `φ`.
* `TauCeti.FunctorOfPoints.tangentSpace.baseChange φ v`: the image of a tangent vector at `x`
  in the tangent space at `F(φ) x`, with `baseChange_id`, `baseChange_comp` and the compatibility
  `tangentMap_baseChange` with differentials.
* `TauCeti.FunctorOfPoints.tangentSpace.baseChangeₛₗ`: for infinitesimally linear `F`, the
  `φ`-semilinear map `tangentSpace F x →ₛₗ[φ] tangentSpace F (F(φ) x)`.
-/

public section

open CategoryTheory Opposite TrivSqZeroExt CommAlgCat

universe u

variable {R : Type u} [CommRing R]

namespace CommAlgCat

variable {A A' : CommAlgCat.{u} R}

/-- The morphism `A[ε] ⟶ A'[ε]`, `a + bε ↦ φ a + φ b ε`, induced by `φ : A ⟶ A'`. -/
noncomputable abbrev dualNumberBaseChange (φ : A ⟶ A') : sqZeroExt A A ⟶ sqZeroExt A' A' :=
  sqZeroExtBaseChange φ φ.hom.toRingHom.toAddMonoidHom fun a m ↦ by simp

/-- The morphism `A[ε₁, ε₂] ⟶ A'[ε₁, ε₂]` induced by `φ : A ⟶ A'`. -/
noncomputable abbrev dualNumber₂BaseChange (φ : A ⟶ A') :
    sqZeroExt A (A × A) ⟶ sqZeroExt A' (A' × A') :=
  sqZeroExtBaseChange φ
    (φ.hom.toRingHom.toAddMonoidHom.prodMap φ.hom.toRingHom.toAddMonoidHom) fun a m ↦ by
      ext <;> simp

/-- Base change of dual numbers commutes with multiplication of `ε` by a scalar. -/
lemma sqZeroExtMap_smul_dualNumberBaseChange (φ : A ⟶ A') (c : A) :
    sqZeroExtMap (c • LinearMap.id : A →ₗ[A] A) ≫ dualNumberBaseChange φ =
      dualNumberBaseChange φ ≫ sqZeroExtMap (φ c • LinearMap.id : A' →ₗ[A'] A') :=
  sqZeroExtMap_baseChange φ _ _ _ _ fun m ↦ by simp

/-- Base change commutes with the first projection `A[ε₁, ε₂] → A[ε]`. -/
lemma sqZeroExtMap_fst_dualNumberBaseChange (φ : A ⟶ A') :
    sqZeroExtMap (LinearMap.fst A A A) ≫ dualNumberBaseChange φ =
      dualNumber₂BaseChange φ ≫ sqZeroExtMap (LinearMap.fst A' A' A') :=
  sqZeroExtMap_baseChange φ _ _ _ _ fun _ ↦ rfl

/-- Base change commutes with the second projection `A[ε₁, ε₂] → A[ε]`. -/
lemma sqZeroExtMap_snd_dualNumberBaseChange (φ : A ⟶ A') :
    sqZeroExtMap (LinearMap.snd A A A) ≫ dualNumberBaseChange φ =
      dualNumber₂BaseChange φ ≫ sqZeroExtMap (LinearMap.snd A' A' A') :=
  sqZeroExtMap_baseChange φ _ _ _ _ fun _ ↦ rfl

/-- Base change commutes with the fold map `A[ε₁, ε₂] → A[ε]`, `εᵢ ↦ ε`. -/
lemma sqZeroExtMap_fold_dualNumberBaseChange (φ : A ⟶ A') :
    sqZeroExtMap (LinearMap.coprod LinearMap.id LinearMap.id : A × A →ₗ[A] A) ≫
        dualNumberBaseChange φ =
      dualNumber₂BaseChange φ ≫
        sqZeroExtMap (LinearMap.coprod LinearMap.id LinearMap.id : A' × A' →ₗ[A'] A') :=
  sqZeroExtMap_baseChange φ _ _ _ _ fun m ↦ by simp

end CommAlgCat

namespace TauCeti.FunctorOfPoints

namespace tangentSpace

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {A A' A'' : CommAlgCat.{u} R}
  {x : F.obj (op (op A))}

/-- The image of a tangent vector at `x` along `A[ε] ⟶ A'[ε]`, a tangent vector at `F(φ) x`. -/
noncomputable def baseChange (φ : A ⟶ A') (v : tangentSpace F x) :
    tangentSpace F (F.map φ.op.op x) :=
  .mk (F.map (dualNumberBaseChange φ).op.op v.val) (by
    rw [map_op_op_comp_apply, sqZeroExtBaseChange_fst, ← map_op_op_comp_apply, v.map_val])

@[simp]
lemma baseChange_val (φ : A ⟶ A') (v : tangentSpace F x) :
    (baseChange φ v).val = F.map (dualNumberBaseChange φ).op.op v.val :=
  mk_val _ _

/-- Base change along the identity does not change the underlying point. -/
lemma baseChange_id_val (v : tangentSpace F x) : (baseChange (𝟙 A) v).val = v.val := by
  rw [baseChange_val, show dualNumberBaseChange (𝟙 A) = 𝟙 _ from sqZeroExtBaseChange_id,
    op_id, op_id, F.map_id]
  rfl

/-- Base change along a composite is the composite of the base changes. -/
lemma baseChange_comp_val (φ : A ⟶ A') (ψ : A' ⟶ A'') (v : tangentSpace F x) :
    (baseChange (φ ≫ ψ) v).val = (baseChange ψ (baseChange φ v)).val := by
  rw [baseChange_val, baseChange_val, baseChange_val, map_op_op_comp_apply,
    sqZeroExtBaseChange_comp]
  rfl

/-- Base change commutes with the differential of a natural transformation. -/
lemma tangentMap_baseChange_val {G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (α : F ⟶ G)
    (φ : A ⟶ A') (v : tangentSpace F x) :
    (tangentMap α _ (baseChange φ v)).val = (baseChange φ (tangentMap α x v)).val := by
  rw [tangentMap_val, baseChange_val, baseChange_val, tangentMap_val, NatTrans.naturality_apply]

/-- Base change sends the zero tangent vector to the zero tangent vector. -/
@[simp]
lemma baseChange_zero (φ : A ⟶ A') : baseChange φ (0 : tangentSpace F x) = 0 := by
  ext
  rw [baseChange_val, zero_val, zero_val, map_op_op_comp_apply, sqZeroExtInl_baseChange,
    ← map_op_op_comp_apply]

/-- Base change is `φ`-semilinear for the scalar actions. -/
@[simp]
lemma baseChange_smul (φ : A ⟶ A') (a : A) (v : tangentSpace F x) :
    baseChange φ (a • v) = φ a • baseChange φ v := by
  ext
  rw [baseChange_val, smul_val, smul_val, baseChange_val, map_op_op_comp_apply,
    map_op_op_comp_apply, sqZeroExtMap_smul_dualNumberBaseChange]

/-- Restricting the base change of `pair v w` along the first projection gives the base change
of `v`. -/
private lemma baseChange_pair_fst [IsInfinitesimallyLinear F] (φ : A ⟶ A')
    (v w : tangentSpace F x) :
    F.map (sqZeroExtMap (LinearMap.fst A' A' A')).op.op
      (F.map (dualNumber₂BaseChange φ).op.op (pair v w)) = (baseChange φ v).val := by
  rw [map_op_op_comp_apply, ← sqZeroExtMap_fst_dualNumberBaseChange,
    ← map_op_op_comp_apply, pair_fst, baseChange_val]

private lemma baseChange_pair_snd [IsInfinitesimallyLinear F] (φ : A ⟶ A')
    (v w : tangentSpace F x) :
    F.map (sqZeroExtMap (LinearMap.snd A' A' A')).op.op
      (F.map (dualNumber₂BaseChange φ).op.op (pair v w)) = (baseChange φ w).val := by
  rw [map_op_op_comp_apply, ← sqZeroExtMap_snd_dualNumberBaseChange,
    ← map_op_op_comp_apply, pair_snd, baseChange_val]

/-- Base change is additive. -/
@[simp]
lemma baseChange_add [IsInfinitesimallyLinear F] (φ : A ⟶ A') (v w : tangentSpace F x) :
    baseChange φ (v + w) = baseChange φ v + baseChange φ w := by
  ext
  rw [add_val_of_fst_snd _ (baseChange_pair_fst φ v w) (baseChange_pair_snd φ v w),
    baseChange_val, add_val, map_op_op_comp_apply, map_op_op_comp_apply,
    sqZeroExtMap_fold_dualNumberBaseChange]

/-- For infinitesimally linear `F`, base change of tangent vectors along `φ : A ⟶ A'` is
`φ`-semilinear for the intrinsic module structures. -/
noncomputable def baseChangeₛₗ [IsInfinitesimallyLinear F] (φ : A ⟶ A') :
    tangentSpace F x →ₛₗ[φ.hom.toRingHom] tangentSpace F (F.map φ.op.op x) where
  toFun := baseChange φ
  map_add' := baseChange_add φ
  map_smul' := baseChange_smul φ

@[simp]
lemma baseChangeₛₗ_apply [IsInfinitesimallyLinear F] (φ : A ⟶ A') (v : tangentSpace F x) :
    baseChangeₛₗ φ v = baseChange φ v :=
  (rfl)

end tangentSpace

end TauCeti.FunctorOfPoints
