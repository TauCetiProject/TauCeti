/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.FundamentalVectorField
public import TauCeti.Geometry.Manifold.FiberBundle.Submersion

/-!
# Tensorial forms of type `Ad` on a principal bundle

Let `P` be a smooth principal `G`-bundle over `B`, with charted total space
`TauCeti.ManifoldTotalSpace G P` and Lie algebra `𝔤` of `G`. A `𝔤`-valued `k`-form `η` on the total
space is **tensorial of type `Ad`** (`TauCeti.PrincipalBundle.IsAdTensorialForm`) when

* it is horizontal: it vanishes as soon as one of its arguments is a fundamental vector `ξ♯`, and
* it is equivariant: `R_g^* η = Ad(g⁻¹) ∘ η` for every `g ∈ G`.

These are the forms on `P` that correspond to `k`-forms on `B` with values in the adjoint bundle
`ad(P) = P ×_G 𝔤` (Kobayashi–Nomizu I, Example II.5.2); that correspondence is not constructed
here. They form a real vector space: sums, negatives and multiples of tensorial forms are
tensorial. A tensorial form vanishes on every vertical tangent vector
(`TauCeti.PrincipalBundle.IsAdTensorialForm.apply_eq_zero_of_mfderiv_proj_eq_zero`).

**Invariant images of tensorial forms descend.** Let `L : 𝔤 → F` be a continuous linear map
invariant under the adjoint action, `L ∘ Ad(g) = L` for every `g ∈ G`; for instance a covector
fixed by the coadjoint action. For a tensorial form `η` the `F`-valued form `L ∘ η` is horizontal
and invariant under the action, so it is basic for the bundle projection `π`
(`TauCeti.PrincipalBundle.IsAdTensorialForm.isBasic_mapCoeff`), and it is the pullback of a unique
form `⟨L, η⟩_B` on the base (`TauCeti.PrincipalBundle.IsAdTensorialForm.descendedPairing`,
`TauCeti.PrincipalBundle.IsAdTensorialForm.eq_descendedPairing_iff`). No connectedness of `G` is
needed, as `L` is invariant under the whole group.

**Commutative structure groups.** When `G` is commutative its adjoint action is trivial, so every
tensorial form is invariant under the action. Being horizontal as well, it is basic for the bundle
projection `π` (`TauCeti.PrincipalBundle.IsAdTensorialForm.isBasic`), so it descends to `B`.
Conversely, the pullback `π^* a` of every `𝔤`-valued form `a` on the base is tensorial
(`TauCeti.PrincipalBundle.isAdTensorialForm_mpullback_proj`).

The connection forms form an affine space over the tensorial one-forms; that is proved in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine`.

## Main definitions

* `TauCeti.PrincipalBundle.IsAdTensorialForm η`: the `𝔤`-valued form `η` on the total space is
  horizontal and `Ad`-equivariant.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.descendedPairing`: the form `⟨L, η⟩_B` on the base
  whose pullback is the image `L ∘ η` of a tensorial form `η` under an `Ad`-invariant map `L`.
* `TauCeti.PrincipalBundle.adTensorialForms G P IB IG k`: the vector space of tensorial `k`-forms.

## Main results

* `TauCeti.PrincipalBundle.IsAdTensorialForm.mpullback_op_smul`: equivariance as the pullback
  identity `R_g^* η = Ad(g⁻¹) ∘ η`, with converse
  `TauCeti.PrincipalBundle.IsAdTensorialForm.of_mpullback_op_smul`.
* `TauCeti.PrincipalBundle.isAdTensorialForm_one_iff`: the two laws for one-forms.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.isBasic_mapCoeff`: the image of a tensorial form under
  an `Ad`-invariant map is basic for the bundle projection.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.isBasic`: for a commutative structure group, a
  tensorial form is basic for the bundle projection.
* `TauCeti.PrincipalBundle.isAdTensorialForm_mpullback_proj`: for a commutative structure group,
  the pullback of a form on the base is tensorial.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (tensorial forms).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj proj_smul)

namespace TauCeti.PrincipalBundle

variable {B G : Type*} {P : B → Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] {k : ℕ}

/-- A **tensorial form of type `Ad`** on a smooth principal bundle: a smooth `k`-form `η` on the
total space with values in the Lie algebra `GroupLieAlgebra IG G` (the model space `EG`) which is

* horizontal, vanishing as soon as one of its arguments is a fundamental vector `ξ♯`, and
* equivariant, `η_{x · g}(d(R_g)_x v₁, …, d(R_g)_x v_k) = Ad(g⁻¹) (η_x(v₁, …, v_k))`, that is
  `R_g^* η = Ad(g⁻¹) ∘ η`.

These correspond to the `k`-forms on the base with values in the adjoint bundle `ad(P)`. -/
structure IsAdTensorialForm (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) :
    Prop where
  /-- A tensorial form vanishes as soon as one of its arguments is a fundamental vector. -/
  apply_update_rightFundamentalVectorField (x : ManifoldTotalSpace G P)
    (v : Fin k → TangentSpace (IB.prod IG) x) (i : Fin k) (ξ : GroupLieAlgebra IG G) :
    η.val x (update v i (rightFundamentalVectorField (IB.prod IG) ξ x)) = 0
  /-- A tensorial form is equivariant: right translation by `g` transforms it by `Ad(g⁻¹)`. -/
  apply_mfderiv_op_smul (g : G) (x : ManifoldTotalSpace G P)
    (v : Fin k → TangentSpace (IB.prod IG) x) :
    η.val (op g • x) (fun i ↦ mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x (v i)) =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (η.val x v)

namespace IsAdTensorialForm

variable {η η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}

/-! ### The vector space of tensorial forms -/

/-- The zero form is tensorial. -/
theorem zero : IsAdTensorialForm (0 : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) where
  apply_update_rightFundamentalVectorField x _ _ _ := by
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, FunLike.coe_zero]
  apply_mfderiv_op_smul g x v := by
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, FunLike.coe_zero]
    -- The adjoint action is read as a linear map of the model space.
    exact (map_zero (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG)).symm

/-- The sum of two tensorial forms is tensorial. -/
theorem add (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η') :
    IsAdTensorialForm (η + η') where
  apply_update_rightFundamentalVectorField x v i ξ := by
    simp only [Submodule.coe_add, Pi.add_apply, add_apply,
      hη.apply_update_rightFundamentalVectorField, hη'.apply_update_rightFundamentalVectorField,
      add_zero]
  apply_mfderiv_op_smul g x v := by
    simp only [Submodule.coe_add, Pi.add_apply, add_apply,
      hη.apply_mfderiv_op_smul, hη'.apply_mfderiv_op_smul]
    -- The adjoint action is read as a linear map of the model space.
    exact (map_add (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG) _ _).symm

/-- A real multiple of a tensorial form is tensorial. -/
theorem smul (hη : IsAdTensorialForm η) (c : ℝ) : IsAdTensorialForm (c • η) where
  apply_update_rightFundamentalVectorField x v i ξ := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_apply,
      hη.apply_update_rightFundamentalVectorField, smul_zero]
  apply_mfderiv_op_smul g x v := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_apply,
      hη.apply_mfderiv_op_smul]
    -- The adjoint action is read as a linear map of the model space.
    exact (map_smul (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG) _ _).symm

/-- The negative of a tensorial form is tensorial. -/
theorem neg (hη : IsAdTensorialForm η) : IsAdTensorialForm (-η) := by
  rw [← neg_one_smul ℝ η]
  exact hη.smul (-1)

/-- The difference of two tensorial forms is tensorial. -/
theorem sub (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η') :
    IsAdTensorialForm (η - η') := by
  simpa only [sub_eq_add_neg] using hη.add hη'.neg

/-! ### Horizontality and equivariance -/

/-- **Equivariance of a tensorial form as a pullback identity**: right translation by `g` pulls a
tensorial form back to its image under `Ad(g⁻¹)`, `R_g^* η = Ad(g⁻¹) ∘ η`. -/
theorem mpullback_op_smul [PrincipalBundle G P] (hη : IsAdTensorialForm η) (g : G) :
    SmoothForm.mpullback (fun x : ManifoldTotalSpace G P ↦ op g • x) (contMDiff_const_smul (op g))
        η =
      SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹) η := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [SmoothForm.mpullback_apply, hη.apply_mfderiv_op_smul,
    SmoothForm.coe_mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)]
  exact (RoughForm.mapCoeff_apply (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)
    η.val x v).symm

/-- A form that vanishes on fundamental vectors and satisfies the pullback identity
`R_g^* η = Ad(g⁻¹) ∘ η` for every `g` is tensorial; this is the converse of
`TauCeti.PrincipalBundle.IsAdTensorialForm.mpullback_op_smul`. -/
theorem of_mpullback_op_smul [PrincipalBundle G P]
    (h₁ : ∀ (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x) (i : Fin k)
      (ξ : GroupLieAlgebra IG G),
      η.val x (update v i (rightFundamentalVectorField (IB.prod IG) ξ x)) = 0)
    (h₂ : ∀ g : G, SmoothForm.mpullback (fun x : ManifoldTotalSpace G P ↦ op g • x)
        (contMDiff_const_smul (op g)) η =
      SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹) η) :
    IsAdTensorialForm η where
  apply_update_rightFundamentalVectorField := h₁
  apply_mfderiv_op_smul g x v := by
    have h := congrArg (fun φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k ↦ φ.val x v)
      (h₂ g)
    rwa [SmoothForm.mpullback_apply,
      SmoothForm.coe_mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹),
      RoughForm.mapCoeff_apply (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)]
      at h

/-- **Tensorial forms are horizontal**: a tensorial form vanishes as soon as one of its arguments is
vertical, that is, lies in the kernel of the derivative of the bundle projection. -/
theorem apply_eq_zero_of_mfderiv_proj_eq_zero [PrincipalBundle G P] (hη : IsAdTensorialForm η)
    {x : ManifoldTotalSpace G P} (v : Fin k → TangentSpace (IB.prod IG) x) {j : Fin k}
    (hj : mfderiv (IB.prod IG) IB (proj G P) x (v j) = 0) : η.val x v = 0 := by
  -- The vertical vector `v j` is the value of a fundamental vector field.
  obtain ⟨ξ, hξ⟩ := (range_rightFundamentalLinearMap_eq_ker_mfderiv_proj x).ge hj
  rw [rightFundamentalLinearMap_apply] at hξ
  simpa only [hξ, update_eq_self] using hη.apply_update_rightFundamentalVectorField x v j ξ

end IsAdTensorialForm

variable (G P IB IG k) in
/-- The real vector space `Ω^k(B; ad P)` of the tensorial `k`-forms of type `Ad`
(`TauCeti.PrincipalBundle.IsAdTensorialForm`), as a subspace of the `𝔤`-valued `k`-forms on the
total space. -/
def adTensorialForms : Submodule ℝ (SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) where
  carrier := {η | IsAdTensorialForm η}
  add_mem' := IsAdTensorialForm.add
  zero_mem' := IsAdTensorialForm.zero
  smul_mem' c _ hη := hη.smul c

@[simp]
theorem mem_adTensorialForms {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k} :
    η ∈ adTensorialForms G P IB IG k ↔ IsAdTensorialForm η :=
  Iff.rfl

/-- A one-form is tensorial of type `Ad` exactly when it vanishes on fundamental vectors and is
equivariant, `η_{x · g}(d(R_g)_x v) = Ad(g⁻¹) (η_x v)`. -/
theorem isAdTensorialForm_one_iff {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} :
    IsAdTensorialForm η ↔
      (∀ (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G),
        η.val x ![rightFundamentalVectorField (IB.prod IG) ξ x] = 0) ∧
      ∀ (g : G) (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x),
        η.val (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
          Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (η.val x ![v]) := by
  -- A family of one vector is constant, `![w] = fun _ ↦ w`, and so is any update of it.
  simp only [Matrix.vec_single_eq_const]
  refine ⟨fun hη ↦ ⟨fun x ξ ↦ ?_, fun g x v ↦ hη.apply_mfderiv_op_smul g x _⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun x v i ξ ↦ ?_, fun g x v ↦ ?_⟩⟩
  · have h := hη.apply_update_rightFundamentalVectorField x 0 0 ξ
    rwa [update_eq_const_of_subsingleton, ← const_def] at h
  · rw [update_eq_const_of_subsingleton, ← const_def]
    exact h₁ x ξ
  · rw [show v = fun _ ↦ v 0 from funext fun i ↦ congrArg v (Subsingleton.elim i 0)]
    exact h₂ g x (v 0)

/-! ### Invariant images of tensorial forms -/

section Descent

variable [PrincipalBundle G P] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : EG →L[ℝ] F}

namespace IsAdTensorialForm

variable {η η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}

/-- **Invariant images of tensorial forms are basic.** For a tensorial form `η` of type `Ad` and a
continuous linear map `L` invariant under the adjoint action, `L ∘ Ad(g) = L`, the form `L ∘ η` is
horizontal and invariant under the action, so it is basic for the bundle projection. -/
theorem isBasic_mapCoeff (hη : IsAdTensorialForm η)
    (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X) :
    RoughForm.IsBasic (V := F) IB (proj G P) (SmoothForm.mapCoeff L η).val := by
  refine RoughForm.isBasic_of_mpullback_eq (σ := fun g : G ↦ fun x ↦ op g • x)
    (ManifoldTotalSpace.contMDiff_proj 1 G P IB IG |>.mdifferentiable one_ne_zero)
    (fun g ↦ (contMDiff_const_smul (op g)).mdifferentiable one_ne_zero)
    (fun g ↦ funext (proj_smul (op g)))
    (fun x y h ↦ .inr (exists_op_smul_eq_of_proj_eq h))
    (fun x v j hj ↦ ?_) fun g ↦ ?_
  · rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      hη.apply_eq_zero_of_mfderiv_proj_eq_zero v hj, map_zero]
  · refine funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
    simp only [mpullback_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      hη.apply_mfderiv_op_smul]
    exact hL g⁻¹ (η.val x v)

variable [IB.Boundaryless] [IG.Boundaryless]

/-- The **descended pairing** `⟨L, η⟩_B` of a tensorial form `η` of type `Ad` with a continuous
linear map `L` invariant under the adjoint action: the unique form on the base whose pullback along
the bundle projection is `L ∘ η`
(`TauCeti.PrincipalBundle.IsAdTensorialForm.eq_descendedPairing_iff`). -/
def descendedPairing (hη : IsAdTensorialForm η)
    (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X) :
    SmoothForm IB B F k :=
  SmoothForm.descendedForm (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG)
    (ManifoldTotalSpace.proj_surjective G P) _ (hη.isBasic_mapCoeff hL)

variable {hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X}

/-- The descended pairing of a tensorial form pulls back to `L ∘ η` on the total space. -/
@[simp]
theorem mpullback_proj_descendedPairing (hη : IsAdTensorialForm η) :
    SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
        (hη.descendedPairing hL) =
      SmoothForm.mapCoeff L η :=
  SmoothForm.mpullback_descendedForm

/-- The descended pairing of a tensorial form `η` is the unique form on the base pulling back to
`L ∘ η`. -/
theorem eq_descendedPairing_iff (hη : IsAdTensorialForm η) {β : SmoothForm IB B F k} :
    β = hη.descendedPairing hL ↔
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) β =
        SmoothForm.mapCoeff L η :=
  SmoothForm.eq_descendedForm_iff

/-- The descended pairing of a tensorial form, evaluated on images of tangent vectors of the total
space under the derivative of the projection, is `L ∘ η`. -/
theorem descendedPairing_apply_mfderiv (hη : IsAdTensorialForm η) (x : ManifoldTotalSpace G P)
    (v : Fin k → TangentSpace (IB.prod IG) x) :
    (hη.descendedPairing hL).val (proj G P x) (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) =
      L (η.val x v) := by
  rw [descendedPairing, SmoothForm.descendedForm_apply_mfderiv, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply]

/-- The descended pairing of the zero form is zero. -/
@[simp]
theorem descendedPairing_zero :
    descendedPairing (η := (0 : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k)) zero hL =
      0 := by
  rw [eq_comm, eq_descendedPairing_iff, map_zero, map_zero]

/-- The descended pairing is additive in the tensorial form. -/
@[simp]
theorem descendedPairing_add (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η') :
    (hη.add hη').descendedPairing hL = hη.descendedPairing hL + hη'.descendedPairing hL := by
  symm
  rw [eq_descendedPairing_iff, map_add, mpullback_proj_descendedPairing,
    mpullback_proj_descendedPairing, map_add]

/-- The descended pairing commutes with real multiples of the tensorial form. -/
@[simp]
theorem descendedPairing_smul (hη : IsAdTensorialForm η) (c : ℝ) :
    (hη.smul c).descendedPairing hL = c • hη.descendedPairing hL := by
  symm
  rw [eq_descendedPairing_iff, map_smul, mpullback_proj_descendedPairing, map_smul]

/-- The descended pairing of the negative of a tensorial form is the negative. -/
@[simp]
theorem descendedPairing_neg (hη : IsAdTensorialForm η) :
    hη.neg.descendedPairing hL = -hη.descendedPairing hL := by
  symm
  rw [eq_descendedPairing_iff, map_neg, mpullback_proj_descendedPairing, map_neg]

/-- The descended pairing of a difference of tensorial forms is the difference. -/
@[simp]
theorem descendedPairing_sub (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η') :
    (hη.sub hη').descendedPairing hL = hη.descendedPairing hL - hη'.descendedPairing hL := by
  symm
  rw [eq_descendedPairing_iff, map_sub, mpullback_proj_descendedPairing,
    mpullback_proj_descendedPairing, map_sub]

end IsAdTensorialForm

end Descent

/-! ### Commutative structure groups -/

section Commutative

variable [PrincipalBundle G P] [IsMulCommutative G]

namespace IsAdTensorialForm

variable {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}

/-- **Tensorial forms for a commutative group are basic.** When `G` is commutative its adjoint
action is trivial, so a tensorial form is invariant under the action; being horizontal, it is basic
for the bundle projection, and so descends to the base. -/
theorem isBasic (hη : IsAdTensorialForm η) : RoughForm.IsBasic (V := EG) IB (proj G P) η.val := by
  -- The trivial adjoint action is read as the identity of the model space.
  simpa only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_id] using
    hη.isBasic_mapCoeff (L := ContinuousLinearMap.id ℝ EG) fun g X ↦ by
      rw [Lie.adjointContinuousLinearMap_eq_id]
      exact ContinuousLinearMap.id_apply (R₁ := ℝ) X

end IsAdTensorialForm

/-- **Forms on the base pull back to tensorial forms.** For a commutative structure group, the
pullback `π^* a` along the bundle projection of a `𝔤`-valued form `a` on the base is tensorial of
type `Ad`. -/
theorem isAdTensorialForm_mpullback_proj (a : SmoothForm IB B EG k) :
    IsAdTensorialForm
      (SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a) where
  apply_update_rightFundamentalVectorField x v i ξ := by
    rw [SmoothForm.mpullback_apply]
    -- The derivative of the projection kills the fundamental vector `ξ♯`.
    have hv : (fun j ↦ mfderiv (IB.prod IG) IB (proj G P) x
        (update v i (rightFundamentalVectorField (IB.prod IG) ξ x) j)) =
          update (fun j ↦ mfderiv (IB.prod IG) IB (proj G P) x (v j)) i 0 := by
      ext j : 1
      rw [apply_update (fun _ ↦ mfderiv (IB.prod IG) IB (proj G P) x),
        mfderiv_proj_rightFundamentalVectorField]
    rw [hv, ContinuousAlternatingMap.map_update_zero]
  apply_mfderiv_op_smul g x v := by
    -- The projection is invariant under the action, so `R_g^* π^* a = π^* a`.
    have h := SmoothForm.mpullback_mpullback (fun y : ManifoldTotalSpace G P ↦ op g • y)
      (proj G P) (contMDiff_const_smul (op g)) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a
    simp only [show proj G P ∘ (fun y ↦ op g • y) = proj G P from funext (proj_smul (op g))] at h
    rw [← SmoothForm.mpullback_apply _ (contMDiff_const_smul (op g)), h,
      Lie.adjointContinuousLinearMap_eq_id]
    -- The trivial adjoint action is read as the identity of the model space.
    exact (ContinuousLinearMap.id_apply (R₁ := ℝ) (M₁ := EG) _).symm

end Commutative

end TauCeti.PrincipalBundle
