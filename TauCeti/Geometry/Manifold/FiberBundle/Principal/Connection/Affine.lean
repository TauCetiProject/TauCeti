/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature
public import TauCeti.Geometry.Manifold.FiberBundle.Submersion

/-!
# The affine space of connection forms

Let `P` be a smooth principal `G`-bundle over `B`, with charted total space
`TauCeti.ManifoldTotalSpace G P` and Lie algebra `𝔤` of `G`. A `𝔤`-valued `k`-form `η` on the total
space is **tensorial of type `Ad`** (`TauCeti.PrincipalBundle.IsAdTensorialForm`) when

* it is horizontal: it vanishes as soon as one of its arguments is a fundamental vector `ξ♯`, and
* it is equivariant: `R_g^* η = Ad(g⁻¹) ∘ η` for every `g ∈ G`.

These are the forms on `P` that correspond to `k`-forms on `B` with values in the adjoint bundle
`ad(P) = P ×_G 𝔤` (Kobayashi–Nomizu I, Example II.5.2); that correspondence is not constructed
here. They form a real vector space: sums, negatives and multiples of tensorial forms are
tensorial. This file shows that the connection forms
(`TauCeti.PrincipalBundle.IsConnectionForm`) form an affine space over the tensorial one-forms of
type `Ad`, and identifies these with the one-forms on `B` when `G` is commutative.

**The affine action.** Two connection forms take the same value `ξ` on `ξ♯` and are equivariant in
the same way, so their difference is tensorial
(`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_sub`). Conversely, adding a tensorial
one-form to a connection form changes neither its values on fundamental vectors nor its
equivariance, so `A + η` is a connection form (`TauCeti.PrincipalBundle.IsConnectionForm.add`).
Hence, once one connection form `A` is fixed, a one-form `A'` is a connection form exactly when
`A' - A` is tensorial
(`TauCeti.PrincipalBundle.IsConnectionForm.isConnectionForm_iff_isAdTensorialForm_sub`). The sum
of two connection forms is not a connection form: it takes the value `2 ξ` on `ξ♯`.

**Curvature.** The curvature `F_A = dA + ½ [A ∧ A]` of a connection form is a tensorial two-form of
type `Ad` (`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCurvature`), which
restates the horizontality and equivariance of `F_A` proved in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature`.

**Commutative structure groups.** When `G` is commutative its adjoint action is trivial, so a
tensorial form is invariant under the action. Being horizontal as well, it is basic for the bundle
projection `π` (`TauCeti.PrincipalBundle.IsAdTensorialForm.isBasic`), so it descends to `B`.
Conversely, the pullback `π^* a` of every `𝔤`-valued form `a` on the base is tensorial
(`TauCeti.PrincipalBundle.isAdTensorialForm_mpullback_proj`). So, over a boundaryless base and for
a boundaryless group, two connection forms differ by the pullback of exactly one one-form on the
base (`TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_eq_add_mpullback_proj`), and every
such sum is a connection form (`TauCeti.PrincipalBundle.IsConnectionForm.add_mpullback_proj`).
For the circle, `𝔤 = iℝ`, this is the familiar description of the connections on a Hermitian line
bundle as `A₀ + a` for a fixed connection `A₀` and imaginary one-forms `a` on the base.

## Main definitions

* `TauCeti.PrincipalBundle.IsAdTensorialForm η`: the `𝔤`-valued form `η` on the total space is
  horizontal and `Ad`-equivariant.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_sub`: the difference of two
  connection forms is tensorial of type `Ad`.
* `TauCeti.PrincipalBundle.IsConnectionForm.add`: a connection form plus a tensorial one-form is a
  connection form.
* `TauCeti.PrincipalBundle.IsConnectionForm.isConnectionForm_iff_isAdTensorialForm_sub`: the
  connection forms are the translates of a fixed one by the tensorial one-forms.
* `TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCurvature`: the curvature of a
  connection form is tensorial of type `Ad`.
* `TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_eq_add_mpullback_proj`: for a commutative
  structure group, two connection forms differ by the pullback of a unique one-form on the base.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (tensorial forms) and §2 (the difference of two connections).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.1 and Lemma 11.3 (the affine space of principal connections).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj proj_smul)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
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
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero]
  apply_mfderiv_op_smul g x v := by
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero]
    -- The adjoint action is read as a linear map of the model space.
    exact (map_zero (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG)).symm

/-- The sum of two tensorial forms is tensorial. -/
theorem add (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η') :
    IsAdTensorialForm (η + η') where
  apply_update_rightFundamentalVectorField x v i ξ := by
    simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      hη.apply_update_rightFundamentalVectorField, hη'.apply_update_rightFundamentalVectorField,
      add_zero]
  apply_mfderiv_op_smul g x v := by
    simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      hη.apply_mfderiv_op_smul, hη'.apply_mfderiv_op_smul]
    -- The adjoint action is read as a linear map of the model space.
    exact (map_add (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG) _ _).symm

/-- A real multiple of a tensorial form is tensorial. -/
theorem smul (hη : IsAdTensorialForm η) (c : ℝ) : IsAdTensorialForm (c • η) where
  apply_update_rightFundamentalVectorField x v i ξ := by
    simp only [Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      hη.apply_update_rightFundamentalVectorField, smul_zero]
  apply_mfderiv_op_smul g x v := by
    simp only [Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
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

/-- A one-form is tensorial of type `Ad` exactly when it vanishes on fundamental vectors and is
equivariant, `η_{x · g}(d(R_g)_x v) = Ad(g⁻¹) (η_x v)`. -/
theorem isAdTensorialForm_one_iff {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} :
    IsAdTensorialForm η ↔
      (∀ (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G),
        η.val x ![rightFundamentalVectorField (IB.prod IG) ξ x] = 0) ∧
      ∀ (g : G) (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x),
        η.val (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
          Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (η.val x ![v]) := by
  refine ⟨fun hη ↦ ⟨fun x ξ ↦ ?_, fun g x v ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun x v i ξ ↦ ?_, fun g x v ↦ ?_⟩⟩
  · convert hη.apply_update_rightFundamentalVectorField x ![0] 0 ξ using 2
    ext i
    fin_cases i
    simp
  · refine Eq.trans (congrArg (η.val (op g • x)) ?_) (hη.apply_mfderiv_op_smul g x ![v])
    ext i
    fin_cases i
    simp
  -- In the converse, a family of one vector is a family `![w]`.
  all_goals obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, by ext i; fin_cases i; simp⟩
  · obtain rfl := Fin.fin_one_eq_zero i
    convert h₁ x ξ using 2
    ext j
    fin_cases j
    simp
  · refine Eq.trans (congrArg (η.val (op g • x)) ?_) (h₂ g x w)
    ext i
    fin_cases i
    simp

/-! ### Connection forms as an affine space -/

namespace IsConnectionForm

variable {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The difference of two connection forms is tensorial of type `Ad`**: it vanishes on vertical
vectors, as both forms take the value `ξ` on `ξ♯`, and it is equivariant. -/
theorem isAdTensorialForm_sub (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    IsAdTensorialForm (A - A') := by
  refine isAdTensorialForm_one_iff.2 ⟨hA.sub_apply_rightFundamentalVectorField_eq_zero hA',
    fun g x v ↦ ?_⟩
  simp only [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
    hA.apply_mfderiv_op_smul, hA'.apply_mfderiv_op_smul]
  -- The adjoint action is read as a linear map of the model space.
  exact (map_sub (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG) _ _).symm

/-- **Translating a connection form by a tensorial one-form.** If `A` is a connection form and `η`
is tensorial of type `Ad`, then `A + η` is a connection form. -/
theorem add (hA : IsConnectionForm A) (hη : IsAdTensorialForm η) : IsConnectionForm (A + η) where
  apply_rightFundamentalVectorField x ξ := by
    simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      hA.apply_rightFundamentalVectorField, (isAdTensorialForm_one_iff.1 hη).1]
    -- The value `ξ` is read in the model space.
    exact add_zero (ξ : EG)
  apply_mfderiv_op_smul g x v := by
    simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      hA.apply_mfderiv_op_smul, (isAdTensorialForm_one_iff.1 hη).2]
    -- The adjoint action is read as a linear map of the model space.
    exact (map_add (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG) _ _).symm

/-- **The connection forms form an affine space over the tensorial one-forms.** Given a connection
form `A`, a one-form `A'` is a connection form exactly when `A' - A` is tensorial of type `Ad`. -/
theorem isConnectionForm_iff_isAdTensorialForm_sub (hA : IsConnectionForm A) :
    IsConnectionForm A' ↔ IsAdTensorialForm (A' - A) :=
  ⟨fun hA' ↦ hA'.isAdTensorialForm_sub hA, fun h ↦ add_sub_cancel A A' ▸ hA.add h⟩

/-- **The curvature of a connection form is tensorial of type `Ad`**: it is horizontal and
equivariant. -/
theorem isAdTensorialForm_gaugeCurvature [PrincipalBundle G P] [IB.Boundaryless]
    [IG.Boundaryless] [FiniteDimensional ℝ EG] {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A) :
    IsAdTensorialForm (gaugeCurvature β A) where
  apply_update_rightFundamentalVectorField x v i ξ :=
    hA.gaugeCurvature_apply_eq_zero_of_mfderiv_proj_eq_zero hβ _ (j := i) <| by
      rw [update_self]
      exact mfderiv_proj_rightFundamentalVectorField x ξ
  apply_mfderiv_op_smul g x v := by
    have := FiniteDimensional.completeSpace ℝ EG
    have h := congrArg (fun φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2 ↦ φ.val x v)
      (hA.mpullback_op_smul_gaugeCurvature hβ g)
    rwa [SmoothForm.mpullback_apply,
      SmoothForm.coe_mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹),
      RoughForm.mapCoeff_apply (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)]
      at h

end IsConnectionForm

/-! ### Commutative structure groups -/

section Commutative

variable [PrincipalBundle G P]

/-- Points of a principal bundle over the same base point differ by the right action of an element
of the structure group. -/
theorem exists_op_smul_eq_of_proj_eq {x y : ManifoldTotalSpace G P}
    (h : proj G P x = proj G P y) : ∃ g : G, op g • x = y := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  obtain ⟨⟨b', q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective y
  simp only [ManifoldTotalSpace.proj_homeomorph] at h
  subst h
  exact ⟨division G p q, by rw [ManifoldTotalSpace.smul_homeomorph, smul_division]⟩

variable [IsMulCommutative G]

namespace IsAdTensorialForm

variable {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}

/-- **Tensorial forms for a commutative group are basic.** When `G` is commutative its adjoint
action is trivial, so a tensorial form is invariant under the action; being horizontal, it is basic
for the bundle projection, and so descends to the base. -/
theorem isBasic (hη : IsAdTensorialForm η) : RoughForm.IsBasic (V := EG) IB (proj G P) η.val := by
  refine RoughForm.isBasic_of_mpullback_eq (σ := fun g : G ↦ fun x ↦ op g • x)
    (ManifoldTotalSpace.contMDiff_proj 1 G P IB IG |>.mdifferentiable one_ne_zero)
    (fun g ↦ (contMDiff_const_smul (op g)).mdifferentiable one_ne_zero)
    (fun g ↦ funext (proj_smul (op g)))
    (fun x y h ↦ .inr (exists_op_smul_eq_of_proj_eq h))
    (fun x v j hj ↦ hη.apply_eq_zero_of_mfderiv_proj_eq_zero v hj) fun g ↦ ?_
  refine funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [mpullback_apply, hη.apply_mfderiv_op_smul, Lie.adjointContinuousLinearMap_eq_id]
  -- The trivial adjoint action is read as the identity of the model space.
  exact ContinuousLinearMap.id_apply (R₁ := ℝ) (η.val x v)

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
    rw [SmoothForm.mpullback_apply, SmoothForm.mpullback_apply,
      Lie.adjointContinuousLinearMap_eq_id]
    -- The trivial adjoint action is read as the identity of the model space.
    refine Eq.trans ?_ (ContinuousLinearMap.id_apply (R₁ := ℝ) (M₁ := EG) _).symm
    -- The projection is invariant under the action, so by the chain rule its derivative is too.
    have hcomp := mfderiv_comp x (ManifoldTotalSpace.mdifferentiableAt_proj (op g • x))
      ((contMDiff_const_smul (I := IB.prod IG) (n := 1) (op g) x).mdifferentiableAt one_ne_zero)
    rw [show proj G P ∘ (fun y ↦ op g • y) = proj G P from funext (proj_smul (op g))] at hcomp
    refine (RoughForm.apply_tangentSpaceCast (I' := IB) (F := EG) (proj_smul (op g) x)
      _).symm.trans ?_
    refine congrArg (a.val (proj G P x)) (funext fun i ↦ ?_)
    -- `tangentSpaceCast` between the tangent spaces at the equal base points is the identity.
    exact (congrArg (· (v i)) hcomp).symm

namespace IsConnectionForm

variable {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- For a commutative structure group, a connection form plus the pullback of a `𝔤`-valued
one-form on the base is a connection form. -/
theorem add_mpullback_proj (hA : IsConnectionForm A) (a : SmoothForm IB B EG 1) :
    IsConnectionForm
      (A + SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a) :=
  hA.add (isAdTensorialForm_mpullback_proj a)

/-- **Connection forms for a commutative structure group.** Over a boundaryless base and for a
boundaryless commutative group, two connection forms `A` and `A'` differ by the pullback of exactly
one `𝔤`-valued one-form `a` on the base: `A' = A + π^* a`. -/
theorem existsUnique_eq_add_mpullback_proj [IB.Boundaryless] [IG.Boundaryless]
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    ∃! a : SmoothForm IB B EG 1,
      A' = A +
        SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a := by
  have hsub := ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG
  -- The fibres of a principal bundle are nonempty, so the projection is surjective.
  have hsurj : Surjective (proj G P) := fun b ↦
    let ⟨p, hp⟩ := FiberBundle.surjective_proj G P b
    ⟨ManifoldTotalSpace.homeomorph G P p, by rw [proj, Homeomorph.symm_apply_apply, hp]⟩
  obtain ⟨a, ha⟩ := (hsub.exists_smoothForm_mpullback_eq_iff hsurj).2
    (hA'.isAdTensorialForm_sub hA).isBasic
  refine ⟨a, (add_sub_cancel A A').symm.trans (congrArg (A + ·) ha.symm), fun a' ha' ↦ ?_⟩
  refine SmoothForm.mpullback_injective_of_surjective hsub.contMDiff hsurj
    (hsub.surjective_mfderiv (by simp)) (Eq.trans ?_ ha.symm)
  rw [ha', add_sub_cancel_left]

end IsConnectionForm

end Commutative

end TauCeti.PrincipalBundle
