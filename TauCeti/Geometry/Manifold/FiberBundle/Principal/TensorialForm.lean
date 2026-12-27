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
import TauCeti.LinearAlgebra.Multilinear.Quotient

/-!
# Tensorial forms of type `Ad` on a principal bundle

Let `P` be a smooth principal `G`-bundle over `B`, with charted total space
`TauCeti.ManifoldTotalSpace G P` and Lie algebra `𝔤` of `G`. A `𝔤`-valued `k`-form `η` on the total
space is **tensorial of type `Ad`** (`TauCeti.PrincipalBundle.IsAdTensorialForm`) when

* it is horizontal: it vanishes as soon as one of its arguments is a fundamental vector `ξ♯`, and
* it is equivariant: `R_g^* η = Ad(g⁻¹) ∘ η` for every `g ∈ G`.

These are the forms on `P` that correspond to `k`-forms on `B` with values in the adjoint bundle
`ad(P) = P ×_G 𝔤` (Kobayashi–Nomizu I, Example II.5.2); that correspondence is
`TauCeti.PrincipalBundle.adTensorialFormsEquivAdjointBundleForms`, in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.AdjointBundle`. They form a real
vector space: sums, negatives and multiples of tensorial forms are tensorial, and so are their
products with smooth functions constant along the orbits
(`TauCeti.PrincipalBundle.IsAdTensorialForm.funSMulₗ`). So is the image
`L ∘ η` of a tensorial form under a continuous linear map `L` of `𝔤` commuting with the adjoint
action (`TauCeti.PrincipalBundle.IsAdTensorialForm.mapCoeff`), such as the projection onto the
centre for a compact group. A tensorial form vanishes on every vertical
tangent vector (`TauCeti.PrincipalBundle.IsAdTensorialForm.apply_eq_zero_of_mfderiv_proj_eq_zero`),
so it only depends on the images of its arguments under the derivative of the projection
(`TauCeti.PrincipalBundle.IsAdTensorialForm.apply_eq_apply_of_mfderiv_proj_eq`). Both facts only
use the vanishing on fundamental vectors, and hold for forms with values in any space
(`TauCeti.PrincipalBundle.apply_eq_zero_of_mfderiv_proj_eq_zero_of_forall_fundamental`,
`TauCeti.PrincipalBundle.apply_eq_apply_of_mfderiv_proj_eq_of_forall_fundamental`). Changing the
point `x` to `x · g` changes the value of a tensorial form by `Ad(g⁻¹)`
(`TauCeti.PrincipalBundle.IsAdTensorialForm.apply_eq_adjointContinuousLinearMap_apply`).

**Invariant images of tensorial forms descend.** Let `L : 𝔤 → F` be a continuous linear map
invariant under the adjoint action, `L ∘ Ad(g) = L` for every `g ∈ G`; for instance a covector
fixed by the coadjoint action. For a tensorial form `η` the `F`-valued form `L ∘ η` is horizontal
and invariant under the action, so it is basic for the bundle projection `π`
(`TauCeti.PrincipalBundle.IsAdTensorialForm.isBasic_mapCoeff`), and it is the pullback of a unique
form `⟨L, η⟩_B` on the base (`TauCeti.PrincipalBundle.descendedPairing`,
`TauCeti.PrincipalBundle.eq_descendedPairing_iff`), linear in `η`. No connectedness of `G` is
needed, as `L` is invariant under the whole group.

**Commutative structure groups.** When `G` is commutative its adjoint action is trivial, so every
tensorial form is invariant under the action. Being horizontal as well, it is basic for the bundle
projection `π` (`TauCeti.PrincipalBundle.IsAdTensorialForm.isBasic`), so it descends to `B`.
Conversely, the pullback `π^* a` of every `𝔤`-valued form `a` on the base is tensorial
(`TauCeti.PrincipalBundle.isAdTensorialForm_mpullback_proj`). For any structure group this holds
for forms whose values are fixed by the adjoint action, such as forms with values in the Lie algebra
of a central subgroup
(`TauCeti.PrincipalBundle.isAdTensorialForm_mpullback_proj_of_forall_adjoint`), and conversely a
tensorial form with such values descends to the base
(`TauCeti.PrincipalBundle.IsAdTensorialForm.exists_mpullback_proj_eq_of_forall_adjoint`). So for a
commutative structure group, pullback along `π` identifies the `𝔤`-valued forms on the base with
the tensorial forms (`TauCeti.PrincipalBundle.adTensorialFormsEquiv`).

The connection forms form an affine space over the tensorial one-forms; that is proved in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic`.

## Main definitions

* `TauCeti.PrincipalBundle.IsAdTensorialForm η`: the `𝔤`-valued form `η` on the total space is
  horizontal and `Ad`-equivariant.
* `TauCeti.PrincipalBundle.descendedPairing`: the linear map `η ↦ ⟨L, η⟩_B` sending a tensorial
  form `η` to the form on the base whose pullback is its image `L ∘ η` under an `Ad`-invariant
  map `L`.
* `TauCeti.PrincipalBundle.adTensorialForms G P IB IG k`: the vector space of tensorial `k`-forms.
* `TauCeti.PrincipalBundle.adTensorialFormsEquiv`: for a commutative structure group, the linear
  equivalence of the tensorial `k`-forms with the `𝔤`-valued `k`-forms on the base.

## Main results

* `TauCeti.PrincipalBundle.IsAdTensorialForm.mpullback_op_smul`: equivariance as the pullback
  identity `R_g^* η = Ad(g⁻¹) ∘ η`, with converse
  `TauCeti.PrincipalBundle.IsAdTensorialForm.of_mpullback_op_smul`.
* `TauCeti.PrincipalBundle.isAdTensorialForm_one_iff`: the two laws for one-forms.
* `TauCeti.PrincipalBundle.isBasic_proj_of_mpullback_eq`: a form on the total space that vanishes
  on vertical vectors and is invariant under the action is basic for the bundle projection.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.mapCoeff`: the image of a tensorial form under an
  `Ad`-equivariant map is tensorial.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.isBasic_mapCoeff`: the image of a tensorial form under
  an `Ad`-invariant map is basic for the bundle projection.
* `TauCeti.PrincipalBundle.descendedPairing_mpullback_proj_mapCoeff`: `⟨L, π^* (ℓ ∘ b)⟩_B = b`
  when `L ∘ ℓ = id`.
* `TauCeti.PrincipalBundle.isClosed_descendedPairing`,
  `TauCeti.PrincipalBundle.descendedPairing_eq_mextDerivₗ`: the descended pairing of a tensorial
  form closed on the total space is closed, and that of `db` is `d` of that of `b`.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.isBasic`: for a commutative structure group, a
  tensorial form is basic for the bundle projection.
* `TauCeti.PrincipalBundle.isAdTensorialForm_mpullback_proj_of_forall_adjoint`: the pullback of a
  form on the base with `Ad`-invariant values is tensorial.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.exists_mpullback_proj_eq_of_forall_adjoint`:
  conversely, a tensorial form with `Ad`-invariant values is the pullback of a form on the base
  with `Ad`-invariant values.
* `TauCeti.PrincipalBundle.isAdTensorialForm_mpullback_proj`: for a commutative structure group,
  the pullback of every form on the base is tensorial.
* `TauCeti.PrincipalBundle.adTensorialFormsEquiv`: for a commutative structure group, the
  tensorial forms are the `𝔤`-valued forms on the base.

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

These correspond to the `k`-forms on the base with values in the adjoint bundle `ad(P)`
(`TauCeti.PrincipalBundle.adTensorialFormsEquivAdjointBundleForms`). -/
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

/-! ### Forms vanishing on fundamental vectors -/

section Horizontal

variable [PrincipalBundle G P] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k}

/-- **Forms vanishing on fundamental vectors are horizontal**: a form, with values in any space,
which vanishes as soon as one of its arguments is a fundamental vector vanishes as soon as one of
its arguments is vertical, that is, lies in the kernel of the derivative of the bundle
projection. -/
theorem apply_eq_zero_of_mfderiv_proj_eq_zero_of_forall_fundamental
    (hα : ∀ (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x) (i : Fin k)
      (ξ : GroupLieAlgebra IG G),
      α.val x (update v i (rightFundamentalVectorField (IB.prod IG) ξ x)) = 0)
    {x : ManifoldTotalSpace G P} (v : Fin k → TangentSpace (IB.prod IG) x) {j : Fin k}
    (hj : mfderiv (IB.prod IG) IB (proj G P) x (v j) = 0) : α.val x v = 0 := by
  -- The vertical vector `v j` is the value of a fundamental vector field.
  obtain ⟨ξ, hξ⟩ := (range_rightFundamentalLinearMap_eq_ker_mfderiv_proj x).ge hj
  rw [rightFundamentalLinearMap_apply] at hξ
  simpa only [hξ, update_eq_self] using hα x v j ξ

/-- A form which vanishes as soon as one of its arguments is a fundamental vector only depends on
the images of its arguments under the derivative of the bundle projection. -/
theorem apply_eq_apply_of_mfderiv_proj_eq_of_forall_fundamental
    (hα : ∀ (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x) (i : Fin k)
      (ξ : GroupLieAlgebra IG G),
      α.val x (update v i (rightFundamentalVectorField (IB.prod IG) ξ x)) = 0)
    {x : ManifoldTotalSpace G P} {v w : Fin k → TangentSpace (IB.prod IG) x}
    (h : ∀ i, mfderiv (IB.prod IG) IB (proj G P) x (v i) =
      mfderiv (IB.prod IG) IB (proj G P) x (w i)) :
    α.val x v = α.val x w :=
  (α.val x).toMultilinearMap.apply_eq_of_mkQ_eq
    (fun _ ↦ (mfderiv (IB.prod IG) IB (proj G P) x).ker)
    (fun _ j _ ht ↦ apply_eq_zero_of_mfderiv_proj_eq_zero_of_forall_fundamental hα _ (j := j)
      (by simpa using ht))
    fun j ↦ (Submodule.Quotient.eq _).2 (by simp [h j])

end Horizontal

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

/-- A tensorial form multiplied by a smooth function constant along the orbits is tensorial. -/
theorem funSMulₗ (hη : IsAdTensorialForm η) (u : C^∞⟮IB.prod IG, ManifoldTotalSpace G P; ℝ⟯)
    (hu : ∀ (g : G) x, u (op g • x) = u x) : IsAdTensorialForm (SmoothForm.funSMulₗ u η) where
  apply_update_rightFundamentalVectorField x v i ξ := by
    rw [SmoothForm.coe_funSMulₗ, smul_apply, hη.apply_update_rightFundamentalVectorField,
      smul_zero]
  apply_mfderiv_op_smul g x v := by
    rw [SmoothForm.coe_funSMulₗ, smul_apply, smul_apply, hη.apply_mfderiv_op_smul, hu]
    -- The adjoint action is read as a linear map of the model space.
    exact (map_smul (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG) _ _).symm

/-- **Equivariant images of tensorial forms are tensorial.** For a continuous linear map `L` of
the Lie algebra commuting with the adjoint action, `L ∘ Ad(g) = Ad(g) ∘ L`, the form `L ∘ η` is
tensorial of type `Ad` whenever `η` is. -/
theorem mapCoeff (hη : IsAdTensorialForm η) {L : EG →L[ℝ] EG}
    (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) =
      Lie.adjointContinuousLinearMap (I := IG) g (L X)) :
    IsAdTensorialForm (SmoothForm.mapCoeff L η) where
  apply_update_rightFundamentalVectorField x v i ξ := by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      hη.apply_update_rightFundamentalVectorField, map_zero]
  apply_mfderiv_op_smul g x v := by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply,
      hη.apply_mfderiv_op_smul, hL]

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
    (hj : mfderiv (IB.prod IG) IB (proj G P) x (v j) = 0) : η.val x v = 0 :=
  apply_eq_zero_of_mfderiv_proj_eq_zero_of_forall_fundamental
    hη.apply_update_rightFundamentalVectorField v hj

/-- A tensorial form only depends on the images of its arguments under the derivative of the
bundle projection. -/
theorem apply_eq_apply_of_mfderiv_proj_eq [PrincipalBundle G P] (hη : IsAdTensorialForm η)
    {x : ManifoldTotalSpace G P} {v w : Fin k → TangentSpace (IB.prod IG) x}
    (h : ∀ i, mfderiv (IB.prod IG) IB (proj G P) x (v i) =
      mfderiv (IB.prod IG) IB (proj G P) x (w i)) :
    η.val x v = η.val x w :=
  apply_eq_apply_of_mfderiv_proj_eq_of_forall_fundamental
    hη.apply_update_rightFundamentalVectorField h

/-- **Change of frame.** If `z = x · g` and the arguments `w` at `z` and `v` at `x` have the same
images under the derivative of the projection, then `η_z(w) = Ad(g⁻¹) η_x(v)`. -/
theorem apply_eq_adjointContinuousLinearMap_apply [PrincipalBundle G P] (hη : IsAdTensorialForm η)
    (g : G) {x z : ManifoldTotalSpace G P} (hz : op g • x = z)
    (v : Fin k → TangentSpace (IB.prod IG) x) (w : Fin k → TangentSpace (IB.prod IG) z)
    (h : ∀ i, mfderiv (IB.prod IG) IB (proj G P) z (w i) =
      mfderiv (IB.prod IG) IB (proj G P) x (v i)) :
    η.val z w = Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (η.val x v) := by
  subst hz
  rw [hη.apply_eq_apply_of_mfderiv_proj_eq (w := fun i ↦
      mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x (v i))
    fun i ↦ by rw [h i, mfderiv_proj_mfderiv_op_smul]]
  exact hη.apply_mfderiv_op_smul g x v

/-- **Equivariance of a tensorial zero-form**: an `Ad`-tensorial zero-form, a map `ξ : P → 𝔤`,
satisfies `ξ(x · g) = Ad(g⁻¹) ξ(x)`. -/
theorem apply_op_smul_zero {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0}
    (hξ : IsAdTensorialForm ξ) (g : G) (x : ManifoldTotalSpace G P) :
    ξ.val (op g • x) 0 = Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (ξ.val x 0) := by
  rw [← hξ.apply_mfderiv_op_smul g x 0]
  exact congrArg _ (Subsingleton.elim _ _)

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

/-- The additive group structure of `Ω^k(B; ad P)`, the one of a submodule. Recorded as an
instance because finding it through the generic submodule and form instances exhausts the
typeclass budget inside larger problems, such as the quotient of the kernel of a covariant
derivative by the image of another one. -/
instance : AddCommGroup (adTensorialForms G P IB IG k) :=
  Submodule.addCommGroup _

@[simp]
theorem mem_adTensorialForms {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k} :
    η ∈ adTensorialForms G P IB IG k ↔ IsAdTensorialForm η :=
  Iff.rfl

/-- Two tensorial forms with the same values are equal. -/
@[ext]
theorem adTensorialForms_ext {η η' : adTensorialForms G P IB IG k}
    (h : ∀ x v, (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v =
      (η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v) : η = η' :=
  Subtype.ext (SmoothBundleForm.ext h)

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

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- **Horizontal invariant forms are basic.** A form on the total space that vanishes as soon as
one of its arguments is vertical, and that is invariant under the right action of every `g ∈ G`, is
basic for the bundle projection. -/
theorem isBasic_proj_of_mpullback_eq {α : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) F k}
    (hvert : ∀ x (v : Fin k → TangentSpace (IB.prod IG) x) j,
      mfderiv (IB.prod IG) IB (proj G P) x (v j) = 0 → α x v = 0)
    (hα : ∀ g : G, mpullback (IB.prod IG) (IB.prod IG) (fun x ↦ op g • x) α = α) :
    RoughForm.IsBasic IB (proj G P) α :=
  RoughForm.isBasic_of_mpullback_eq (σ := fun g : G ↦ fun x ↦ op g • x)
    (ManifoldTotalSpace.contMDiff_proj 1 G P IB IG |>.mdifferentiable one_ne_zero)
    (fun g ↦ (contMDiff_const_smul (op g)).mdifferentiable one_ne_zero)
    (fun g ↦ funext (proj_smul (op g)))
    (fun _ _ h ↦ .inr (ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G h)) hvert hα

namespace IsAdTensorialForm

variable {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}

/-- **Invariant images of tensorial forms are basic.** For a tensorial form `η` of type `Ad` and a
continuous linear map `L` invariant under the adjoint action, `L ∘ Ad(g) = L`, the form `L ∘ η` is
horizontal and invariant under the action, so it is basic for the bundle projection. -/
theorem isBasic_mapCoeff (hη : IsAdTensorialForm η)
    (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X) :
    RoughForm.IsBasic (V := F) IB (proj G P) (SmoothForm.mapCoeff L η).val := by
  refine isBasic_proj_of_mpullback_eq (fun x v j hj ↦ ?_) fun g ↦ ?_
  · rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      hη.apply_eq_zero_of_mfderiv_proj_eq_zero v hj, map_zero]
  · refine funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
    simp only [mpullback_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      hη.apply_mfderiv_op_smul]
    exact hL g⁻¹ (η.val x v)

end IsAdTensorialForm

variable [IB.Boundaryless] [IG.Boundaryless]

/-- The **descended pairing** `η ↦ ⟨L, η⟩_B` of tensorial forms of type `Ad` with a continuous
linear map `L` invariant under the adjoint action: `⟨L, η⟩_B` is the unique form on the base whose
pullback along the bundle projection is `L ∘ η`
(`TauCeti.PrincipalBundle.eq_descendedPairing_iff`). It is linear in `η`. -/
def descendedPairing
    (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X) :
    adTensorialForms G P IB IG k →ₗ[ℝ] SmoothForm IB B F k where
  toFun η := SmoothForm.descendedForm (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG)
    (ManifoldTotalSpace.proj_surjective G P) _
    ((mem_adTensorialForms.1 η.property).isBasic_mapCoeff hL)
  map_add' η η' := (SmoothForm.eq_descendedForm_iff.2 (by
    rw [map_add, SmoothForm.mpullback_descendedForm, SmoothForm.mpullback_descendedForm,
      Submodule.coe_add, map_add])).symm
  map_smul' c η := (SmoothForm.eq_descendedForm_iff.2 (by
    rw [map_smul, SmoothForm.mpullback_descendedForm, Submodule.coe_smul, map_smul,
      RingHom.id_apply])).symm

variable {hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X}
  {η : adTensorialForms G P IB IG k}

/-- The descended pairing of a tensorial form `η` is the unique form on the base pulling back to
`L ∘ η`. -/
theorem eq_descendedPairing_iff {β : SmoothForm IB B F k} :
    β = descendedPairing hL η ↔
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) β =
        SmoothForm.mapCoeff L (η : SmoothForm _ _ EG k) :=
  SmoothForm.eq_descendedForm_iff

/-- The descended pairing of a tensorial form pulls back to `L ∘ η` on the total space. -/
@[simp]
theorem mpullback_proj_descendedPairing :
    SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
        (descendedPairing hL η) =
      SmoothForm.mapCoeff L (η : SmoothForm _ _ EG k) :=
  eq_descendedPairing_iff.1 rfl

/-- **The descended pairing of a pulled-back form.** If `ℓ` is a right inverse of `L`,
`L ∘ ℓ = id`, and the pullback `π^* (ℓ ∘ b)` of a form `b` on the base is tensorial, then
`⟨L, π^* (ℓ ∘ b)⟩_B = b`. -/
theorem descendedPairing_mpullback_proj_mapCoeff {ℓ : F →L[ℝ] EG}
    (hℓ : L.comp ℓ = ContinuousLinearMap.id ℝ F) {b : SmoothForm IB B F k}
    (ha : IsAdTensorialForm (SmoothForm.mpullback (proj G P)
      (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) (SmoothForm.mapCoeff ℓ b))) :
    descendedPairing hL ⟨_, mem_adTensorialForms.2 ha⟩ = b := by
  rw [eq_comm, eq_descendedPairing_iff, ← SmoothForm.mpullback_mapCoeff,
    SmoothForm.mapCoeff_mapCoeff, hℓ, SmoothForm.mapCoeff_id, LinearMap.id_apply]

/-- The descended pairing of a tensorial form, evaluated on images of tangent vectors of the total
space under the derivative of the projection, is `L ∘ η`. -/
theorem descendedPairing_apply_mfderiv (x : ManifoldTotalSpace G P)
    (v : Fin k → TangentSpace (IB.prod IG) x) :
    (descendedPairing hL η).val (proj G P x)
        (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) =
      L ((η : SmoothForm _ _ EG k).val x v) := by
  rw [← RoughForm.mapCoeff_apply, ← SmoothForm.coe_mapCoeff]
  exact SmoothForm.descendedForm_apply_mfderiv x v

/-- The descended pairing of a tensorial form `η` with `dη = 0` on the total space is closed: its
pullback `L ∘ η` is closed, and the bundle projection is a surjective submersion. -/
theorem isClosed_descendedPairing
    (hη : mextDerivₗ (IB.prod IG) k
      (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) = 0) :
    (descendedPairing hL η).IsClosed := by
  rw [← (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).isClosed_mpullback_iff
      (ManifoldTotalSpace.proj_surjective G P), mpullback_proj_descendedPairing,
    SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mapCoeff, hη, map_zero]

/-- If a tensorial form `η` is the exterior derivative `db` of a tensorial form `b` on the total
space, then its descended pairing is the exterior derivative of that of `b`:
`⟨L, db⟩_B = d ⟨L, b⟩_B`. -/
theorem descendedPairing_eq_mextDerivₗ {b : adTensorialForms G P IB IG k}
    {η : adTensorialForms G P IB IG (k + 1)}
    (h : (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG (k + 1)) =
      mextDerivₗ (IB.prod IG) k (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k)) :
    descendedPairing hL η = mextDerivₗ IB k (descendedPairing hL b) := by
  rw [eq_comm, eq_descendedPairing_iff, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_proj_descendedPairing, SmoothForm.mextDerivₗ_mapCoeff, h]

end Descent

/-! ### Forms pulled back from the base -/

section Pullback

variable [PrincipalBundle G P]

/-- **Forms on the base with `Ad`-invariant values pull back to tensorial forms.** If a `𝔤`-valued
form `a` on the base takes values fixed by the adjoint action of `G`, such as values in the Lie
algebra of a central subgroup, then its pullback `π^* a` along the bundle projection is tensorial
of type `Ad`. -/
theorem isAdTensorialForm_mpullback_proj_of_forall_adjoint (a : SmoothForm IB B EG k)
    (ha : ∀ (g : G) (x : B) (v : Fin k → TangentSpace IB x),
      Lie.adjointContinuousLinearMap (I := IG) g (a.val x v) = a.val x v) :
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
    rw [← SmoothForm.mpullback_apply _ (contMDiff_const_smul (op g)), h, SmoothForm.mpullback_apply]
    exact (ha _ _ _).symm

variable [IB.Boundaryless] [IG.Boundaryless] in
/-- **Tensorial forms with `Ad`-invariant values descend to the base.** A tensorial form `η` of
type `Ad` whose values are fixed by the adjoint action of `G` is horizontal and invariant under the
action, so it is the pullback `π^* c` along the bundle projection of a form `c` on the base, whose
values are again fixed by the adjoint action. This is the converse of
`TauCeti.PrincipalBundle.isAdTensorialForm_mpullback_proj_of_forall_adjoint`. -/
theorem IsAdTensorialForm.exists_mpullback_proj_eq_of_forall_adjoint
    {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k} (hη : IsAdTensorialForm η)
    (hη' : ∀ (g : G) x (v : Fin k → TangentSpace (IB.prod IG) x),
      Lie.adjointContinuousLinearMap (I := IG) g (η.val x v) = η.val x v) :
    ∃ c : SmoothForm IB B EG k,
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) c = η ∧
      ∀ (g : G) b (u : Fin k → TangentSpace IB b),
        Lie.adjointContinuousLinearMap (I := IG) g (c.val b u) = c.val b u := by
  have hπ := ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG
  have hbasic : RoughForm.IsBasic (V := EG) IB (proj G P) η.val :=
    isBasic_proj_of_mpullback_eq (fun x v j hj ↦ hη.apply_eq_zero_of_mfderiv_proj_eq_zero v hj)
      fun g ↦ funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
        rw [mpullback_apply, hη.apply_mfderiv_op_smul, hη']
  refine ⟨SmoothForm.descendedForm hπ (ManifoldTotalSpace.proj_surjective G P) _ hbasic,
    SmoothForm.mpullback_descendedForm, fun g b u ↦ ?_⟩
  -- Every tangent vector of the base is the image of one of the total space.
  obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
  choose v hv using fun i ↦ hπ.surjective_mfderiv (by simp) x (u i)
  rw [show u = fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i) from
    funext fun i ↦ (hv i).symm, SmoothForm.descendedForm_apply_mfderiv]
  exact hη' g x v

end Pullback

/-! ### Commutative structure groups -/

section Commutative

variable [PrincipalBundle G P] [IsMulCommutative G]

namespace IsAdTensorialForm

variable {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}

/-- **Tensorial forms for a commutative group are basic.** When `G` is commutative its adjoint
action is trivial, so a tensorial form is invariant under the action; being horizontal, it is basic
for the bundle projection, and so descends to the base. -/
theorem isBasic (hη : IsAdTensorialForm η) : RoughForm.IsBasic (V := EG) IB (proj G P) η.val := by
  simpa only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_id] using
    hη.isBasic_mapCoeff (L := ContinuousLinearMap.id ℝ EG) fun g X ↦
      congrArg _ (Lie.adjointContinuousLinearMap_apply_of_isMulCommutative g X)

end IsAdTensorialForm

/-- **Forms on the base pull back to tensorial forms.** For a commutative structure group, the
pullback `π^* a` along the bundle projection of a `𝔤`-valued form `a` on the base is tensorial of
type `Ad`. -/
theorem isAdTensorialForm_mpullback_proj (a : SmoothForm IB B EG k) :
    IsAdTensorialForm
      (SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a) :=
  isAdTensorialForm_mpullback_proj_of_forall_adjoint a fun g _ _ ↦
    Lie.adjointContinuousLinearMap_apply_of_isMulCommutative g _

variable [IB.Boundaryless] [IG.Boundaryless]

variable (G P IB IG k) in
/-- **The tensorial forms of a commutative structure group are the forms on the base.** When `G`
is commutative, sending a tensorial `k`-form to the `𝔤`-valued form on the base that it descends
to is a linear equivalence, with inverse the pullback `a ↦ π^* a` along the bundle projection
(`TauCeti.PrincipalBundle.coe_adTensorialFormsEquiv_symm`). -/
def adTensorialFormsEquiv : adTensorialForms G P IB IG k ≃ₗ[ℝ] SmoothForm IB B EG k :=
  have hid : ∀ (g : G) (X : EG),
      ContinuousLinearMap.id ℝ EG (Lie.adjointContinuousLinearMap (I := IG) g X) =
        ContinuousLinearMap.id ℝ EG X := fun g X ↦
    congrArg _ (Lie.adjointContinuousLinearMap_apply_of_isMulCommutative g X)
  { descendedPairing hid with
    invFun a := ⟨SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a,
      mem_adTensorialForms.2 (isAdTensorialForm_mpullback_proj a)⟩
    left_inv η := Subtype.ext <| by
      simp only [LinearMap.toFun_eq_coe, mpullback_proj_descendedPairing, SmoothForm.mapCoeff_id,
        LinearMap.id_apply]
    right_inv a := (eq_descendedPairing_iff.2 (by
      rw [SmoothForm.mapCoeff_id, LinearMap.id_apply])).symm }

/-- The tensorial form corresponding to a form `a` on the base is its pullback `π^* a`. -/
@[simp]
theorem coe_adTensorialFormsEquiv_symm (a : SmoothForm IB B EG k) :
    ((adTensorialFormsEquiv G P IB IG k).symm a : SmoothForm _ _ EG k) =
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a :=
  (rfl)

/-- A tensorial form is the pullback of the form on the base corresponding to it. -/
@[simp]
theorem mpullback_proj_adTensorialFormsEquiv (η : adTensorialForms G P IB IG k) :
    SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
        (adTensorialFormsEquiv G P IB IG k η) =
      (η : SmoothForm _ _ EG k) := by
  rw [← coe_adTensorialFormsEquiv_symm, LinearEquiv.symm_apply_apply]

/-- The form on the base corresponding to a tensorial form `η` is the unique form whose pullback
along the bundle projection is `η`. -/
theorem eq_adTensorialFormsEquiv_iff {η : adTensorialForms G P IB IG k}
    {a : SmoothForm IB B EG k} :
    a = adTensorialFormsEquiv G P IB IG k η ↔
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a =
        (η : SmoothForm _ _ EG k) := by
  rw [← LinearEquiv.symm_apply_eq, Subtype.ext_iff, coe_adTensorialFormsEquiv_symm]

end Commutative

end TauCeti.PrincipalBundle
