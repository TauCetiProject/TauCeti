/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.BumpFunction
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm
public import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.DifferentialForm.Tensoriality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.FiberBundle.Submersion

/-!
# Products with forms on the base and values of sections of the adjoint bundle

Let `P → B` be a smooth principal `G`-bundle with Lie algebra `𝔤`. The tensorial zero-forms of
type `Ad` (`TauCeti.PrincipalBundle.IsAdTensorialForm`) are the smooth maps `ξ : P → 𝔤` with
`ξ(x · g) = Ad(g⁻¹) ξ(x)`, that is the sections of the adjoint bundle `ad P`, and the tensorial
`l`-forms are the `ad P`-valued `l`-forms on `B`. This file provides two operations on them that
are needed to test tensorial forms against each other.

* **Products with forms on the base.** For a real `l`-form `c` on `B` and a tensorial zero-form
  `ξ`, the `𝔤`-valued form `(π^* c) ξ` on the total space, `v ↦ c(dπ v) ξ(x)`
  (`TauCeti.PrincipalBundle.baseFormSMul`), is tensorial of degree `l`: `π^* c` vanishes on
  vertical vectors and is invariant under the right action, while `ξ` transforms by `Ad(g⁻¹)`. It
  is the product of the real form `c` with the section `ξ` of `ad P`.
* **Sections of `ad P` take every value.** For every point `x₀` of the total space and every
  `z ∈ 𝔤` there is a tensorial zero-form `ξ` with `ξ(x₀) = z`, which vanishes outside the preimage
  of a compact subset of the base (`TauCeti.PrincipalBundle.exists_adTensorialForms_zero_apply_eq`).
  Over the base set `U` of the trivialization at `b₀ = π x₀`, with fibre coordinate `h`, the map
  `x ↦ ψ(π x) Ad(h(x)⁻¹) z₀` is equivariant because `h(x · g) = h(x) g`; for a smooth bump function
  `ψ` at `b₀` supported in `U` it extends by zero to the whole total space, and
  `z₀ = Ad(h(x₀)) z` gives the value `z` at `x₀`. Letting `z₀` depend on the base point through a
  section `s` of the bundle, `z₀(b) = Ad(h(s b)) v`, gives sections `ξ_v` of `ad P`, linear in `v`,
  with `ξ_v(s b · g) = Ad(g⁻¹) v` near a point of the base
  (`TauCeti.PrincipalBundle.exists_linearMap_adTensorialForms_zero_apply_op_smul_eq`). For a
  central `v` the section `ξ_v` is locally constant there, because the identity component of `G`
  acts trivially on the centre of `𝔤`
  (`TauCeti.PrincipalBundle.eventually_apply_eq_of_apply_op_smul_preferredSection`).
* **Tensorial one-forms take every value.** Over a base of positive dimension, for every point `x`
  of the total space and every `z ∈ 𝔤` there are a tensorial one-form `η` and a tangent vector `v`
  at `x` with `η_x(v) = z` (`TauCeti.PrincipalBundle.exists_adTensorialForms_one_apply_eq`): take
  `η = (π^* c) ξ` for a section `ξ` of `ad P` with `ξ(x) = z` and a real one-form `c` on the base
  with `c(dπ v) = 1`.
* **Evaluation at a point.** Evaluation of sections of `ad P` at a point `x₀` of the total space
  is a linear map `Ω⁰(B; ad P) → 𝔤` (`TauCeti.PrincipalBundle.evalAdTensorialForms`), surjective
  because sections of `ad P` take every value
  (`TauCeti.PrincipalBundle.exists_adTensorialForms_zero_apply_eq`,
  `TauCeti.PrincipalBundle.evalAdTensorialForms_surjective`). Its kernel, the sections vanishing at
  `x₀`, is the Lie algebra of the gauge transformations equal to `1` at `x₀`.

## Main definitions

* `TauCeti.PrincipalBundle.baseFormSMul c ξ`: the tensorial form `(π^* c) ξ`.
* `TauCeti.PrincipalBundle.baseFormSMulₗ`: the product `(π^* c) ξ` as a bilinear map.
* `TauCeti.PrincipalBundle.evalAdTensorialForms x₀`: evaluation of sections of `ad P` at `x₀`.

## Main results

* `TauCeti.PrincipalBundle.baseFormSMul_apply`: `(π^* c) ξ` evaluates as `c(dπ v) ξ(x)`.
* `TauCeti.PrincipalBundle.baseFormSMul_val_eq_zero_of_notMem_tsupport`,
  `TauCeti.PrincipalBundle.baseFormSMul_congr_right`: `(π^* c) ξ` vanishes off the support of `c`,
  and only depends on `ξ` over it.
* `TauCeti.PrincipalBundle.mextDerivₗ_coe_baseFormSMul`: `d((π^* b) ζ) = (π^* db) ζ` when the
  section `ζ` of `ad P` is closed over the support of `b`.
* `TauCeti.PrincipalBundle.baseFormSMul_add_left`,
  `TauCeti.PrincipalBundle.baseFormSMul_smul_left`,
  `TauCeti.PrincipalBundle.baseFormSMul_add_right`,
  `TauCeti.PrincipalBundle.baseFormSMul_smul_right`: `(π^* c) ξ` is bilinear in `c` and `ξ`.
* `TauCeti.PrincipalBundle.exists_adTensorialForms_zero_apply_eq`: a section of the adjoint
  bundle with a prescribed value at a point and compact support on the base.
* `TauCeti.PrincipalBundle.exists_linearMap_adTensorialForms_zero_apply_op_smul_eq`: sections of
  the adjoint bundle with prescribed values along a local section, linear in the value.
* `TauCeti.PrincipalBundle.eventually_apply_eq_of_apply_op_smul_preferredSection`: such a section
  is locally constant when its prescribed value is central.
* `TauCeti.PrincipalBundle.exists_adTensorialForms_one_apply_eq`: over a base of positive
  dimension, a tensorial one-form takes a prescribed value on some tangent vector at a point.
* `TauCeti.PrincipalBundle.evalAdTensorialForms_surjective`: evaluation of sections of `ad P` at a
  point is surjective.
* `TauCeti.PrincipalBundle.sum_baseFormSMul_ofFunction_apply`: the value of a combination
  `Σ_i ρ_i ζ_i` of sections of `ad P` with functions on the base.
* `TauCeti.PrincipalBundle.eventually_forall_apply_eq_zero`: a section of `ad P` vanishing near a
  point vanishes on the fibres over a neighbourhood of its base point.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (tensorial forms of type `Ad` as forms with values in the adjoint bundle).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj proj_smul fiberCoord contMDiffAt_fiberCoord)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  {l : ℕ}

/-! ### Products with forms on the base -/

/-- The `𝔤`-valued form `(π^* c) ξ` of a real form `c` on the base and a tensorial zero-form `ξ`,
the paired wedge of `π^* c` and `ξ` by scalar multiplication, is tensorial. -/
private theorem isAdTensorialForm_wedgeWith_lsmul (c : SmoothForm IB B ℝ l)
    {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0} (hξ : IsAdTensorialForm ξ) :
    IsAdTensorialForm (SmoothForm.wedgeWith (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] EG →L[ℝ] EG)
      (SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) c) ξ) := by
  have happly (x : ManifoldTotalSpace G P) (v : Fin l → TangentSpace (IB.prod IG) x) :
      (SmoothForm.wedgeWith (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] EG →L[ℝ] EG)
        (SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) c)
        ξ).val x v =
      c.val (proj G P x) (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) • ξ.val x 0 := by
    rw [SmoothForm.wedgeWith_apply_zero_right, SmoothForm.mpullback_apply,
      ContinuousLinearMap.lsmul_apply]
  refine ⟨fun x v i η ↦ ?_, fun g x v ↦ ?_⟩
  · -- The derivative of the projection kills the fundamental vector `η♯`.
    rw [happly, ContinuousAlternatingMap.map_coord_zero _ i
      (by simp only [update_self, mfderiv_proj_rightFundamentalVectorField]), zero_smul]
  · -- The projection is invariant under the action, so `R_g^* π^* c = π^* c`.
    have h := SmoothForm.mpullback_mpullback (fun y : ManifoldTotalSpace G P ↦ op g • y)
      (proj G P) (contMDiff_const_smul (op g)) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) c
    simp only [show proj G P ∘ (fun y ↦ op g • y) = proj G P from funext (proj_smul (op g))] at h
    have hc := congrArg (fun φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) ℝ l ↦
      φ.val x v) h
    simp only [SmoothForm.mpullback_apply] at hc
    have hξ' := hξ.apply_op_smul_zero g x
    rw [happly, happly, ← hc, hξ']
    -- The adjoint action is read as a linear map of the model space.
    exact (map_smul (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG) _ _).symm

/-- The **product of a form on the base with a section of the adjoint bundle**: for a real
`l`-form `c` on the base and a tensorial zero-form `ξ`, an equivariant map `P → 𝔤`, the tensorial
`l`-form `(π^* c) ξ`, which takes `(v₁, …, v_l)` at `x` to `c(dπ v₁, …, dπ v_l) ξ(x)`
(`TauCeti.PrincipalBundle.baseFormSMul_apply`). Reading tensorial forms as forms with values in
`ad P`, it is the product of `c` with the section `ξ`. -/
def baseFormSMul (c : SmoothForm IB B ℝ l) (ξ : adTensorialForms G P IB IG 0) :
    adTensorialForms G P IB IG l :=
  ⟨SmoothForm.wedgeWith (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] EG →L[ℝ] EG)
      (SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) c)
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0),
    mem_adTensorialForms.2
      (isAdTensorialForm_wedgeWith_lsmul c (mem_adTensorialForms.1 ξ.property))⟩

/-- The product `(π^* c) ξ` is the paired wedge of `π^* c` and `ξ` by scalar multiplication. -/
theorem coe_baseFormSMul (c : SmoothForm IB B ℝ l) (ξ : adTensorialForms G P IB IG 0) :
    (baseFormSMul c ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG l) =
      SmoothForm.wedgeWith (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] EG →L[ℝ] EG)
        (SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) c)
        (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0) :=
  (rfl)

/-- The product `(π^* c) ξ` evaluates as `c(dπ v₁, …, dπ v_l) ξ(x)`. -/
@[simp]
theorem baseFormSMul_apply (c : SmoothForm IB B ℝ l) (ξ : adTensorialForms G P IB IG 0)
    (x : ManifoldTotalSpace G P) (v : Fin l → TangentSpace (IB.prod IG) x) :
    (baseFormSMul c ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG l).val x v =
      c.val (proj G P x) (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) •
        (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
  rw [coe_baseFormSMul, SmoothForm.wedgeWith_apply_zero_right, SmoothForm.mpullback_apply,
    ContinuousLinearMap.lsmul_apply]

/-- The product `(π^* c) ξ` vanishes at every point over the complement of the support of `c`. -/
theorem baseFormSMul_val_eq_zero_of_notMem_tsupport (c : SmoothForm IB B ℝ l)
    (ξ : adTensorialForms G P IB IG 0) {x : ManifoldTotalSpace G P}
    (hx : proj G P x ∉ tsupport (α := EB [⋀^Fin l]→L[ℝ] ℝ) c.val) :
    (baseFormSMul c ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG l).val x = 0 := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have h0 : c.val (proj G P x) (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx]
    -- The zero map at `π x` is applied to images of tangent vectors at `x`, through the
    -- identification of both tangent spaces with `EB`, so `zero_apply` does not match.
    rfl
  rw [baseFormSMul_apply, h0, zero_smul, zero_apply]

/-- The product `(π^* c) ξ` only depends on the values of `ξ` over the support of `c`. -/
theorem baseFormSMul_congr_right (c : SmoothForm IB B ℝ l) {ξ ξ' : adTensorialForms G P IB IG 0}
    (h : ∀ x, proj G P x ∈ tsupport (α := EB [⋀^Fin l]→L[ℝ] ℝ) c.val →
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        (ξ' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) :
    baseFormSMul c ξ = baseFormSMul c ξ' :=
  adTensorialForms_ext fun x v ↦ by
    by_cases hx : proj G P x ∈ tsupport (α := EB [⋀^Fin l]→L[ℝ] ℝ) c.val
    · rw [baseFormSMul_apply, baseFormSMul_apply, h x hx]
    · rw [baseFormSMul_val_eq_zero_of_notMem_tsupport c ξ hx,
        baseFormSMul_val_eq_zero_of_notMem_tsupport c ξ' hx]

/-- The product `(π^* c) ξ` is additive in the form `c`. -/
theorem baseFormSMul_add_left (c c' : SmoothForm IB B ℝ l) (ξ : adTensorialForms G P IB IG 0) :
    baseFormSMul (c + c') ξ = baseFormSMul c ξ + baseFormSMul c' ξ :=
  adTensorialForms_ext fun x v ↦ by
    simp only [baseFormSMul_apply, Submodule.coe_add, Pi.add_apply,
      add_apply, add_smul]

/-- The product `(π^* c) ξ` is homogeneous in the form `c`. -/
theorem baseFormSMul_smul_left (a : ℝ) (c : SmoothForm IB B ℝ l)
    (ξ : adTensorialForms G P IB IG 0) :
    baseFormSMul (a • c) ξ = a • baseFormSMul c ξ :=
  adTensorialForms_ext fun x v ↦ by
    simp only [baseFormSMul_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_apply, smul_eq_mul, mul_smul]

/-- The product `(π^* c) ξ` is additive in the section `ξ`. -/
theorem baseFormSMul_add_right (c : SmoothForm IB B ℝ l) (ξ ξ' : adTensorialForms G P IB IG 0) :
    baseFormSMul c (ξ + ξ') = baseFormSMul c ξ + baseFormSMul c ξ' :=
  adTensorialForms_ext fun x v ↦ by
    simp only [baseFormSMul_apply, Submodule.coe_add, Pi.add_apply,
      add_apply, smul_add]

/-- The product `(π^* c) ξ` is homogeneous in the section `ξ`. -/
theorem baseFormSMul_smul_right (c : SmoothForm IB B ℝ l) (a : ℝ)
    (ξ : adTensorialForms G P IB IG 0) :
    baseFormSMul c (a • ξ) = a • baseFormSMul c ξ :=
  adTensorialForms_ext fun x v ↦ by
    simp only [baseFormSMul_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_apply, smul_comm a]

/-- The product `(π^* c) ξ` as a bilinear map in the form `c` on the base and the section `ξ` of
the adjoint bundle; `map_zero`, `map_neg` and `map_sub` give its compatibility with zero, negation
and subtraction in each argument. -/
def baseFormSMulₗ :
    SmoothForm IB B ℝ l →ₗ[ℝ] adTensorialForms G P IB IG 0 →ₗ[ℝ] adTensorialForms G P IB IG l :=
  LinearMap.mk₂ ℝ baseFormSMul baseFormSMul_add_left baseFormSMul_smul_left
    baseFormSMul_add_right fun a c ξ ↦ baseFormSMul_smul_right c a ξ

/-- The bilinear map `baseFormSMulₗ` evaluates as the product `(π^* c) ξ`. -/
@[simp]
theorem baseFormSMulₗ_apply (c : SmoothForm IB B ℝ l) (ξ : adTensorialForms G P IB IG 0) :
    baseFormSMulₗ c ξ = baseFormSMul c ξ :=
  (rfl)

/-- **The exterior derivative of a product with a form on the base.** If a section `ζ` of `ad P`
is closed at every point over the support of a real `n`-form `b` on the base, then
`d ((π^* b) ζ) = (π^* db) ζ`: the Leibniz rule `d ((π^* b) ζ) = (π^* db) ζ ± π^* b ∧ dζ` loses its
second term. -/
theorem mextDerivₗ_coe_baseFormSMul {n : ℕ} (b : SmoothForm IB B ℝ n)
    (ζ : adTensorialForms G P IB IG 0)
    (hζ : ∀ x, proj G P x ∈ tsupport (α := EB [⋀^Fin n]→L[ℝ] ℝ) b.val →
      mextDeriv (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x = 0) :
    mextDerivₗ (IB.prod IG) n
        (baseFormSMul b ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG n) =
      (baseFormSMul (mextDerivₗ IB n b) ζ :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG (n + 1)) := by
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG
  -- The second term of the Leibniz rule vanishes pointwise.
  have h0 : SmoothForm.wedgeWith (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] EG →L[ℝ] EG)
      (SmoothForm.mpullback (proj G P) hπ b)
      (mextDerivₗ (IB.prod IG) 0 (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)) =
        0 := by
    refine SmoothBundleForm.ext fun x v ↦ ?_
    rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', SmoothBundleForm.val_zero_apply]
    by_cases hx : proj G P x ∈ tsupport (α := EB [⋀^Fin n]→L[ℝ] ℝ) b.val
    · rw [show (mextDerivₗ (IB.prod IG) 0
          (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val x = 0 by
            rw [mextDerivₗ_apply]; exact hζ x hx,
        ContinuousAlternatingMap.pairedWedge_zero_right, zero_apply]
    · have hb : (SmoothForm.mpullback (proj G P) hπ b).val x = 0 := by
        ext u
        rw [SmoothForm.mpullback_apply, image_eq_zero_of_notMem_tsupport hx]
        -- The zero map at `π x` is applied to images of tangent vectors at `x`, through the
        -- identification of both tangent spaces with `EB`, so `zero_apply` does not match.
        rfl
      rw [hb, ContinuousAlternatingMap.pairedWedge_zero_left, zero_apply]
  rw [coe_baseFormSMul, coe_baseFormSMul]
  refine (SmoothForm.mextDerivₗ_wedgeWith (k := n) (l := 0) _ _ _).trans ?_
  rw [h0, ← SmoothForm.mextDerivₗ_mpullback]
  simp only [Nat.add_zero, LinearEquiv.cast_refl, LinearEquiv.refl_apply, map_zero, smul_zero,
    add_zero]

/-! ### Sections of the adjoint bundle with a prescribed value -/

section BumpSection

variable (IG) in
/-- The adjoint action of `g`, retyped as a linear map of the model space `EG` of the Lie algebra,
where the values of tensorial forms live. A type ascription does not change the type
`GroupLieAlgebra IG G` that Lean infers for `Lie.adjointContinuousLinearMap g`, so without this
retyping the smoothness and scalar multiplication instances below are sought on
`GroupLieAlgebra IG G` rather than `EG`. -/
private def adEnd (g : G) : EG →L[ℝ] EG :=
  Lie.adjointContinuousLinearMap (I := IG) g

variable {b₀ : B} {ψ : B → ℝ} {z : B → EG}

variable (IG) in
/-- The map `x ↦ ψ(π x) Ad(h(x)⁻¹) z(π x)` on the total space, for functions `ψ` and `z` on the
base, where `h` is the fibre coordinate in the trivialization at `b₀`. -/
private def bumpSection (b₀ : B) (ψ : B → ℝ) (z : B → EG) (x : ManifoldTotalSpace G P) : EG :=
  ψ (proj G P x) • adEnd IG (fiberCoord G P b₀ x)⁻¹ (z (proj G P x))

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]
  [PrincipalBundle G P] in
private theorem bumpSection_eq_zero {x : ManifoldTotalSpace G P}
    (hx : proj G P x ∉ tsupport ψ) : bumpSection IG b₀ ψ z x = 0 := by
  rw [bumpSection, image_eq_zero_of_notMem_tsupport hx, zero_smul]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [IsManifold IB ∞ B] [PrincipalBundle G P] in
/-- The map `x ↦ ψ(π x) Ad(h(x)⁻¹) z(π x)` is smooth when `ψ` is smooth with closed support in the
base set of the trivialization at `b₀` and `z` is smooth at the points of that support: it is smooth
over that base set and vanishes off the preimage of the support of `ψ`. -/
private theorem contMDiff_bumpSection (hψ : ContMDiff IB 𝓘(ℝ) ∞ ψ)
    (hψU : tsupport ψ ⊆ (trivializationAt G P b₀).baseSet)
    (hz : ∀ b ∈ tsupport ψ, ContMDiffAt IB 𝓘(ℝ, EG) ∞ z b) :
    ContMDiff (IB.prod IG) 𝓘(ℝ, EG) ∞ (bumpSection (G := G) (P := P) IG b₀ ψ z) := by
  have hproj := ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG
  refine contMDiff_of_tsupport fun x hx ↦ ?_
  have hx' : proj G P x ∈ tsupport ψ :=
    ((tsupport_smul_subset_left _ _).trans (tsupport_comp_subset_preimage ψ hproj.continuous)) hx
  have hAd : ContMDiffAt (IB.prod IG) 𝓘(ℝ, EG →L[ℝ] EG) ∞
      (fun y ↦ adEnd IG (fiberCoord G P b₀ y)⁻¹) x :=
    (Lie.contMDiff_adjointContinuousLinearMap (I := IG) (G := G) _).comp x
      (contMDiffAt_fiberCoord (hψU hx')).inv
  exact ((hψ _).comp x (hproj x)).smul (hAd.clm_apply ((hz _ hx').comp x (hproj x)))

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The map `x ↦ ψ(π x) Ad(h(x)⁻¹) z(π x)` is equivariant when the support of `ψ` lies in the base
set of the trivialization at `b₀`, since `h(x · g) = h(x) g` there. -/
private theorem bumpSection_op_smul (hψU : tsupport ψ ⊆ (trivializationAt G P b₀).baseSet)
    (g : G) (x : ManifoldTotalSpace G P) :
    bumpSection IG b₀ ψ z (op g • x) = adEnd IG g⁻¹ (bumpSection IG b₀ ψ z x) := by
  by_cases hx : proj G P x ∈ tsupport ψ
  · rw [bumpSection, bumpSection, proj_smul, fiberCoord_op_smul (hψU hx) g, mul_inv_rev, map_smul]
    -- `Ad(g⁻¹ h⁻¹) = Ad(g⁻¹) ∘ Ad(h⁻¹)`, read on the model space through `adEnd`.
    exact congrArg (ψ (proj G P x) • ·)
      (DFunLike.congr_fun (Lie.adjointContinuousLinearMap_mul (I := IG) _ _) (z (proj G P x)))
  · rw [bumpSection_eq_zero hx, bumpSection_eq_zero (by rwa [proj_smul]), map_zero]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]
  [PrincipalBundle G P] in
private theorem bumpSection_add (z z' : B → EG) (x : ManifoldTotalSpace G P) :
    bumpSection IG b₀ ψ (z + z') x = bumpSection IG b₀ ψ z x + bumpSection IG b₀ ψ z' x := by
  simp only [bumpSection, Pi.add_apply, map_add, smul_add]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]
  [PrincipalBundle G P] in
private theorem bumpSection_smul (c : ℝ) (z : B → EG) (x : ManifoldTotalSpace G P) :
    bumpSection IG b₀ ψ (c • z) x = c • bumpSection IG b₀ ψ z x := by
  simp only [bumpSection, Pi.smul_apply, map_smul, smul_comm c]

variable (IG) in
/-- The map `x ↦ ψ(π x) Ad(h(x)⁻¹) z(π x)`, as a smooth map. -/
private def bumpMap (hψ : ContMDiff IB 𝓘(ℝ) ∞ ψ)
    (hψU : tsupport ψ ⊆ (trivializationAt G P b₀).baseSet)
    (hz : ∀ b ∈ tsupport ψ, ContMDiffAt IB 𝓘(ℝ, EG) ∞ z b) :
    C^∞⟮IB.prod IG, ManifoldTotalSpace G P; 𝓘(ℝ, EG), EG⟯ :=
  ⟨bumpSection IG b₀ ψ z, contMDiff_bumpSection hψ hψU hz⟩

variable (IG) in
/-- The map `x ↦ ψ(π x) Ad(h(x)⁻¹) z(π x)`, as a section of the adjoint bundle. -/
private def bumpForm (hψ : ContMDiff IB 𝓘(ℝ) ∞ ψ)
    (hψU : tsupport ψ ⊆ (trivializationAt G P b₀).baseSet)
    (hz : ∀ b ∈ tsupport ψ, ContMDiffAt IB 𝓘(ℝ, EG) ∞ z b) : adTensorialForms G P IB IG 0 :=
  ⟨SmoothForm.ofFunction (bumpMap IG hψ hψU hz),
    mem_adTensorialForms.2 ⟨fun _ _ i _ ↦ i.elim0, fun g x _ ↦ by
      rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, RoughForm.ofFunction_apply]
      -- `bumpMap` is `bumpSection` as a bare function, by definition.
      exact bumpSection_op_smul hψU g x⟩⟩

variable (IG) in
private theorem bumpForm_apply (hψ : ContMDiff IB 𝓘(ℝ) ∞ ψ)
    (hψU : tsupport ψ ⊆ (trivializationAt G P b₀).baseSet)
    (hz : ∀ b ∈ tsupport ψ, ContMDiffAt IB 𝓘(ℝ, EG) ∞ z b) (x : ManifoldTotalSpace G P)
    (v : Fin 0 → TangentSpace (IB.prod IG) x) :
    (bumpForm IG hψ hψU hz : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x v =
      bumpSection IG b₀ ψ z x := by
  rw [bumpForm, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, bumpMap,
    ContMDiffMap.coeFn_mk]

variable (IG) in
/-- The section `x ↦ ψ(π x) Ad(h(x)⁻¹) z(π x)` is additive in `z`. -/
private theorem bumpForm_add (hψ : ContMDiff IB 𝓘(ℝ) ∞ ψ)
    (hψU : tsupport ψ ⊆ (trivializationAt G P b₀).baseSet) {z' z'' : B → EG}
    (hz : ∀ b ∈ tsupport ψ, ContMDiffAt IB 𝓘(ℝ, EG) ∞ z b)
    (hz' : ∀ b ∈ tsupport ψ, ContMDiffAt IB 𝓘(ℝ, EG) ∞ z' b)
    (hz'' : ∀ b ∈ tsupport ψ, ContMDiffAt IB 𝓘(ℝ, EG) ∞ z'' b) (h : z'' = z + z') :
    bumpForm IG hψ hψU hz'' = bumpForm IG hψ hψU hz + bumpForm IG hψ hψU hz' := by
  subst h
  refine adTensorialForms_ext fun x v ↦ ?_
  simp only [Submodule.coe_add, Pi.add_apply, add_apply, bumpForm_apply,
    bumpSection_add]

variable (IG) in
/-- The section `x ↦ ψ(π x) Ad(h(x)⁻¹) z(π x)` is homogeneous in `z`. -/
private theorem bumpForm_smul (hψ : ContMDiff IB 𝓘(ℝ) ∞ ψ)
    (hψU : tsupport ψ ⊆ (trivializationAt G P b₀).baseSet) (c : ℝ) {z' : B → EG}
    (hz : ∀ b ∈ tsupport ψ, ContMDiffAt IB 𝓘(ℝ, EG) ∞ z b)
    (hz' : ∀ b ∈ tsupport ψ, ContMDiffAt IB 𝓘(ℝ, EG) ∞ z' b) (h : z' = c • z) :
    bumpForm IG hψ hψU hz' = c • bumpForm IG hψ hψU hz := by
  subst h
  refine adTensorialForms_ext fun x v ↦ ?_
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_apply,
    bumpForm_apply, bumpSection_smul]

end BumpSection

/-- **Sections of the adjoint bundle take every value.** For every point `x₀` of the total space
and every `z ∈ 𝔤` there is a tensorial zero-form `ξ`, an equivariant smooth map `P → 𝔤`, with
`ξ(x₀) = z`. It can be chosen to vanish at every point whose base point lies outside a compact
set `K`. -/
theorem exists_adTensorialForms_zero_apply_eq [FiniteDimensional ℝ EB] [T2Space B]
    (x₀ : ManifoldTotalSpace G P) (z : EG) :
    ∃ (ξ : adTensorialForms G P IB IG 0) (K : Set B), IsCompact K ∧
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x₀ 0 = z ∧
      ∀ x, proj G P x ∉ K →
        (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 = 0 := by
  set b₀ := proj G P x₀
  -- A bump function at `b₀` whose closed support lies in the base set of the trivialization.
  obtain ⟨ψ, -, hψU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IB) b₀).mem_iff.1
    ((trivializationAt G P b₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt G P b₀))
  set z₀ : EG := adEnd IG (fiberCoord G P b₀ x₀) z
  have hz : ∀ b ∈ tsupport ψ, ContMDiffAt IB 𝓘(ℝ, EG) ∞ (fun _ ↦ z₀) b :=
    fun _ _ ↦ contMDiffAt_const
  refine ⟨bumpForm IG ψ.contMDiff hψU hz, tsupport ψ, ψ.hasCompactSupport, ?_,
    fun x hx ↦ by rw [bumpForm_apply IG, bumpSection_eq_zero hx]⟩
  rw [bumpForm_apply IG, bumpSection, ψ.eq_one, one_smul]
  exact Lie.adjointContinuousLinearMap_inv_adjointContinuousLinearMap _ z

/-- **Sections of the adjoint bundle with prescribed values along a local section.** Let `s` be a
section of the bundle, smooth over an open set `V` of the base. Every point `b₀ ∈ V` has an open
neighbourhood `U ⊆ V` with a linear map `v ↦ ξ_v` from the Lie algebra to the sections of the
adjoint bundle such that `ξ_v(s b · g) = Ad(g⁻¹) v` for all `b ∈ U` and `g ∈ G`. -/
theorem exists_linearMap_adTensorialForms_zero_apply_op_smul_eq [FiniteDimensional ℝ EB]
    [T2Space B] {s : B → ManifoldTotalSpace G P} {V : Set B} (hV : IsOpen V)
    (hs : ContMDiffOn IB (IB.prod IG) ∞ s V) (hsp : ∀ b ∈ V, proj G P (s b) = b) {b₀ : B}
    (hb₀ : b₀ ∈ V) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ U ⊆ V ∧ ∃ Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0,
      ∀ v, ∀ b ∈ U, ∀ g : G,
        (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val (op g • s b) 0 =
          Lie.adjointContinuousLinearMap (I := IG) g⁻¹ v := by
  -- A bump function `χ` at `b₀` supported in `V` and in the base set of the trivialization at
  -- `b₀`, and the open set `U` where it is one.
  obtain ⟨χ, -, hχVT⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IB) b₀).mem_iff.1
    (Filter.inter_mem (hV.mem_nhds hb₀) ((trivializationAt G P b₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt G P b₀)))
  set U := interior {b | χ b = 1}
  have hUχ (b : B) (hb : b ∈ U) : χ b = 1 := interior_subset hb
  have hUV (b : B) (hb : b ∈ U) : b ∈ V ∩ (trivializationAt G P b₀).baseSet :=
    hχVT (subset_tsupport _ (by rw [mem_support, hUχ b hb]; exact one_ne_zero))
  -- The sections `x ↦ χ(π x) Ad(h(x)⁻¹) Ad(h(s(π x))) v`, equal to `χ v` along `s`.
  have hz (v : EG) : ∀ b ∈ tsupport χ, ContMDiffAt IB 𝓘(ℝ, EG) ∞
      (fun b ↦ adEnd IG (fiberCoord G P b₀ (s b)) v) b := fun b hb ↦
    ((Lie.contMDiff_adjointContinuousLinearMap (I := IG) (G := G) _).comp b
      ((contMDiffAt_fiberCoord (by
        -- `((homeomorph G P).symm (s b)).proj` is `proj G P (s b)` by definition.
        change proj G P (s b) ∈ _
        rw [hsp b (hχVT hb).1]
        exact (hχVT hb).2)).comp b (hs.contMDiffAt (hV.mem_nhds (hχVT hb).1)))).clm_apply
      contMDiffAt_const
  have hχT : tsupport χ ⊆ (trivializationAt G P b₀).baseSet := fun b hb ↦ (hχVT hb).2
  let Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0 :=
    { toFun v := bumpForm IG χ.contMDiff hχT (hz v)
      map_add' v w := bumpForm_add IG χ.contMDiff hχT (hz v) (hz w) (hz (v + w))
        (funext fun _ ↦ map_add _ v w)
      map_smul' c v := bumpForm_smul IG χ.contMDiff hχT c (hz v) (hz (c • v))
        (funext fun _ ↦ map_smul _ c v) }
  refine ⟨U, isOpen_interior, mem_interior_iff_mem_nhds.2 χ.eventuallyEq_one,
    fun b hb ↦ (hUV b hb).1, Z, fun v b hb g ↦ ?_⟩
  simp only [Z, LinearMap.coe_mk, AddHom.coe_mk]
  rw [bumpForm_apply IG, bumpSection_op_smul hχT, bumpSection, hsp b (hUV b hb).1, hUχ b hb,
    one_smul]
  exact congrArg (adEnd IG g⁻¹)
    (Lie.adjointContinuousLinearMap_inv_adjointContinuousLinearMap (I := IG) _ v)

/-- **Frame sections of a central vector are locally constant.** Let `ζ` be a section of the adjoint
bundle with `ζ(s b · g) = Ad(g⁻¹) v` for all `b` in an open set `U` and `g ∈ G`, where `s` is the
preferred local section at `b₀` and `v` is central in the Lie algebra. The identity component of
the structure group, connected or not, acts trivially on the centre, so `ζ` is constant near every
point over `U`. -/
theorem eventually_apply_eq_of_apply_op_smul_preferredSection [FiniteDimensional ℝ EG]
    [IG.Boundaryless] (b₀ : B) {U : Set B} (hU : IsOpen U)
    (hUb : U ⊆ (trivializationAt G P b₀).baseSet) {ζ : adTensorialForms G P IB IG 0} {v : EG}
    (hv : (v : GroupLieAlgebra IG G) ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G))
    (hζ : ∀ b ∈ U, ∀ g : G, (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val
      (op g • preferredSection G P b₀ b) 0 = Lie.adjointContinuousLinearMap (I := IG) g⁻¹ v)
    {x : ManifoldTotalSpace G P} (hx : proj G P x ∈ U) :
    ∀ᶠ y in 𝓝 x, (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y 0 =
      (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have : T2Space G := IG.t2Space_of_lieGroup (G := G) ∞
  have : LocallyConnectedSpace HG := IG.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace HG G
  let k : ManifoldTotalSpace G P → G := fiberCoord G P b₀
  have hval {y : ManifoldTotalSpace G P} (hy : proj G P y ∈ U) :
      (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y 0 =
        Lie.adjointContinuousLinearMap (I := IG) (k y)⁻¹ v := by
    rw [← hζ _ hy, op_fiberCoord_smul_preferredSection (hUb hy)]
  -- Near `x` the fibre coordinate `k y` stays in one coset of the identity component.
  have hk : ContinuousAt k x :=
    (contMDiffAt_fiberCoord (IB := IB) (IF := IG) (n := 0) (hUb hx)).continuousAt
  have hO : IsOpen (Subgroup.connectedComponentOfOne G : Set G) := by
    rw [Subgroup.coe_connectedComponentOfOne]
    exact isOpen_connectedComponent
  have h1 : ∀ᶠ y in 𝓝 x, k x * (k y)⁻¹ ∈ Subgroup.connectedComponentOfOne G :=
    (continuousAt_const.mul hk.inv).eventually_mem
      (hO.mem_nhds (by simpa [k] using mem_connectedComponent))
  filter_upwards [h1, (hU.preimage
    (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous).mem_nhds hx] with y hy hyU
  rw [hval hyU, hval hx, ← inv_mul_cancel_left (k x) (k y)⁻¹, Lie.adjointContinuousLinearMap_mul]
  exact congrArg (Lie.adjointContinuousLinearMap (I := IG) (k x)⁻¹)
    (Lie.adjointContinuousLinearMap_apply_eq_self_of_mem_connectedComponentOfOne hy hv)

/-- **Tensorial one-forms take every value.** At a point `x` of the total space of a principal
bundle over a base of positive dimension, for every `z` in the Lie algebra there are a tensorial
one-form `η` and a tangent vector `v` at `x` with `η_x(v) = z`: take `η = (π^* c) ξ` for a section
`ξ` of the adjoint bundle with `ξ(x) = z` and a real one-form `c` on the base with `c(dπ v) = 1`. -/
theorem exists_adTensorialForms_one_apply_eq [FiniteDimensional ℝ EB] [T2Space B] [Nontrivial EB]
    (x : ManifoldTotalSpace G P) (z : EG) :
    ∃ (η : adTensorialForms G P IB IG 1) (v : TangentSpace (IB.prod IG) x),
      (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x ![v] = z := by
  set b := proj G P x
  obtain ⟨ξ, -, -, hξ, -⟩ := exists_adTensorialForms_zero_apply_eq (IB := IB) (IG := IG) x z
  obtain ⟨w, hw⟩ := exists_ne (0 : EB)
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw
  obtain ⟨c, hc⟩ := SmoothForm.exists_val_eq (I := IB) (F := ℝ) b
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB b) ℝ (0 : Fin 1) f)
  obtain ⟨v, hv⟩ :=
    (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv (by simp) x w
  refine ⟨baseFormSMul c ξ, v, ?_⟩
  rw [baseFormSMul_apply, hc, hξ]
  convert one_smul ℝ z
  -- `ofSubsingleton ℝ _ ℝ 0 f` evaluates a one-element family at its only entry, here `dπ v`.
  exact (congrArg f hv).trans hf

/-! ### Evaluation at a point -/

omit [PrincipalBundle G P] in
variable (IB IG) in
/-- **Evaluation at a point** `x₀` of the total space of the sections of the adjoint bundle, the
tensorial zero-forms `ξ : P → 𝔤`: the linear map `ξ ↦ ξ(x₀)`. Its kernel is the Lie algebra of the
gauge transformations equal to `1` at `x₀`. -/
def evalAdTensorialForms (x₀ : ManifoldTotalSpace G P) :
    adTensorialForms G P IB IG 0 →ₗ[ℝ] EG where
  toFun ξ := (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x₀ 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [PrincipalBundle G P] in
@[simp]
theorem evalAdTensorialForms_apply (x₀ : ManifoldTotalSpace G P)
    (ξ : adTensorialForms G P IB IG 0) :
    evalAdTensorialForms IB IG x₀ ξ =
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x₀ 0 :=
  (rfl)

/-- **Sections of the adjoint bundle take every value at a point**: evaluation at `x₀` is
surjective. -/
theorem evalAdTensorialForms_surjective [FiniteDimensional ℝ EB] [T2Space B]
    (x₀ : ManifoldTotalSpace G P) : Surjective (evalAdTensorialForms IB IG x₀) := fun z ↦ by
  obtain ⟨ξ, -, -, hξ, -⟩ := exists_adTensorialForms_zero_apply_eq (IB := IB) (IG := IG) x₀ z
  exact ⟨ξ, hξ⟩

/-- **Combinations of sections with functions on the base, pointwise.** The section
`Σ_i ρ_i ζ_i` of the adjoint bundle, for functions `ρ_i` on the base, takes the value
`Σ_i ρ_i(π x) ζ_i(x)` at `x`. -/
theorem sum_baseFormSMul_ofFunction_apply {ι : Type*} [Fintype ι]
    (ρ : ι → C^∞⟮IB, B; 𝓘(ℝ), ℝ⟯) (ζ : ι → adTensorialForms G P IB IG 0)
    (x : ManifoldTotalSpace G P) :
    ((∑ i, baseFormSMul (SmoothForm.ofFunction (ρ i)) (ζ i) : adTensorialForms G P IB IG 0) :
      SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
      ∑ i, ρ i (proj G P x) •
        (ζ i : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
  have h := map_sum (evalAdTensorialForms IB IG x)
    (fun i ↦ baseFormSMul (SmoothForm.ofFunction (ρ i)) (ζ i)) Finset.univ
  simp only [evalAdTensorialForms_apply, baseFormSMul_apply, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply] at h
  exact h

open Filter Topology in
/-- A section of `ad P` vanishing near a point `x` vanishes at every point over a neighbourhood of
`π x`: along a local section `s` of `P` through `x` it vanishes near `π x`, and every point over
`b` is `s b · g`, where the section takes the value `Ad(g⁻¹) ξ(s b)`. -/
theorem eventually_forall_apply_eq_zero {ζ : adTensorialForms G P IB IG 0}
    {x : ManifoldTotalSpace G P}
    (h : ∀ᶠ y in 𝓝 x, (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y 0 = 0) :
    ∀ᶠ b in 𝓝 (proj G P x), ∀ y, proj G P y = b →
      (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y 0 = 0 := by
  set b₀ := proj G P x
  have hb₀ := mem_baseSet_trivializationAt G P b₀
  -- The local section `b ↦ s b · g₀` through `x`.
  obtain ⟨g₀, hg₀⟩ :=
    ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G (x := preferredSection G P b₀ b₀) (y := x)
    (proj_preferredSection hb₀)
  have hc : ContinuousAt (fun b ↦ op g₀ • preferredSection G P b₀ b) b₀ :=
    (contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g₀)).continuous.continuousAt.comp
      (contMDiffAt_preferredSection (IB := IB) (IG := IG) (n := 0) b₀).continuousAt
  have ht : Tendsto (fun b ↦ op g₀ • preferredSection G P b₀ b) (𝓝 b₀) (𝓝 x) := by
    have := hc.tendsto
    rwa [hg₀] at this
  filter_upwards [ht.eventually h,
    (trivializationAt G P b₀).open_baseSet.mem_nhds hb₀] with b hb hbV y hy
  obtain ⟨g, rfl⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G
    (x := op g₀ • preferredSection G P b₀ b) (y := y)
    (by rw [ManifoldTotalSpace.proj_smul, proj_preferredSection hbV, hy])
  rw [(mem_adTensorialForms.1 ζ.property).apply_op_smul_zero, hb]
  exact (Lie.adjointContinuousLinearMap (I := IG) g⁻¹).map_zero

end TauCeti.PrincipalBundle
