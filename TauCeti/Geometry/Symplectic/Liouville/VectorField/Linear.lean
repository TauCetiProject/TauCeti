/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Linear
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Basic
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Module.WeakSpace.FiniteDimensional
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.StableSubspace
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Symplectic.Duality
import TauCeti.Geometry.Symplectic.Liouville.Scaling
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Linear Liouville fields

Let `ω` be a linear symplectic form on a finite-dimensional real vector space `V`. A linear vector
field `x ↦ A x` on `V` is a Liouville field of the constant form `ω` exactly when

`ω (A v) w + ω v (A w) = ω v w`

(`TauCeti.SymplecticForm.IsLinearLiouvilleField`,
`TauCeti.SymplecticForm.isLiouvilleVectorField_iff_isLinearLiouvilleField`). Its primitive is
`αₓ(v) = ω (A x) v` (`TauCeti.SymplecticForm.linearPrimitive`). The radial field `x / 2` is one
example; the fields of Weinstein handles, which contract some directions, are others.

The flow `exp (t • A)` of such a field multiplies `ω` by `e ^ t`. So `ω` vanishes on the stable
subspace, of the `v` with `exp (t • A) v → 0` as `t → ∞`, which is therefore isotropic. The unstable
subspace, of the `v` with `exp (t • A) v → 0` as `t → -∞`, is coisotropic. Each of them is
Lagrangian when it has half the dimension of `V`, and then the primitive vanishes on it. These are
the linear models of the core and the cocore of a Weinstein handle.

## Main definitions

* `TauCeti.SymplecticForm.linearPrimitive`: the one-form `αₓ(v) = ω (A x) v`.
* `TauCeti.SymplecticForm.IsLinearLiouvilleField`: the operator `A` is an infinitesimal conformal
  symplectic map of rate `1`.

## Main results

* `TauCeti.SymplecticForm.isLiouvilleVectorField_iff_isLinearLiouvilleField`: `x ↦ A x` is a
  Liouville vector field of the constant form `ω` exactly when `A` is a linear Liouville field.
* `TauCeti.SymplecticForm.IsLinearLiouvilleField.apply_exp_smul_apply_exp_smul`: the flow rescales
  `ω` by `e ^ t`.
* `TauCeti.SymplecticForm.IsLinearLiouvilleField.isIsotropic_stableSubspace`,
  `TauCeti.SymplecticForm.IsLinearLiouvilleField.isCoisotropic_unstableSubspace`: the stable
  subspace is isotropic, and the unstable subspace is coisotropic.
* `TauCeti.SymplecticForm.IsLinearLiouvilleField.isLagrangian_stableSubspace`,
  `TauCeti.SymplecticForm.IsLinearLiouvilleField.isLagrangian_unstableSubspace`: each of
  them is Lagrangian when it has half the dimension.

## References

* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Chapter 11 (zeros of Liouville fields).
* A. Weinstein, *Contact surgery and symplectic handlebodies*, Hokkaido Math. J. 20 (1991).
-/

public section

open Filter Module NormedSpace Topology
open scoped Manifold

namespace TauCeti

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V) {A : V →L[ℝ] V}

/-! ### The primitive of a linear field -/

/-- The one-form `αₓ(v) = ω (A x) v` obtained by contracting the constant form `ω` with the linear
vector field `x ↦ A x`, as a smooth one-form on `V`. When `A` is a linear Liouville field, it is a
primitive of `ω` (`TauCeti.SymplecticForm.IsLinearLiouvilleField.mextDeriv_linearPrimitive`). -/
noncomputable def linearPrimitive (A : V →L[ℝ] V) : SmoothForm 𝓘(ℝ, V) V ℝ 1 :=
  ⟨fun x ↦ ContinuousLinearMap.liouvilleFormCLM
      ((2 : ℝ) • ω.toBilinForm.toContinuousBilinearMap ∘L A) x,
    (isSmoothForm_modelSpace_iff.mpr
      (ContinuousLinearMap.liouvilleFormCLM _).contDiff).mem_smoothBundleForms⟩

private theorem linearPrimitive_toRoughForm (A : V →L[ℝ] V) :
    (ω.linearPrimitive A).val = fun x ↦ ContinuousLinearMap.liouvilleFormCLM
      ((2 : ℝ) • ω.toBilinForm.toContinuousBilinearMap ∘L A) x :=
  (rfl)

/-- The one-form of a linear field evaluates as `αₓ(v) = ω (A x) v`. -/
@[simp]
theorem linearPrimitive_apply (A : V →L[ℝ] V) (x : V) (v : TangentSpace 𝓘(ℝ, V) x) :
    (ω.linearPrimitive A).val x ![v] = ω (A x) v := by
  rw [linearPrimitive_toRoughForm]
  refine (ContinuousLinearMap.liouvilleFormCLM_apply _ x ![v]).trans ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.toContinuousBilinearMap_apply, smul_eq_mul, inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
  -- `![v] 0` is `v` by `Matrix.cons_val_zero`, which cannot rewrite here because `![v]` is typed
  -- in `V` while `v` lives in `TangentSpace 𝓘(ℝ, V) x`.
  rfl

/-- The one-form of the linear field `x ↦ A x` is its contraction with the constant form `ω`. -/
theorem constSmooth_interior_continuousLinearMap (A : V →L[ℝ] V) :
    RoughForm.interior (I := 𝓘(ℝ, V)) (fun x : V ↦ A x) ω.constSmooth.val =
      (ω.linearPrimitive A).val := by
  funext x
  ext v
  have hv : v = ![v 0] := (FinVec.etaExpand_eq v).symm
  rw [hv, linearPrimitive_apply]
  exact (RoughForm.interior_apply _ _ x _).trans
    ((SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans (ω.constSmooth_apply _ _ _))

/-- The primitive of the field `x / 2` is the radial primitive `αₓ(v) = ω x v / 2`. -/
@[simp]
theorem linearPrimitive_two_inv_smul_id :
    ω.linearPrimitive ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ V) = ω.radialPrimitive :=
  Subtype.ext <| (ω.constSmooth_interior_continuousLinearMap _).symm.trans
    ω.constSmooth_interior_two_inv_smul

variable {ω} in
/-- The one-form `αₓ(v) = ω (A x) v` vanishes on every isotropic subspace invariant under `A`. -/
theorem IsIsotropic.linearPrimitive_apply_eq_zero {L : Submodule ℝ V} (hL : ω.IsIsotropic L)
    (hAL : ∀ x ∈ L, A x ∈ L) {x v : V} (hx : x ∈ L) (hv : v ∈ L) :
    (ω.linearPrimitive A).val x ![v] = 0 :=
  (ω.linearPrimitive_apply A x v).trans (isIsotropic_iff.1 hL _ (hAL x hx) v hv)

/-- The exterior derivative of the one-form `αₓ(v) = ω (A x) v` is the constant two-form
`(v, w) ↦ ω (A v) w + ω v (A w)`. -/
@[simp]
theorem mextDeriv_linearPrimitive_apply (A : V →L[ℝ] V) (x : V)
    (v w : TangentSpace 𝓘(ℝ, V) x) :
    mextDeriv (ω.linearPrimitive A).val x ![v, w] = ω (A v) w + ω v (A w) := by
  rw [mextDeriv_eq_extDeriv]
  refine (ContinuousLinearMap.extDeriv_liouvilleFormCLM_apply _ x ![v, w]).trans ?_
  have h := ω.neg_eq (A w) v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.toContinuousBilinearMap_apply, smul_eq_mul]
  -- As above, `![v, w] 0` and `![v, w] 1` are `v` and `w`, read in `V`.
  change 2⁻¹ * (2 * ω (A v) w - 2 * ω (A w) v) = _
  linear_combination h

/-! ### Linear Liouville fields -/

/-- The linear vector field `x ↦ A x` is a **linear Liouville field** of the linear symplectic form
`ω` when `ω (A v) w + ω v (A w) = ω v w` for all `v` and `w`. Equivalently, it is a Liouville vector
field of the constant form `ω`
(`TauCeti.SymplecticForm.isLiouvilleVectorField_iff_isLinearLiouvilleField`). -/
def IsLinearLiouvilleField (ω : SymplecticForm V) (A : V →L[ℝ] V) : Prop :=
  ∀ v w, ω (A v) w + ω v (A w) = ω v w

variable {ω}

omit [FiniteDimensional ℝ V] in
/-- Unfolding `TauCeti.SymplecticForm.IsLinearLiouvilleField`. -/
theorem isLinearLiouvilleField_iff :
    ω.IsLinearLiouvilleField A ↔ ∀ v w, ω (A v) w + ω v (A w) = ω v w :=
  Iff.rfl

omit [FiniteDimensional ℝ V] in
/-- Half the position field is a linear Liouville field of every linear symplectic form. -/
theorem isLinearLiouvilleField_two_inv_smul_id :
    ω.IsLinearLiouvilleField ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ V) := fun v w ↦ by
  simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The one-form `αₓ(v) = ω (A x) v` is a primitive of the constant form `ω` exactly when `A` is a
linear Liouville field. -/
theorem mextDeriv_linearPrimitive_eq_iff :
    mextDeriv (ω.linearPrimitive A).val = ω.constSmooth.val ↔ ω.IsLinearLiouvilleField A := by
  have hω (x v w : V) : ω.constSmooth.val x ![v, w] = ω v w :=
    (SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans (ω.constSmooth_apply x v w)
  refine ⟨fun h v w ↦ ?_, fun h ↦ funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_⟩
  · exact (ω.mextDeriv_linearPrimitive_apply A 0 v w).symm.trans
      ((congrArg (fun β ↦ β 0 ![v, w]) h).trans (hω 0 v w))
  · have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, mextDeriv_linearPrimitive_apply]
    exact (h _ _).trans (hω x _ _).symm

/-- **A linear field is a Liouville vector field of the constant form `ω` exactly when it is a
linear Liouville field.** -/
theorem isLiouvilleVectorField_iff_isLinearLiouvilleField :
    IsLiouvilleVectorField (I := 𝓘(ℝ, V)) ω.constSmooth.val (fun x : V ↦ A x) ↔
      ω.IsLinearLiouvilleField A := by
  rw [isLiouvilleVectorField_iff_mextDeriv_interior_eq (SmoothForm.mdifferentiable _)
    ((A.contMDiff_vectorField 1).mdifferentiable one_ne_zero)
    ((SmoothForm.isClosed_def _).1 ω.isClosed_constSmooth),
    constSmooth_interior_continuousLinearMap, mextDeriv_linearPrimitive_eq_iff]

namespace IsLinearLiouvilleField

/-- **The one-form of a linear Liouville field is a primitive** of the constant form `ω`. -/
theorem mextDeriv_linearPrimitive (h : ω.IsLinearLiouvilleField A) :
    mextDeriv (ω.linearPrimitive A).val = ω.constSmooth.val :=
  mextDeriv_linearPrimitive_eq_iff.2 h

/-! ### The flow, and the stable and unstable subspaces -/

/-- **The flow of a linear Liouville field multiplies `ω` by `e ^ t`.** -/
theorem apply_exp_smul_apply_exp_smul (h : ω.IsLinearLiouvilleField A) (t : ℝ) (v w : V) :
    ω (exp (t • A) v) (exp (t • A) w) = Real.exp t * ω v w := by
  have hscale := (isLiouvilleVectorField_iff_isLinearLiouvilleField.2 h
    ).mpullback_flowOf_apply_eq_exp_smul (A.contMDiff_vectorField 1) (SmoothForm.mdifferentiable _)
    (A.isCompleteVectorField.mem_flowDomain t 0)
  have hflow : flowOf (I := 𝓘(ℝ, V)) (fun x : V ↦ A x) t = exp (t • A) :=
    funext fun x ↦ A.flowOf_apply t x
  rw [hflow] at hscale
  -- Evaluate both sides on `v` and `w`, read as tangent vectors at the origin.
  let v₀ : TangentSpace 𝓘(ℝ, V) (0 : V) := v
  let w₀ : TangentSpace 𝓘(ℝ, V) (0 : V) := w
  have hvw := congr($hscale ![v₀, w₀])
  rw [mpullback_apply_pair, ← SmoothBundleForm.eval₂_apply,
    eval₂_constSmooth_mfderiv_continuousLinearMap] at hvw
  exact hvw.trans (congrArg (Real.exp t * ·)
    ((SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans (ω.constSmooth_apply 0 v w)))

/-- The flow of a linear Liouville field moves across `ω` as `ω (exp (t • A) v) w =
e ^ t * ω v (exp (-t • A) w)`. -/
theorem apply_exp_smul_apply (h : ω.IsLinearLiouvilleField A) (t : ℝ) (v w : V) :
    ω (exp (t • A) v) w = Real.exp t * ω v (exp (-t • A) w) := by
  rw [← h.apply_exp_smul_apply_exp_smul, ← A.exp_add_smul_apply, add_neg_cancel, zero_smul,
    exp_zero, one_apply_eq_self]

/-- **The stable subspace of a linear Liouville field is isotropic**: `ω v w = 0` if `exp (t • A) v`
and `exp (t • A) w` tend to `0` as `t → ∞`. -/
theorem isIsotropic_stableSubspace (h : ω.IsLinearLiouvilleField A) :
    ω.IsIsotropic A.stableSubspace := by
  refine isIsotropic_iff.2 fun v hv w hw ↦ ?_
  rw [ContinuousLinearMap.mem_stableSubspace] at hv hw
  -- The flow multiplies `ω v w` by `e ^ t`, but contracts `v` and `w`.
  have hlim : Tendsto (fun t : ℝ ↦ ω (exp (t • A) v) (exp (t • A) w)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ω.toBilinForm.toContinuousBilinearMap.isBoundedBilinearMap.continuous.tendsto
        ((0 : V), (0 : V))).comp (hv.prodMk_nhds hw)
  have hlim' : Tendsto (fun t : ℝ ↦ Real.exp (-t) * ω (exp (t • A) v) (exp (t • A) w)) atTop
      (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul hlim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ ?_) hlim'
  rw [h.apply_exp_smul_apply_exp_smul, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul]

/-- The stable subspace of a linear Liouville field has at most half the dimension. -/
theorem two_mul_finrank_stableSubspace_le (h : ω.IsLinearLiouvilleField A) :
    2 * finrank ℝ A.stableSubspace ≤ finrank ℝ V :=
  h.isIsotropic_stableSubspace.two_mul_finrank_le

/-- **The unstable subspace of a linear Liouville field is coisotropic**: every vector which is
`ω`-orthogonal to all `v` with `exp (t • A) v → 0` as `t → -∞` is itself such a vector. The field is
not assumed hyperbolic. -/
theorem isCoisotropic_unstableSubspace (h : ω.IsLinearLiouvilleField A) :
    ω.IsCoisotropic A.unstableSubspace := by
  refine isCoisotropic_iff.2 fun v hv ↦ ContinuousLinearMap.mem_unstableSubspace.2 ?_
  rw [mem_orthogonal_iff'] at hv
  beta_reduce at hv
  -- Split the space into the stable and the unstable subspace of `B = A - δ`, with `0 < δ < 1`.
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hB⟩ :=
    A.exists_mem_Ioo_isCompl_stableSubspace_unstableSubspace_sub_smul_id one_pos
  set B := A - δ • ContinuousLinearMap.id ℝ V
  have hexp (t : ℝ) (w : V) : exp (t • A) w = Real.exp (δ * t) • exp (t • B) w := by
    have hAB : t • A = t • B + (δ * t) • (1 : V →L[ℝ] V) := by
      simp only [B, smul_sub, smul_smul, ContinuousLinearMap.one_def, mul_comm δ t, sub_add_cancel]
    rw [hAB, exp_add_real_smul_one, smul_apply]
  -- The orbit of `v` pairs to `0` with the unstable subspace of `B`, which lies in that of `A`. Its
  -- pairing with a stable vector `s` of `B` is `e ^ ((1 - δ) t) * ω v (exp (-t • B) s)`.
  have hlim (w : V) : Tendsto (fun t : ℝ ↦ ω (exp (t • A) v) w) atBot (𝓝 0) := by
    obtain ⟨s, hs, u, hu, rfl⟩ := Submodule.mem_sup.1 (hB.sup_eq_top ▸ Submodule.mem_top (x := w))
    have hs' : Tendsto (fun t : ℝ ↦ exp (-t • B) s) atBot (𝓝 0) :=
      (ContinuousLinearMap.mem_stableSubspace.1 hs).comp tendsto_neg_atBot_atTop
    have hu' : u ∈ A.unstableSubspace := by
      rw [ContinuousLinearMap.mem_unstableSubspace] at hu ⊢
      simpa [hexp] using
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ0)).smul hu
    have hsu (t : ℝ) :
        ω (exp (t • A) v) (s + u) = Real.exp ((1 - δ) * t) * ω v (exp (-t • B) s) := by
      rw [h.apply_exp_smul_apply, map_add]
      beta_reduce
      rw [map_add, hv _ (ContinuousLinearMap.exp_smul_apply_mem_unstableSubspace_iff.2 hu'),
        add_zero, hexp, map_smul, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      rw [show t + δ * -t = (1 - δ) * t by ring]
    simpa only [hsu, map_zero, mul_zero, Function.comp_def, id_eq,
      LinearMap.toContinuousBilinearMap_apply] using
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (sub_pos.2 hδ1))).mul
          (((ω.toBilinForm.toContinuousBilinearMap v).continuous.tendsto 0).comp hs')
  -- Every functional is a pairing with `ω`, so the orbit tends to `0` weakly, hence in norm.
  have hweak : Tendsto (fun t : ℝ ↦ toWeakSpace ℝ V (exp (t • A) v)) atBot
      (𝓝 (toWeakSpace ℝ V 0)) := tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun f ↦ by
    simpa using hlim (ω.rightDualEquiv.symm f.toLinearMap)
  simpa [Function.comp_def] using
    ((toWeakSpaceContinuousLinearEquiv ℝ V).symm.continuous.tendsto _).comp hweak

/-- The stable subspace of a linear Liouville field is Lagrangian when it has half the
dimension. -/
theorem isLagrangian_stableSubspace (h : ω.IsLinearLiouvilleField A)
    (hdim : 2 * finrank ℝ A.stableSubspace = finrank ℝ V) : ω.IsLagrangian A.stableSubspace :=
  h.isIsotropic_stableSubspace.isLagrangian_of_finrank hdim

/-- The unstable subspace of a linear Liouville field is Lagrangian when it has half the
dimension. -/
theorem isLagrangian_unstableSubspace (h : ω.IsLinearLiouvilleField A)
    (hdim : 2 * finrank ℝ A.unstableSubspace = finrank ℝ V) : ω.IsLagrangian A.unstableSubspace :=
  h.isCoisotropic_unstableSubspace.isLagrangian_of_finrank hdim

/-- The primitive of a linear Liouville field vanishes on the stable subspace. -/
theorem linearPrimitive_apply_eq_zero_of_mem_stableSubspace (h : ω.IsLinearLiouvilleField A)
    {x v : V} (hx : x ∈ A.stableSubspace) (hv : v ∈ A.stableSubspace) :
    (ω.linearPrimitive A).val x ![v] = 0 :=
  h.isIsotropic_stableSubspace.linearPrimitive_apply_eq_zero
    (fun _ ↦ ContinuousLinearMap.apply_mem_stableSubspace) hx hv

/-- The primitive of a linear Liouville field vanishes on the unstable subspace when that subspace
has half the dimension, so that it is an exact Lagrangian. -/
theorem linearPrimitive_apply_eq_zero_of_mem_unstableSubspace (h : ω.IsLinearLiouvilleField A)
    (hdim : 2 * finrank ℝ A.unstableSubspace = finrank ℝ V) {x v : V}
    (hx : x ∈ A.unstableSubspace) (hv : v ∈ A.unstableSubspace) :
    (ω.linearPrimitive A).val x ![v] = 0 :=
  (h.isLagrangian_unstableSubspace hdim).isIsotropic.linearPrimitive_apply_eq_zero
    (fun _ ↦ ContinuousLinearMap.apply_mem_unstableSubspace) hx hv

end IsLinearLiouvilleField

end SymplecticForm

end TauCeti
