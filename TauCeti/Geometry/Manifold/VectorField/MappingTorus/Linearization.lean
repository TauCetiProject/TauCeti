/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus

/-!
# The linearized suspension flow of a mapping torus

Let `φ : M ≃ₘ⟮I, I⟯ M` be a diffeomorphism of a locally compact Hausdorff smooth manifold, let
`Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its smooth mapping torus, with quotient map
`q : (t, x) ↦ [t, x]`, projection `p : Y_φ → ℝ / ℤ`, suspension flow `Φ_s : [t, x] ↦ [t + s, x]`
and vector field `T = ∂_t`. This file computes the differential of the suspension flow, the
linearized flow, in the splitting `T Y_φ = ℝ T ⊕ V` with `V = ker dp`.

At `[t, x]` every tangent vector is `dq (b, v) = b T + d(ι_t) v`, where `ι_t : x ↦ [t, x]` is the
inclusion of the fibre at height `t` (`TauCeti.SmoothMappingTorus.mfderiv_uncurry_mk_apply`). On
the cover `ℝ × M` the flow is the translation `(t, x) ↦ (t + s, x)`, whose differential is the
identity, so `dΦ_s (dq_(t, x) w) = dq_(t + s, x) w`
(`TauCeti.SmoothMappingTorus.mfderiv_flow_mfderiv_uncurry_mk`). Hence the linearized flow is block
diagonal:

* it fixes the field, `dΦ_s T = T` (`TauCeti.SmoothMappingTorus.mfderiv_flow_timeVectorField`);
* it preserves `dp`, so it maps `V` to `V`
  (`TauCeti.SmoothMappingTorus.mfderiv_flow_mem_ker_mfderiv_proj_iff`);
* on `V` it moves fibre vectors along the fibres, `dΦ_s (d(ι_t) v) = d(ι_(t + s)) v`
  (`TauCeti.SmoothMappingTorus.mfderiv_flow_mfderiv_mk`).

The seam identity `[t + k, x] = [t, φ^k x]` differentiates to
`d(ι_(t + k)) v = d(ι_t) (dφ^k v)` (`TauCeti.SmoothMappingTorus.mfderiv_mk_add_intCast`, in
`TauCeti.Geometry.Manifold.Instances.MappingTorus`). So at an integer time `k` the vertical block
of the linearized flow, read in the fibre at height `t`, is the differential of `φ^k`:
`dΦ_k (d(ι_t) v) = d(ι_t) (dφ^k v)`
(`TauCeti.SmoothMappingTorus.mfderiv_flow_intCast_mfderiv_mk`). At a periodic point `x` of period
`d`, the time-`d` map fixes `[t, x]`, and its linearization on `V` is the linearized return map of
the closed orbit through `[t, x]`. It has no eigenvalue `1` exactly when `x` is a nondegenerate
fixed point of `φ^d` (`TauCeti.SmoothMappingTorus.isNondegenerateFixedPt_iterate_iff_mfderiv_flow`).
The flow also preserves the time form and every fiber form, `Φ_s^* dt = dt` and `Φ_s^* σ_v = σ_v`
(`TauCeti.SmoothMappingTorus.mpullback_flow_timeForm`,
`TauCeti.SmoothMappingTorus.mpullback_flow_fiberForm`, in
`TauCeti.Geometry.Manifold.DifferentialForm.MappingTorus`), so the linearized return map preserves
the restriction of `σ_v` to `V`. No compactness of `M` is needed.

## Main definitions

* `TauCeti.SmoothMappingTorus.fiberSubspace`: the family of subspaces of the tangent spaces of
  `Y_φ` induced along the fibres by a family of subspaces of the tangent spaces of `M`.

## Main results

* `TauCeti.SmoothMappingTorus.mfderiv_uncurry_mk_apply`: `dq (b, v) = b T + d(ι_t) v`.
* `TauCeti.SmoothMappingTorus.mfderiv_uncurry_mk_add_intCast`: the tangent seam identity
  `dq_(t + k, x) (b, v) = dq_(t, φ^k x) (b, dφ^k v)`.
* `TauCeti.SmoothMappingTorus.mfderiv_flow_mfderiv_uncurry_mk`: the flow lifts to the translation
  of the cover, `dΦ_s ∘ dq_(t, x) = dq_(t + s, x)`.
* `TauCeti.SmoothMappingTorus.mfderiv_flow_timeVectorField`: `dΦ_s T = T`.
* `TauCeti.SmoothMappingTorus.mfderiv_proj_mfderiv_flow`,
  `TauCeti.SmoothMappingTorus.mfderiv_flow_mem_ker_mfderiv_proj_iff`: `dp ∘ dΦ_s = dp`, so `dΦ_s`
  preserves the vertical tangent spaces.
* `TauCeti.SmoothMappingTorus.mfderiv_flow_mfderiv_mk`,
  `TauCeti.SmoothMappingTorus.mfderiv_flow_intCast_mfderiv_mk`: the vertical block of the
  linearized flow, and its value `dφ^k` at integer times.
* `TauCeti.SmoothMappingTorus.mfderiv_flow_natCast_mfderiv_mk_of_isPeriodicPt`: at a periodic
  point `x` of period `d`, the time-`d` linearized flow acts on the fibre through `[t, x]` as
  `dφ^d_x`.
* `TauCeti.SmoothMappingTorus.isNondegenerateFixedPt_iterate_iff_mfderiv_flow`: the closed orbit
  through a periodic point `x` of period `d` has a vertical linearized return map without
  eigenvalue `1` exactly when `x` is a nondegenerate fixed point of `φ^d`.
* `TauCeti.SmoothMappingTorus.fiberSubspace_mk`: for a family `P` invariant under `dφ`, the induced
  subspace at `[t, x]` is `d(ι_t) (P x)`.
* `TauCeti.SmoothMappingTorus.map_mfderiv_flow_fiberSubspace`: the linearized flow preserves the
  family induced by an invariant family.
* `TauCeti.SmoothMappingTorus.isCompl_fiberSubspace`: complementary invariant families on `M`
  induce, with the line of `T`, a splitting of the tangent spaces of `Y_φ`.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (the linearized return map of a closed orbit
  of the suspension flow is the differential of the return map of `φ`).
-/

public section

open Function Manifold
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  (φ : M ≃ₘ⟮I, I⟯ M)

/-! ### The differential of the quotient map -/

/-- The differential of the quotient map `q : (t, x) ↦ [t, x]` splits along `T Y_φ = ℝ T ⊕ V`:
`dq (b, v) = b T + d(ι_t) v`, where `ι_t : x ↦ [t, x]` is the inclusion of the fibre at
height `t`. -/
theorem mfderiv_uncurry_mk_apply (t : ℝ) (x : M) (b : ℝ) (v : TangentSpace I x) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)) =
      b • timeVectorField φ (mk φ t x) + mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v := by
  -- The differential of `q` read on pairs `(b, v)`, a linear map on `T_t ℝ × T_x M`.
  let L := (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)).comp
    (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)).symm.toContinuousLinearMap
  have hL (a : TangentSpace 𝓘(ℝ) t × TangentSpace I x) :
      L a = mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm a) := (rfl)
  have hsplit : ((b, v) : TangentSpace 𝓘(ℝ) t × TangentSpace I x) =
      b • ((1, 0) : TangentSpace 𝓘(ℝ) t × TangentSpace I x) + (0, v) := by
    refine Prod.ext ?_ (by simp)
    simp only [Prod.fst_add, Prod.smul_fst, add_zero]
    -- Tangent vectors of `ℝ` are real numbers, on which `b • 1` is `b * 1`.
    exact (mul_one b).symm
  rw [timeVectorField_mk, mfderiv_mk_apply φ (by simp), ← hL, ← hL, ← hL, hsplit, map_add,
    map_smul]
  -- `L` is a `let`-bound name for the composite, so `L a` is `dq` applied to the vector of
  -- `T_(t, x) (ℝ × M)` with components `a`, by definition.
  rfl

/-- The seam identity for the differential of the quotient map `q : (t, x) ↦ [t, x]`:
`dq_(t + k, x) (b, v) = dq_(t, φ^k x) (b, dφ^k_x v)`. -/
theorem mfderiv_uncurry_mk_add_intCast (t : ℝ) (k : ℤ) (x : M) (b : ℝ) (v : TangentSpace I x) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t + k, x)
        ((Manifold.tangentSpaceProdEquiv (t + k, x)).symm (b, v)) =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, (φ ^ k) x)
        ((Manifold.tangentSpaceProdEquiv (t, (φ ^ k) x)).symm (b, mfderiv I I (φ ^ k) x v)) := by
  rw [mfderiv_uncurry_mk_apply, mfderiv_uncurry_mk_apply, mfderiv_mk_add_intCast φ (by simp),
    mk_add_intCast]

/-! ### The linearized flow -/

/-- The suspension flow lifts to the translation `(t, x) ↦ (t + s, x)` of `ℝ × M`, whose
differential is the identity: `dΦ_s (dq_(t, x) (b, v)) = dq_(t + s, x) (b, v)`. -/
theorem mfderiv_flow_mfderiv_uncurry_mk (s t : ℝ) (x : M) (b : ℝ) (v : TangentSpace I x) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ s) (mk φ t x)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))) =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t + s, x)
        ((Manifold.tangentSpaceProdEquiv (t + s, x)).symm (b, v)) := by
  have hadd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (· + s) t :=
    (differentiableAt_id.add_const s).mdifferentiableAt
  -- The translation of `ℝ × M` has the identity as differential.
  have htr : mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (· + s) id) (t, x)
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)) =
        (Manifold.tangentSpaceProdEquiv (t + s, x)).symm (b, v) := by
    rw [Manifold.mfderiv_prodMap_apply hadd mdifferentiableAt_id, mfderiv_id, mfderiv_eq_fderiv,
      fderiv_add_const, fderiv_fun_id]
    -- The derivative of the identity of `ℝ`, read in the tangent lines of `ℝ`, is the identity.
    rfl
  rw [← mfderiv_comp_apply_of_eq (t, x) (y := mk φ t x)
    ((contMDiff_flow φ s _).mdifferentiableAt (by simp))
    ((contMDiff_uncurry_mk φ _).mdifferentiableAt (by simp)) rfl, flow_comp_uncurry_mk,
    mfderiv_comp_apply_of_eq (t, x) (y := (t + s, x))
      ((contMDiff_uncurry_mk φ _).mdifferentiableAt (by simp))
      (hadd.prodMap mdifferentiableAt_id) rfl, htr]

/-- The linearized suspension flow fixes the field `T`: `dΦ_s T = T`. -/
@[simp]
theorem mfderiv_flow_timeVectorField (s : ℝ) (y : SmoothMappingTorus φ) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ s) y (timeVectorField φ y) =
      timeVectorField φ (flow φ s y) := by
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ y
  rw [uncurry_apply_pair, flow_mk, timeVectorField_mk, timeVectorField_mk]
  exact mfderiv_flow_mfderiv_uncurry_mk φ s t x 1 0

/-- The linearized suspension flow moves fibre vectors along the fibres:
`dΦ_s (d(ι_t) v) = d(ι_(t + s)) v`, where `ι_t : x ↦ [t, x]`. -/
@[simp]
theorem mfderiv_flow_mfderiv_mk (s t : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ s) (mk φ t x)
        (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v) =
      mfderiv I (𝓘(ℝ).prod I) (mk φ (t + s)) x v := by
  rw [mfderiv_mk_apply φ (by simp), mfderiv_mk_apply φ (by simp)]
  exact mfderiv_flow_mfderiv_uncurry_mk φ s t x 0 v

/-- At an integer time `k`, the linearized suspension flow acts on the fibre at height `t` as the
differential of `φ^k`: `dΦ_k (d(ι_t) v) = d(ι_t) (dφ^k v)`. -/
theorem mfderiv_flow_intCast_mfderiv_mk (k : ℤ) (t : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ k) (mk φ t x)
        (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v) =
      mfderiv I (𝓘(ℝ).prod I) (mk φ t) ((φ ^ k) x) (mfderiv I I (φ ^ k) x v) := by
  rw [mfderiv_flow_mfderiv_mk, mfderiv_mk_add_intCast φ (by simp)]

/-- The linearized suspension flow preserves the differential of the projection to the circle:
`dp (dΦ_s w) = dp w`. -/
@[simp]
theorem mfderiv_proj_mfderiv_flow (s : ℝ) (y : SmoothMappingTorus φ)
    (w : TangentSpace (𝓘(ℝ).prod I) y) :
    mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (flow φ s y)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ s) y w) =
      mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y w := by
  rw [← mfderiv_comp_apply_of_eq y ((contMDiff_proj φ _).mdifferentiableAt (by simp))
    ((contMDiff_flow φ s y).mdifferentiableAt (by simp)) rfl, proj_comp_flow,
    mfderiv_comp_apply_of_eq y (y := proj φ y)
      ((mdifferentiable_add_right (I := 𝓘(ℝ)) (a := (s : UnitAddCircle))) _)
      ((contMDiff_proj φ y).mdifferentiableAt (by simp)) rfl, AddCircle.mfderiv_add_right]
  -- The translation of the circle has the identity of `ℝ` as differential.
  rfl

/-- The linearized suspension flow preserves the vertical tangent spaces `V = ker dp`. -/
theorem mfderiv_flow_mem_ker_mfderiv_proj_iff (s : ℝ) (y : SmoothMappingTorus φ)
    (w : TangentSpace (𝓘(ℝ).prod I) y) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ s) y w ∈
        (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (flow φ s y)).ker ↔
      w ∈ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker := by
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_proj_mfderiv_flow]
  -- The two zeros live in the tangent lines of the circle at different points, both `ℝ`.
  exact Iff.rfl

/-- At a periodic point `x` of `φ` of period `d`, the time-`d` map of the linearized suspension
flow acts on the fibre at height `t` through `[t, x]` as `dφ^d_x`:
`dΦ_d (d(ι_t) v) = d(ι_t) (dφ^d_x v)`, where `ι_t : x ↦ [t, x]`. -/
theorem mfderiv_flow_natCast_mfderiv_mk_of_isPeriodicPt (t : ℝ) {d : ℕ} {x : M}
    (hx : IsPeriodicPt φ d x) (v : TangentSpace I x) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ d) (mk φ t x)
        (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v) =
      mfderiv I (𝓘(ℝ).prod I) (mk φ t) x (mfderiv I I (⇑φ)^[d] x v) := by
  rw [mfderiv_flow_mfderiv_mk, mfderiv_mk_add_natCast φ (by simp), hx.eq]

/-- **The linearized return map of a closed orbit.** Let `x` be a periodic point of `φ` of
period `d`, so that the time-`d` map of the suspension flow fixes `[t, x]`. Its differential
there fixes no nonzero vertical vector exactly when `x` is a nondegenerate fixed point of `φ^d`:
the vertical block of the linearized return map of the closed orbit through `[t, x]` is `dφ^d_x`. -/
theorem isNondegenerateFixedPt_iterate_iff_mfderiv_flow (t : ℝ) {d : ℕ} {x : M}
    (hx : IsPeriodicPt φ d x) :
    IsNondegenerateFixedPt I (⇑φ)^[d] x ↔
      ∀ w ∈ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (mk φ t x)).ker,
        mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ d) (mk φ t x) w = w → w = 0 := by
  have hflow := mfderiv_flow_natCast_mfderiv_mk_of_isPeriodicPt φ t hx
  have hinj := injective_mfderiv_mk φ (n := ∞) (by simp) t x
  have hdiff : MDifferentiableAt I I (⇑φ)^[d] x := by
    rw [← Diffeomorph.coe_pow]
    exact (φ ^ d).mdifferentiable (by simp) x
  rw [isNondegenerateFixedPt_iff, ← range_mfderiv_mk]
  refine ⟨fun ⟨_, _, h⟩ w hw hfix ↦ ?_, fun h ↦ ⟨hx, hdiff, fun v hv ↦ hinj ?_⟩⟩
  · obtain ⟨v, rfl⟩ := hw
    rw [ContinuousLinearMap.coe_coe] at hfix ⊢
    rw [hflow] at hfix
    rw [h v (hinj hfix), map_zero]
  · refine (h _ ⟨v, rfl⟩ ?_).trans (map_zero _).symm
    rw [ContinuousLinearMap.coe_coe, hflow, hv]

/-! ### Invariant families of subspaces of the fibres -/

/-- The image of the subspace `P x` of `T_xM` under the differential of the fibre inclusion
`x ↦ [t, x]`, as a subspace of the model space `ℝ × E` of the mapping torus. -/
private noncomputable def fiberImage (P : ∀ x : M, Submodule ℝ (TangentSpace I x)) (t : ℝ) (x : M) :
    Submodule ℝ (ℝ × E) :=
  (P x).map (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x).toLinearMap

/-- For a family `P` with `Dφ(P x) = P (φ x)`, moving the height by an integer `k` moves the base
point by `φᵏ`. -/
private theorem fiberImage_add_intCast {P : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hP : ∀ x, (P x).map (mfderiv I I φ x).toLinearMap = P (φ x)) (k : ℤ) (t : ℝ) (x : M) :
    fiberImage φ P (t + k) x = fiberImage φ P t ((φ ^ k) x) := by
  -- One step of the seam identity.
  have hone (t : ℝ) (x : M) : fiberImage φ P (t + 1) x = fiberImage φ P t (φ x) := by
    rw [fiberImage, fiberImage, ← hP x]
    refine Eq.trans ?_ (Submodule.map_comp _ _ _)
    congr 1
    exact LinearMap.ext (mfderiv_mk_add_one φ (by simp) t x)
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Diffeomorph.mul_apply, ← ih, ← hone]
    push_cast
    rw [add_assoc]
  | pred k ih =>
    rw [zpow_sub_one, Diffeomorph.mul_apply, ← ih]
    have h := hone (t + (-(k : ℝ) - 1)) (φ⁻¹ x)
    rw [Diffeomorph.inv_apply, φ.apply_symm_apply] at h
    push_cast
    rw [← h]
    congr 1
    ring

/-- The family of subspaces of the tangent spaces of the mapping torus induced along the fibres by a
family `P` of subspaces of the tangent spaces of `M`: at `[t, x]` it is the image of `P x` under the
differential of `x ↦ [t, x]`, for a chosen representative `(t, x)`. For an invariant family the
choice does not matter (`fiberSubspace_mk`). -/
noncomputable def fiberSubspace (P : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (y : SmoothMappingTorus φ) : Submodule ℝ (TangentSpace (𝓘(ℝ).prod I) y) :=
  fiberImage φ P (uncurry_mk_surjective φ y).choose.1 (uncurry_mk_surjective φ y).choose.2

/-- At `[t, x]` the subspace induced by an invariant family `P` is the image of `P x` under the
differential of the fibre inclusion `x ↦ [t, x]`. -/
theorem fiberSubspace_mk {P : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hP : ∀ x, (P x).map (mfderiv I I φ x).toLinearMap = P (φ x)) (t : ℝ) (x : M) :
    fiberSubspace φ P (mk φ t x) =
      (P x).map (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x).toLinearMap := by
  obtain ⟨k, hk, hk'⟩ :=
    (mk_eq_mk_iff φ).1 (uncurry_mk_surjective φ (mk φ t x)).choose_spec
  rw [fiberSubspace, hk, hk', fiberImage_add_intCast φ hP, ← Diffeomorph.mul_apply, ← zpow_add,
    add_neg_cancel, zpow_zero, Diffeomorph.one_apply]
  -- `fiberImage φ P t x` is the right-hand side, read as a subspace of the model space `ℝ × E`.
  rfl

/-- The linearized suspension flow preserves the family of subspaces of the mapping torus induced
by an invariant family. -/
theorem map_mfderiv_flow_fiberSubspace {P : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hP : ∀ x, (P x).map (mfderiv I I φ x).toLinearMap = P (φ x)) (y : SmoothMappingTorus φ)
    (s : ℝ) :
    (fiberSubspace φ P y).map
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ s) y).toLinearMap =
      fiberSubspace φ P (flow φ s y) := by
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ y
  rw [uncurry_apply_pair, flow_mk, fiberSubspace_mk φ hP, fiberSubspace_mk φ hP,
    ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext (mfderiv_flow_mfderiv_mk φ s t x)

/-- Complementary invariant families `P`, `Q` of subspaces of the tangent spaces of `M` give, with
the line of `∂_t`, a splitting of the tangent spaces of the mapping torus into three subspaces. -/
theorem isCompl_fiberSubspace {P Q : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hP : ∀ x, (P x).map (mfderiv I I φ x).toLinearMap = P (φ x))
    (hQ : ∀ x, (Q x).map (mfderiv I I φ x).toLinearMap = Q (φ x))
    (hPQ : ∀ x, IsCompl (P x) (Q x)) (y : SmoothMappingTorus φ) :
    Disjoint (fiberSubspace φ P y) (ℝ ∙ timeVectorField φ y) ∧
      IsCompl (fiberSubspace φ P y ⊔ ℝ ∙ timeVectorField φ y) (fiberSubspace φ Q y) := by
  have hsplit := isCompl_span_timeVectorField_ker_mfderiv_proj φ y
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ y
  rw [uncurry_apply_pair] at hsplit ⊢
  have hsup : fiberSubspace φ P (mk φ t x) ⊔ fiberSubspace φ Q (mk φ t x) =
      (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (mk φ t x)).ker := by
    rw [fiberSubspace_mk φ hP, fiberSubspace_mk φ hQ, ← Submodule.map_sup, (hPQ x).sup_eq_top,
      Submodule.map_top, ← range_mfderiv_mk]
  have hdisj : Disjoint (fiberSubspace φ P (mk φ t x)) (fiberSubspace φ Q (mk φ t x)) := by
    rw [fiberSubspace_mk φ hP, fiberSubspace_mk φ hQ]
    exact Submodule.disjoint_map (injective_mfderiv_mk φ (by simp) t x) (hPQ x).disjoint
  rw [← hsup] at hsplit
  refine ⟨hsplit.symm.disjoint.mono_left le_sup_left, ?_, ?_⟩
  · refine (Disjoint.disjoint_sup_right_of_disjoint_sup_left hdisj.symm ?_).symm
    rw [sup_comm]
    exact hsplit.symm.disjoint
  · rw [codisjoint_iff, sup_right_comm]
    exact hsplit.symm.sup_eq_top

end SmoothMappingTorus

end TauCeti
