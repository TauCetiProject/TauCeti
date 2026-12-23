/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Tangent bundles of open subsets of a normed space

On a normed space, and on an open subset of it, all charts are restrictions of the identity, so
the tangent-bundle trivializations are the identity; the homothety `v ↦ t • v` of an open set
star-shaped about `0` has differential `t • id`, and the straight-line contraction
`(p, t) ↦ a + t • (p - a)` of an open set star-shaped about `a` is a smooth homotopy
`U × [0, 1] → U` from the constant map at `a` to the identity.

## Main results

* `TauCeti.Manifold.trivializationAt_opens_model_space_symmL`: the tangent-bundle
  trivializations of an open subset of a normed space are the identity, and
  `TauCeti.Manifold.contMDiffAt_section_opens_model_space_iff`: so a field of bilinear maps there
  is a `C^n` section exactly when it is `C^n` as a map into the bilinear maps on the normed space.
* `TauCeti.Manifold.trivializationAt_model_space_symmL` and
  `TauCeti.Manifold.contMDiff_section_model_space_iff`: the same for the model space of a model with
  corners, such as a normed space, a half-space or a quadrant.
* `StarConvex.opensHomothety`: the homothety `v ↦ t • v`, `t ∈ [0, 1]`, of an open set that is
  star-shaped about `0`, with differential `t • id` (`StarConvex.mfderiv_opensHomothety`).
* `StarConvex.opensContraction`: the straight-line contraction of an open set star-shaped about
  `a`, with its smoothness (`StarConvex.contMDiff_opensContraction`) and its derivative
  (`StarConvex.mfderiv_opensContraction_apply`, which sends the time vector to `p - a` by
  `StarConvex.mfderiv_opensContraction_apply_time`).
-/

public section

open Bundle Manifold Set TopologicalSpace
open scoped Bundle Manifold Topology ContDiff

noncomputable section

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {U : Opens E}

/-- Every tangent-bundle trivialization of an open subset of a normed space is defined over the
whole subset. -/
theorem mem_trivializationAt_opens_model_space_baseSet (x y : U) :
    y ∈ (trivializationAt E (TangentSpace 𝓘(𝕜, E) : U → Type _) x).baseSet := by
  simp only [TangentBundle.trivializationAt_baseSet, Opens.chartAt_opens_model_space_eq x y]
  exact mem_chart_source E y

/-- The tangent-bundle trivializations of an open subset of a normed space are the identity. -/
@[simp]
theorem trivializationAt_opens_model_space_symmL (x y : U) (u : E) :
    (trivializationAt E (TangentSpace 𝓘(𝕜, E) : U → Type _) x).symmL 𝕜 y u = u := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (by
    simpa using mem_trivializationAt_opens_model_space_baseSet (𝕜 := 𝕜) x y)]
  have hxy : achart E x = achart E y := Subtype.ext (Opens.chartAt_opens_model_space_eq x y)
  rw [hxy]
  exact (tangentBundleCore 𝓘(𝕜, E) U).coordChange_self _ _ (mem_achart_source E y) u

/-- On an open subset of a normed space, a field of bilinear maps on the tangent spaces is a
`C^n` section exactly when it is `C^n` as a map into the bilinear maps on the normed space. -/
theorem contMDiffAt_section_opens_model_space_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {n : ℕ∞ω}
    {b : ∀ x : U, TangentSpace 𝓘(𝕜, E) x →L[𝕜] TangentSpace 𝓘(𝕜, E) x →L[𝕜] F} {x₀ : U} :
    ContMDiffAt 𝓘(𝕜, E) (𝓘(𝕜, E).prod 𝓘(𝕜, E →L[𝕜] E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (E →L[𝕜] E →L[𝕜] F)
        (E := fun x : U ↦ TangentSpace 𝓘(𝕜, E) x →L[𝕜] TangentSpace 𝓘(𝕜, E) x →L[𝕜] F) x
        (b x)) x₀ ↔
      ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E →L[𝕜] E →L[𝕜] F) n
        (fun x : U ↦ show E →L[𝕜] E →L[𝕜] F from b x) x₀ := by
  rw [Bundle.contMDiffAt_section_iff]
  refine Filter.EventuallyEq.contMDiffAt_iff (Filter.Eventually.of_forall fun y ↦ ?_)
  have hy := mem_trivializationAt_opens_model_space_baseSet (𝕜 := 𝕜) x₀ y
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hy hy (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  rw [← Trivialization.symmL_apply (R := 𝕜) _ hy, trivializationAt_opens_model_space_symmL,
    ← Trivialization.symmL_apply (R := 𝕜) _ hy, trivializationAt_opens_model_space_symmL]
  -- Both sides are `b y v w`, read in `E` and in the tangent space `TangentSpace 𝓘(𝕜, E) y = E`.
  rfl

section ModelSpace

variable {H F : Type*} [TopologicalSpace H] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}

/-- The tangent-bundle trivializations of the model space `H` of a model with corners, in particular
of a normed space, are the identity. Not a simp lemma: on a normed space `simp` already rewrites its
left-hand side by `TangentBundle.symmL_model_space`. -/
theorem trivializationAt_model_space_symmL (x y : H) (u : E) :
    (trivializationAt E (TangentSpace I) x).symmL 𝕜 y u = u := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (by simp),
    tangentBundleCore_coordChange_model_space]
  -- `ContinuousLinearMap.id 𝕜 E u` is `u`, read in `E` and in `TangentSpace I y = E`.
  rfl

/-- On the model space of a model with corners, in particular on a normed space, a field of bilinear
maps on the tangent spaces is a `C^n` section at a point exactly when it is `C^n` there as a map
into the bilinear maps on `E`. -/
theorem contMDiffAt_section_model_space_iff
    {b : ∀ x : H, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F} {x₀ : H} :
    ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (E →L[𝕜] E →L[𝕜] F)
        (E := fun x : H ↦ TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F) x (b x)) x₀ ↔
      -- `show` reads `b x`, a bilinear map on `TangentSpace I x`, as one on `E`.
      ContMDiffAt I 𝓘(𝕜, E →L[𝕜] E →L[𝕜] F) n
        (fun x : H ↦ show E →L[𝕜] E →L[𝕜] F from b x) x₀ := by
  rw [Bundle.contMDiffAt_section_iff]
  refine Filter.EventuallyEq.contMDiffAt_iff (Filter.Eventually.of_forall fun y ↦ ?_)
  have hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simp
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hy hy (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  rw [← Trivialization.symmL_apply (R := 𝕜) _ hy, trivializationAt_model_space_symmL,
    ← Trivialization.symmL_apply (R := 𝕜) _ hy, trivializationAt_model_space_symmL]
  -- Both sides are `b y v w`, read in `E` and in the tangent space `TangentSpace I y = E`.
  rfl

/-- On the model space of a model with corners, in particular on a normed space, a field of bilinear
maps on the tangent spaces is a `C^n` section exactly when it is `C^n` as a map into the bilinear
maps on `E`. -/
theorem contMDiff_section_model_space_iff
    {b : ∀ x : H, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F} :
    ContMDiff I (I.prod 𝓘(𝕜, E →L[𝕜] E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (E →L[𝕜] E →L[𝕜] F)
        (E := fun x : H ↦ TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F) x (b x)) ↔
      ContMDiff I 𝓘(𝕜, E →L[𝕜] E →L[𝕜] F) n
        (fun x : H ↦ show E →L[𝕜] E →L[𝕜] F from b x) :=
  forall_congr' fun _ ↦ contMDiffAt_section_model_space_iff

end ModelSpace

end TauCeti.Manifold

/-! ### Homotheties of star-shaped open sets -/

namespace StarConvex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Opens V}
  (hU : StarConvex ℝ 0 (U : Set V))

/-- The homothety `v ↦ t • v` with centre `0` and ratio `t ∈ [0, 1]`, as a self-map of an open set
that is star-shaped about `0`. -/
def opensHomothety (t : Icc (0 : ℝ) 1) (v : U) : U :=
  ⟨(t : ℝ) • (v : V), starConvex_zero_iff.1 hU v.property t.property.1 t.property.2⟩

@[simp]
theorem coe_opensHomothety (t : Icc (0 : ℝ) 1) (v : U) :
    (hU.opensHomothety t v : V) = (t : ℝ) • (v : V) :=
  (rfl)

/-- The homothety of ratio `0` is the constant map to the origin. -/
@[simp]
theorem opensHomothety_zero (v : U) :
    hU.opensHomothety 0 v = ⟨0, hU.mem (Set.nonempty_of_mem v.property)⟩ :=
  Subtype.ext ((hU.coe_opensHomothety 0 v).trans (_root_.zero_smul ℝ (v : V)))

/-- The homothety of ratio `1` is the identity. -/
@[simp]
theorem opensHomothety_one : hU.opensHomothety 1 = id :=
  funext fun v ↦ Subtype.ext ((hU.coe_opensHomothety 1 v).trans (one_smul ℝ (v : V)))

theorem contMDiff_opensHomothety {n : ℕ∞ω} (t : Icc (0 : ℝ) 1) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) n (hU.opensHomothety t) := by
  refine (TauCeti.ContMDiff.subtypeVal_comp_iff U (hU.opensHomothety t)).1 ?_
  have h : (Subtype.val ∘ hU.opensHomothety t) = fun v : U ↦ (t : ℝ) • (v : V) :=
    funext (hU.coe_opensHomothety t)
  rw [h]
  exact (contDiff_const_smul (t : ℝ)).contMDiff.comp contMDiff_subtypeVal

/-- The differential of the homothety of ratio `t` is multiplication by `t`. -/
@[simp]
theorem mfderiv_opensHomothety (t : Icc (0 : ℝ) 1) (v : U) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (hU.opensHomothety t) v = (t : ℝ) • ContinuousLinearMap.id ℝ V := by
  ext u
  rw [TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq
    (A := ⇑((t : ℝ) • ContinuousLinearMap.id ℝ V)) (funext fun w ↦ hU.coe_opensHomothety t w) u,
    ContinuousLinearMap.mfderiv_eq]
  -- Both sides apply `t • id` to `u`, read in `V` and in the tangent space `TangentSpace _ v = V`.
  rfl

/-- A homothety of nonzero ratio has invertible differential. -/
theorem isInvertible_mfderiv_opensHomothety (t : Icc (0 : ℝ) 1) (ht : (t : ℝ) ≠ 0) (v : U) :
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (hU.opensHomothety t) v).IsInvertible := by
  have h : ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 (t : ℝ) ht) : V ≃L[ℝ] V) :
      V →L[ℝ] V) = (t : ℝ) • ContinuousLinearMap.id ℝ V :=
    ContinuousLinearMap.ext fun u ↦ by
      simp [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def]
  rw [hU.mfderiv_opensHomothety t v, ← h]
  exact ContinuousLinearMap.isInvertible_equiv

end StarConvex

/-! ### Straight-line contractions of star-shaped open sets -/

namespace StarConvex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Opens V} {a : V}
  (hU : StarConvex ℝ a (U : Set V))

/-- The **straight-line contraction** `(p, t) ↦ a + t • (p - a)` of an open set `U` star-shaped
about `a`, a homotopy `U × [0, 1] → U` from the constant map at `a` to the identity. -/
def opensContraction (q : U × Icc (0 : ℝ) 1) : U :=
  ⟨a + (q.2 : ℝ) • ((q.1 : V) - a),
    hU.add_smul_sub_mem q.1.property q.2.property.1 q.2.property.2⟩

/-- The straight-line contraction, read in `V`. -/
@[simp]
theorem coe_opensContraction (q : U × Icc (0 : ℝ) 1) :
    (hU.opensContraction q : V) = a + (q.2 : ℝ) • ((q.1 : V) - a) :=
  (rfl)

/-- The straight-line contraction, read in `V`, is the affine path from `a` to `p` at time `t`,
in the convention of `AffineMap.lineMap`. -/
theorem coe_opensContraction_eq_lineMap (q : U × Icc (0 : ℝ) 1) :
    (hU.opensContraction q : V) = AffineMap.lineMap a (q.1 : V) (q.2 : ℝ) := by
  rw [coe_opensContraction, AffineMap.lineMap_apply_module', add_comm]

/-- At time `1` the straight-line contraction is the identity. -/
@[simp]
theorem opensContraction_one (p : U) : hU.opensContraction (p, 1) = p :=
  Subtype.ext (by simp)

/-- At time `0` the straight-line contraction is the constant map at the centre. -/
theorem opensContraction_zero (ha : a ∈ U) (p : U) : hU.opensContraction (p, 0) = ⟨a, ha⟩ :=
  Subtype.ext (by simp)

/-- The straight-line contraction fixes the centre at all times. -/
@[simp]
theorem opensContraction_center (ha : a ∈ U) (t : Icc (0 : ℝ) 1) :
    hU.opensContraction (⟨a, ha⟩, t) = ⟨a, ha⟩ :=
  Subtype.ext (by simp)

/-- The straight-line contraction is smooth, including at the two ends of the time interval. -/
theorem contMDiff_opensContraction {n : WithTop ℕ∞} :
    ContMDiff (𝓘(ℝ, V).prod (𝓡∂ 1)) 𝓘(ℝ, V) n hU.opensContraction := by
  refine (TauCeti.ContMDiff.subtypeVal_comp_iff U _).1 ?_
  have h : (Subtype.val ∘ hU.opensContraction) =
      fun q : U × Icc (0 : ℝ) 1 ↦ a + (q.2 : ℝ) • ((q.1 : V) - a) :=
    funext (hU.coe_opensContraction)
  rw [h]
  exact contMDiff_const.add (((contMDiff_subtypeVal_Icc).comp contMDiff_snd).smul
    ((contMDiff_subtypeVal.comp contMDiff_fst).sub contMDiff_const))

/-- **The derivative of the straight-line contraction.** At `(p, t)` it sends a tangent vector
`(u, w)` of `U × [0, 1]` to `t • u + s • (p - a)`, where `s` is the real number that the
derivative of the inclusion `[0, 1] → ℝ` assigns to `w`. -/
theorem mfderiv_opensContraction_apply (q : U × Icc (0 : ℝ) 1)
    (v : TangentSpace (𝓘(ℝ, V).prod (𝓡∂ 1)) q) :
    mfderiv (𝓘(ℝ, V).prod (𝓡∂ 1)) 𝓘(ℝ, V) hU.opensContraction q v =
      (q.2 : ℝ) • v.1 + TauCeti.subtypeValIccTangentEquiv q.2 v.2 • ((q.1 : V) - a) := by
  obtain ⟨p, t⟩ := q
  have hH := (hU.contMDiff_opensContraction (n := 1)).mdifferentiableAt one_ne_zero (x := (p, t))
  rw [mfderiv_prod_eq_add_comp hH]
  -- The space slice is the restriction of the affine map `x ↦ a + t • (x - a)`.
  have hspace (u : V) : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun z : U ↦ hU.opensContraction (z, t)) p u =
      (t : ℝ) • u := by
    rw [TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq
      (A := fun x : V ↦ a + (t : ℝ) • (x - a)) (funext fun z ↦ hU.coe_opensContraction (z, t)) u,
      mfderiv_eq_fderiv]
    have hd : HasFDerivAt (fun x : V ↦ a + (t : ℝ) • (x - a)) ((t : ℝ) • ContinuousLinearMap.id ℝ V)
        (p : V) :=
      (((hasFDerivAt_id (p : V)).sub_const a).const_smul (t : ℝ)).const_add a
    rw [hd.fderiv]
    -- `mfderiv_eq_fderiv` wraps `fderiv` in the identifications `NormedSpace.fromTangentSpace`
    -- of the tangent spaces with `V`, so both sides apply `t • id` to `u` read in `V` and in
    -- `TangentSpace 𝓘(ℝ, V) p = V`; the `_apply` lemmas cannot cross this identification.
    rfl
  -- The time slice is the restriction to `[0, 1]` of the affine path `s ↦ a + s • (p - a)`.
  have htime (w : TangentSpace (𝓡∂ 1) t) :
      mfderiv (𝓡∂ 1) 𝓘(ℝ, V) (fun s : Icc (0 : ℝ) 1 ↦ hU.opensContraction (p, s)) t w =
        TauCeti.subtypeValIccTangentEquiv t w • ((p : V) - a) := by
    rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply]
    have hd : HasFDerivWithinAt (fun s : ℝ ↦ a + s • ((p : V) - a))
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((p : V) - a)) (Icc 0 1) (t : ℝ) :=
      ((hasDerivAt_id (t : ℝ)).smul_const ((p : V) - a) |>.const_add a |>.hasFDerivAt
        |>.hasFDerivWithinAt).congr_fderiv (by ext; simp)
    exact hd.mfderiv_comp_subtypeVal_Icc_apply w
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  -- The two projections act on `v` through the identification of the tangent space of the
  -- product with `V × EuclideanSpace ℝ (Fin 1)`.
  exact congrArg₂ (· + ·) (hspace v.1) (htime v.2)

/-- The derivative of the straight-line contraction sends the unit time vector `∂ₜ = (0, 1)` to
`p - a`, at every time, including both ends. -/
theorem mfderiv_opensContraction_apply_time (q : U × Icc (0 : ℝ) 1) :
    mfderiv (𝓘(ℝ, V).prod (𝓡∂ 1)) 𝓘(ℝ, V) hU.opensContraction q
      ((0 : V), (1 : TangentSpace (𝓡∂ 1) q.2)) = (q.1 : V) - a := by
  refine (hU.mfderiv_opensContraction_apply q _).trans ?_
  rw [smul_zero, zero_add, TauCeti.subtypeValIccTangentEquiv_apply, PiLp.proj_apply,
    TauCeti.one_tangentSpace_Icc_apply]
  -- The unit vector `1` has the chart sign as its coordinate, so its image is `sign * sign = 1`;
  -- what is left is `q.1 - a = q.1 - a` between `V` and the tangent space of `U`, equal by
  -- definition of `TangentSpace`.
  split_ifs <;> norm_num <;> rfl

end StarConvex
