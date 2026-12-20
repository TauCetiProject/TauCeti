/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Manifold.Flow.Eulerian
import TauCeti.Geometry.Manifold.Instances.Icc.Curve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# The velocity field of a diffeotopy

Let `φ_t`, `t ∈ [0, 1]`, be a diffeotopy of a manifold `M`, with motion `(x, t) ↦ φ_t x` on the
cylinder `M × [0, 1]` (`TauCeti.Diffeotopy.cylinderMap`). Its **velocity field** at time `t` is the
time-dependent vector field

`X_t = (∂ₜ φ_t) ∘ φ_t⁻¹`

(`TauCeti.Diffeotopy.velocity`): at a point `x` it is the velocity of the trajectory through
`φ_t⁻¹ x`, so that `X_t (φ_t y) = ∂ₜ φ_t y` (`TauCeti.Diffeotopy.velocity_apply`). This is the
Eulerian description of the motion, in which the field is read at the current position; the
time derivative `∂ₜ φ_t x` at the initial position `x` is its Lagrangian description. For a family
`φ : ℝ → M ≃ M` extending the diffeotopy beyond `[0, 1]`, it is the Eulerian velocity field
`TauCeti.eulerianField` of the family wherever the trajectories are differentiable
(`TauCeti.Diffeotopy.velocity_eq_eulerianField`); it is defined from the diffeotopy alone, with
one-sided time derivatives at the time ends.

Along a trajectory whose time is reparametrized by a curve `β : ℝ → [0, 1]`, the chain rule reads
the velocity as `∂ₛ φ_{β s} x = β' s • X_{β s} (φ_{β s} x)`
(`TauCeti.Diffeotopy.curveVelocity_comp_eq_deriv_smul_velocity`), also where `β` meets an end of
`[0, 1]`. For the trajectory over real times clamped to `[0, 1]` this is the velocity field itself
at interior times (`TauCeti.Diffeotopy.curveVelocity_projIcc_eq_velocity`).

On spatial tangent vectors the motion acts by the differential of the time slice,
`dΦ_(x, t) (v, 0) = dφ_t v` (`TauCeti.Diffeotopy.mfderiv_cylinderMap_inl`). Differentiating
`φ_t ∘ φ_t⁻¹ = id` in time then expresses the velocity of the inverse diffeotopy through the
velocity field: the time derivative of `φ_t⁻¹ x` is carried by `dφ_t` to `-X_t x`
(`TauCeti.Diffeotopy.mfderiv_timeSlice_mfderiv_cylinderMap_symm`), that is

`∂ₜ (φ_t⁻¹ x) = -(dφ_t)⁻¹ (X_t x)`.

## Main definitions

* `TauCeti.Diffeotopy.velocity`: the velocity field `X_t = (∂ₜ φ_t) ∘ φ_t⁻¹` of a diffeotopy.

## Main results

* `TauCeti.Diffeotopy.velocity_apply`: `X_t (φ_t y) = ∂ₜ φ_t y`.
* `TauCeti.Diffeotopy.curveVelocity_comp_eq_deriv_smul_velocity`: the velocity of the
  reparametrized trajectory `s ↦ φ_{β s} x` is `β' s • X_{β s} (φ_{β s} x)`.
* `TauCeti.Diffeotopy.curveVelocity_projIcc_eq_velocity`: at interior times, the trajectory
  `u ↦ φ_u x` has velocity `X_u (φ_u x)`.
* `TauCeti.Diffeotopy.velocity_eq_eulerianField`: comparison with the Eulerian field of an
  extension of the diffeotopy to all times.
* `TauCeti.Diffeotopy.velocity_refl`: the constant diffeotopy has zero velocity.
* `TauCeti.Diffeotopy.velocity_eq_zero_of_forall_apply_eq`: the velocity field vanishes at the
  points the motion fixes.
* `TauCeti.Diffeotopy.apply_eq_self_of_velocity_eq_zero`: conversely, the motion fixes the points
  of an open set on which the velocity field vanishes.
* `TauCeti.Diffeotopy.mfderiv_timeSlice_mfderiv_cylinderMap_symm`: the velocity of the inverse
  diffeotopy, `dφ_t (∂ₜ (φ_t⁻¹ x)) = -X_t x`.
* `TauCeti.Diffeotopy.velocity_trans`: the product velocity identity `X_(ψ φ) = X_ψ + (ψ_t)_* X_φ`.
* `TauCeti.Diffeotopy.mfderiv_timeSlice_velocity_trans_symm`: the velocity of the corrected
  isotopy `ψ_t⁻¹ ∘ φ_t`, `dψ_t (X_(ψ⁻¹ φ)) = X_φ ∘ ψ_t - X_ψ ∘ ψ_t`.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 3.1 (the vector field `X_t` of an isotopy, with
  `∂ₜ ψ_t = X_t ∘ ψ_t`).
-/

public section

noncomputable section

open unitInterval
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

namespace Diffeotopy

variable (Φ : Diffeotopy J n M)

/-- The **velocity field** `X_t = (∂ₜ φ_t) ∘ φ_t⁻¹` of a diffeotopy at time `t`: at `x` it is the
time derivative of the motion `(y, t) ↦ φ_t y` at the point `(φ_t⁻¹ x, t)`, the velocity of the
trajectory currently passing through `x`. -/
def velocity (t : I) (x : M) : TangentSpace J x :=
  mfderiv (J.prod (𝓡∂ 1)) J Φ.cylinderMap (Φ.symm (t, x), t)
    ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))

/-- The velocity field unfolds to the time derivative of the motion at `(φ_t⁻¹ x, t)`. -/
theorem velocity_def (t : I) (x : M) :
    Φ.velocity t x = mfderiv (J.prod (𝓡∂ 1)) J Φ.cylinderMap (Φ.symm (t, x), t)
      ((0 : E), (1 : TangentSpace (𝓡∂ 1) t)) :=
  (rfl)

/-- **The velocity field along the motion.** At the point `φ_t y` reached from `y`, the velocity
field is the time derivative `∂ₜ φ_t y` of the trajectory of `y`. -/
theorem velocity_apply (t : I) (y : M) :
    Φ.velocity t (Φ (t, y)) = mfderiv (J.prod (𝓡∂ 1)) J Φ.cylinderMap (y, t)
      ((0 : E), (1 : TangentSpace (𝓡∂ 1) t)) := by
  rw [velocity_def, symm_apply_mk_apply]

/-- **The velocity of a reparametrized trajectory.** For a time reparametrization
`β : ℝ → [0, 1]` differentiable at `s`, the curve `r ↦ φ_{β r} x` has at `s` the velocity
`β' s • X_{β s} (φ_{β s} x)`, also where `β` meets an end of `[0, 1]`. -/
theorem curveVelocity_comp_eq_deriv_smul_velocity (hn : 1 ≤ n) (x : M) {β : ℝ → I} {s : ℝ}
    (hβ : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) β s) :
    Manifold.curveVelocity J (fun r ↦ Φ (β r, x)) s =
      deriv (fun r ↦ (β r : ℝ)) s • Φ.velocity (β s) (Φ (β s, x)) := by
  have hc : MDifferentiableAt 𝓘(ℝ) (J.prod (𝓡∂ 1)) (fun r ↦ (x, β r)) s :=
    mdifferentiableAt_const.prodMk hβ
  have hΨ : MDifferentiableAt (J.prod (𝓡∂ 1)) J Φ.cylinderMap (x, β s) :=
    Φ.contMDiff_cylinderMap.mdifferentiableAt (zero_lt_one.trans_le (by exact_mod_cast hn)).ne'
  -- The curve `r ↦ (x, β r)` has velocity `β' s • (0, ∂ₜ)`.
  have hd : mfderiv 𝓘(ℝ) (J.prod (𝓡∂ 1)) (fun r ↦ (x, β r)) s 1 =
      deriv (fun r ↦ (β r : ℝ)) s •
        (((0 : E), (1 : TangentSpace (𝓡∂ 1) (β s))) : TangentSpace (J.prod (𝓡∂ 1)) (x, β s)) := by
    rw [mfderiv_prodMk mdifferentiableAt_const hβ]
    exact Prod.ext ((congrArg (· 1)
      (mfderiv_const : mfderiv 𝓘(ℝ) J (fun _ : ℝ ↦ x) s = 0)).trans (smul_zero _).symm)
      (mfderiv_Icc_apply_one_eq_deriv_smul hβ)
  have hcomp : (fun r ↦ Φ (β r, x)) = Φ.cylinderMap ∘ fun r ↦ (x, β r) :=
    funext fun r ↦ (cylinderMap_apply Φ (x, β r)).symm
  rw [Manifold.curveVelocity_apply, velocity_apply, hcomp]
  -- The tangent spaces at `φ_{β s} x` and at the motion of `(x, β s)` are both `E`, so the chain
  -- rule is applied by `exact` rather than `rw`.
  exact (mfderiv_comp_apply s hΨ hc 1).trans ((congrArg _ hd).trans (map_smul _ _ _))

/-- **The velocity of a trajectory at interior times.** At a time `t ∈ (0, 1)`, the trajectory
`u ↦ φ_u x`, over real times clamped to `[0, 1]`, has the velocity `X_t (φ_t x)`. -/
theorem curveVelocity_projIcc_eq_velocity (hn : 1 ≤ n) (x : M) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Manifold.curveVelocity J (fun u ↦ Φ (Set.projIcc 0 1 zero_le_one u, x)) t =
      Φ.velocity (Set.projIcc 0 1 zero_le_one t) (Φ (Set.projIcc 0 1 zero_le_one t, x)) := by
  -- Near an interior time, the clamp `projIcc` is the identity, so its derivative is `1`.
  have h1 : deriv (fun u ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ)) t = 1 :=
    ((hasDerivAt_id t).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Ioo_mem_nhds ht.1 ht.2) fun u hu ↦
      congrArg Subtype.val (Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self hu)))).deriv
  rw [Φ.curveVelocity_comp_eq_deriv_smul_velocity hn x (mdifferentiableAt_projIcc ht), h1,
    one_smul]

/-- **The velocity field is the Eulerian field of an extension.** Let `φ : ℝ → M ≃ M` be a family
of bijections which agrees with the diffeotopy at the times of `[0, 1]`. Where the trajectory
`u ↦ φ_u (φ_t⁻¹ x)` is differentiable at `t`, the velocity field of the diffeotopy is the Eulerian
velocity field `TauCeti.eulerianField` of the family. -/
theorem velocity_eq_eulerianField (hn : 1 ≤ n) {φ : ℝ → M ≃ M}
    (hφ : ∀ (s : I) (y : M), φ s y = Φ (s, y)) {t : I} {x : M}
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun u ↦ φ u ((φ t).symm x)) t) :
    Φ.velocity t x = eulerianField J φ t x := by
  set y := (φ t).symm x
  have hy : Φ.symm (t, x) = y := by
    have hx : Φ (t, y) = x := by
      rw [← hφ]
      exact (φ t).apply_symm_apply x
    rw [← hx, symm_apply_mk_apply]
  -- Along the time direction, the motion is the trajectory `u ↦ φ_u y` restricted to `[0, 1]`.
  have htraj : (fun s : I ↦ Φ.cylinderMap (y, s)) = (fun u ↦ φ u y) ∘ Subtype.val :=
    funext fun s ↦ by rw [cylinderMap_apply, Function.comp_apply, hφ]
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : I → ℝ) t :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  rw [velocity_def, hy, eulerianField_def, Manifold.curveVelocity_apply]
  refine (mfderiv_prod_eq_add_apply (Φ.contMDiff_cylinderMap.mdifferentiableAt
    (zero_lt_one.trans_le (by exact_mod_cast hn)).ne')).trans ?_
  refine ((congrArg (· + _) (map_zero _)).trans (zero_add _)).trans ?_
  have hcomp := mfderiv_comp_apply (t : I) hd hval (1 : TangentSpace (𝓡∂ 1) t)
  exact (congrArg (fun f : I → M ↦ (mfderiv (𝓡∂ 1) J f t (1 : TangentSpace (𝓡∂ 1) t) : E))
    htraj).trans (hcomp.trans (congrArg _ (mfderiv_subtypeVal_Icc_one t)))

/-- The constant diffeotopy has zero velocity. -/
@[simp]
theorem velocity_refl (t : I) : (refl J n M).velocity t = 0 := by
  have hcyl : (refl J n M).cylinderMap = Prod.fst := funext fun p ↦ by simp
  funext x
  rw [velocity_def, hcyl, mfderiv_fst]
  -- The spatial component of `(0, ∂ₜ)` is `0`. The tangent space of the product is `E × ℝ¹` only
  -- up to unfolding `TangentSpace`, so `ContinuousLinearMap.coe_fst'` does not rewrite here and
  -- the projection is computed by `rfl`.
  rfl

/-- **The velocity field vanishes where nothing moves.** If the motion fixes a point `x` at every
time, then the velocity field vanishes at `x` at every time. -/
theorem velocity_eq_zero_of_forall_apply_eq (hn : 1 ≤ n) {x : M} (h : ∀ s, Φ (s, x) = x)
    (t : I) : Φ.velocity t x = 0 := by
  have htraj : (fun s : I ↦ Φ.cylinderMap (x, s)) = fun _ ↦ x :=
    funext fun s ↦ by rw [cylinderMap_apply, h]
  rw [velocity_def, Φ.symm_apply_eq_self_iff.2 (h t)]
  refine (mfderiv_prod_eq_add_apply (Φ.contMDiff_cylinderMap.mdifferentiableAt
    (zero_lt_one.trans_le (by exact_mod_cast hn)).ne')).trans ?_
  -- The spatial component of the tangent vector `(0, ∂ₜ)` is zero, so its summand vanishes by
  -- `map_zero`. As in `velocity_eq_eulerianField`, the product tangent space is a type synonym
  -- which `rw [map_zero]` cannot see through, so the summand is dropped by `congrArg`.
  refine ((congrArg (· + _) (map_zero _)).trans (zero_add _)).trans ?_
  -- Only the time derivative of the trajectory `s ↦ φ_s x` remains, and it is constant. The zero
  -- map applied to `∂ₜ` is `0` by definition; `zero_apply` does not apply, since the codomain
  -- `TangentSpace J (φ_t x)` is only a type synonym of `TangentSpace J x` after rewriting.
  rw [htraj, mfderiv_const]
  rfl

/-- **A diffeotopy fixes the open sets on which its velocity vanishes.** If the velocity field of
a diffeotopy vanishes at every time on an open set `U`, then the motion fixes every point of `U`
at every time. This is a converse of `TauCeti.Diffeotopy.velocity_eq_zero_of_forall_apply_eq`: for
instance, an isotopy generated by Hamiltonians which are constant on `U` fixes `U` pointwise. -/
theorem apply_eq_self_of_velocity_eq_zero [IsManifold J 1 M] (hn : 1 ≤ n)
    {U : Set M} (hU : IsOpen U) (hX : ∀ t, ∀ y ∈ U, Φ.velocity t y = 0) {x : M} (hx : x ∈ U)
    (t : I) : Φ (t, x) = x := by
  -- The trajectory of `x` over real times clamped to `[0, 1]`.
  set γ : ℝ → M := fun u ↦ Φ (Set.projIcc 0 1 zero_le_one u, x)
  have hγc : Continuous γ :=
    Φ.contMDiff.continuous.comp (continuous_projIcc.prodMk continuous_const)
  have hγ0 : γ 0 = x := by simp [γ]
  -- At an interior time at which it lies in `U`, the trajectory has velocity zero.
  have hγ (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hγu : γ u ∈ U) :
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) J γ (Set.Ioo 0 1) u 0 := by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) J γ u :=
      (Φ.contMDiff.mdifferentiableAt (zero_lt_one.trans_le (by exact_mod_cast hn)).ne').comp u
        ((mdifferentiableAt_projIcc hu).prodMk mdifferentiableAt_const)
    have hv : Manifold.curveVelocity J γ u = 0 :=
      (Φ.curveVelocity_projIcc_eq_velocity hn x hu).trans (hX _ _ hγu)
    have h := (Manifold.hasMFDerivAt_curveVelocity hd).hasMFDerivWithinAt (s := Set.Ioo 0 1)
    rwa [hv, ContinuousLinearMap.smulRight_zero] at h
  -- Shortly after time `0` the trajectory is still in `U`, and from then on it stays put.
  obtain ⟨t₀, ht₀, ht₀U⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (Ioo_mem_nhdsGT zero_lt_one)
    (nhdsWithin_le_nhds (hγc.continuousAt.preimage_mem_nhds (hU.mem_nhds (hγ0 ▸ hx)))))
  have hconst : Set.Ioo (0 : ℝ) 1 ⊆ {u | γ u = γ t₀} := fun u hu ↦
    isPreconnected_Ioo.apply_eq_of_hasMFDerivWithinAt_zero hU hγc.continuousOn hγ ht₀ ht₀U hu
  -- By continuity the trajectory is at `γ t₀` on all of `[0, 1]`, in particular at time `0`.
  have hclosed : Set.Icc (0 : ℝ) 1 ⊆ {u | γ u = γ t₀} := by
    rw [← closure_Ioo zero_ne_one]
    have : T1Space M := J.t1Space M
    exact closure_minimal hconst (isClosed_singleton.preimage hγc)
  have ht : Φ (t, x) = γ t := by simp [γ]
  rw [ht, hclosed t.property, ← hclosed (Set.left_mem_Icc.2 zero_le_one), hγ0]

/-- **The velocity of the inverse diffeotopy.** Differentiating `φ_t (φ_t⁻¹ x) = x` in time, the
differential of `φ_t` carries the time derivative `∂ₜ (φ_t⁻¹ x)` of the inverse diffeotopy to
minus the velocity field `X_t x`. -/
theorem mfderiv_timeSlice_mfderiv_cylinderMap_symm (hn : 1 ≤ n) (t : I) (x : M) :
    mfderiv J J (Φ.timeSlice t) (Φ.symm (t, x))
        (mfderiv (J.prod (𝓡∂ 1)) J Φ.symm.cylinderMap (x, t)
          ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))) =
      -Φ.velocity t x := by
  rw [velocity_def, ← Φ.symm.cylinderMap_apply (x, t)]
  set V : E := mfderiv (J.prod (𝓡∂ 1)) J Φ.symm.cylinderMap (x, t)
    ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))
  -- `dΦ (V, ∂ₜ) = 0` at `(φ_t⁻¹ x, t)`; split `(V, ∂ₜ)` into its spatial and time parts.
  have hd := Φ.mfderiv_cylinderMap_mfderiv_cylinderMap_symm hn (x, t)
    ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))
  have hsplit : ((V, (1 : TangentSpace (𝓡∂ 1) t)) : E × TangentSpace (𝓡∂ 1) t) =
      ((V, 0) : E × TangentSpace (𝓡∂ 1) t) + ((0 : E), (1 : TangentSpace (𝓡∂ 1) t)) := by
    simp
  have hsum := (map_add (mfderiv (J.prod (𝓡∂ 1)) J Φ.cylinderMap (Φ.symm.cylinderMap (x, t), t))
    ((V, 0) : E × TangentSpace (𝓡∂ 1) t) ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))).symm.trans
    ((congrArg _ hsplit.symm).trans hd)
  have hinl := Φ.mfderiv_cylinderMap_inl hn (Φ.symm.cylinderMap (x, t), t) V
  exact eq_neg_of_add_eq_zero_left ((congrArg (· + _) hinl).symm.trans hsum)

/-- **The product velocity identity.** The velocity field of the pointwise composite
`t ↦ ψ_t ∘ φ_t` of two diffeotopies (`TauCeti.Diffeotopy.trans`) is `X_ψ + (ψ_t)_* X_φ`: at the
point `ψ_t z`, it is the sum of `X_ψ (ψ_t z)` and of the image under `dψ_t` of `X_φ z`. -/
theorem velocity_trans (hn : 1 ≤ n) (Ψ : Diffeotopy J n M) (t : I) (z : M) :
    (Φ.trans Ψ).velocity t (Ψ.timeSlice t z) =
      Ψ.velocity t (Ψ.timeSlice t z) + mfderiv J J (Ψ.timeSlice t) z (Φ.velocity t z) := by
  have hn₀ : n ≠ 0 := (zero_lt_one.trans_le (by exact_mod_cast hn)).ne'
  obtain ⟨y, rfl⟩ : ∃ y, Φ (t, y) = z := ⟨Φ.symm (t, z), Φ.apply_mk_symm_apply t z⟩
  set V : E := mfderiv (J.prod (𝓡∂ 1)) J Φ.cylinderMap (y, t)
    ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))
  have hV : Φ.velocity t (Φ (t, y)) = V := Φ.velocity_apply t y
  -- The motion of `ψ_t ∘ φ_t` is the motion of `ψ` after `(x, t) ↦ (φ_t x, t)`, which sends `∂ₜ`
  -- to `(V, ∂ₜ)` with `V = ∂ₜ φ_t y`.
  have hc := mfderiv_comp_apply (I' := J.prod (𝓡∂ 1)) (y, t)
    (Ψ.contMDiff_cylinderMap.mdifferentiableAt hn₀)
    (Φ.contMDiff_cylinderMap_prodMk_snd.mdifferentiableAt hn₀)
    ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))
  rw [← cylinderMap_trans] at hc
  have hc' := hc.trans (congrArg (mfderiv (J.prod (𝓡∂ 1)) J Ψ.cylinderMap (Φ.cylinderMap (y, t), t))
    (Φ.mfderiv_cylinderMap_prodMk_snd hn (y, t) ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))))
  -- Split `(V, ∂ₜ)` into the time vector and the spatial vector `V`, on which `dψ` is `dψ_t`.
  have hsplit : ((V, (1 : TangentSpace (𝓡∂ 1) t)) :
      TangentSpace (J.prod (𝓡∂ 1)) (Φ.cylinderMap (y, t), t)) =
      ((0 : E), (1 : TangentSpace (𝓡∂ 1) t)) + (V, (0 : TangentSpace (𝓡∂ 1) t)) :=
    Prod.ext (zero_add V).symm (add_zero _).symm
  have hΨ := (congrArg (mfderiv (J.prod (𝓡∂ 1)) J Ψ.cylinderMap (Φ.cylinderMap (y, t), t))
    hsplit).trans (map_add _ _ _)
  have hinl := Ψ.mfderiv_cylinderMap_inl hn (Φ.cylinderMap (y, t), t) V
  have hvel := Ψ.velocity_apply t (Φ.cylinderMap (y, t))
  rw [Φ.cylinderMap_apply (y, t)] at hc' hΨ hinl hvel
  have hl := (Φ.trans Ψ).velocity_apply t y
  rw [trans_apply] at hl
  rw [timeSlice_apply, hV]
  -- The steps match up to the projections `(y, t).2 = t` and `(0, ∂ₜ).2 = ∂ₜ` of pairs, which
  -- `mfderiv_comp_apply` and `mfderiv_cylinderMap_prodMk_snd` leave unreduced.
  exact hl.trans (hc'.trans (hΨ.trans
    (congrArg₂ (· + ·) hvel.symm hinl)))

/-- **The velocity field of a corrected isotopy.** The differential `dψ_t` carries the velocity
field of the pointwise composite `t ↦ ψ_t⁻¹ ∘ φ_t` to the difference `X_φ - X_ψ` of the velocity
fields: `dψ_t (X_(ψ⁻¹ φ) x) = X_φ (ψ_t x) - X_ψ (ψ_t x)`. -/
theorem mfderiv_timeSlice_velocity_trans_symm (hn : 1 ≤ n) (Ψ : Diffeotopy J n M) (t : I)
    (x : M) : mfderiv J J (Ψ.timeSlice t) x ((Φ.trans Ψ.symm).velocity t x) =
      Φ.velocity t (Ψ.timeSlice t x) - Ψ.velocity t (Ψ.timeSlice t x) := by
  obtain ⟨w, rfl⟩ : ∃ w, Ψ.symm (t, w) = x := ⟨Ψ (t, x), Ψ.symm_apply_apply_mk t x⟩
  -- By the product velocity identity, the field at `ψ_t⁻¹ w` is `X_(ψ⁻¹) + (ψ_t⁻¹)_* X_φ`.
  have hvt := Φ.velocity_trans hn Ψ.symm t w
  rw [timeSlice_apply] at hvt
  -- `dψ_t` sends `X_(ψ⁻¹)` to `-X_ψ w` and undoes `d(ψ_t⁻¹)`.
  have ha := Ψ.mfderiv_timeSlice_mfderiv_cylinderMap_symm hn t w
  rw [← Ψ.symm.velocity_apply] at ha
  have hb : mfderiv J J (Ψ.timeSlice t) (Ψ.symm (t, w))
      (mfderiv J J (Ψ.symm.timeSlice t) w (Φ.velocity t w)) = Φ.velocity t w :=
    (congrArg (mfderiv J J (Ψ.timeSlice t) (Ψ.symm (t, w)))
      (Ψ.symm.mfderiv_cylinderMap_inl hn (w, t) (Φ.velocity t w)).symm).trans
      (Ψ.mfderiv_timeSlice_mfderiv_cylinderMap_symm_inl hn t w (Φ.velocity t w))
  have hpush : mfderiv J J (Ψ.timeSlice t) (Ψ.symm (t, w))
      ((Φ.trans Ψ.symm).velocity t (Ψ.symm (t, w))) = (Φ.velocity t w - Ψ.velocity t w : E) := by
    rw [hvt, map_add]
    exact (congrArg₂ (· + ·) ha hb).trans (neg_add_eq_sub _ _)
  have hy : Ψ.timeSlice t (Ψ.symm (t, w)) = w := by
    rw [timeSlice_apply]
    exact Ψ.apply_mk_symm_apply t w
  exact hpush.trans (congrArg (fun y : M ↦ (Φ.velocity t y - Ψ.velocity t y : E)) hy.symm)

end Diffeotopy

end TauCeti
