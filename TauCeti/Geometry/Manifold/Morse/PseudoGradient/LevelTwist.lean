/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import TauCeti.Geometry.Manifold.Flow.Ordered
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Diffeomorph
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Flow.SpanningFamily
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.RegularValue.Partial
import TauCeti.Geometry.Manifold.VectorField.Regularity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Twisting a manifold along a regular level

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold `M`, and suppose that
`df(X) = -1` near the level `f⁻¹(c)`. Then the flow `φ` of `X` identifies a neighbourhood of the
level with the product of the level and an interval, `x ↦ (φ_(f x - c) x, f x)`. This file extends
isotopies of the level to diffeomorphisms of `M` that preserve `f`, and that preserve `X` near the
level.

The isotopies are the ordered flows `ψ_t` (`TauCeti.orderedFlowOf`) of finitely many vector fields
`V` on `M` tangent to the levels of `f`. For a bump function `ρ` centred at `c`, the **level twist**
(`TauCeti.IsAdaptedPseudoGradient.levelTwist`) is

`θ_t x = φ_(c - f x) (ψ_(ρ (f x) • t) (φ_(f x - c) x))`:

move `x` to the level along `X`, apply the isotopy there, stopped by `ρ`, and move back. No choice
is needed far from the level, where `ρ (f x) = 0` and the two flows cancel. If `df(X) = -1` on the
support of `ρ`, then `f ∘ θ_t = f`, and `θ_t` is a diffeomorphism, whose inverse is the level twist
for the inverse isotopy (`TauCeti.IsAdaptedPseudoGradient.levelTwistDiffeomorph`). Where `ρ = 1` it
commutes with the flow of `X`, so `θ_t^* X = X` there
(`TauCeti.IsAdaptedPseudoGradient.mpullback_levelTwistDiffeomorph_of_mem_ball`).

Fields tangent to the levels are easy to find: for every field `Y`, the combination
`df(Y) • X - df(X) • Y` is one. Starting with fields `Y` that span the tangent spaces of `M`, these
combinations and `X` span them at the points of the level. So the maps `φ_q ∘ θ_t`, for `(q, t)`
near zero, move every point near the level in all directions
(`TauCeti.IsAdaptedPseudoGradient.exists_eventually_forall_surjective_mfderiv_flow_levelTwist`),
which is the hypothesis of parametric transversality arguments.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `levelTwist`: the level twist, as a map.
* `levelTwistDiffeomorph`: the level twist, as a diffeomorphism.

## Main results

* `levelTwist_zero`, `levelTwistDiffeomorph_zero`: the level twist for the times zero is the
  identity.
* `levelTwistDiffeomorph_symm_apply`: its inverse is the level twist of the fields in the reverse
  order for the negated times.
* `apply_levelTwist`: the level twist preserves `f`.
* `contMDiff_levelTwist_uncurry`: it is jointly smooth in the point and the times.
* `levelTwist_flow`: near the level it commutes with the flow of `X`.
* `mpullback_levelTwistDiffeomorph_of_mem_ball`: so it preserves `X` there.
* `mpullback_levelTwistDiffeomorph_of_notMem_closedBall`: away from the level it preserves every
  field.
* `exists_eventually_forall_surjective_mfderiv_flow_levelTwist`: level twists and the flow of `X`
  move the points near the level in all directions.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  the proof of Theorem 2.2.5.
* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, Lemma 4.6
  (extending an isotopy of a level along a gradient-like field).
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {c : ℝ}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

variable {k : ℕ}

/-- The **level twist** of `M` along the level `f⁻¹(c)`: move `x` to the level along the flow of the
pseudo-gradient `X`, apply there the ordered flow of the fields `V` for the times `ρ (f x) • t`,
where `ρ` is a bump function centred at `c`, and move back. -/
def levelTwist (ρ : ContDiffBump c) (V : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (t : Fin k → ℝ) (x : M) : M :=
  hX.flow (c - f x) (orderedFlowOf V (ρ (f x) • t) (hX.flow (f x - c) x))

variable (ρ : ContDiffBump c) {V : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x} {x : M}
  {t : Fin k → ℝ}

/-- The unfolding of `TauCeti.IsAdaptedPseudoGradient.levelTwist`. -/
theorem levelTwist_apply : hX.levelTwist ρ V t x =
    hX.flow (c - f x) (orderedFlowOf V (ρ (f x) • t) (hX.flow (f x - c) x)) :=
  (rfl)

/-- The level twist for the times zero is the identity. -/
@[simp]
theorem levelTwist_zero : hX.levelTwist ρ V 0 x = x := by
  have h1 := congrFun (orderedFlowOf_zero V) (hX.flow (f x - c) x)
  rw [levelTwist_apply, smul_zero, show (0 : Fin k → ℝ) = fun _ ↦ 0 from rfl, h1, id_eq,
    ← Flow.map_add]
  simp

/-- The level twist fixes the points whose value is outside the support of the bump function. -/
theorem levelTwist_of_notMem_ball (hx : f x ∉ ball c ρ.rOut) : hX.levelTwist ρ V t x = x := by
  have h0 : ρ (f x) • t = ρ (f x) • 0 := by
    rw [ρ.zero_of_le_dist (not_lt.1 hx), zero_smul, zero_smul]
  rw [levelTwist_apply, h0, ← levelTwist_apply, levelTwist_zero]

section Preserving

variable (hunit : ∀ x, f x ∈ ball c ρ.rOut → mvfderiv 𝓘(ℝ, E) f x (X x) = -1)
  (hV : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
    (fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M)))

include hV in
/-- The level twist is jointly smooth in the point and the times. -/
theorem contMDiff_levelTwist_uncurry (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, E) ∞
      fun p : M × (Fin k → ℝ) ↦ hX.levelTwist ρ V p.2 p.1 := by
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))
  have hf' : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ) ∞
      fun p : M × (Fin k → ℝ) ↦ f p.1 := hf.comp contMDiff_fst
  have hz : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, E) ∞
      fun p : M × (Fin k → ℝ) ↦ hX.flow (f p.1 - c) p.1 :=
    hX.contMDiff_flow_uncurry.comp ((hf'.sub contMDiff_const).prodMk contMDiff_fst)
  have ht : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin k → ℝ) ∞
      fun p : M × (Fin k → ℝ) ↦ ρ (f p.1) • p.2 :=
    (ρ.contDiff.contMDiff.comp hf').smul contMDiff_snd
  exact hX.contMDiff_flow_uncurry.comp ((contMDiff_const.sub hf').prodMk
    ((contMDiff_orderedFlowOf_uncurry (n := ⊤) le_top hV hc).comp (ht.prodMk hz)))

include hV in
/-- The level twist for the times `s 1, …, s k` followed by the flow of `X` for the time `s 0` is
jointly smooth in the point and the times. -/
theorem contMDiff_flow_levelTwist_uncurry (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Fin (k + 1) → ℝ)) 𝓘(ℝ, E) ∞ fun p : M × (Fin (k + 1) → ℝ) ↦
      hX.flow (p.2 0) (hX.levelTwist ρ V (fun i ↦ p.2 i.succ) p.1) :=
  hX.contMDiff_flow_uncurry.comp
    (((contDiff_apply ℝ (fun _ ↦ ℝ) 0).contMDiff.comp contMDiff_snd).prodMk
      ((hX.contMDiff_levelTwist_uncurry ρ hV hf).comp (contMDiff_fst.prodMk
        ((contDiff_pi.2 fun i : Fin k ↦ contDiff_apply ℝ (fun _ ↦ ℝ) i.succ).contMDiff.comp
          contMDiff_snd))))

include hunit in
/-- The flow carries a point near the level `f⁻¹(c)` to the level. -/
private theorem apply_flow_sub (hx : f x ∈ ball c ρ.rOut) : f (hX.flow (f x - c) x) = c := by
  have := (convex_ball c ρ.rOut).ordConnected
  rw [hX.apply_flow_eq_sub isOpen_ball hunit hx (by simpa using ρ.rOut_pos), sub_sub_cancel]

variable (hVf : ∀ i x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x (V i x) = 0)

include hunit hV hVf in
/-- The level twist preserves `f`. -/
theorem apply_levelTwist (t : Fin k → ℝ) (x : M) : f (hX.levelTwist ρ V t x) = f x := by
  by_cases hx : f x ∈ ball c ρ.rOut
  swap
  · rw [hX.levelTwist_of_notMem_ball ρ hx]
  have := (convex_ball c ρ.rOut).ordConnected
  -- The ordered flow keeps the level `c`, from which the flow of `X` returns to the level of `x`.
  have hz : f (orderedFlowOf V (ρ (f x) • t) (hX.flow (f x - c) x)) = c := by
    rw [apply_orderedFlowOf_of_mfderiv_apply_eq_zero (fun i ↦ (hV i).of_le (by simp))
      (fun i ↦ isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))) hX.mdifferentiable
      hVf, hX.apply_flow_sub ρ hunit hx]
  rw [levelTwist_apply, hX.apply_flow_eq_sub isOpen_ball hunit, hz, sub_sub_cancel]
  · rw [hz]
    exact mem_ball_self ρ.rOut_pos
  · rwa [hz, sub_sub_cancel]

include hunit hV hVf in
/-- The level twist of the fields in the reverse order for the negated times undoes the level
twist. -/
theorem levelTwist_rev_neg_levelTwist (t : Fin k → ℝ) (x : M) :
    hX.levelTwist ρ (fun i ↦ V i.rev) (fun i ↦ -t i.rev) (hX.levelTwist ρ V t x) = x := by
  have hfx := hX.apply_levelTwist ρ hunit hV hVf t x
  rw [levelTwist_apply, hfx]
  have h (z : M) : hX.flow (f x - c) (hX.flow (c - f x) z) = z := by
    rw [← Flow.map_add]
    simp
  rw [levelTwist_apply, h]
  have hr := orderedFlowOf_rev_neg_orderedFlowOf (fun i ↦ (hV i).of_le (by simp))
    (fun i ↦ isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))) (ρ (f x) • t)
    (hX.flow (f x - c) x)
  rw [show (ρ (f x) • fun i : Fin k ↦ -t i.rev) = fun i ↦ -(ρ (f x) • t) i.rev by
    ext i; simp, hr, ← Flow.map_add]
  simp

/-- **The level twist as a diffeomorphism.** Let `df(X) = -1` at the points whose value lies in the
support of the bump function, and let the smooth fields `V` be tangent to the levels of `f`. Then
the level twist is a diffeomorphism of `M`; its inverse is the level twist of the fields in the
reverse order for the negated times. -/
def levelTwistDiffeomorph (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (t : Fin k → ℝ) :
    M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M where
  toFun := hX.levelTwist ρ V t
  invFun := hX.levelTwist ρ (fun i ↦ V i.rev) fun i ↦ -t i.rev
  left_inv := hX.levelTwist_rev_neg_levelTwist ρ hunit hV hVf t
  right_inv x := by
    simpa using hX.levelTwist_rev_neg_levelTwist ρ hunit (fun i ↦ hV i.rev) (fun i ↦ hVf i.rev)
      (fun i ↦ -t i.rev) x
  contMDiff_toFun :=
    (hX.contMDiff_levelTwist_uncurry ρ hV hf).comp (contMDiff_id.prodMk contMDiff_const)
  contMDiff_invFun := (hX.contMDiff_levelTwist_uncurry ρ (fun i ↦ hV i.rev) hf).comp
    (contMDiff_id.prodMk contMDiff_const)

variable (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)

/-- The diffeomorphism `levelTwistDiffeomorph` is the level twist. -/
@[simp]
theorem levelTwistDiffeomorph_apply (t : Fin k → ℝ) (x : M) :
    hX.levelTwistDiffeomorph ρ hunit hV hVf hf t x = hX.levelTwist ρ V t x :=
  (rfl)

/-- The inverse of the diffeomorphism `levelTwistDiffeomorph` is the level twist of the fields in
the reverse order for the negated times. -/
@[simp]
theorem levelTwistDiffeomorph_symm_apply (t : Fin k → ℝ) (x : M) :
    (hX.levelTwistDiffeomorph ρ hunit hV hVf hf t).symm x =
      hX.levelTwist ρ (fun i ↦ V i.rev) (fun i ↦ -t i.rev) x :=
  (rfl)

/-- The level twist for the times zero is the identity diffeomorphism. -/
@[simp]
theorem levelTwistDiffeomorph_zero :
    hX.levelTwistDiffeomorph ρ hunit hV hVf hf 0 = Diffeomorph.refl 𝓘(ℝ, E) M ∞ :=
  Diffeomorph.ext fun _ ↦ hX.levelTwist_zero ρ

/-- The level twist preserves `f`, as an identity of functions. -/
theorem comp_levelTwistDiffeomorph (t : Fin k → ℝ) :
    f ∘ hX.levelTwistDiffeomorph ρ hunit hV hVf hf t = f :=
  funext fun x ↦ hX.apply_levelTwist ρ hunit hV hVf t x

include hunit in
/-- Near the level `f⁻¹(c)` the level twist commutes with the flow of `X`. -/
theorem levelTwist_flow {s : ℝ} (hx : f x ∈ closedBall c ρ.rIn)
    (hs : f x - s ∈ closedBall c ρ.rIn) :
    hX.levelTwist ρ V t (hX.flow s x) = hX.flow s (hX.levelTwist ρ V t x) := by
  have := (convex_ball c ρ.rOut).ordConnected
  have hfs : f (hX.flow s x) = f x - s := hX.apply_flow_eq_sub isOpen_ball hunit
    (closedBall_subset_ball ρ.rIn_lt_rOut hx) (closedBall_subset_ball ρ.rIn_lt_rOut hs)
  rw [levelTwist_apply, levelTwist_apply, hfs, ρ.one_of_mem_closedBall hx,
    ρ.one_of_mem_closedBall hs, ← Flow.map_add, ← Flow.map_add]
  congr 1
  · ring
  · congr 2
    ring

/-- **Near the level the level twist preserves the pseudo-gradient.** -/
theorem mpullback_levelTwistDiffeomorph_of_mem_ball (hx : f x ∈ ball c ρ.rIn) :
    VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.levelTwistDiffeomorph ρ hunit hV hVf hf t) X x =
      X x := by
  set θ := hX.levelTwistDiffeomorph ρ hunit hV hVf hf t
  refine (θ.isInvertible_mfderiv (by simp)).injective ?_
  rw [θ.mfderiv_apply_mpullback (by simp)]
  -- Both sides are the velocity at time `0` of the curve `s ↦ θ (φ_s x) = φ_s (θ x)`.
  have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) (θ ∘ fun s ↦ hX.flow s x) 0
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ (hX.flow 0 x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (hX.flow 0 x)))) :=
    (θ.mdifferentiable (by simp) _).hasMFDerivAt.comp 0 (hX.isMIntegralCurve_flow x 0)
  have hev : (fun s ↦ hX.flow s (θ x)) =ᶠ[𝓝 0] θ ∘ fun s ↦ hX.flow s x := by
    have : ∀ᶠ s in 𝓝 (0 : ℝ), f x - s ∈ ball c ρ.rIn :=
      (continuous_const.sub continuous_id).continuousAt.eventually_mem
        (isOpen_ball.mem_nhds (by simpa using hx))
    filter_upwards [this] with s hs
    exact (hX.levelTwist_flow ρ hunit (ball_subset_closedBall hx)
      (ball_subset_closedBall hs)).symm
  have h2 := hasMFDerivAt_unique (h1.congr_of_eventuallyEq_abuse hev)
    (hX.isMIntegralCurve_flow (θ x) 0)
  -- The tangent spaces are all the model space `E`.
  have h3 : @Eq E ((1 : ℝ) • mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ (hX.flow 0 x) (X (hX.flow 0 x)))
      ((1 : ℝ) • X (hX.flow 0 (θ x))) :=
    (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ (hX.flow 0 x)) (1 : ℝ) (X (hX.flow 0 x))).symm.trans
      congr($h2 (1 : ℝ))
  rw [Flow.map_zero_apply, Flow.map_zero_apply, one_smul, one_smul] at h3
  exact h3.symm

/-- Away from the support of the bump function the level twist does not change any field. -/
theorem mpullback_levelTwistDiffeomorph_of_notMem_closedBall (hx : f x ∉ closedBall c ρ.rOut)
    (Y : (x : M) → TangentSpace 𝓘(ℝ, E) x) :
    VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.levelTwistDiffeomorph ρ hunit hV hVf hf t) Y x =
      Y x := by
  set θ := hX.levelTwistDiffeomorph ρ hunit hV hVf hf t
  have hev : θ =ᶠ[𝓝 x] id := by
    filter_upwards [hf.continuous.continuousAt.eventually_mem
      (isClosed_closedBall.isOpen_compl.mem_nhds hx)] with y hy
    exact hX.levelTwist_of_notMem_ball ρ fun h ↦ hy (ball_subset_closedBall h)
  refine (θ.isInvertible_mfderiv (by simp)).injective ?_
  rw [θ.mfderiv_apply_mpullback (by simp)]
  have hid : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ x = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    ((hasMFDerivAt_id x).congr_of_eventuallyEq_abuse hev).mfderiv
  rw [hid]
  -- The tangent spaces at `θ x` and at `x` are both the model space `E`.
  change @Eq E (Y (θ x)) (Y x)
  rw [show θ x = x from hev.self_of_nhds]

end Preserving

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The derivative of `f` vanishes along the combination `df(Y) • X - df(X) • Y`. -/
private theorem mfderiv_apply_smul_sub_smul (X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x) (x : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x (mvfderiv 𝓘(ℝ, E) f x (Y x) • X x -
      mvfderiv 𝓘(ℝ, E) f x (X x) • Y x) = 0 := by
  have h : mvfderiv 𝓘(ℝ, E) f x (mvfderiv 𝓘(ℝ, E) f x (Y x) • X x -
      mvfderiv 𝓘(ℝ, E) f x (X x) • Y x) = 0 := by
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  rwa [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply] at h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- At a point where `df(X) ≠ 0`, the field `X` and the combinations `df(Y i) • X - df(X) • Y i`
span the tangent space if the fields `Y i` do. -/
private theorem span_range_cons_eq_top {k : ℕ} (X : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (Y : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x) {z : M}
    (hz : mvfderiv 𝓘(ℝ, E) f z (X z) ≠ 0)
    (hY : Submodule.span ℝ (range fun i ↦ Y i z) = ⊤) :
    Submodule.span ℝ (range fun i ↦ (Fin.cons (α := fun _ ↦ (x : M) → TangentSpace 𝓘(ℝ, E) x) X
      (fun i x ↦ mvfderiv 𝓘(ℝ, E) f x (Y i x) • X x - mvfderiv 𝓘(ℝ, E) f x (X x) • Y i x) :
        Fin (k + 1) → (x : M) → TangentSpace 𝓘(ℝ, E) x) i z) = ⊤ := by
  set S := Submodule.span ℝ (range fun i ↦ (Fin.cons (α := fun _ ↦ (x : M) → TangentSpace 𝓘(ℝ, E) x)
    X (fun i x ↦ mvfderiv 𝓘(ℝ, E) f x (Y i x) • X x - mvfderiv 𝓘(ℝ, E) f x (X x) • Y i x) :
      Fin (k + 1) → (x : M) → TangentSpace 𝓘(ℝ, E) x) i z)
  have h0 : X z ∈ S := Submodule.subset_span ⟨0, rfl⟩
  refine eq_top_iff.2 (hY.symm.le.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨i, rfl⟩
  have hi : mvfderiv 𝓘(ℝ, E) f z (Y i z) • X z - mvfderiv 𝓘(ℝ, E) f z (X z) • Y i z ∈ S :=
    Submodule.subset_span ⟨i.succ, rfl⟩
  have h := S.sub_mem (S.smul_mem (mvfderiv 𝓘(ℝ, E) f z (Y i z)) h0) hi
  rw [sub_sub_cancel] at h
  exact (S.smul_mem_iff hz).1 h

/-- Near the level, the level twist followed by the flow of `X` is conjugate by the flow of `X` to
the ordered flow of the fields `X, V 0, …, V (k - 1)`. -/
private theorem flow_levelTwist_eq (hx : f x ∈ closedBall c ρ.rIn) (s : Fin (k + 1) → ℝ) :
    hX.flow (s 0) (hX.levelTwist ρ V (fun i ↦ s i.succ) x) = hX.flow (c - f x)
      (orderedFlowOf (Fin.cons (α := fun _ ↦ (x : M) → TangentSpace 𝓘(ℝ, E) x) X V) s
        (hX.flow (f x - c) x)) := by
  rw [levelTwist_apply, ρ.one_of_mem_closedBall hx, one_smul, orderedFlowOf_succ,
    Function.comp_apply, flowOf_apply]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← hX.flow_apply, ← Flow.map_add, ← Flow.map_add, add_comm]

/-- **Level twists and the flow move the points near a level in all directions.** Let `df(X) = -1`
at the points whose value lies in the support of the bump function. There are finitely many smooth
fields `V` tangent to the levels of `f` such that, for all times `s` near zero, the derivative in
`s` of the level twist for the times `s 1, …, s k` followed by the flow of `X` for the time `s 0` is
onto at every point `x` near the level `f⁻¹(c)`. -/
theorem exists_eventually_forall_surjective_mfderiv_flow_levelTwist
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hunit : ∀ x, f x ∈ ball c ρ.rOut → mvfderiv 𝓘(ℝ, E) f x (X x) = -1) :
    ∃ (k : ℕ) (V : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x),
      (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M))) ∧
      (∀ i x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x (V i x) = 0) ∧
      ∀ᶠ s in 𝓝 (0 : Fin (k + 1) → ℝ), ∀ x, f x ∈ closedBall c ρ.rIn →
        Surjective (mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E)
          (fun s ↦ hX.flow (s 0) (hX.levelTwist ρ V (fun i ↦ s i.succ) x)) s) := by
  obtain ⟨k, Y, -, -, -, hY, -, hspan⟩ := exists_span_range_eq_top_of_isCompact
    (I := 𝓘(ℝ, E)) (M := M) isCompact_univ isOpen_univ subset_rfl
  have hdf {Z : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hZ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Z x⟩ : TangentBundle 𝓘(ℝ, E) M))) :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fun x ↦ mvfderiv 𝓘(ℝ, E) f x (Z x) :=
    (hf.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hZ
  let V : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x := fun i x ↦
    mvfderiv 𝓘(ℝ, E) f x (Y i x) • X x - mvfderiv 𝓘(ℝ, E) f x (X x) • Y i x
  have hV (i : Fin k) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    ((hdf (hY i)).smul_section hX.contMDiff).sub_section ((hdf hX.contMDiff).smul_section (hY i))
  refine ⟨k, V, hV, fun i x ↦ mfderiv_apply_smul_sub_smul X (Y i) x, ?_⟩
  -- The fields `X, V 0, …, V (k - 1)` are smooth and span the tangent spaces along the level `c`.
  let W : Fin (k + 1) → (x : M) → TangentSpace 𝓘(ℝ, E) x :=
    Fin.cons (α := fun _ ↦ (x : M) → TangentSpace 𝓘(ℝ, E) x) X V
  have hW (i : Fin (k + 1)) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, W i x⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    Fin.cases hX.contMDiff hV i
  have hWc (i : Fin (k + 1)) : IsCompleteVectorField (W i) :=
    isCompleteVectorField_of_compactSpace ((hW i).of_le (by simp))
  have hWspan (z : M) (hz : f z = c) : Submodule.span ℝ (range fun i ↦ W i z) = ⊤ :=
    span_range_cons_eq_top X Y (by
      rw [hunit z (by rw [hz]; exact mem_ball_self ρ.rOut_pos)]
      norm_num) (hspan z (mem_univ z))
  -- So their ordered flow moves the points of the level in all directions, for small times.
  have hO := isOpen_setOf_surjective_mfderiv_left (contMDiff_orderedFlowOf_uncurry (n := ⊤) le_top
    hW hWc) (by exact_mod_cast le_top)
  have hK : IsCompact {z | f z = c} := (isClosed_eq hf.continuous continuous_const).isCompact
  have hev : ∀ᶠ s in 𝓝 (0 : Fin (k + 1) → ℝ), ∀ z ∈ {z | f z = c},
      Surjective (mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) (fun s ↦ orderedFlowOf W s z) s) :=
    hK.eventually_forall_of_forall_eventually fun z hz ↦ hO.mem_nhds
      (surjective_mfderiv_orderedFlowOf_zero (fun i ↦ (hW i).of_le (by simp)) hWc (hWspan z hz))
  filter_upwards [hev] with s hs x hx
  -- Conjugating by the flow of `X` carries this statement to the points near the level.
  set z := hX.flow (f x - c) x
  rw [show (fun s : Fin (k + 1) → ℝ ↦ hX.flow (s 0) (hX.levelTwist ρ V (fun i ↦ s i.succ) x)) =
    hX.flow (c - f x) ∘ fun s ↦ orderedFlowOf W s z from funext (hX.flow_levelTwist_eq ρ hx)]
  refine surjective_mfderiv_comp ((hX.contMDiff_flow_apply _).mdifferentiableAt (by simp))
    (((contMDiff_orderedFlowOf_uncurry (n := ⊤) le_top hW hWc).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)) ?_
    (hs z (hX.apply_flow_sub ρ hunit (closedBall_subset_ball ρ.rIn_lt_rOut hx)))
  have h := ((hX.flowDiffeomorph (c - f x)).isInvertible_mfderiv (by simp)
    (x := orderedFlowOf W s z)).surjective
  rwa [show ⇑(hX.flowDiffeomorph (c - f x)) = hX.flow (c - f x) from
    funext (hX.flowDiffeomorph_apply _)] at h

end IsAdaptedPseudoGradient

end TauCeti
