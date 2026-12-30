/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Exponential.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv

/-!
# The exponential map of a connection with a variable base point

Let `∇` be a connection on the tangent bundle of `M`. Its exponential maps at all points form one
map `(x, v) ↦ (x, exp_x v)` from an open subset of `TM` to `M × M`, which is `C^n` for a `C^n`
connection with `1 ≤ n ≤ ∞`. The map preserves base points, so its differential is block
triangular with respect to the vertical vectors, and it is a local diffeomorphism at `(q, v)`
exactly when the differential of `exp_q` at `v` is invertible. In particular it is a local
diffeomorphism at every zero vector: a point `y` close to `x` is `exp_x v` for a unique small `v`,
which is a `C^n` function of the pair `(x, y)`.

## Main results

* `CovariantDerivative.contMDiffOn_prodMk_proj_exp`: the map `(x, v) ↦ (x, exp_x v)` is `C^n`.
* `CovariantDerivative.mfderiv_prodMk_proj_exp_vertical`: on vertical vectors its
  differential is that of the exponential map at the base point.
* `CovariantDerivative.isLocalDiffeomorphAt_prodMk_proj_exp_iff`: **the variable-base inverse
  function theorem**, `(x, v) ↦ (x, exp_x v)` is a local diffeomorphism exactly where the
  differential of the exponential map at the base point is invertible.
* `CovariantDerivative.isLocalDiffeomorphAt_prodMk_proj_exp_zero`: it is a local diffeomorphism at
  every zero vector.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Wiley, 1963, Ch. III,
  §8.
-/

public section

open Bundle Function Set
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  {q : M} {v : TangentSpace I q} {n : ℕ∞}

/-- The map `(x, v) ↦ (x, exp_x v)` of a `C^n` connection is `C^n` on the open subset of the tangent
bundle where the exponential map is defined, for `1 ≤ n ≤ ∞`. -/
theorem contMDiffOn_prodMk_proj_exp (hn : 1 ≤ n) [ContMDiffCovariantDerivative cov n] :
    ContMDiffOn I.tangent (I.prod I) n
      (fun z : TangentBundle I M ↦ (z.proj, cov.exp z.proj z.snd))
      {z | z.snd ∈ cov.expDomain z.proj} :=
  (Bundle.contMDiff_proj (TangentSpace I)).contMDiffOn.prodMk (cov.contMDiffOn_exp_tangentBundle hn)

/-- On vertical vectors, the differential at `(q, v)` of the map `(x, v) ↦ (x, exp_x v)` of a `C^n`
connection, `1 ≤ n ≤ ∞`, is the differential of `exp_q` at `v`. The vertical vector `(0, w)` is the
velocity at `r = 0` of the line `r ↦ v + r w` in the fibre over `q`. -/
theorem mfderiv_prodMk_proj_exp_vertical (hn : 1 ≤ n) [ContMDiffCovariantDerivative cov n]
    (hv : v ∈ cov.expDomain q) (w : TangentSpace I q) :
    mfderiv I.tangent (I.prod I) (fun z : TangentBundle I M ↦ (z.proj, cov.exp z.proj z.snd))
      ⟨q, v⟩ (0, w) = (0, cov.mfderivExp q v w) := by
  have : ContMDiffCovariantDerivative cov 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov n).one_of_one_le hn
  set F := fun z : TangentBundle I M ↦ (z.proj, cov.exp z.proj z.snd)
  have hFd : MDifferentiableAt I.tangent (I.prod I) F ⟨q, v⟩ :=
    ((cov.contMDiffOn_prodMk_proj_exp hn).contMDiffAt
      (cov.isOpen_setOfPred_mem_expDomain.mem_nhds hv)).mdifferentiableAt
        (zero_lt_one.trans_le (mod_cast hn : (1 : ℕ∞ω) ≤ n)).ne'
  have hv0 : v + (0 : ℝ) • w ∈ cov.expDomain q := by simpa using hv
  have hvel := cov.curveVelocity_exp_add_smul hv0
  rw [curveVelocity_apply, zero_smul, add_zero] at hvel
  have hcomp := mfderiv_comp_apply_of_eq (0 : ℝ) hFd
    (hasMFDerivAt_totalSpaceMk_add_smul (IB := I) (F := E) q v w).mdifferentiableAt (by simp)
    (1 : ℝ)
  have hfun : F ∘ (fun r : ℝ ↦ TotalSpace.mk' E q (v + r • w)) =
      fun r ↦ (q, cov.exp q (v + r • w)) := rfl
  rw [hfun, mfderiv_prodMk mdifferentiableAt_const (cov.mdifferentiableAt_exp_add_smul hv0),
    mfderiv_const, mfderiv_totalSpaceMk_add_smul_apply_one,
    continuousLinearMapAt_trivializationAt_self] at hcomp
  -- `hcomp` lives in the tangent space at `(q, exp_q (v + 0 • w))`, the claim in that at
  -- `(q, exp_q v)`. Both are the model space `E × E`.
  exact hcomp.symm.trans ((ContinuousLinearMap.prod_apply _ _ (1 : ℝ)).trans
    (Prod.ext rfl hvel))

/-- **The variable-base inverse function theorem.** At a vector `v` in the domain of `exp_q`, the
map `(x, v) ↦ (x, exp_x v)` of a `C^n` connection, `1 ≤ n ≤ ∞`, is a `C^n` local diffeomorphism
exactly when the differential of `exp_q` at `v` is invertible. -/
theorem isLocalDiffeomorphAt_prodMk_proj_exp_iff (hn : 1 ≤ n) [ContMDiffCovariantDerivative cov n]
    (hv : v ∈ cov.expDomain q) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) n
        (fun z : TangentBundle I M ↦ (z.proj, cov.exp z.proj z.snd)) ⟨q, v⟩ ↔
      (cov.mfderivExp q v).IsInvertible := by
  have : ContMDiffCovariantDerivative cov 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov n).one_of_one_le hn
  have hn' : (1 : ℕ∞ω) ≤ n := mod_cast hn
  have hn0 : (n : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le hn').ne'
  set F := fun z : TangentBundle I M ↦ (z.proj, cov.exp z.proj z.snd)
  have hopen := cov.isOpen_setOfPred_mem_expDomain
  have hF := cov.contMDiffOn_prodMk_proj_exp hn
  have hexpd : MDifferentiableAt I.tangent I
      (fun z : TangentBundle I M ↦ cov.exp z.proj z.snd) ⟨q, v⟩ :=
    ((cov.contMDiffOn_exp_tangentBundle hn).contMDiffAt (hopen.mem_nhds hv)).mdifferentiableAt hn0
  have hπd : MDifferentiableAt I.tangent I (π E (TangentSpace I)) (⟨q, v⟩ : TangentBundle I M) :=
    (Bundle.contMDiff_proj (TangentSpace I) _).mdifferentiableAt one_ne_zero
  have hvert := cov.mfderiv_prodMk_proj_exp_vertical hn hv
  constructor
  · intro h
    obtain ⟨A, hA⟩ := h.isInvertible_mfderiv hn0
    have hinj : Injective (cov.mfderivExp q v) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
      have h0 := hvert w
      rw [hw, ← hA] at h0
      exact (Prod.mk.inj (A.injective (h0.trans (map_zero A).symm))).2
    -- Both tangent spaces are the model space `E`, so their dimensions agree.
    have : FiniteDimensional ℝ (TangentSpace I q) := inferInstanceAs (FiniteDimensional ℝ E)
    have : FiniteDimensional ℝ (TangentSpace I (cov.exp q v)) :=
      inferInstanceAs (FiniteDimensional ℝ E)
    have hdim : Module.finrank ℝ (TangentSpace I q) =
      Module.finrank ℝ (TangentSpace I (cov.exp q v)) := rfl
    exact ⟨(LinearMap.linearEquivOfInjective (cov.mfderivExp q v).toLinearMap hinj
      hdim).toContinuousLinearEquiv, ContinuousLinearMap.ext fun w ↦
        LinearMap.linearEquivOfInjective_apply hinj hdim w⟩
  · intro h
    -- A vector killed by the differential is killed by that of the projection, so it is vertical,
    -- and on vertical vectors the differential is that of `exp_q`, which is injective.
    refine isLocalDiffeomorphAt_of_injective_mfderiv hF hopen hv
      BoundarylessManifold.isInteriorPoint hn' ?_ rfl
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
    have hξ' := hξ
    rw [mfderiv_prodMk hπd hexpd] at hξ'
    replace hξ' := (Prod.mk_eq_zero.1 ((ContinuousLinearMap.prod_apply _ _ ξ).symm.trans hξ')).1
    rw [Bundle.mfderiv_proj] at hξ'
    -- The tangent space of `TM` is the model space `E × E`, with the vertical vectors as `0 × E`.
    obtain ⟨u, w⟩ := ξ
    obtain rfl : u = 0 := hξ'
    have hw := (Prod.mk_eq_zero.1 ((hvert w).symm.trans hξ)).2
    rw [(h.injective.eq_iff' (map_zero _)).1 hw]
    exact Prod.mk_zero_zero

/-- The map `(x, v) ↦ (x, exp_x v)` of a `C^n` connection, `1 ≤ n ≤ ∞`, is a `C^n` local
diffeomorphism at every zero vector. -/
theorem isLocalDiffeomorphAt_prodMk_proj_exp_zero (hn : 1 ≤ n)
    [ContMDiffCovariantDerivative cov n] (p : M) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) n
      (fun z : TangentBundle I M ↦ (z.proj, cov.exp z.proj z.snd)) ⟨p, 0⟩ :=
  have : ContMDiffCovariantDerivative cov 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov n).one_of_one_le hn
  (cov.isLocalDiffeomorphAt_prodMk_proj_exp_iff hn (cov.zero_mem_expDomain p)).2
    (cov.isInvertible_mfderivExp_zero p)

end CovariantDerivative

end
