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
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.Regularity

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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The inclusion of the tangent space at `q`, read in the model space, has differential
`w ↦ (0, w)`: tangent vectors to `TM` at `(q, v)` are pairs of a base and a fibre coordinate. -/
private theorem mfderiv_mk_tangentSpaceCastModel_symm (q : M) (u w : E) :
    mfderiv 𝓘(ℝ, E) I.tangent
      (fun w : E ↦ (TotalSpace.mk' E q ((tangentSpaceCastModel I q).symm w) : TangentBundle I M))
      u w = (0, w) := by
  let ι : E → TangentBundle I M := fun w ↦ TotalSpace.mk' E q ((tangentSpaceCastModel I q).symm w)
  let e := trivializationAt E (TangentSpace I) q
  have hι : MDifferentiableAt 𝓘(ℝ, E) I.tangent ι u :=
    ((contMDiff_tangentBundle_mk_constBase (n := 1) contMDiff_id q).mdifferentiable one_ne_zero) u
  have hfst := mfderiv_comp_apply u
    ((Bundle.contMDiff_proj (TangentSpace I) (n := 1) (ι u)).mdifferentiableAt one_ne_zero) hι w
  have hsnd := mfderiv_comp_apply u
    ((Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := 1) (IB := I)
      (ι u)).mdifferentiableAt one_ne_zero) hι w
  have hproj : π E (TangentSpace I : M → Type _) ∘ ι = fun _ ↦ q := rfl
  have hcoord : (fun z : TangentBundle I M ↦ (e z).2) ∘ ι = id := funext fun w ↦ by
    have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) q
    rw [comp_apply, ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hq,
      continuousLinearMapAt_trivializationAt_self]
    rfl
  rw [hproj, mfderiv_const, Bundle.mfderiv_proj] at hfst
  rw [hcoord, mfderiv_id, Bundle.TotalSpace.mfderiv_trivializationAt_snd] at hsnd
  exact Prod.ext hfst.symm hsnd.symm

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
  let L := tangentSpaceCastModel I q
  let ι : E → TangentBundle I M := fun w ↦ TotalSpace.mk' E q (L.symm w)
  have hopen := cov.isOpen_setOfPred_mem_expDomain
  have hF := cov.contMDiffOn_prodMk_proj_exp hn
  have hz : ι (L v) = ⟨q, v⟩ := congrArg (TotalSpace.mk' E q) (L.symm_apply_apply v)
  have hdom : ι (L v) ∈ {z : TangentBundle I M | z.snd ∈ cov.expDomain z.proj} := by rwa [hz]
  rw [← hz]
  have hFd : MDifferentiableAt I.tangent (I.prod I) F (ι (L v)) :=
    (hF.contMDiffAt (hopen.mem_nhds hdom)).mdifferentiableAt hn0
  have hexpd : MDifferentiableAt I.tangent I
      (fun z : TangentBundle I M ↦ cov.exp z.proj z.snd) (ι (L v)) :=
    ((cov.contMDiffOn_exp_tangentBundle hn).contMDiffAt (hopen.mem_nhds hdom)).mdifferentiableAt hn0
  have hπd : MDifferentiableAt I.tangent I (π E (TangentSpace I)) (ι (L v)) :=
    (Bundle.contMDiff_proj (TangentSpace I) _).mdifferentiableAt one_ne_zero
  have hι : MDifferentiableAt 𝓘(ℝ, E) I.tangent ι (L v) :=
    ((contMDiff_tangentBundle_mk_constBase (n := 1) contMDiff_id q).mdifferentiable one_ne_zero) _
  -- On the vertical vectors `(0, w)` the differential of `F` is that of `exp_q`.
  have hvert (w : TangentSpace I q) :
      mfderiv I.tangent (I.prod I) F (ι (L v)) (0, L w) = (0, cov.mfderivExp q v w) := by
    rw [← mfderiv_mk_tangentSpaceCastModel_symm]
    have hcomp := mfderiv_comp_apply (L v) hFd hι (L w)
    have hfun : F ∘ ι = fun w ↦ (q, cov.exp q (L.symm w)) := rfl
    rw [hfun, mfderiv_prodMk mdifferentiableAt_const (cov.mdifferentiableAt_exp hv),
      mfderiv_const] at hcomp
    exact hcomp.symm.trans ((ContinuousLinearMap.prod_apply _ _ (L w)).trans
      (congrArg (0, ·) (cov.mfderivExp_apply q v w).symm))
  constructor
  · intro h
    obtain ⟨A, hA⟩ := h.isInvertible_mfderiv hn0
    have hinj : Injective (cov.mfderivExp q v) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
      have h0 := hvert w
      rw [hw, ← hA] at h0
      exact L.injective ((Prod.mk.inj (A.injective (h0.trans (map_zero A).symm))).2.trans
        (map_zero L).symm)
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
    refine isLocalDiffeomorphAt_of_injective_mfderiv hF hopen hdom
      BoundarylessManifold.isInteriorPoint hn' ?_ rfl
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
    have hξ' := hξ
    rw [mfderiv_prodMk hπd hexpd] at hξ'
    replace hξ' := (Prod.mk_eq_zero.1 ((ContinuousLinearMap.prod_apply _ _ ξ).symm.trans hξ')).1
    rw [Bundle.mfderiv_proj] at hξ'
    obtain ⟨w, hw⟩ := L.surjective ξ.2
    obtain rfl : ξ = (0, L w) := Prod.ext hξ' hw.symm
    have hw := (Prod.mk_eq_zero.1 ((hvert w).symm.trans hξ)).2
    rw [(h.injective.eq_iff' (map_zero _)).1 hw, map_zero]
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
