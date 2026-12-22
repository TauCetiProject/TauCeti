/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Normed.Operator.LinearIsometry

/-!
# Lifting smooth quotients through linear maps

Suppose that multiplying a smooth map `g` by a power of a nonzero linear form over a
field of characteristic zero gives a map with a smooth lift through a continuous linear
map `J`. Differentiating transversely to the kernel of the form recovers a preimage of
each value of `g`. If `J` is a linear isometry, the lift of `g` is smooth even when the range
is not closed. In particular this applies to quotients constructed in the completion of a
normed space.
-/

public section

open scoped ContDiff Topology

universe u v w

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {v : E} {m : ℕ}

/-- Let `ℓ` be a nonzero linear form and `g` be `C^m` at `x`. If `y ↦ ℓ y ^ m • g y` agrees
near `x` with `J ∘ f` for some `f` that is `C^m` at `x`, then `g x` lies in the range of `J`,
even when `ℓ x = 0`. -/
theorem ContinuousLinearMap.exists_lift_of_pow_smul {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (J : F →L[𝕜] G) {ℓ : E →L[𝕜] 𝕜} (hv : ℓ v = 1) {f : E → F} {g : E → G}
    (x : E) (hf : ContDiffAt 𝕜 m f x) (hg : ContDiffAt 𝕜 m g x)
    (he : J ∘ f =ᶠ[𝓝 x] fun y ↦ ℓ y ^ m • g y) : ∃ y, J y = g x := by
  by_cases hx : ℓ x = 0
  · let line := fun t : 𝕜 ↦ x + t • v
    have hl : ContDiffAt 𝕜 m line 0 := by unfold line; fun_prop
    have h0 : line 0 = x := by simp [line]
    rw [← h0] at hf hg he
    have he' : J ∘ (f ∘ line) =ᶠ[𝓝 0] fun t ↦ (t - 0) ^ m • (g ∘ line) t := by
      simpa [Function.comp_def, line, hx, hv] using he.comp_tendsto hl.continuousAt.tendsto
    have h := he'.iteratedDeriv_eq m
    rw [J.iteratedDeriv_comp_left (hf.comp 0 hl) le_rfl,
      TauCeti.iteratedDeriv_pow_sub_smul_self (hg.comp 0 hl)] at h
    refine ⟨(m.factorial : 𝕜)⁻¹ • iteratedDeriv m (f ∘ line) 0, ?_⟩
    rw [map_smul, h, ← Nat.cast_smul_eq_nsmul 𝕜,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
    simp [h0]
  · refine ⟨(ℓ x ^ m)⁻¹ • f x, ?_⟩
    rw [map_smul, ← Function.comp_apply (f := J), he.self_of_nhds]
    exact inv_smul_smul₀ (pow_ne_zero _ hx) _

-- Induct on the order with target universes closed under taking derivative spaces.
private theorem LinearIsometry.contDiff_lift_of_pow_smul_nat
    {F : Type (max u v)} {G : Type (max u w)}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (J : F →ₗᵢ[𝕜] G) {ℓ : E →L[𝕜] 𝕜} (hv : ℓ v = 1) {f : E → F} {g : E → G}
    (hf : ContDiff 𝕜 ∞ f) (hg : ContDiff 𝕜 ∞ g)
    (he : J.toContinuousLinearMap ∘ f = fun x ↦ ℓ x ^ m • g x)
    {q : E → F} (hq : J.toContinuousLinearMap ∘ q = g) (n : ℕ) : ContDiff 𝕜 n q := by
  induction n generalizing F G m with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    apply J.isometry.isEmbedding.isInducing.continuous_iff.mpr
    exact hq.symm ▸ hg.continuous
  | succ n ih =>
    let p := fun x ↦ ℓ x ^ m
    have hp : ContDiff 𝕜 ∞ p := ℓ.contDiff.pow m
    obtain ⟨df, hdf⟩ := contDiff_infty_iff_fderiv.mp hf
    obtain ⟨dg, hdg⟩ := contDiff_infty_iff_fderiv.mp hg
    obtain ⟨dp, hdp⟩ := contDiff_infty_iff_fderiv.mp hp
    let J' : (E →L[𝕜] F) →ₗᵢ[𝕜] (E →L[𝕜] G) := J.postcomp
    let r := fun x ↦ p x • fderiv 𝕜 f x - (fderiv 𝕜 p x).smulRight (f x)
    have hr : ContDiff 𝕜 ∞ r := (hp.smul hdf).sub (hdp.smulRight hf)
    have he' : J'.toContinuousLinearMap ∘ r = fun x ↦ ℓ x ^ (m + m) • fderiv 𝕜 g x := by
      funext x
      rw [pow_add]
      -- Clear the square of the denominator in the quotient rule.
      have h := J.toContinuousLinearMap.hasFDerivAt.comp x (df x).hasFDerivAt
      rw [he] at h
      have h' := h.unique ((dp x).hasFDerivAt.smul (dg x).hasFDerivAt)
      ext y
      have hy : J (fderiv 𝕜 f x y) = p x • fderiv 𝕜 g x y + fderiv 𝕜 p x y • g x := by
        simpa using DFunLike.congr_fun h' y
      have hx : J (f x) = p x • g x := by
        simpa only [Function.comp_apply, LinearIsometry.coe_toContinuousLinearMap, p] using
          congrFun he x
      simp [J', r, LinearIsometry.postcomp_apply, hy, hx, smul_add, smul_smul, mul_comm, p]
    choose D hD using fun x ↦ J'.toContinuousLinearMap.exists_lift_of_pow_smul hv x
      (contDiff_infty.mp hr _).contDiffAt (contDiff_infty.mp hdg _).contDiffAt (.of_eq he')
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨D, ih J' hr hdg he' (funext hD), fun x ↦ ?_⟩
    apply (J.toContinuousLinearMap.hasFDerivAt_comp_left_iff_of_isEmbedding
      J.isometry.isEmbedding).mp
    have hDx : J.toContinuousLinearMap.comp (D x) = fderiv 𝕜 g x := by
      simpa only [J', LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.postcomp_eq_comp]
        using hD x
    rw [hq, hDx]
    exact (dg x).hasFDerivAt

/-- A lift of a smooth map through a linear isometry is smooth if multiplying the map
by a power of a nonzero linear form gives a map with a smooth lift. -/
theorem LinearIsometry.contDiff_lift_of_pow_smul {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (J : F →ₗᵢ[𝕜] G) {ℓ : E →L[𝕜] 𝕜} (hv : ℓ v = 1) {f : E → F} {g : E → G}
    (hf : ContDiff 𝕜 ∞ f) (hg : ContDiff 𝕜 ∞ g) (he : J ∘ f = fun x ↦ ℓ x ^ m • g x)
    {q : E → F} (hq : J ∘ q = g) : ContDiff 𝕜 ∞ q := by
  let i : ULift.{u} F ≃ₗᵢ[𝕜] F := LinearIsometryEquiv.ulift 𝕜 F
  let j : ULift.{u} G ≃ₗᵢ[𝕜] G := LinearIsometryEquiv.ulift 𝕜 G
  let K := j.symm.toLinearIsometry.comp (J.comp i.toLinearIsometry)
  apply i.symm.toContinuousLinearEquiv.comp_contDiff_iff.mp
  refine contDiff_infty.mpr (K.contDiff_lift_of_pow_smul_nat hv
    (i.symm.contDiff.comp hf) (j.symm.contDiff.comp hg) (m := m) ?_ ?_)
  · funext x
    simpa [K] using congrArg j.symm (congrFun he x)
  · funext x
    simpa [K] using congrArg j.symm (congrFun hq x)
