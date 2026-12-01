/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Lojasiewicz.Comparison
import TauCeti.Analysis.Calculus.Lojasiewicz.WeightMomentNormSq
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice

/-!
# Łojasiewicz's inequality in a chart reading a map as the weight model

Let `F` be a subspace of a finite-dimensional real normed space `𝔱`, let `βₖ ∈ F*`, `k ∈ ι`, be
weights, and let `g : ℂ^ι → 𝔱*`, with `ℂ^ι = ℝ^ι × ℝ^ι`, be `C¹` near `0` and read on `F` as the
weight model moment map near `0`: `g = g(0) + μ_β` on `F`. Suppose that the derivative of `g` at
`0` is onto the covectors vanishing on `F`, and vanishes on the vectors whose coordinates of
weight zero vanish. This is how a moment map of a torus reads in the weight chart of the stabilizer
of a point (`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightChart_stabilizer`), and it is the
hypothesis under which `TauCeti.exists_isConvexChart_of_comp_eq_weightMomentMap` builds convexity
charts. This file proves that then, for every continuous linear map `T` from `𝔱*` to a real inner
product space, the norm square `‖T ∘ g‖²` satisfies Łojasiewicz's gradient inequality with exponent
`3 / 4` at `0` (`TauCeti.exists_mul_abs_sub_rpow_le_norm_fderiv_of_comp_eq_weightMomentMap`).

Choose a left inverse `r` of the inclusion of `F`. Every covector `λ ∈ 𝔱*` splits as
`λ = P λ + (λ|_F) ∘ r`, where `P λ = λ - (λ|_F) ∘ r` vanishes on `F`
(`ContinuousLinearMap.projKerOfRightInverse`). Since `(g - g(0))|_F = μ_β`,

`T g = T g(0) + T P (g - g(0)) + ∑_{βₖ ≠ 0} |zₖ|² wₖ`, with `wₖ = -½ T (βₖ ∘ r)`,

so near `0`, `‖T ∘ g‖² = p ∘ Φ` for the polynomial `p(a, z) = ‖T g(0) + a + ∑ |zₖ|² wₖ‖²` on
`W × ℂ^s`, where `W` is the image of `T P`, `s` is the set of coordinates of nonzero weight, and
`Φ = (T P (g - g(0)), (zₖ)_{k ∈ s})`. The derivative of `Φ` at `0` is onto, by the two hypotheses
on the derivative of `g`. So the inequality for `p`
(`TauCeti.exists_mul_abs_sub_rpow_le_norm_fderiv`) passes to `p ∘ Φ`
(`TauCeti.exists_mul_abs_sub_rpow_le_norm_fderiv_of_eventuallyEq_comp`).

## References

* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (Łojasiewicz's inequality for the norm square of a moment map,
  through the local normal form).
-/

public section

open Filter Function Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] {𝔱 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱]
  {F : Submodule ℝ 𝔱} {β : ι → StrongDual ℝ F} {s : Finset ι}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The identification `ℝ^s × ℝ^s ≃ ℂ^s`, `(q, p) ↦ q + i p`
(`TauCeti.complexEuclideanEquivRealProd`), with values in plain functions. -/
private noncomputable def complexCoordEquiv (s : Finset ι) :
    (EuclideanSpace ℝ s × EuclideanSpace ℝ s) ≃L[ℝ] (s → ℂ) :=
  (complexEuclideanEquivRealProd s).symm.trans (PiLp.continuousLinearEquiv 2 ℝ fun _ : s ↦ ℂ)

/-- The complex coordinates `zₖ = qₖ + i pₖ`, `k ∈ s`, of `ℂ^ι = ℝ^ι × ℝ^ι`: the coordinates
`TauCeti.finsetCoord s` read through `complexCoordEquiv s`. -/
private noncomputable def complexCoord (s : Finset ι) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] (s → ℂ) :=
  (complexCoordEquiv s : _ →L[ℝ] _).comp (finsetCoord s)

private theorem complexCoord_apply (s : Finset ι) (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (k : s) : complexCoord s v k = v.1 k + v.2 k * Complex.I := by
  simp [complexCoord, complexCoordEquiv]

private theorem norm_complexCoord_sq (s : Finset ι) (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (k : s) : ‖complexCoord s v k‖ ^ 2 = v.1 k ^ 2 + v.2 k ^ 2 := by
  rw [complexCoord_apply, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- If `λ - λ₀` reads as the weight model `μ_β(v)` on `F`, then for a left inverse `r` of the
inclusion of `F`, `T λ = T λ₀ + T P (λ - λ₀) + ∑_{βₖ ≠ 0} |zₖ|² (-½ T (βₖ ∘ r))`, where
`P μ = μ - (μ|_F) ∘ r`. -/
private theorem apply_eq_add_add_sum (hs : ∀ k, k ∈ s ↔ β k ≠ 0) {r : 𝔱 →L[ℝ] F}
    (T : StrongDual ℝ 𝔱 →L[ℝ] V) {lam₀ lam : StrongDual ℝ 𝔱}
    {v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (h : (lam - lam₀).comp F.subtypeL = weightMomentMap β v) :
    T lam = T lam₀ + T (lam - lam₀ - ((lam - lam₀).comp F.subtypeL).comp r) +
      ∑ k : s, ‖complexCoord s v k‖ ^ 2 • ((-(1 / 2) : ℝ) • T ((β k).comp r)) := by
  have hsum : T ((weightMomentMap β v).comp r) =
      ∑ k : s, ‖complexCoord s v k‖ ^ 2 • ((-(1 / 2) : ℝ) • T ((β k).comp r)) := by
    rw [weightMomentMap_comp_eq s (fun k hk ↦ not_not.1 (mt (hs k).2 hk)) r v,
      weightMomentMap_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_smul, norm_complexCoord_sq, smul_smul, finsetCoord_apply_fst,
      finsetCoord_apply_snd]
    congr 1
    ring
  rw [← hsum, ← h, add_assoc, ← map_add, ← map_add, sub_add_cancel, add_sub_cancel]

/-- If `Q` is onto from the covectors vanishing on `F`, `D` is onto the covectors vanishing on `F`
and vanishes on the vectors supported on the coordinates of nonzero weight, then
`v ↦ (Q (D v), (zₖ)_{βₖ ≠ 0})` is onto. -/
private theorem range_prod_complexCoord_eq_top (hs : ∀ k, k ∈ s ↔ β k ≠ 0)
    {W : Type*} [AddCommGroup W]
    [Module ℝ W] [TopologicalSpace W] {Q : StrongDual ℝ 𝔱 →L[ℝ] W}
    {D : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] StrongDual ℝ 𝔱}
    (hQ : ∀ w, ∃ a : StrongDual ℝ 𝔱, a.comp F.subtypeL = 0 ∧ Q a = w)
    (hrange : ∀ a : StrongDual ℝ 𝔱, a.comp F.subtypeL = 0 → ∃ v, D v = a)
    (hvan : ∀ v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (∀ k, β k = 0 → v.1 k = 0 ∧ v.2 k = 0) → D v = 0) :
    ((Q ∘L D).prod (complexCoord s)).range = ⊤ := by
  -- `complexCoord s` is `finsetCoord s` followed by an isomorphism.
  have h := range_prod_finsetCoord_eq_top (i := F.subtypeL) hQ hrange fun v hv ↦
    hvan v fun k hk ↦ hv k fun hks ↦ (hs k).1 hks hk
  rw [LinearMap.range_eq_top] at h ⊢
  rintro ⟨w, z⟩
  obtain ⟨v, hv⟩ := h (w, (complexCoordEquiv s).symm z)
  have h₁ : Q (D v) = w := by simpa using congr_arg Prod.fst hv
  have h₂ : finsetCoord s v = (complexCoordEquiv s).symm z := by
    simpa using congr_arg Prod.snd hv
  refine ⟨v, Prod.ext (by simpa using h₁) ?_⟩
  simp [complexCoord, h₂]

variable [FiniteDimensional ℝ 𝔱]

/-- **Łojasiewicz's inequality in a chart reading a map as the weight model.** Let `F` be a
subspace of a finite-dimensional real normed space `𝔱`, let `βₖ ∈ F*` be weights, and let
`g : ℂ^ι → 𝔱*` be `C¹` at `0`, with `g = g(0) + μ_β` on `F` near `0`. Suppose that the derivative
of `g` at `0` is onto the covectors vanishing on `F` and vanishes on the vectors whose coordinates
of weight zero vanish. Then for every continuous linear map `T` from `𝔱*` to a real inner product
space, `‖T ∘ g‖²` satisfies Łojasiewicz's gradient inequality with exponent `3 / 4` at `0`:

`c |‖T (g v)‖² - ‖T (g 0)‖²| ^ (3 / 4) ≤ ‖D(‖T ∘ g‖²)(v)‖` for `v` near `0`, for some `c > 0`. -/
theorem exists_mul_abs_sub_rpow_le_norm_fderiv_of_comp_eq_weightMomentMap
    {g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → StrongDual ℝ 𝔱} (hg : ContDiffAt ℝ 1 g 0)
    (hgF : ∀ᶠ v in 𝓝 0, (g v - g 0).comp F.subtypeL = weightMomentMap β v)
    (hrange : ∀ a : StrongDual ℝ 𝔱, a.comp F.subtypeL = 0 → ∃ v, fderiv ℝ g 0 v = a)
    (hvan : ∀ v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (∀ k, β k = 0 → v.1 k = 0 ∧ v.2 k = 0) → fderiv ℝ g 0 v = 0)
    (T : StrongDual ℝ 𝔱 →L[ℝ] V) :
    ∃ c > 0, ∀ᶠ v in 𝓝 0, c * |‖T (g v)‖ ^ 2 - ‖T (g 0)‖ ^ 2| ^ (3 / 4 : ℝ) ≤
      ‖fderiv ℝ (fun v ↦ ‖T (g v)‖ ^ 2) v‖ := by
  classical
  -- A left inverse `r` of the inclusion of `F`, and the projection `P μ = μ - (μ|_F) ∘ r` onto the
  -- covectors vanishing on `F`. Replace `V` by the finite-dimensional range of `T`.
  obtain ⟨r₀, hr₀⟩ := F.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype F)
  set r : 𝔱 →L[ℝ] F := LinearMap.toContinuousLinearMap r₀
  set ρ : StrongDual ℝ F →L[ℝ] StrongDual ℝ 𝔱 := ContinuousLinearMap.precomp ℝ r
  set res : StrongDual ℝ 𝔱 →L[ℝ] StrongDual ℝ F := ContinuousLinearMap.precomp ℝ F.subtypeL
  have hRI : RightInverse ρ res := fun μ ↦
    ContinuousLinearMap.ext fun η ↦ congr(μ $(congr($hr₀ η)))
  set P := res.projKerOfRightInverse ρ hRI
  set V₁ := LinearMap.range (T : StrongDual ℝ 𝔱 →ₗ[ℝ] V)
  set T₁ := T.codRestrict V₁ (LinearMap.mem_range_self (T : StrongDual ℝ 𝔱 →ₗ[ℝ] V))
  set L : StrongDual ℝ 𝔱 →L[ℝ] V₁ := T₁ ∘L (Submodule.subtypeL _) ∘L P
  set W := LinearMap.range (L : StrongDual ℝ 𝔱 →ₗ[ℝ] V₁)
  set Q : StrongDual ℝ 𝔱 →L[ℝ] W :=
    L.codRestrict W (LinearMap.mem_range_self (L : StrongDual ℝ 𝔱 →ₗ[ℝ] V₁))
  set s := Finset.univ.filter fun k ↦ β k ≠ 0
  have hs (k) : k ∈ s ↔ β k ≠ 0 := by simp [s]
  set w : s → V₁ := fun k ↦ (-(1 / 2) : ℝ) • T₁ ((β k).comp r)
  set p : W × (s → ℂ) → ℝ := fun x ↦ ‖T₁ (g 0) + x.1 + ∑ k, ‖x.2 k‖ ^ 2 • w k‖ ^ 2
  set Φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → W × (s → ℂ) :=
    fun v ↦ (Q (g v - g 0), complexCoord s v)
  -- `Q a = T₁ (P a)`, with `P a = a - (a|_F) ∘ r`.
  have hQa (a : StrongDual ℝ 𝔱) : (Q a : V₁) = T₁ (a - (a.comp F.subtypeL).comp r) := by
    simp only [Q, L, P, ρ, res, ContinuousLinearMap.coe_codRestrict_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.coe_projKerOfRightInverse_apply, ContinuousLinearMap.precomp_apply]
  -- Near `0`, `‖T ∘ g‖² = p ∘ Φ`, and `Φ` is `C¹` with onto derivative at `0`.
  have hpΦ : (fun v ↦ ‖T (g v)‖ ^ 2) =ᶠ[𝓝 0] p ∘ Φ := hgF.mono fun v hv ↦ by
    simp only [comp_apply, p, Φ, w, hQa]
    -- `T₁` is `T` with values in its range.
    rw [← apply_eq_add_add_sum hs T₁ (r := r) hv, ← Submodule.norm_coe,
      ContinuousLinearMap.coe_codRestrict_apply]
  have hΦ : ContDiffAt ℝ 1 Φ 0 := (Q.contDiff.contDiffAt.comp 0 (hg.sub contDiffAt_const)).prodMk
    (complexCoord s).contDiff.contDiffAt
  have hΦ0 : fderiv ℝ Φ 0 = (Q ∘L fderiv ℝ g 0).prod (complexCoord s) :=
    ((Q.hasFDerivAt.comp 0 ((hg.differentiableAt one_ne_zero).hasFDerivAt.sub_const (g 0))).prodMk
      (complexCoord s).hasFDerivAt).fderiv
  have hQ (w : W) : ∃ a : StrongDual ℝ 𝔱, a.comp F.subtypeL = 0 ∧ Q a = w := by
    obtain ⟨_, μ, rfl⟩ := w
    refine ⟨P μ, LinearMap.mem_ker.1 (P μ).property, Subtype.ext ?_⟩
    have hPP : P (P μ) = P μ := res.projKerOfRightInverse_apply_idem ρ hRI (P μ)
    simp only [Q, L, ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, hPP, ContinuousLinearMap.coe_coe]
  obtain ⟨R, hR⟩ := (fderiv ℝ Φ 0).exists_rightInverse_of_surjective
    (hΦ0 ▸ range_prod_complexCoord_eq_top hs hQ hrange hvan)
  -- Łojasiewicz's inequality for the polynomial `p` near `Φ 0` carries over to `p ∘ Φ` near `0`.
  have hp : Differentiable ℝ p :=
    (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero |>.comp
      (((W.subtypeL.differentiable.comp differentiable_fst).const_add _).add
        (Differentiable.fun_sum fun k _ ↦
          (((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero).comp
            (by fun_prop : Differentiable ℝ fun x : W × (s → ℂ) ↦ x.2 k)).smul_const (w k)))
  exact exists_mul_abs_sub_rpow_le_norm_fderiv_of_eventuallyEq_comp hpΦ hΦ hR
    (.of_forall fun v ↦ hp _) (exists_mul_abs_sub_rpow_le_norm_fderiv (T₁ (g 0)) w (Φ 0))

end TauCeti
