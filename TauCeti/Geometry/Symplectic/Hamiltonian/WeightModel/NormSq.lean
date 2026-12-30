/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.RealExtension

/-!
# The norm square of a map read as the weight model in a chart

Let `F` be a subspace of a finite-dimensional real normed space `𝔱`, let `βₖ ∈ F*`, `k ∈ ι`, be
weights, and let `g : ℂ^ι → 𝔱*`, with `ℂ^ι = ℝ^ι × ℝ^ι`, be `C^n` near `0`, `n ≥ 1`, and read on `F`
as the weight model moment map near `0`: `g = g(0) + μ_β` on `F`. Suppose that the derivative of `g`
at `0` is onto the covectors vanishing on `F`, and vanishes on the vectors whose coordinates of
weight zero vanish. This is how a moment map of a torus reads in the weight chart of the stabilizer
of a point (`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightChart_stabilizer`).

This file shows that for every continuous linear map `T` from `𝔱*` to a real inner product space
`V`, the norm square `‖T ∘ g‖²` is near `0` the polynomial model

`p(a, z) = ‖T g(0) + a + ∑ₖ ‖zₖ‖² wₖ‖²` on `W × ℂ^s`,

composed with a `C^n` map `Φ` with `Φ 0 = 0` whose derivative at `0` has a continuous right inverse
(`TauCeti.exists_eventuallyEq_norm_sq_comp_of_comp_eq_weightMomentMap`). Here `W ⊆ V` is a
finite-dimensional subspace, `s` is the set of coordinates of nonzero weight and `wₖ ∈ V`. The local
analysis of the polynomial `p`, its Łojasiewicz inequality
(`TauCeti.exists_mul_abs_sub_rpow_le_norm_fderiv`) and its minimal degeneracy
(`TauCeti.eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff_and_eq`), therefore passes to the norm
square of a torus moment map.

Choose a left inverse `r` of the inclusion of `F`. Every covector `λ ∈ 𝔱*` splits as
`λ = P λ + (λ|_F) ∘ r`, where `P λ = λ - (λ|_F) ∘ r` vanishes on `F`
(`ContinuousLinearMap.projKerOfRightInverse`). Since `(g - g(0))|_F = μ_β`,

`T g = T g(0) + T P (g - g(0)) + ∑_{βₖ ≠ 0} |zₖ|² wₖ`, with `wₖ = -½ T (βₖ ∘ r)`,

so `W` is the image of `T P` and `Φ = (T P (g - g(0)), (zₖ)_{k ∈ s})`. The derivative of `Φ` at `0`
is onto, by the two hypotheses on the derivative of `g`.

## References

* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (the local normal form of the norm square of a moment map).
-/

public section

open Filter Function Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] {𝔱 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱]
  {F : Submodule ℝ 𝔱} {β : ι → StrongDual ℝ F} {s : Finset ι}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The complex coordinates `zₖ = qₖ + i pₖ`, `k ∈ s`, of `ℂ^ι = ℝ^ι × ℝ^ι`. -/
private noncomputable def complexCoord (s : Finset ι) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] (s → ℂ) :=
  ContinuousLinearMap.pi fun k ↦ complexCoordCLM (k : ι)

omit [Fintype ι] in
private theorem complexCoord_apply (s : Finset ι) (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (k : s) : complexCoord s v k = v.1 k + v.2 k * Complex.I := by
  simp [complexCoord]

omit [Fintype ι] in
private theorem norm_complexCoord_sq (s : Finset ι) (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (k : s) : ‖complexCoord s v k‖ ^ 2 = v.1 k ^ 2 + v.2 k ^ 2 := by
  rw [complexCoord_apply, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- If `λ - λ₀` reads as the weight model `μ_β(v)` on `F`, then for a continuous linear `r : 𝔱 → F`
with `βₖ ∘ r = 0` for `k ∉ s`, `T λ = T λ₀ + T P (λ - λ₀) + ∑_{k ∈ s} |zₖ|² (-½ T (βₖ ∘ r))`, where
`P μ = μ - (μ|_F) ∘ r`. -/
private theorem apply_eq_add_add_sum {r : 𝔱 →L[ℝ] F} (hs : ∀ k ∉ s, (β k).comp r = 0)
    (T : StrongDual ℝ 𝔱 →L[ℝ] V) {lam₀ lam : StrongDual ℝ 𝔱}
    {v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (h : (lam - lam₀).comp F.subtypeL = weightMomentMap β v) :
    T lam = T lam₀ + T (lam - lam₀ - ((lam - lam₀).comp F.subtypeL).comp r) +
      ∑ k : s, ‖complexCoord s v k‖ ^ 2 • ((-(1 / 2) : ℝ) • T ((β k).comp r)) := by
  have hsum : T ((weightMomentMap β v).comp r) =
      ∑ k : s, ‖complexCoord s v k‖ ^ 2 • ((-(1 / 2) : ℝ) • T ((β k).comp r)) := by
    rw [weightMomentMap_comp_eq (s : Set ι) r hs v, weightMomentMap_def]
    simp only [coordRestrict_apply_fst, coordRestrict_apply_snd, norm_complexCoord_sq]
    rw [Finset.sum_finset_coe
      (fun k ↦ (-(1 / 2) * (v.1 k ^ 2 + v.2 k ^ 2) : ℝ) • (β k).comp r) s,
      ← Finset.sum_coe_sort s, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_smul, mul_comm]
  rw [← hsum, ← h, add_assoc, ← map_add, ← map_add, sub_add_cancel, add_sub_cancel]

omit [Fintype ι] in
/-- If `Q` is onto from the covectors vanishing on `F`, `D` is onto the covectors vanishing on `F`
and vanishes on the vectors supported on the coordinates of nonzero weight, and the weights in `s`
are nonzero, then `v ↦ (Q (D v), (zₖ)_{k ∈ s})` is onto. -/
private theorem range_prod_complexCoord_eq_top (hs : ∀ k ∈ s, β k ≠ 0)
    {W : Type*} [AddCommGroup W]
    [Module ℝ W] [TopologicalSpace W] {Q : StrongDual ℝ 𝔱 →L[ℝ] W}
    {D : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] StrongDual ℝ 𝔱}
    (hQ : ∀ w, ∃ a : StrongDual ℝ 𝔱, a.comp F.subtypeL = 0 ∧ Q a = w)
    (hrange : ∀ a : StrongDual ℝ 𝔱, a.comp F.subtypeL = 0 → ∃ v, D v = a)
    (hvan : ∀ v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (∀ k, β k = 0 → v.1 k = 0 ∧ v.2 k = 0) → D v = 0) :
    ((Q ∘L D).prod (complexCoord s)).range = ⊤ := by
  have hQD : Surjective (Q ∘L D) := fun w ↦ by
    obtain ⟨a, ha, rfl⟩ := hQ w
    obtain ⟨v, rfl⟩ := hrange a ha
    exact ⟨v, rfl⟩
  have h := range_prod_coordRestrict_eq_top (A := (s : Set ι)) hQD fun v hv ↦ by
    rw [ContinuousLinearMap.comp_apply,
      hvan v fun k hk ↦ hv k fun hks ↦ hs k (Finset.mem_coe.1 hks) hk, map_zero]
  rw [LinearMap.range_eq_top] at h ⊢
  rintro ⟨w, z⟩
  obtain ⟨v, hv⟩ := h (w, complexEuclideanEquivRealProd (s : Set ι)
    (WithLp.toLp 2 fun k ↦ z ⟨k, Finset.mem_coe.1 k.property⟩))
  have hv₁ : Q (D v) = w := by simpa using congr_arg Prod.fst hv
  have hv₂ : coordRestrict (s : Set ι) v = complexEuclideanEquivRealProd (s : Set ι)
      (WithLp.toLp 2 fun k ↦ z ⟨k, Finset.mem_coe.1 k.property⟩) := by
    simpa using congr_arg Prod.snd hv
  refine ⟨v, Prod.ext (by simpa using hv₁) (funext fun k ↦ ?_)⟩
  have h₁ : v.1 k = (z k).re := by
    rw [← coordRestrict_apply_fst v ⟨k, Finset.mem_coe.2 k.property⟩, hv₂]
    simp
  have h₂ : v.2 k = (z k).im := by
    rw [← coordRestrict_apply_snd v ⟨k, Finset.mem_coe.2 k.property⟩, hv₂]
    simp
  simp [complexCoord_apply, h₁, h₂, Complex.re_add_im]

variable [FiniteDimensional ℝ 𝔱]

/-- **The norm square of a map read as the weight model is the polynomial model near `0`.** Let `F`
be a subspace of a finite-dimensional real normed space `𝔱`, let `βₖ ∈ F*` be weights, and let
`g : ℂ^ι → 𝔱*` be `C^n` at `0`, `n ≠ 0`, with `g = g(0) + μ_β` on `F` near `0`. Suppose that the
derivative of `g` at `0` is onto the covectors vanishing on `F` and vanishes on the vectors whose
coordinates of weight zero vanish. Then for every continuous linear map `T` from `𝔱*` to a real
inner product space `V`, there are a finite-dimensional subspace `W ⊆ V`, a finite set `s` of
coordinates, vectors `wₖ ∈ V` and a `C^n` map `Φ` with `Φ 0 = 0`, whose derivative at `0` has a
continuous right inverse, such that near `0`

`‖T (g v)‖² = ‖T g(0) + a + ∑ₖ ‖zₖ‖² wₖ‖²`, where `(a, z) = Φ v`. -/
theorem exists_eventuallyEq_norm_sq_comp_of_comp_eq_weightMomentMap
    {g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → StrongDual ℝ 𝔱} {n : WithTop ℕ∞}
    (hn : n ≠ 0) (hg : ContDiffAt ℝ n g 0)
    (hgF : ∀ᶠ v in 𝓝 0, (g v - g 0).comp F.subtypeL = weightMomentMap β v)
    (hrange : ∀ a : StrongDual ℝ 𝔱, a.comp F.subtypeL = 0 → ∃ v, fderiv ℝ g 0 v = a)
    (hvan : ∀ v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (∀ k, β k = 0 → v.1 k = 0 ∧ v.2 k = 0) → fderiv ℝ g 0 v = 0)
    (T : StrongDual ℝ 𝔱 →L[ℝ] V) :
    ∃ (W : Submodule ℝ V) (_ : FiniteDimensional ℝ W) (s : Finset ι) (w : s → V)
      (Φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → W × (s → ℂ)) (R : W × (s → ℂ) →L[ℝ]
        EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      Φ 0 = 0 ∧ ContDiffAt ℝ n Φ 0 ∧ fderiv ℝ Φ 0 ∘L R = .id ℝ _ ∧
        (fun v ↦ ‖T (g v)‖ ^ 2) =ᶠ[𝓝 0]
          (fun x : W × (s → ℂ) ↦ ‖T (g 0) + x.1 + ∑ k, ‖x.2 k‖ ^ 2 • w k‖ ^ 2) ∘ Φ := by
  classical
  -- A left inverse `r` of the inclusion of `F`, and the projection `P μ = μ - (μ|_F) ∘ r` onto the
  -- covectors vanishing on `F`.
  obtain ⟨r₀, hr₀⟩ := F.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype F)
  set r : 𝔱 →L[ℝ] F := LinearMap.toContinuousLinearMap r₀
  set ρ : StrongDual ℝ F →L[ℝ] StrongDual ℝ 𝔱 := ContinuousLinearMap.precomp ℝ r
  set res : StrongDual ℝ 𝔱 →L[ℝ] StrongDual ℝ F := ContinuousLinearMap.precomp ℝ F.subtypeL
  have hRI : RightInverse ρ res := fun μ ↦
    ContinuousLinearMap.ext fun η ↦ congr(μ $(congr($hr₀ η)))
  set P := res.projKerOfRightInverse ρ hRI
  set L : StrongDual ℝ 𝔱 →L[ℝ] V := T ∘L (Submodule.subtypeL _) ∘L P
  set W := LinearMap.range (L : StrongDual ℝ 𝔱 →ₗ[ℝ] V)
  set Q : StrongDual ℝ 𝔱 →L[ℝ] W :=
    L.codRestrict W (LinearMap.mem_range_self (L : StrongDual ℝ 𝔱 →ₗ[ℝ] V))
  set s := Finset.univ.filter fun k ↦ β k ≠ 0
  have hs (k) : k ∈ s ↔ β k ≠ 0 := by simp [s]
  set Φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → W × (s → ℂ) :=
    fun v ↦ (Q (g v - g 0), complexCoord s v)
  -- `Q a = T (P a)`, with `P a = a - (a|_F) ∘ r`.
  have hQa (a : StrongDual ℝ 𝔱) : (Q a : V) = T (a - (a.comp F.subtypeL).comp r) := by
    simp only [Q, L, P, ρ, res, ContinuousLinearMap.coe_codRestrict_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.coe_projKerOfRightInverse_apply, ContinuousLinearMap.precomp_apply]
  -- `Φ` is `C^n` with onto derivative at `0`.
  have hΦ : ContDiffAt ℝ n Φ 0 :=
    (Q.contDiff.contDiffAt.comp 0 (hg.sub contDiffAt_const)).prodMk
      (complexCoord s).contDiff.contDiffAt
  have hΦ0 : fderiv ℝ Φ 0 = (Q ∘L fderiv ℝ g 0).prod (complexCoord s) :=
    ((Q.hasFDerivAt.comp 0 ((hg.differentiableAt hn).hasFDerivAt.sub_const (g 0))).prodMk
      (complexCoord s).hasFDerivAt).fderiv
  have hQ (w : W) : ∃ a : StrongDual ℝ 𝔱, a.comp F.subtypeL = 0 ∧ Q a = w := by
    obtain ⟨_, μ, rfl⟩ := w
    refine ⟨P μ, LinearMap.mem_ker.1 (P μ).property, Subtype.ext ?_⟩
    have hPP : P (P μ) = P μ := res.projKerOfRightInverse_apply_idem ρ hRI (P μ)
    simp only [Q, L, ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, hPP, ContinuousLinearMap.coe_coe]
  obtain ⟨R, hR⟩ := (fderiv ℝ Φ 0).exists_rightInverse_of_surjective
    (hΦ0 ▸ range_prod_complexCoord_eq_top (fun k ↦ (hs k).1) hQ hrange hvan)
  refine ⟨W, inferInstance, s, fun k ↦ (-(1 / 2) : ℝ) • T ((β k).comp r), Φ, R, ?_, hΦ, hR, ?_⟩
  · simp [Φ]
  -- Near `0`, `‖T ∘ g‖² = p ∘ Φ`.
  have hβr (k) (hk : k ∉ s) : (β k).comp r = 0 := by
    rw [not_not.1 (mt (hs k).2 hk), ContinuousLinearMap.zero_comp]
  exact hgF.mono fun v hv ↦ by
    simp only [comp_apply, Φ, hQa]
    rw [← apply_eq_add_add_sum hβr T hv]

end TauCeti
