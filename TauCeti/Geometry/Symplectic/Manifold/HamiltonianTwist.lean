/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Hamiltonian
public import TauCeti.Geometry.Symplectic.Manifold.Darboux
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Symplectic.Hamiltonian.Complete
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Dynamics.PeriodicPts.LocalPerturbation
import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Nondegenerate
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Hamiltonian twists of a symplectic surface and nondegenerate periodic orbits

Let `(M, σ)` be a boundaryless Hausdorff symplectic surface and `p` a point of `M`. This file
builds, for every angle `θ`, a **compactly supported Hamiltonian diffeomorphism** `Φ` of `M`,
an element of `Ham_c(M, σ)` (`TauCeti.SmoothForm.compactHamiltonianGroup`), which fixes `p`, is the
identity outside a compact subset of a prescribed neighbourhood of `p`, and whose derivative at
`p` is the rotation by `θ` read through a fixed identification of `T_p M` with `ℂ`
(`IsSymplectic.exists_continuousLinearEquiv_forall_exists_mem_compactHamiltonianGroup`, in the
namespace `TauCeti.SmoothTwoForm` like the other results of this file).

As a consequence, a periodic orbit of a map `φ : M → M` whose linearized return map has determinant
one can be made nondegenerate in all iterates by composing `φ` with such a `Φ`
(`IsSymplectic.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate`). This is the
Hamiltonian form of
`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_isNondegenerateFixedPt_iterate`, which
produces a symplectic diffeomorphism without an isotopy. The perturbation `φ ∘ Φ` differs from `φ`
by the endpoint of a compactly supported Hamiltonian isotopy. So when `φ` is a diffeomorphism, the
mapping tori of `φ` and `φ ∘ Φ` are diffeomorphic over the circle, through that isotopy
(`TauCeti.SmoothMappingTorus.congrDiffeotopy`).

**The construction.** Take a Darboux chart `κ : M → ℂ` centred at `p`, with `κ^* ω = σ` for the
standard area form `ω(z, w) = Re z Im w - Im z Re w` (`TauCeti.stdComplexSymplecticForm`). For a
smooth cutoff `k` equal to the identity near `0` and vanishing on `[ρ² / 4, ∞)`, the function

`f(x) = -(θ / 2) k(‖κ x‖²)`,

extended by `0` outside the chart, is smooth with compact support inside the chart. The time-one
map `Φ` of the flow of its Hamiltonian vector field `X_f`, `ι_{X_f} σ = df`, lies in `Ham_c(M, σ)`
(`TauCeti.SmoothForm.final_globalFlowDiffeotopy_mem_compactHamiltonianGroup`). Near `p`, where
`f = -(θ / 2) ‖κ‖²`, the chart sends `X_f` to the rotation field `z ↦ i θ z`, since
`ω(i θ z, u) = -θ ⟪z, u⟫ = d(-(θ / 2) ‖·‖²)_z (u)`. So the curves `t ↦ κ⁻¹ (exp (i θ t) κ x)` are
integral curves of `X_f`, and `Φ = κ⁻¹ ∘ (exp (i θ) ·) ∘ κ` near `p`. Only countably many angles
make some nonzero power of the perturbed return map have the eigenvalue `1`
(`LinearMap.countable_setOf_exists_det_one_sub_pow_mul_lmul_exp_eq_zero`).

## Main results

* `IsSymplectic.exists_continuousLinearEquiv_forall_exists_mem_compactHamiltonianGroup`:
  compactly supported Hamiltonian twists at `p` realizing every rotation of `T_p M ≅ ℂ`.
* `IsSymplectic.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate`: a compactly
  supported Hamiltonian diffeomorphism supported near a periodic point makes its orbit
  nondegenerate in all iterates.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.2 (Darboux charts) and Section 10.2 (the Hamiltonian group).
-/

public section

noncomputable section

open Complex Filter Function Set Module
open scoped Manifold Topology ContDiff

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]

omit [IsManifold I ∞ M] [I.Boundaryless] in
/-- **A quadratic Hamiltonian in a Darboux chart, cut off.** For a partial diffeomorphism `κ` to
`ℂ` whose target contains the closed disc of radius `ρ / 2` about `0`, some smooth function `f` is
supported over that disc and equals `-(θ / 2) ‖κ ·‖²` near each point over the disc of radius
`ρ / 4`. It is `-(θ / 2) k(‖κ ·‖²)` on the source, extended by `0`, for a cutoff `k` equal to the
identity near `0`. -/
private theorem exists_contMDiff_tsupport_subset_eventuallyEq
    (κ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞) {ρ : ℝ} (hρ : 0 < ρ)
    (hρt : Metric.closedBall 0 (ρ / 2) ⊆ κ.target) (θ : ℝ) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ tsupport f ⊆ κ.symm '' Metric.closedBall 0 (ρ / 2) ∧
      ∀ z ∈ κ.target, ‖z‖ < ρ / 4 → f =ᶠ[𝓝 (κ.symm z)] fun x ↦ -(θ / 2) * ‖κ x‖ ^ 2 := by
  obtain ⟨k, hk, hk_id, hk_zero, -⟩ :=
    exists_contDiff_cutoff_id (r := ρ ^ 2 / 16) (R := ρ ^ 2 / 4) (by nlinarith)
  set h : ℂ → ℝ := fun z ↦ -(θ / 2) * k (‖z‖ ^ 2)
  have hh : ContDiff ℝ ∞ h := contDiff_const.mul (hk.comp (contDiff_norm_sq ℝ))
  set K : Set M := κ.symm '' Metric.closedBall 0 (ρ / 2)
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 _).image_of_continuousOn (κ.symm.contMDiffOn.continuousOn.mono hρt)
  have hKs : K ⊆ κ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact κ.toPartialEquiv.map_target (hρt hz)
  -- Off `K`, either `x` is outside the chart or `‖κ x‖ > ρ / 2`, where `k(‖κ x‖²) = 0`.
  have hfK (x : M) (hx : x ∉ K) : κ.source.indicator (h ∘ κ) x = 0 := by
    by_cases hxs : x ∈ κ.source
    · rw [Set.indicator_of_mem hxs, comp_apply]
      have hC : ρ / 2 < ‖κ x‖ := by
        by_contra hC
        exact hx ⟨κ x, mem_closedBall_zero_iff.2 (not_lt.1 hC), κ.toPartialEquiv.left_inv hxs⟩
      have : ρ ^ 2 / 4 ≤ |‖κ x‖ ^ 2| := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith
      simp only [h, hk_zero _ this, mul_zero]
    · exact Set.indicator_of_notMem hxs _
  have htsupp : tsupport (κ.source.indicator (h ∘ κ)) ⊆ K :=
    closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx (hfK x hxK)) hKc.isClosed
  have hfeq (x : M) (hx : x ∈ κ.source) : κ.source.indicator (h ∘ κ) =ᶠ[𝓝 x] h ∘ κ :=
    eventually_of_mem (κ.open_source.mem_nhds hx) fun y hy ↦ Set.indicator_of_mem hy _
  refine ⟨κ.source.indicator (h ∘ κ), contMDiff_of_tsupport fun x hx ↦ ?_, htsupp,
    fun z hzt hz ↦ ?_⟩
  · exact (hh.contMDiff.contMDiffAt.comp x (κ.contMDiffOn.contMDiffAt
      (κ.open_source.mem_nhds (hKs (htsupp hx))))).congr_of_eventuallyEq
      (hfeq x (hKs (htsupp hx)))
  -- Over the disc of radius `ρ / 4`, `k(‖κ x‖²) = ‖κ x‖²`.
  have hκz : κ (κ.symm z) = z := κ.toPartialEquiv.right_inv hzt
  have hW : IsOpen (κ.source ∩ κ ⁻¹' Metric.ball 0 (ρ / 4)) :=
    κ.contMDiffOn.continuousOn.isOpen_inter_preimage κ.open_source Metric.isOpen_ball
  -- The membership is stated through `κ (κ.symm z)`, which `hκz` rewrites; the preimage elaborates
  -- `κ` through `κ.toPartialEquiv`, a different form of the same function.
  refine eventually_of_mem (hW.mem_nhds ⟨κ.toPartialEquiv.map_target hzt,
    mem_ball_zero_iff.2 (show ‖κ (κ.symm z)‖ < ρ / 4 by rw [hκz]; exact hz)⟩) fun y hy ↦ ?_
  have hy' : |‖κ y‖ ^ 2| ≤ ρ ^ 2 / 16 := by
    have := mem_ball_zero_iff.1 hy.2
    rw [abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (κ y)]
  rw [hfeq y hy.1 |>.eq_of_nhds, comp_apply]
  simp only [h, hk_id _ hy']

omit [I.Boundaryless] [T2Space M] in
/-- **The Hamiltonian vector field of `-(θ / 2) ‖κ ·‖²` in a Darboux chart.** If `κ` is a Darboux
chart to `ℂ` with its standard area form and `f = -(θ / 2) ‖κ ·‖²` near `κ⁻¹ z`, the chart sends the
Hamiltonian vector field of `f` at `κ⁻¹ z` to the rotation field `i θ z`, since
`ω(i θ z, u) = -θ ⟪z, u⟫ = d(-(θ / 2) ‖·‖²)_z (u)`. -/
private theorem hamiltonianVectorField_symm_eq_of_darbouxChart [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {κ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞}
    (hκσ : ∀ x ∈ κ.source, ∀ v w : TangentSpace I x,
      σ.eval₂ x v w = stdComplexSymplecticForm (mvfderiv I κ x v) (mvfderiv I κ x w))
    {f : M → ℝ} {θ : ℝ} {z : ℂ} (hzt : z ∈ κ.target)
    (hf : f =ᶠ[𝓝 (κ.symm z)] fun x ↦ -(θ / 2) * ‖κ x‖ ^ 2) :
    σ.hamiltonianVectorField f (κ.symm z) =
      mfderiv 𝓘(ℝ, ℂ) I κ.symm z (Complex.I * (θ : ℂ) * z) := by
  have hys : κ.symm z ∈ κ.source := κ.toPartialEquiv.map_target hzt
  have hκz : κ (κ.symm z) = z := κ.toPartialEquiv.right_inv hzt
  -- `f = q ∘ κ` near `κ⁻¹ z`, with `dq_z = -(θ / 2) • 2 ⟪z, ·⟫`.
  set q : ℂ → ℝ := fun u ↦ -(θ / 2) * ‖u‖ ^ 2
  have hq : HasFDerivAt q ((-(θ / 2)) • (2 • innerSL ℝ z)) (κ (κ.symm z)) := by
    rw [hκz]
    exact ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul (-(θ / 2))
  have hd : HasMFDerivAt I 𝓘(ℝ) (fun x ↦ -(θ / 2) * ‖κ x‖ ^ 2) (κ.symm z)
      (((-(θ / 2)) • (2 • innerSL ℝ z)).comp (mfderiv I 𝓘(ℝ, ℂ) κ (κ.symm z))) :=
    (hasMFDerivAt_iff_hasFDerivAt.2 hq).comp _ (κ.mdifferentiableAt (by simp) hys).hasMFDerivAt
  have hκκ : mfderiv I 𝓘(ℝ, ℂ) κ (κ.symm z)
      (mfderiv 𝓘(ℝ, ℂ) I κ.symm z (Complex.I * (θ : ℂ) * z)) = Complex.I * (θ : ℂ) * z :=
    κ.mfderiv_apply_mfderiv_symm_apply (by simp) hzt _
  refine (hamiltonianVectorField_eq_iff_of_isInvertible_flat
    (hσ.isInvertible_flat _)).2 fun w ↦ ?_
  rw [hf.mvfderiv_eq, mvfderiv_apply_eq_mfderiv_apply, hd.mfderiv, hκσ _ hys,
    mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply, hκκ]
  set u : ℂ := mfderiv I 𝓘(ℝ, ℂ) κ (κ.symm z) w
  have key : stdComplexSymplecticForm (Complex.I * (θ : ℂ) * z) u =
      ((-(θ / 2)) • (2 • innerSL ℝ z)) u := by
    rw [stdComplexSymplecticForm_apply]
    simp [Complex.inner]
    ring
  -- The goal is `key` with the coercion of `stdComplexSymplecticForm` unfolded and the composite
  -- applied to `w`; `rw` cannot reach it through the synonym `TangentSpace 𝓘(ℝ, ℂ) _` of `ℂ`.
  exact key

/-- **Rotation curves in a Darboux chart.** If a complete vector field `X` is sent by a chart `κ` to
the rotation field `i θ z` over the disc of radius `r` about `0`, its flow at time one rotates the
points over that disc by the angle `θ` in the coordinate `κ`: the curves
`t ↦ κ⁻¹ (exp (i θ t) κ x)` stay over the disc and are integral curves of `X`. -/
private theorem globalFlow_one_eq_of_darbouxChart [FiniteDimensional ℝ E]
    {κ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞} {X : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField X) {θ r : ℝ}
    (hX : ∀ z : ℂ, ‖z‖ < r → z ∈ κ.target ∧
      X (κ.symm z) = mfderiv 𝓘(ℝ, ℂ) I κ.symm z (Complex.I * (θ : ℂ) * z))
    {x : M} (hxs : x ∈ κ.source) (hx : ‖κ x‖ < r) :
    globalFlow X hv hc 1 x = κ.symm (exp (θ * Complex.I) * κ x) := by
  set c : ℝ → ℂ := fun t ↦ exp ((θ * t : ℝ) * Complex.I) * κ x
  have hcn (t : ℝ) : ‖c t‖ = ‖κ x‖ := by
    simp only [c, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hγ : IsMIntegralCurve (κ.symm ∘ c) X := by
    intro t
    have hct := hX (c t) (by rw [hcn]; exact hx)
    have hcd : HasDerivAt c (Complex.I * (θ : ℂ) * c t) t := by
      have h₁ : HasDerivAt (fun t : ℝ ↦ ((θ * t : ℝ) : ℂ) * Complex.I) (θ * Complex.I) t := by
        simpa using (((hasDerivAt_id t).const_mul θ).ofReal_comp).mul_const Complex.I
      convert (h₁.cexp).mul_const (κ x) using 1
      simp only [c]
      ring
    refine ((κ.symm.mdifferentiableAt (by simp) hct.1).hasMFDerivAt.comp t
      (hasMFDerivAt_iff_hasFDerivAt.2 hcd.hasFDerivAt)).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)
    -- Both sides are evaluated at `1`, where `toSpanSingleton` and `smulRight 1` are `1 • ·`; the
    -- tangent spaces of `ℝ` and `ℂ` are type synonyms, which block the `simp` lemmas for these.
    change mfderiv 𝓘(ℝ, ℂ) I κ.symm (c t) ((1 : ℝ) • (Complex.I * (θ : ℂ) * c t)) =
      (1 : ℝ) • X (κ.symm (c t))
    rw [one_smul, one_smul, hct.2]
  have hγ0 : (κ.symm ∘ c) 0 = x := by simp [c, κ.toPartialEquiv.left_inv hxs]
  have h₁ := globalFlow_eq_of_isMIntegralCurve hv hc hγ 1
  rw [hγ0] at h₁
  rw [h₁]
  simp [c]

/-- **A Hamiltonian twist in a Darboux chart.** Let `κ` be a Darboux chart to `ℂ` for a symplectic
form `σ`, and let the disc of radius `ρ` about `0` lie in its target, over `U`. For every angle `θ`
some element of `Ham_c(M, σ)` is the identity outside a compact subset of `U`, and agrees with the
rotation `κ⁻¹ ∘ (exp (i θ) ·) ∘ κ` over the disc of radius `ρ / 4`: the time-one map of the
Hamiltonian flow of a function equal to `-(θ / 2) ‖κ ·‖²` there and supported over the disc of
radius `ρ / 2`. -/
private theorem exists_mem_compactHamiltonianGroup_of_darbouxChart [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {κ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞}
    (hκσ : ∀ x ∈ κ.source, ∀ v w : TangentSpace I x,
      σ.eval₂ x v w = stdComplexSymplecticForm (mvfderiv I κ x v) (mvfderiv I κ x w))
    {U : Set M} {ρ : ℝ} (hρ : 0 < ρ) (hρV : ∀ z : ℂ, ‖z‖ < ρ → z ∈ κ.target ∧ κ.symm z ∈ U)
    (θ : ℝ) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ,
      (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧
        ∀ x ∈ κ.source, ‖κ x‖ < ρ / 4 → Φ x = κ.symm (exp (θ * Complex.I) * κ x) := by
  have hCρ (z : ℂ) (hz : z ∈ Metric.closedBall 0 (ρ / 2)) : ‖z‖ < ρ :=
    lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz) (half_lt_self hρ)
  obtain ⟨f, hfs, hfK, hfq⟩ := exists_contMDiff_tsupport_subset_eventuallyEq κ hρ
    (fun z hz ↦ (hρV z (hCρ z hz)).1) θ
  set K : Set M := κ.symm '' Metric.closedBall 0 (ρ / 2)
  have hKc : IsCompact K := (isCompact_closedBall 0 _).image_of_continuousOn
    (κ.symm.contMDiffOn.continuousOn.mono fun z hz ↦ (hρV z (hCρ z hz)).1)
  have hKU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hρV z (hCρ z hz)).2
  have hfc : HasCompactSupport f := hKc.of_isClosed_subset (isClosed_tsupport f) hfK
  -- The flow of the Hamiltonian vector field `X` of `f`, a complete smooth field.
  have hnd : σ.IsNondegenerate := hσ.isNondegenerate
  let X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
    ⟨σ.hamiltonianVectorField f, hnd.contMDiff_hamiltonianVectorField le_rfl (by simpa using hfs)⟩
  have hX : σ.IsHamiltonianVectorField f X :=
    isHamiltonianVectorField_hamiltonianVectorField_of_isInvertible hnd.isInvertible_flat f
  have hc : IsCompleteVectorField X :=
    hnd.isCompleteVectorField_hamiltonianVectorField_of_hasCompactSupport (hfs.of_le (by simp)) hfc
  have hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    X.contMDiff.of_le (by simp)
  refine ⟨(globalFlowDiffeotopy le_top X.contMDiff hc 1).final,
    SmoothForm.final_globalFlowDiffeotopy_mem_compactHamiltonianGroup hσ.isClosed hnd hfs hfc hX
      hc 1, ⟨K, hKc, hKU, fun x hx ↦ ?_⟩, fun x hxs hx ↦ ?_⟩
  · rw [Diffeotopy.final_apply]
    exact globalFlowDiffeotopy_apply_of_eq_zero le_top X.contMDiff hc 1
      (hX.apply_eq_zero_of_notMem_tsupport hnd fun h' ↦ hx (hfK h')) 1
  -- Over the disc of radius `ρ / 4` the chart sends `X` to the rotation field `z ↦ i θ z`.
  rw [Diffeotopy.final_apply, globalFlowDiffeotopy_apply, one_mul, ← globalFlow_apply hv hc]
  refine globalFlow_one_eq_of_darbouxChart hv hc (fun z hz ↦ ?_) hxs hx
  have hzt : z ∈ κ.target := (hρV z (by linarith)).1
  exact ⟨hzt, hamiltonianVectorField_symm_eq_of_darbouxChart hnd hκσ hzt (hfq z hzt hz)⟩

/-- **Hamiltonian twists of a surface at a point.** Let `(M, σ)` be a boundaryless Hausdorff
symplectic surface, `p` a point and `U` a neighbourhood of `p`. There is a real-linear
identification `L` of `T_p M` with `ℂ` such that, for every angle `θ`, some element `Φ` of the
compactly supported Hamiltonian group `Ham_c(M, σ)` fixes `p` and every point outside a compact
subset of `U`, and has derivative at `p` the rotation by `θ` read through `L`. -/
theorem IsSymplectic.exists_continuousLinearEquiv_forall_exists_mem_compactHamiltonianGroup
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (hE : finrank ℝ E = 2) {p : M} {U : Set M}
    (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ L : TangentSpace I p ≃L[ℝ] ℂ, ∀ θ : ℝ, ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ,
      (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧ Φ p = p ∧
      HasMFDerivAt I I Φ p ((L.symm : ℂ →L[ℝ] TangentSpace I p).comp
        ((exp (θ * Complex.I) • ContinuousLinearMap.id ℝ ℂ).comp
          (L : TangentSpace I p →L[ℝ] ℂ))) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  -- Darboux coordinates `κ` at `p`, with values in `ℂ` and its standard area form.
  obtain ⟨κ, hpκ, hκp, hκσ⟩ :=
    hσ.exists_darbouxChart_of_symplecticForm_of_finrank_eq_of_isInteriorPoint
      (by rw [Complex.finrank_real_complex, hE]) stdComplexSymplecticForm
      (BoundarylessManifold.isInteriorPoint (I := I) (x := p))
  have hl : κ.symm (κ p) = p := κ.toPartialEquiv.left_inv hpκ
  have hκt : κ p ∈ κ.target := κ.toPartialEquiv.map_source hpκ
  -- A disc about `0` in the coordinates `κ`, lying over `U`.
  obtain ⟨ρ, hρ, hρV⟩ : ∃ ρ > 0, ∀ z : ℂ, ‖z‖ < ρ → z ∈ κ.target ∧ κ.symm z ∈ U := by
    have hV : IsOpen (κ.target ∩ κ.symm ⁻¹' U) :=
      κ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage κ.open_target hU
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hV 0
      ⟨by rw [← hκp]; exact hκt, by rw [mem_preimage, ← hκp, hl]; exact hpU⟩
    exact ⟨ρ, hρ, fun z hz ↦ hball (by simpa using hz)⟩
  -- The identification `L = dκ_p`, with inverse `dκ⁻¹_{κ p}`.
  set L : TangentSpace I p ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofContinuousLinearMap
    (mfderiv I 𝓘(ℝ, ℂ) κ p) (mfderiv 𝓘(ℝ, ℂ) I κ.symm (κ p))
    (ContinuousLinearMap.ext fun y ↦ by
      have h := κ.mfderiv_apply_mfderiv_symm_apply (by simp) hκt y
      rwa [hl] at h)
    (ContinuousLinearMap.ext (κ.mfderiv_symm_apply_mfderiv_apply (by simp) hpκ))
  refine ⟨L, fun θ ↦ ?_⟩
  obtain ⟨Φ, hΦ, hΦK, hΦrot⟩ := exists_mem_compactHamiltonianGroup_of_darbouxChart hσ hκσ hρ hρV θ
  -- Near `p`, `Φ` is the rotation by `θ` in the coordinate `κ`.
  have hW : IsOpen (κ.source ∩ κ ⁻¹' Metric.ball 0 (ρ / 4)) :=
    κ.contMDiffOn.continuousOn.isOpen_inter_preimage κ.open_source Metric.isOpen_ball
  have heq : ⇑Φ =ᶠ[𝓝 p] fun x ↦ κ.symm (exp (θ * Complex.I) * κ x) :=
    eventually_of_mem (hW.mem_nhds ⟨hpκ, by simp [hκp, hρ]⟩) fun x hx ↦
      hΦrot x hx.1 (by simpa using hx.2)
  have hΦp : Φ p = p := by
    rw [hΦrot p hpκ (by simp [hκp, hρ]), hκp, mul_zero, ← hκp, hl]
  refine ⟨Φ, hΦ, hΦK, hΦp, ?_⟩
  have hs : HasMFDerivAt 𝓘(ℝ, ℂ) I κ.symm (exp (θ * Complex.I) * κ p)
      (mfderiv 𝓘(ℝ, ℂ) I κ.symm (κ p)) := by
    rw [hκp, mul_zero, ← hκp]
    exact (κ.symm.mdifferentiableAt (by simp) hκt).hasMFDerivAt
  have hm : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ exp (θ * Complex.I) * z) (κ p)
      (exp (θ * Complex.I) • ContinuousLinearMap.id ℝ ℂ) :=
    hasMFDerivAt_iff_hasFDerivAt.2
      (((hasFDerivAt_id (𝕜 := ℝ) (κ p)).const_mul (exp (θ * Complex.I))).congr_fderiv
        (by ext; simp))
  exact (hs.comp p (hm.comp p (κ.mdifferentiableAt (by simp) hpκ).hasMFDerivAt))
    |>.congr_of_eventuallyEq heq

/-- **Making a periodic orbit nondegenerate in all iterates by a Hamiltonian twist.** Let
`(M, σ)` be a boundaryless Hausdorff symplectic surface and `p` a periodic point of period `k > 0`
of a map `φ : M → M`, whose linearized return map `A`, the derivative of `φ^[k]` at `p`, has
determinant one, as for an area-preserving map. Let `U` be a neighbourhood of `p` containing no
other point of its orbit. Then some element `Φ` of the compactly supported Hamiltonian group
`Ham_c(M, σ)`, fixing `p` and every point outside a compact subset of `U`, makes the orbit
nondegenerate in all iterates: `p` is a nondegenerate fixed point of `(φ ∘ Φ)^[k * n]` for every
`n > 0`. Since `Φ` preserves `σ`, the perturbed map `φ ∘ Φ` is area preserving whenever `φ` is,
and it differs from `φ` by the endpoint of a compactly supported Hamiltonian isotopy. -/
theorem IsSymplectic.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (hE : finrank ℝ E = 2)
    {φ : M → M} {p : M} {k : ℕ} (hk : 0 < k) (hp : φ^[k] p = p)
    {A : TangentSpace I p →L[ℝ] TangentSpace I p} (hA : HasMFDerivAt I I φ^[k] p A)
    (hdet : LinearMap.det (A : TangentSpace I p →ₗ[ℝ] TangentSpace I p) = 1)
    (hφ : ∀ j < k, ContinuousAt φ (φ^[j] p)) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U)
    (horb : ∀ j, 0 < j → j < k → φ^[j] p ∉ U) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ,
      (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧ Φ p = p ∧
      ∀ n, 0 < n → IsNondegenerateFixedPt I (φ ∘ Φ)^[k * n] p := by
  obtain ⟨L, hL⟩ :=
    hσ.exists_continuousLinearEquiv_forall_exists_mem_compactHamiltonianGroup hE hU hpU
  -- The return map read in `ℂ` through `L`, and an angle `θ` such that no nonzero power of the
  -- rotation by `θ` followed by it has the eigenvalue `1`; all but countably many angles do.
  set B : Module.End ℝ ℂ := (L.toLinearEquiv : TangentSpace I p →ₗ[ℝ] ℂ) ∘ₗ
    (A : TangentSpace I p →ₗ[ℝ] TangentSpace I p) ∘ₗ
      (L.toLinearEquiv.symm : ℂ →ₗ[ℝ] TangentSpace I p)
  have hB : LinearMap.det B = 1 := by rw [LinearMap.det_conj, hdet]
  obtain ⟨θ, hθ⟩ :=
    ((LinearMap.countable_setOf_exists_det_one_sub_pow_mul_lmul_exp_eq_zero hB).dense_compl
      ℝ).nonempty
  obtain ⟨Φ, hΦH, ⟨K, hKc, hKU, hΦK⟩, hΦp, hΦd⟩ := hL θ
  refine ⟨Φ, hΦH, ⟨K, hKc, hKU, hΦK⟩, hΦp, fun n hn ↦ ?_⟩
  -- The return map of `φ ∘ Φ` at `p` is `A` composed with the derivative of `Φ`.
  have hid (j : ℕ) (hj : 0 < j) (hjk : j < k) : ⇑Φ =ᶠ[𝓝 (φ^[j] p)] id :=
    eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds fun h ↦ horb j hj hjk (hKU h)) hΦK
  have heq : (φ ∘ Φ)^[k] =ᶠ[𝓝 p] φ^[k] ∘ Φ :=
    iterate_comp_eventuallyEq_of_eventuallyEq_id hk hΦp Φ.continuous.continuousAt hφ hid
  have hT := ((by rw [hΦp]; exact hA : HasMFDerivAt I I φ^[k] (Φ p) A).comp p
    hΦd).congr_of_eventuallyEq heq
  have hfix : IsFixedPt (φ ∘ Φ)^[k] p := by
    rw [IsFixedPt, heq.eq_of_nhds, comp_apply, hΦp, hp]
  rw [iterate_mul, isNondegenerateFixedPt_iterate_iff hT hfix]
  intro v hv
  -- `L` conjugates the return map to the rotation by `θ` followed by `B`.
  set Bθ : Module.End ℝ ℂ := B * Algebra.lmul ℝ ℂ (exp (θ * Complex.I))
  set D : TangentSpace I p →L[ℝ] TangentSpace I p :=
    A.comp ((L.symm : ℂ →L[ℝ] TangentSpace I p).comp
      ((exp (θ * Complex.I) • ContinuousLinearMap.id ℝ ℂ).comp (L : TangentSpace I p →L[ℝ] ℂ)))
  have hD : L.toLinearEquiv.conjAlgEquiv ℝ (D : Module.End ℝ (TangentSpace I p)) = Bθ := by
    ext z
    simp [D, Bθ, B]
  have hpow (u : TangentSpace I p) : L ((D ^ n) u) = (Bθ ^ n) (L u) := by
    rw [← hD, ← map_pow, LinearEquiv.conjAlgEquiv_apply, ← ContinuousLinearMap.toLinearMap_pow]
    simp [-ContinuousLinearMap.toLinearMap_pow]
  have hinj : Injective ((1 : Module.End ℝ ℂ) - Bθ ^ n) := by
    have hdet : LinearMap.det ((1 : Module.End ℝ ℂ) - Bθ ^ n) ≠ 0 := fun h ↦ hθ ⟨n, hn.ne', h⟩
    exact ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))).1
  have hLv : L v = 0 := hinj <| by
    rw [map_zero, LinearMap.sub_apply, ← hpow, one_apply_eq_self, sub_eq_zero]
    exact congrArg L hv.symm
  simpa using hLv

end SmoothTwoForm

end TauCeti
