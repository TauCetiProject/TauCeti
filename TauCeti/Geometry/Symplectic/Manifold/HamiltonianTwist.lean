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
import TauCeti.Dynamics.PeriodicPts.LocalPerturbation
import TauCeti.Geometry.Symplectic.Hamiltonian.Complete
import TauCeti.Geometry.Symplectic.Hamiltonian.RadialTwist
import TauCeti.Geometry.Symplectic.Manifold.ReturnMapPerturbation
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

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

Twists at distinct orbits can be supported away from each other's orbits, so finitely many
periodic orbits are made nondegenerate in all iterates by a single element of `Ham_c(M, σ)`, the
product of one twist at a point of each orbit, which fixes the points of these orbits
(`IsSymplectic.exists_mem_compactHamiltonianGroup_forall_isNondegenerateFixedPt_iterate`).

**The construction.** Take a Darboux chart `κ : M → ℂ` centred at `p`, with `κ^* ω = σ` for the
standard area form `ω(z, w) = Re z Im w - Im z Re w` (`TauCeti.stdComplexSymplecticForm`). For a
smooth cutoff `k` equal to the identity near `0` and vanishing on `[ρ² / 4, ∞)`, the function

`f(x) = -(θ / 2) k(‖κ x‖²)`,

the radial Hamiltonian of the profile `θ k` (`TauCeti.radialHamiltonian`) read in the chart and
extended by `0` outside it, is smooth with compact support inside the chart. The time-one
map `Φ` of the flow of its Hamiltonian vector field `X_f`, `ι_{X_f} σ = df`, lies in `Ham_c(M, σ)`
(`TauCeti.SmoothForm.final_globalFlowDiffeotopy_mem_compactHamiltonianGroup`). Near `p`, where
`f = -(θ / 2) ‖κ‖²`, the chart sends `X_f` to the rotation field `z ↦ i θ z`, the Hamiltonian
vector field of the radial Hamiltonian on `ℂ`
(`TauCeti.hamiltonianVectorField_radialHamiltonian`). So the curves `t ↦ κ⁻¹ (exp (i θ t) κ x)` are
integral curves of `X_f`, and `Φ = κ⁻¹ ∘ (exp (i θ) ·) ∘ κ` near `p`, so its derivative at `p` is
the rotation by `θ` read through `dκ_p`
(`PartialDiffeomorph.exists_pos_continuousLinearEquiv_forall_hasMFDerivAt_rotation`). Only
countably many angles make some nonzero power of the perturbed return map have the eigenvalue `1`
(`TauCeti.exists_forall_isNondegenerateFixedPt_iterate_comp`).

## Main results

* `IsSymplectic.exists_continuousLinearEquiv_forall_exists_mem_compactHamiltonianGroup`:
  compactly supported Hamiltonian twists at `p` realizing every rotation of `T_p M ≅ ℂ`.
* `IsSymplectic.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate`: a compactly
  supported Hamiltonian diffeomorphism supported near a periodic point makes its orbit
  nondegenerate in all iterates.
* `IsSymplectic.exists_mem_compactHamiltonianGroup_forall_isNondegenerateFixedPt_iterate`: one
  compactly supported Hamiltonian diffeomorphism makes finitely many periodic orbits nondegenerate
  in all iterates at once.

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
supported over that disc and equals the radial Hamiltonian `-(θ / 2) ‖κ ·‖²` near each point over
the disc of radius `ρ / 4`. It is the radial Hamiltonian `-(θ / 2) k(‖κ ·‖²)` of the profile `θ k`
on the source, extended by `0`, for a cutoff `k` equal to the identity near `0`. -/
private theorem exists_contMDiff_tsupport_subset_eventuallyEq
    (κ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞) {ρ : ℝ} (hρ : 0 < ρ)
    (hρt : Metric.closedBall 0 (ρ / 2) ⊆ κ.target) (θ : ℝ) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ tsupport f ⊆ κ.symm '' Metric.closedBall 0 (ρ / 2) ∧
      ∀ z ∈ κ.target, ‖z‖ < ρ / 4 →
        f =ᶠ[𝓝 (κ.symm z)] radialHamiltonian (fun s ↦ θ * s) 0 ∘ κ := by
  obtain ⟨k, hk, hk_id, hk_zero, -⟩ :=
    exists_contDiff_cutoff_id (r := ρ ^ 2 / 16) (R := ρ ^ 2 / 4) (by nlinarith)
  set h : ℂ → ℝ := radialHamiltonian (fun s ↦ θ * k s) 0
  have hh : ContDiff ℝ ∞ h := contDiff_radialHamiltonian (contDiff_const.mul hk) 0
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
      simp only [h, radialHamiltonian_apply, sub_zero, hk_zero _ this, mul_zero, neg_zero,
        zero_div]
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
  rw [hfeq y hy.1 |>.eq_of_nhds]
  simp only [h, comp_apply, radialHamiltonian_apply, sub_zero, hk_id _ hy']

omit [I.Boundaryless] [T2Space M] in
/-- **The Hamiltonian vector field of `-(θ / 2) ‖κ ·‖²` in a Darboux chart.** If `κ` is a Darboux
chart to `ℂ` with its standard area form and `f` is the radial Hamiltonian `-(θ / 2) ‖κ ·‖²` near
`κ⁻¹ z`, the chart sends the Hamiltonian vector field of `f` at `κ⁻¹ z` to the rotation field
`i θ z`, the Hamiltonian vector field of that radial Hamiltonian on `ℂ`. -/
private theorem hamiltonianVectorField_symm_eq_of_darbouxChart [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {κ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞}
    (hκσ : ∀ x ∈ κ.source, ∀ v w : TangentSpace I x,
      σ.eval₂ x v w = stdComplexSymplecticForm (mvfderiv I κ x v) (mvfderiv I κ x w))
    {f : M → ℝ} {θ : ℝ} {z : ℂ} (hzt : z ∈ κ.target)
    (hf : f =ᶠ[𝓝 (κ.symm z)] radialHamiltonian (fun s ↦ θ * s) 0 ∘ κ) :
    σ.hamiltonianVectorField f (κ.symm z) =
      mfderiv 𝓘(ℝ, ℂ) I κ.symm z (Complex.I * (θ : ℂ) * z) := by
  have hys : κ.symm z ∈ κ.source := κ.toPartialEquiv.map_target hzt
  have hκz : κ (κ.symm z) = z := κ.toPartialEquiv.right_inv hzt
  -- `f = q ∘ κ` near `κ⁻¹ z`, for the radial Hamiltonian `q` with `dq_z = -θ ⟪z, ·⟫`.
  set q : ℂ → ℝ := radialHamiltonian (fun s ↦ θ * s) 0
  have hG : HasDerivAt (fun s : ℝ ↦ θ * s) θ (‖z - 0‖ ^ 2) :=
    ((hasDerivAt_id' _).const_mul θ).congr_deriv (mul_one θ)
  have hq : HasFDerivAt q (-θ • innerSL ℝ (z - 0)) (κ (κ.symm z)) := by
    rw [hκz]
    exact hasFDerivAt_radialHamiltonian hG
  have hd : HasMFDerivAt I 𝓘(ℝ) (q ∘ κ) (κ.symm z)
      ((-θ • innerSL ℝ (z - 0)).comp (mfderiv I 𝓘(ℝ, ℂ) κ (κ.symm z))) :=
    (hasMFDerivAt_iff_hasFDerivAt.2 hq).comp _ (κ.mdifferentiableAt (by simp) hys).hasMFDerivAt
  have hκκ : mfderiv I 𝓘(ℝ, ℂ) κ (κ.symm z)
      (mfderiv 𝓘(ℝ, ℂ) I κ.symm z (Complex.I * (θ : ℂ) * z)) = Complex.I * (θ : ℂ) * z :=
    κ.mfderiv_apply_mfderiv_symm_apply (by simp) hzt _
  refine (hamiltonianVectorField_eq_iff_of_isInvertible_flat
    (hσ.isInvertible_flat _)).2 fun w ↦ ?_
  rw [hf.mvfderiv_eq, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hd.mfderiv, hκσ _ hys,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hκκ]
  set u : ℂ := mfderiv I 𝓘(ℝ, ℂ) κ (κ.symm z) w
  -- On `ℂ`, `i θ z` is the Hamiltonian vector field of `q` at `z`.
  have key : stdComplexSymplecticForm (Complex.I * (θ : ℂ) * z) u =
      (-θ • innerSL ℝ (z - 0)) u := by
    rw [← (hasFDerivAt_radialHamiltonian hG).fderiv,
      ← stdComplexSymplecticForm.apply_hamiltonianVectorField,
      hamiltonianVectorField_radialHamiltonian hG.differentiableAt, hG.deriv, sub_zero]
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
  -- A disc about `0` in the coordinates `κ` lying over `U`, and the identification `L = dκ_p`.
  obtain ⟨ρ, hρ, hρV, L, hL⟩ := κ.exists_pos_continuousLinearEquiv_forall_hasMFDerivAt_rotation
    (ContinuousLinearEquiv.refl ℝ ℂ) hpκ hκp hU hpU
  refine ⟨L, fun θ ↦ ?_⟩
  obtain ⟨Φ, hΦ, hΦK, hΦrot⟩ := exists_mem_compactHamiltonianGroup_of_darbouxChart hσ hκσ hρ hρV θ
  -- Near `p`, `Φ` is the rotation by `θ` in the coordinate `κ`.
  have hW : IsOpen (κ.source ∩ κ ⁻¹' Metric.ball 0 (ρ / 4)) :=
    κ.contMDiffOn.continuousOn.isOpen_inter_preimage κ.open_source Metric.isOpen_ball
  exact ⟨Φ, hΦ, hΦK, hL θ Φ <| eventually_of_mem (hW.mem_nhds ⟨hpκ, by simp [hκp, hρ]⟩)
    fun x hx ↦ hΦrot x hx.1 (by simpa using hx.2)⟩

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
  exact exists_forall_isNondegenerateFixedPt_iterate_comp (· ∈ SmoothForm.compactHamiltonianGroup σ)
    hk hp hA hdet hφ horb L hL

/-- The inductive step of
`IsSymplectic.exists_mem_compactHamiltonianGroup_forall_isNondegenerateFixedPt_iterate`. Let `O`
be a finite set of orbit points and `Φt ∈ Ham_c(M, σ)` fix `O`, be supported away from the points
of `O` other than the `p i`, `i ∈ t`, and make the orbits of these `p i` nondegenerate. If `a ∉ t`
indexes a periodic point whose orbit lies in `O` and avoids the `p i`, `i ∈ t`, and their orbits
avoid `p a`, then a twist at `p a` composed with `Φt` makes the orbits of the `p i`,
`i ∈ insert a t`, nondegenerate. -/
private theorem exists_mul_mem_compactHamiltonianGroup_insert [DecidableEq M] {ι : Type*}
    [DecidableEq ι] {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (hE : finrank ℝ E = 2)
    {φ : M → M} {p : ι → M} {k : ι → ℕ} {O : Finset M} {t : Finset ι} {a : ι} {U : Set M}
    (hU : IsOpen U) (haU : p a ∈ U) (hk : 0 < k a) (hp : φ^[k a] (p a) = p a)
    {A : TangentSpace I (p a) →L[ℝ] TangentSpace I (p a)} (hA : HasMFDerivAt I I φ^[k a] (p a) A)
    (hdet : LinearMap.det (A : TangentSpace I (p a) →ₗ[ℝ] TangentSpace I (p a)) = 1)
    (hmin : ∀ j, 0 < j → j < k a → φ^[j] (p a) ≠ p a)
    (hφ : ∀ i ∈ insert a t, ∀ j, ContinuousAt φ (φ^[j] (p i)))
    (hOa : ∀ j, φ^[j] (p a) ∈ O \ t.image p) (hOt : ∀ i ∈ t, ∀ j, φ^[j] (p i) ∈ O.erase (p a))
    {Φt : M ≃ₘ⟮I, I⟯ M} (hΦt : Φt ∈ SmoothForm.compactHamiltonianGroup σ) {Kt : Set M}
    (hKt : IsCompact Kt) (hKtU : Kt ⊆ U \ ↑(O \ t.image p)) (hΦtK : ∀ x ∉ Kt, Φt x = x)
    (hΦtO : ∀ x ∈ O, Φt x = x)
    (hΦt_nd : ∀ i ∈ t, ∀ n, 0 < n → IsNondegenerateFixedPt I (φ ∘ Φt)^[k i * n] (p i)) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ,
      (∃ K, IsCompact K ∧ K ⊆ U \ ↑(O \ (insert a t).image p) ∧ ∀ x ∉ K, Φ x = x) ∧
      (∀ x ∈ O, Φ x = x) ∧
      ∀ i ∈ insert a t, ∀ n, 0 < n → IsNondegenerateFixedPt I (φ ∘ Φ)^[k i * n] (p i) := by
  have ha : a ∈ insert a t := Finset.mem_insert_self a t
  have hO (i) (hi : i ∈ insert a t) (j : ℕ) : φ^[j] (p i) ∈ O := by
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [(Finset.mem_sdiff.1 (hOa j)).1, Finset.mem_of_mem_erase (hOt i hi j)]
  -- `Φt` fixes `O`, so the orbits of `φ ∘ Φt` through the `p i` are those of `φ`.
  have horb (i) (hi : i ∈ insert a t) (j : ℕ) : (φ ∘ Φt)^[j] (p i) = φ^[j] (p i) :=
    Function.iterate_comp_apply_eq_of_forall_apply_iterate_eq fun l _ ↦ hΦtO _ (hO i hi l)
  have hcont (i) (hi : i ∈ insert a t) (j : ℕ) :
      ContinuousAt (φ ∘ Φt) ((φ ∘ Φt)^[j] (p i)) := by
    rw [horb i hi]
    exact (hφ i hi j).comp_of_eq Φt.continuous.continuousAt (hΦtO _ (hO i hi j))
  -- Near the orbit of `p a`, `Φt` is the identity, so the return map of `p a` is unchanged.
  have hA' : HasMFDerivAt I I (φ ∘ Φt)^[k a] (p a) A := hA.congr_of_eventuallyEq <|
    Function.iterate_comp_eventuallyEq_iterate (fun j _ ↦ hφ a ha j) fun j _ ↦
      eventually_of_mem (hKt.isClosed.isOpen_compl.mem_nhds fun h ↦ (hKtU h).2 (hOa j)) hΦtK
  -- A twist at `p a`, supported away from the other points of `O`.
  obtain ⟨Φa, hΦa, ⟨Ka, hKa, hKaU, hΦaK⟩, hΦa_a, hΦa_nd⟩ :=
    hσ.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate hE hk
      (by rw [horb a ha]; exact hp) hA' hdet (fun j _ ↦ hcont a ha j)
      (hU.sdiff (O.erase (p a)).finite_toSet.isClosed) ⟨haU, by simp⟩ fun j hj hjk h ↦ h.2 <| by
        rw [horb a ha]
        exact Finset.mem_erase.2 ⟨hmin j hj hjk, hO a ha j⟩
  have hΦa_id {x} (hx : x ∈ O.erase (p a)) : ⇑Φa =ᶠ[𝓝 x] id :=
    eventually_of_mem (hKa.isClosed.isOpen_compl.mem_nhds fun h ↦ (hKaU h).2 hx) hΦaK
  have hΦa_O {x} (hx : x ∈ O) : Φa x = x := by
    by_cases hxa : x = p a
    · rw [hxa, hΦa_a]
    · exact (hΦa_id (Finset.mem_erase.2 ⟨hxa, hx⟩)).eq_of_nhds
  -- The points of `O` left free by the new support avoid `p a` and the `p i`, `i ∈ t`.
  have hsub_t : O \ (insert a t).image p ⊆ O \ t.image p :=
    Finset.sdiff_subset_sdiff le_rfl (Finset.image_subset_image (Finset.subset_insert a t))
  have hsub_a : O \ (insert a t).image p ⊆ O.erase (p a) := fun x hx ↦ Finset.mem_erase.2
    ⟨fun e ↦ (Finset.mem_sdiff.1 hx).2 (e ▸ Finset.mem_image_of_mem p ha), Finset.sdiff_subset hx⟩
  refine ⟨Φt * Φa, mul_mem hΦt hΦa, ⟨Kt ∪ Ka, hKt.union hKa, union_subset
    (fun x hx ↦ ⟨(hKtU hx).1, fun h ↦ (hKtU hx).2 (hsub_t h)⟩)
    (fun x hx ↦ ⟨(hKaU hx).1, fun h ↦ (hKaU hx).2 (hsub_a h)⟩), fun x hx ↦ ?_⟩,
    fun x hx ↦ ?_, fun i hi n hn ↦ ?_⟩
  · rw [mem_union, not_or] at hx
    rw [Diffeomorph.mul_apply, hΦaK x hx.2, hΦtK x hx.1]
  · rw [Diffeomorph.mul_apply, hΦa_O hx, hΦtO x hx]
  · rw [Diffeomorph.coe_mul, ← Function.comp_assoc]
    rcases Finset.mem_insert.1 hi with rfl | hit
    · exact hΦa_nd n hn
    -- Near the orbit of `p i`, `i ∈ t`, which avoids `p a`, `Φa` is the identity.
    refine (hΦt_nd i hit n hn).congr_of_eventuallyEq <|
      Function.iterate_comp_eventuallyEq_iterate (fun j _ ↦ hcont i hi j) fun j _ ↦ ?_
    rw [horb i hi]
    exact hΦa_id (hOt i hit j)

/-- **Making finitely many periodic orbits nondegenerate at once.** Let `(M, σ)` be a boundaryless
Hausdorff symplectic surface, `φ : M → M` a map and `p i` finitely many periodic points of `φ`,
of periods `k i > 0`. The only orbit point `φ^[j] (p i')`, `j < k i'`, equal to some `p i` is
`p i'` itself, at `j = 0`: the `p i` lie on pairwise distinct orbits, of least periods `k i`.
Suppose that each linearized return map, the derivative of `φ^[k i]` at `p i`, has determinant
one, as for an area-preserving map, that `φ` is continuous along the orbits, and let `U` be an
open set containing the `p i`. Then some element `Φ` of the compactly supported Hamiltonian group
`Ham_c(M, σ)`, fixing every point outside a compact subset of `U`, fixes the points of these
orbits and makes all of them nondegenerate in all iterates: each `p i` is a nondegenerate fixed
point of `(φ ∘ Φ)^[k i * n]` for every `n > 0`. Since `Φ` fixes the orbits, they are also the
orbits of `φ ∘ Φ` (`Function.iterate_comp_apply_eq_of_forall_apply_iterate_eq`).

`Φ` is a product of Hamiltonian twists at the points `p i`
(`IsSymplectic.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate`), each supported
away from the other orbit points, so that it changes the linearized return map of its own orbit
only. This is the surface counterpart of
`TauCeti.exists_hamiltonianFlow_forall_det_one_sub_pow_ne_zero_of_finite` on `ℂ`, without its
`C¹` bounds. -/
theorem IsSymplectic.exists_mem_compactHamiltonianGroup_forall_isNondegenerateFixedPt_iterate
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (hE : finrank ℝ E = 2) {ι : Type*} [Finite ι]
    {φ : M → M} {p : ι → M} {k : ι → ℕ} (hk : ∀ i, 0 < k i) (hp : ∀ i, φ^[k i] (p i) = p i)
    (hdet : ∀ i, ∃ A : TangentSpace I (p i) →L[ℝ] TangentSpace I (p i),
      HasMFDerivAt I I φ^[k i] (p i) A ∧
        LinearMap.det (A : TangentSpace I (p i) →ₗ[ℝ] TangentSpace I (p i)) = 1)
    (hφ : ∀ i, ∀ j < k i, ContinuousAt φ (φ^[j] (p i)))
    (horb : ∀ i i' j, j < k i' → (0 < j ∨ i' ≠ i) → φ^[j] (p i') ≠ p i)
    {U : Set M} (hU : IsOpen U) (hpU : ∀ i, p i ∈ U) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ,
      (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧ (∀ i j, Φ (φ^[j] (p i)) = φ^[j] (p i)) ∧
      ∀ i n, 0 < n → IsNondegenerateFixedPt I (φ ∘ Φ)^[k i * n] (p i) := by
  classical
  have := Fintype.ofFinite ι
  -- The finite set `O` of the points of the orbits.
  set O : Finset M := Finset.univ.biUnion fun i ↦ (Finset.range (k i)).image fun j ↦ φ^[j] (p i)
  have hmod (i) (j : ℕ) : φ^[j] (p i) = φ^[j % k i] (p i) :=
    (IsPeriodicPt.iterate_mod_apply (hp i) j).symm
  have hO (i) (j : ℕ) : φ^[j] (p i) ∈ O := by
    rw [hmod i]
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
      Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ (hk i)))⟩
  have hφ' (i) (j : ℕ) : ContinuousAt φ (φ^[j] (p i)) := by
    rw [hmod i]
    exact hφ i _ (Nat.mod_lt _ (hk i))
  have hdisj {i i'} (h : i' ≠ i) (j : ℕ) : φ^[j] (p i') ≠ p i := by
    rw [hmod i']
    exact horb i i' _ (Nat.mod_lt _ (hk i')) (Or.inr h)
  -- Twist at the points `p i`, `i ∈ t`, one at a time, away from the other points of `O`.
  suffices h : ∀ t : Finset ι, ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ,
      (∃ K, IsCompact K ∧ K ⊆ U \ ↑(O \ t.image p) ∧ ∀ x ∉ K, Φ x = x) ∧ (∀ x ∈ O, Φ x = x) ∧
      ∀ i ∈ t, ∀ n, 0 < n → IsNondegenerateFixedPt I (φ ∘ Φ)^[k i * n] (p i) by
    obtain ⟨Φ, hΦ, ⟨K, hK, hKU, hΦK⟩, hΦO, hnd⟩ := h Finset.univ
    exact ⟨Φ, hΦ, ⟨K, hK, hKU.trans sdiff_subset, hΦK⟩, fun i j ↦ hΦO _ (hO i j),
      fun i ↦ hnd i (Finset.mem_univ i)⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨1, one_mem _, ⟨∅, isCompact_empty, empty_subset _, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl,
      by simp⟩
  | insert a t hat ih =>
    obtain ⟨Φt, hΦt, ⟨Kt, hKt, hKtU, hΦtK⟩, hΦtO, hΦt_nd⟩ := ih
    obtain ⟨A, hA, hdetA⟩ := hdet a
    refine exists_mul_mem_compactHamiltonianGroup_insert hσ hE hU (hpU a) (hk a) (hp a) hA hdetA
      (fun j hj hjk ↦ horb a a j hjk (Or.inl hj)) (fun i _ ↦ hφ' i) (fun j ↦ ?_)
      (fun i hi j ↦ Finset.mem_erase.2 ⟨hdisj (ne_of_mem_of_not_mem hi hat) j, hO i j⟩)
      hΦt hKt hKtU hΦtK hΦtO hΦt_nd
    refine Finset.mem_sdiff.2 ⟨hO a j, fun h ↦ ?_⟩
    obtain ⟨i, hi, hia⟩ := Finset.mem_image.1 h
    exact hdisj (fun e : a = i ↦ hat (e ▸ hi)) j hia.symm

end SmoothTwoForm

end TauCeti
