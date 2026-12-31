/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.ForcedDisc.Basic
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Manifold
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.LoopClass
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.Wirtinger.ConstantForcing
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Geometry.Manifold.Complex.TotallyReal.ForcedDisc.SmallEnergy
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Symplectic.Complex.ImInner.ForcedDisc
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.LoopClass

/-!
# Forced holomorphic discs with Lagrangian boundary near zero forcing

Let `ι : N → E` be a Lagrangian embedding of a compact manifold into a finite-dimensional complex
inner product space, such as a compact Lagrangian submanifold of `ℂⁿ`, for the symplectic form
`Im ⟪·, ·⟫_ℂ`. Gromov proves that `ι(N)` bounds a nonconstant holomorphic disc by following the
solutions `u ∈ C^{1,α}(D, E)` of the forced equation

`u_s + i u_t = G (λ, z, u)`, `u(∂D) ⊆ ι(N)`, `u(1) = ι x₀`,

in the class of the constant discs, from the zero forcing `G (0, ·, ·) = 0` to a forcing without
solutions. This file describes the solutions near `λ = 0`: they form a single curve `u = U(λ)`,
which starts at the constant disc `ι x₀`.

The condition on the class of `u` is used in the weaker form that the boundary loop of `u` bounds in
`N`: its lift to a loop in `N` has zero class in `H₁(N; ℤ)` (`TauCeti.HasNullHomologousBoundary`),
as for a null-homotopic boundary loop.

* **The energy bound.** The symplectic area of such a disc is zero, so its energy is controlled by
  the forcing: if `‖G‖ ≤ M` along `u` then `∫_D ‖Du‖² ≤ π M²`
  (`TauCeti.IsForcedDisc.lintegral_enorm_fderiv_sq_le`). The disc is only `C¹`, up to the boundary
  circle, so this uses Stokes' formula without second derivatives. If the forcing vanishes, the
  solutions are exactly the constant discs at the points of `ι(N)`
  (`TauCeti.isForcedDisc_and_hasNullHomologousBoundary_iff`).
* **Confinement.** For `λ` near `0` the energy is therefore small, and the forced discs of small
  energy with `u(1) = ι x₀` and values in a compact neighbourhood `K` of `ι x₀` lie on the curve
  `U`, by `TauCeti.IsTotallyRealEmbedding.exists_eventually_isForcedDisc_and_forall_eq`. Conversely
  the boundary loop of `U(λ)` bounds, since it is close to a constant loop
  (`TauCeti.HasNullHomologousBoundary.eventually`).
* **Gromov's family.** For the Hamiltonian forcing `G = ∇_w H` with `H(λ, z, w) = λ Re ⟪a, w⟫_ℂ` for
  `‖w‖ ≥ C`, where `‖ι‖ < C`, every solution has values in the ball of radius `C`
  (`TauCeti.IsForcedDisc.norm_le`), so no condition on the values remains.

## Main definitions

* `TauCeti.HasNullHomologousBoundary`: the boundary loop of a disc lifts to a loop in `N` with zero
  class in `H₁(N; ℤ)`.

## Main results

* `TauCeti.IsForcedDisc.lintegral_enorm_fderiv_sq_le`: the energy bound for forced discs of class
  `C^{1,α}`.

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianEmbedding`:

* `exists_eventually_isForcedDisc_iff_eq`: near a parameter with zero forcing, the forced discs with
  `u(1) = ι x₀`, with values in `K` and with bounding boundary loop are the values of one `C^n` map.
* `exists_forall_Ico_isForcedDisc_iff_eq`: for Gromov's Hamiltonian family, the solutions with
  `λ ∈ [0, ε)` are the curve `u = U(λ)`.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347 (compact Lagrangian submanifolds of `ℂⁿ` bound holomorphic discs).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications **52**, 2012, Section 9.2.
-/

public section

noncomputable section

open Complex Filter Function Metric Set MeasureTheory TauCeti.HurewiczOne
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace TauCeti

open CkHolderSpaceOn

/-! ### Discs whose boundary loop bounds -/

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : ℝ≥0} {N : Type}
  [TopologicalSpace N] {ι : N → E} {u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E}

/-- The boundary loop of the disc `u ∈ C^{1,α}(D, E)` lifts along `ι : N → E` to a loop in `N` whose
class in `H₁(N; ℤ)` vanishes. The loop is `t ↦ u(e^{i(2πt - π)})`, one counterclockwise turn. -/
def HasNullHomologousBoundary (ι : N → E) (u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E) : Prop :=
  ∃ (x : N) (ℓ : Path x x),
    (∀ t : unitInterval, ι (ℓ t) = u.closureExtend (circleMap 0 1 (2 * π * t - π))) ∧
      loopClass ℤ (X := .of N) ℓ = 0

/-- The defining property of `TauCeti.HasNullHomologousBoundary`. -/
theorem hasNullHomologousBoundary_def :
    HasNullHomologousBoundary ι u ↔ ∃ (x : N) (ℓ : Path x x),
      (∀ t : unitInterval, ι (ℓ t) = u.closureExtend (circleMap 0 1 (2 * π * t - π))) ∧
        loopClass ℤ (X := .of N) ℓ = 0 :=
  .rfl

/-- If `ι` is injective, the condition can be tested on any lift of the boundary loop. -/
theorem hasNullHomologousBoundary_iff_of_lift (hι : Injective ι) {x : N} {ℓ : Path x x}
    (hℓ : ∀ t : unitInterval, ι (ℓ t) = u.closureExtend (circleMap 0 1 (2 * π * t - π))) :
    HasNullHomologousBoundary ι u ↔ loopClass ℤ (X := .of N) ℓ = 0 := by
  refine ⟨fun ⟨y, ℓ', hℓ', h0⟩ ↦ ?_, fun h0 ↦ ⟨x, ℓ, hℓ, h0⟩⟩
  rw [← h0]
  exact loopClass_eq_of_apply_eq (X := .of N) ℓ ℓ' fun t ↦ hι ((hℓ t).trans (hℓ' t).symm)

/-- The boundary loop of a constant disc at a point of `ι(N)` bounds. -/
theorem hasNullHomologousBoundary_const (x : N) :
    HasNullHomologousBoundary ι (const 1 α (unitBallOpens ℂ) (ι x)) :=
  ⟨x, .refl x, fun t ↦ by
    rw [closureExtend_const _ (by
      rw [closure_unitBallOpens]; exact circleMap_mem_closedBall 0 zero_le_one _)]
    rfl, loopClass_refl ℤ (X := .of N) x⟩

/-- A disc whose boundary loop lifts along `ι` has its boundary circle in `ι(N)`. -/
theorem HasNullHomologousBoundary.closureExtend_mem_range (h : HasNullHomologousBoundary ι u)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) : u.closureExtend w ∈ range ι := by
  obtain ⟨x, ℓ, hℓ, -⟩ := h
  rw [← abs_one, ← range_circleMap,
    ← (periodic_circleMap 0 1).image_Ioc Real.two_pi_pos (-π)] at hw
  obtain ⟨θ, ⟨hθ₀, hθ⟩, rfl⟩ := hw
  refine ⟨ℓ ⟨(θ + π) / (2 * π), div_nonneg (by linarith) (by positivity), by
    rw [div_le_one (by positivity)]; linarith⟩, ?_⟩
  rw [hℓ]
  congr 2
  field_simp
  ring

/-- **Bounding boundary loops are an open condition.** Let `N` be locally path-connected
and semilocally simply connected, such as a manifold, and `ι : N → E` a topological embedding. If
the boundary loop of `u₀` bounds in `N`, then so does that of every disc near `u₀` in the norm of
`C^{1,α}(D, E)` whose boundary circle lies in `ι(N)`. -/
theorem HasNullHomologousBoundary.eventually [CompleteSpace E] [LocallyPathConnectedSpace N]
    [SemilocallySimplyConnectedSpace N] (hι : Topology.IsEmbedding ι)
    {u₀ : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E} (h : HasNullHomologousBoundary ι u₀) :
    ∀ᶠ u in 𝓝 u₀, (∀ w ∈ sphere (0 : ℂ) 1, u.closureExtend w ∈ range ι) →
      HasNullHomologousBoundary ι u := by
  let Y := {u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E //
    ∀ w ∈ sphere (0 : ℂ) 1, u.closureExtend w ∈ range ι}
  let e : unitInterval → ℂ := fun t ↦ circleMap 0 1 (2 * π * t - π)
  have he (t : unitInterval) : e t ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one _
  have hec : Continuous e := (continuous_circleMap 0 1).comp (by fun_prop)
  have he1 : e 1 = e 0 := by
    simp only [e, Icc.coe_one, Icc.coe_zero]
    rw [show 2 * π * 1 - π = 2 * π * 0 - π + 2 * π by ring, periodic_circleMap]
  -- The lifts of the boundary loops, as a continuous function of the disc and the time.
  choose L hL using fun (y : Y) (t : unitInterval) ↦ y.property (e t) (he t)
  have hLc : Continuous fun p : Y × unitInterval ↦ L p.1 p.2 := by
    rw [hι.continuous_iff, show ι ∘ (fun p : Y × unitInterval ↦ L p.1 p.2) =
      fun p ↦ p.1.val.closureExtend (e p.2) from funext fun p ↦ hL p.1 p.2]
    exact (continuousOn_uncurry_closureExtend (k := 0) (convex_unitBallOpens ℂ)).comp_continuous
      (f := fun p : Y × unitInterval ↦ (p.1.val, e p.2))
      ((continuous_subtypeVal.comp continuous_fst).prodMk (hec.comp continuous_snd))
      fun p ↦ ⟨mem_univ _, by
        rw [closure_unitBallOpens]; exact sphere_subset_closedBall (he p.2)⟩
  let γ (y : Y) : Path (L y 0) (L y 0) :=
    { toFun := L y
      continuous_toFun := hLc.comp (by fun_prop : Continuous fun t : unitInterval ↦ (y, t))
      source' := rfl
      target' := hι.injective (by rw [hL, hL, he1]) }
  have hiff (y : Y) : HasNullHomologousBoundary ι y.val ↔ loopClass ℤ (X := .of N) (γ y) = 0 :=
    hasNullHomologousBoundary_iff_of_lift hι.injective (hL y)
  let y₀ : Y := ⟨u₀, fun _ hw ↦ h.closureExtend_mem_range hw⟩
  have hev : ∀ᶠ y : Y in 𝓝 y₀, HasNullHomologousBoundary ι y.val := by
    filter_upwards [eventually_loopClass_eq_of_semilocallySimplyConnectedOn ℤ γ hLc
      (.of_semilocallySimplyConnectedSpace _)] with y hy
    exact (hiff y).2 (hy.trans ((hiff y₀).1 h))
  rw [nhds_subtype_eq_comap, eventually_comap] at hev
  filter_upwards [hev] with u hu hbd
  exact hu ⟨u, hbd⟩ rfl

end Boundary

/-! ### The energy bound -/

section Energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {α : ℝ≥0} {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {ι : N → E} {G : ℂ × E → E}
  {u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E}

omit [FiniteDimensional ℂ E] [TopologicalSpace N] in
/-- On the open disc, a forced disc solves the equation as a map on the closed disc. -/
private theorem IsForcedDisc.equation_closureExtend (hu : IsForcedDisc ι G u) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    fderiv ℝ u.closureExtend z 1 + I • fderiv ℝ u.closureExtend z I =
      G (z, u.closureExtend z) := by
  have hz' : z ∈ unitBallOpens ℂ := mem_unitBallOpens_iff_mem_ball.2 hz
  rw [(u.closureExtend_eventuallyEq_extend hz').fderiv_eq, hu.equation ⟨z, hz'⟩,
    ← u.closureExtend_apply ⟨z, hz'⟩]

omit [FiniteDimensional ℂ E] in
private theorem contDiffOn_closureExtend_closedBall [CompleteSpace E] (hα : 0 < α)
    (u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E) :
    ContDiffOn ℝ 1 u.closureExtend (closedBall 0 1) := by
  simpa only [closure_unitBallOpens] using u.contDiffOn_closureExtend (convex_unitBallOpens ℂ) hα

omit [FiniteDimensional ℂ E] [FiniteDimensional ℝ E'] [IsManifold I' ∞ N] in
/-- The boundary loop of a disc with bounding boundary loop lifts to a `C¹` curve tracing a loop
whose class vanishes. -/
private theorem HasNullHomologousBoundary.exists_contMDiff_lift [CompleteSpace E] (hα : 0 < α)
    (hι : Manifold.IsSmoothEmbedding I' 𝓘(ℝ, E) ∞ ι) (h : HasNullHomologousBoundary ι u) :
    ∃ c : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) I' 1 c ∧
      (∀ θ, u.closureExtend (circleMap 0 1 θ) = ι (c θ)) ∧
      ∃ γ : Path (c (-π)) (c (-π)), (∀ t : unitInterval, γ t = c (2 * π * t - π)) ∧
        loopClass ℤ (X := .of N) γ = 0 := by
  obtain ⟨c, hc, hlift, γ, hγ⟩ := hι.exists_contMDiff_lift_circleMap zero_le_one
    (contDiffOn_closureExtend_closedBall hα u)
    fun θ ↦ h.closureExtend_mem_range (circleMap_mem_sphere 0 zero_le_one θ)
  exact ⟨c, hc, hlift, γ, hγ, (hasNullHomologousBoundary_iff_of_lift hι.isEmbedding.injective
    fun t ↦ by rw [hγ, hlift]).1 h⟩

/-- **The energy of a forced disc with Lagrangian boundary.** Let `u ∈ C^{1,α}(D, E)`, `0 < α`,
solve `u_s + i u_t = G (z, u)` with boundary on a smoothly embedded isotropic submanifold `ι(N)`, in
which its boundary loop bounds. If `‖G (z, u)‖ ≤ M` along `u`, then `∫_D ‖Du‖² ≤ π M²`. -/
theorem IsForcedDisc.lintegral_enorm_fderiv_sq_le (hα : 0 < α)
    (hι : Manifold.IsSmoothEmbedding I' 𝓘(ℝ, E) ∞ ι)
    (hiso : (SymplecticForm.isNondegenerate_constSmooth
      (imInnerSymplecticForm E)).IsIsotropicMap I' ι)
    (hu : IsForcedDisc ι G u) (h0 : HasNullHomologousBoundary ι u) {M : ℝ}
    (hM : ∀ z : unitBallOpens ℂ, ‖G (z, u z)‖ ≤ M) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖fderiv ℝ u.extend z‖ₑ ^ 2 ≤ ENNReal.ofReal (π * M ^ 2) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : T2Space N := hι.isEmbedding.t2Space
  obtain ⟨c, hc, hlift, γ, hγ, hγ0⟩ := h0.exists_contMDiff_lift hα hι
  have hE := stdComplexLineEnergy_ball_le_of_fderiv_one_add_I_smul_fderiv_I_eq
    (G := fun z w ↦ G (z, w)) (contDiffOn_closureExtend_closedBall hα u)
    (fun z hz ↦ hu.equation_closureExtend hz) (M := M) (fun z hz ↦ by
      have hz' : z ∈ unitBallOpens ℂ := mem_unitBallOpens_iff_mem_ball.2 hz
      simpa [← u.closureExtend_apply ⟨z, hz'⟩] using hM ⟨z, hz'⟩)
    hι.contMDiff (isIsotropicMap_imInnerSymplecticForm_iff.1 hiso) hc (fun θ _ ↦ hlift θ) hγ hγ0
  rw [SymplecticForm.stdComplexLineEnergy_def] at hE
  -- The operator norm is bounded by the Hilbert–Schmidt norm, twice the energy density.
  calc ∫⁻ z in ball (0 : ℂ) 1, ‖fderiv ℝ u.extend z‖ₑ ^ 2
      ≤ ∫⁻ z in ball (0 : ℂ) 1, 2 * ENNReal.ofReal
          ((imInnerSymplecticForm E).stdComplexLineEnergyDensity
            (AlmostComplexStructure.ofComplexModule E)
            ((fderiv ℝ u.closureExtend z).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :
              (ℝ × ℝ) →ₗ[ℝ] E) / 2) := by
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
        rw [(u.closureExtend_eventuallyEq_extend
          (mem_unitBallOpens_iff_mem_ball.2 hz)).fderiv_eq]
        have h := (fderiv ℝ u.extend z).opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis
          Complex.orthonormalBasisOneI
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul zero_le_two]
        refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
        simp [SymplecticForm.stdComplexLineEnergyDensity_def, inner_smul_right,
          inner_self_eq_norm_sq_to_K, ← ofReal_pow]
        ring
    _ ≤ 2 * ENNReal.ofReal (π * 1 ^ 2 * M ^ 2 / 2) := by
        rw [lintegral_const_mul' _ _ (by simp)]
        gcongr
    _ = ENNReal.ofReal (π * M ^ 2) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
        congr 1
        ring

/-- **Unforced discs whose boundary loop bounds are constant.** Let the forcing vanish. A disc
`u ∈ C^{1,α}(D, E)`, `0 < α`, is a solution with boundary on the smoothly embedded isotropic
submanifold `ι(N)`, in which its boundary loop bounds, exactly when it is constant at a point of
`ι(N)`. -/
theorem isForcedDisc_and_hasNullHomologousBoundary_iff (hα : 0 < α)
    (hι : Manifold.IsSmoothEmbedding I' 𝓘(ℝ, E) ∞ ι)
    (hiso : (SymplecticForm.isNondegenerate_constSmooth
      (imInnerSymplecticForm E)).IsIsotropicMap I' ι)
    (hG : ∀ z ∈ ball (0 : ℂ) 1, ∀ w, G (z, w) = 0) :
    IsForcedDisc ι G u ∧ HasNullHomologousBoundary ι u ↔
      ∃ x, u = const 1 α (unitBallOpens ℂ) (ι x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : T2Space N := hι.isEmbedding.t2Space
  refine ⟨fun ⟨hu, h0⟩ ↦ ?_, ?_⟩
  · obtain ⟨c, hc, hlift, γ, hγ, hγ0⟩ := h0.exists_contMDiff_lift hα hι
    obtain ⟨x, hx⟩ := exists_eqOn_const_of_fderiv_one_add_I_smul_fderiv_I_eq_zero
      (contDiffOn_closureExtend_closedBall hα u)
      (fun z hz ↦ (hu.equation_closureExtend hz).trans (hG z hz _)) hι.contMDiff
      (isIsotropicMap_imInnerSymplecticForm_iff.1 hiso) hc (fun θ _ ↦ hlift θ) hγ hγ0
    refine ⟨x, CkHolderSpaceOn.ext fun z ↦ ?_⟩
    rw [CkHolderSpaceOn.const_apply, ← u.closureExtend_apply z]
    exact hx (ball_subset_closedBall (mem_unitBallOpens_iff_mem_ball.1 z.property))
  · rintro ⟨x, rfl⟩
    exact ⟨isForcedDisc_const_iff.2 fun z hz ↦ hG z hz _, hasNullHomologousBoundary_const x⟩

end Energy

/-! ### Confinement near zero forcing -/

section Confinement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {α : ℝ≥0} {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N]
  [ChartedSpace H' N] {ι : N → E}

omit [FiniteDimensional ℂ E] [TopologicalSpace N] in
/-- **The image bound for forced discs.** If the boundary submanifold `ι(N)` lies in the closed ball
of radius `C`, and the forcing `G (z, w)` is a constant where `‖w‖ > C`, then every forced disc has
values in that ball. -/
theorem IsForcedDisc.norm_le [CompleteSpace E] {G : ℂ × E → E}
    {u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E} (hu : IsForcedDisc ι G u) {C : ℝ}
    (hC : ∀ x, ‖ι x‖ ≤ C) {a : E} (ha : ∀ z ∈ ball (0 : ℂ) 1, ∀ w, C < ‖w‖ → G (z, w) = a)
    (z : unitBallOpens ℂ) : ‖u z‖ ≤ C := by
  rw [← u.closureExtend_apply z]
  refine norm_le_of_fderiv_one_add_I_smul_fderiv_I_eq_of_norm_le_sphere
    (G := fun z w ↦ G (z, w)) one_pos ?_ (fun y hy _ ↦ ?_)
    (fun y hy _ ↦ hu.equation_closureExtend hy) ha (fun y hy ↦ ?_) z
    (ball_subset_closedBall (mem_unitBallOpens_iff_mem_ball.1 z.property))
  · simpa only [closure_unitBallOpens] using
      continuousOn_closureExtend (k := 0) (convex_unitBallOpens ℂ) u
  · exact (differentiableOn_closureExtend (k := 0) u).differentiableAt
      ((unitBallOpens ℂ).isOpen.mem_nhds (mem_unitBallOpens_iff_mem_ball.2 hy))
  · obtain ⟨x, hx⟩ := hu.boundary y hy
    exact hx ▸ hC x

/-- **Confinement of forced discs with Lagrangian boundary.** Let `N` be compact, `ι : N → E` a
Lagrangian embedding, `x₀ ∈ N` and `K` a compact neighbourhood of `ι x₀`. Let the forcing
`G (p, z, w)` be of class `C^{n+2}`, `n ≥ 1`, at the points `(p₀, z, w)`, `|z| ≤ 1`, `w ∈ K`, and
vanish there. Then there is a map `U : P → C^{1,α}(D, E)`, of class `C^n` at `p₀` and with `U p₀`
the constant disc `ι x₀`, such that for all `p` near `p₀` the disc `U p` is the *only* solution `u`
of `u_s + i u_t = G (p, z, u)` with boundary on `ι(N)`, with `u(1) = ι x₀`, with values in `K`, and
whose boundary loop bounds in `N`.

Neither closeness to the constant disc nor a bound on the energy is assumed of `u`. -/
theorem SmoothTwoForm.IsNondegenerate.IsLagrangianEmbedding.exists_eventually_isForcedDisc_iff_eq
    [I'.Boundaryless] [IsManifold I' ∞ N] [CompactSpace N] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hι : (SymplecticForm.isNondegenerate_constSmooth
      (imInnerSymplecticForm E)).IsLagrangianEmbedding I' ι)
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : n ≠ 0) {G : P × ℂ × E → E} {p₀ : P} {x₀ : N}
    {K : Set E} (hK : IsCompact K) (hx₀ : K ∈ 𝓝 (ι x₀))
    (hG : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ K, ContDiffAt ℝ (n + 2 : ℕ) G (p₀, z, w))
    (hG0 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ K, G (p₀, z, w) = 0) :
    ∃ U : P → CkHolderSpaceOn 1 α (unitBallOpens ℂ) E,
      U p₀ = CkHolderSpaceOn.const 1 α (unitBallOpens ℂ) (ι x₀) ∧ ContDiffAt ℝ n U p₀ ∧
      ∀ᶠ p in 𝓝 p₀, ∀ u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E,
        (IsForcedDisc ι (fun y ↦ G (p, y)) u ∧ u.closureExtend 1 = ι x₀ ∧
          HasNullHomologousBoundary ι u ∧ ∀ z, u z ∈ K) ↔ u = U p := by
  have : Nonempty N := ⟨x₀⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : LocallyPathConnectedSpace N := I'.locallyPathConnectedSpace_of_chartedSpace N
  have : SemilocallySimplyConnectedSpace N := I'.semilocallySimplyConnectedSpace N
  have htr := hι.isTotallyRealEmbedding_of_tames
    (A := fun _ ↦ AlmostComplexStructure.ofComplexModule E) fun x ↦ by
      rw [SymplecticForm.isNondegenerate_constSmooth_symplecticFormAt]
      exact (imInnerSymplecticForm_compatible (E := E)).tames
  obtain ⟨U, hU0, hU, δ, hδ, hev⟩ := (htr.of_le
    (WithTop.coe_le_coe.2 le_top)).exists_eventually_isForcedDisc_and_forall_eq
      hn hα0 hα1 hK hx₀ hG hG0
  refine ⟨U, hU0, hU, ?_⟩
  -- Near `p₀` the forcing is so small that the energy bound puts every solution below `δ`.
  have hsmall : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ closedBall (0 : ℂ) 1 ×ˢ K, π * ‖G (p, y)‖ ^ 2 < δ := by
    refine ((isCompact_closedBall 0 1).prod hK).eventually_forall_of_forall_eventually
      fun y hy ↦ ?_
    have hc : ContinuousAt (fun q : P × ℂ × E ↦ π * ‖G q‖ ^ 2) (p₀, y) :=
      ((hG _ hy.1 _ hy.2).continuousAt.norm.pow 2).const_mul π
    exact hc.eventually_lt_const (by simpa [hG0 _ hy.1 _ hy.2] using hδ)
  -- Near `p₀` the disc `U p` is close to the constant disc `ι x₀`.
  have hUt : Tendsto U (𝓝 p₀) (𝓝 (CkHolderSpaceOn.const 1 α (unitBallOpens ℂ) (ι x₀))) :=
    hU0 ▸ hU.continuousAt
  filter_upwards [hev, hsmall,
    hUt.eventually (eventually_forall_closureExtend_mem (k := 0) (convex_unitBallOpens ℂ) _ hx₀),
    hUt.eventually ((hasNullHomologousBoundary_const x₀).eventually hι.isEmbedding)]
    with p ⟨⟨hUp, hUp1⟩, huniq⟩ hp hUK hUb u
  refine ⟨fun ⟨hu, hu1, hu0, huK⟩ ↦ huniq u hu hu1 huK ?_, ?_⟩
  · have hM (z : unitBallOpens ℂ) : ‖G (p, z, u z)‖ ≤ √(δ / π) := by
      refine Real.le_sqrt_of_sq_le ((le_div_iff₀' Real.pi_pos).2 (hp (z, u z) ⟨?_, huK z⟩).le)
      exact ball_subset_closedBall (mem_unitBallOpens_iff_mem_ball.1 z.property)
    refine (hu.lintegral_enorm_fderiv_sq_le hα0 hι.isSmoothEmbedding
      hι.isLagrangianMap.isIsotropicMap hu0 hM).trans_eq ?_
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ Real.pi_ne_zero, ENNReal.ofReal_coe_nnreal]
  · rintro rfl
    refine ⟨hUp, hUp1, hUb hUp.boundary, fun z ↦ ?_⟩
    rw [← (U p).closureExtend_apply z]
    exact hUK z (subset_closure z.property)

section Hamiltonian

attribute [local instance] InnerProductSpace.complexToReal

/-- **The curve of Gromov's forced discs at `λ = 0`.** Let `N` be compact and `ι : N → E` a
Lagrangian embedding with `‖ι‖ < C`. Let `H (t, z, w)` be real functions with gradients
`G (t, z, w)` in `w` for the real inner product `Re ⟪·, ·⟫_ℂ`, such that `H (0, z, w) = 0` and
`H (t, z, w) = t Re ⟪a, w⟫_ℂ` for `‖w‖ ≥ C`, and let `G` be of class `C^{n+2}`, `n ≥ 1`, at the
points `(0, z, w)`, `|z| ≤ 1`, `‖w‖ ≤ C`. Then for `x₀ ∈ N` there are `ε > 0` and a curve
`U : ℝ → C^{1,α}(D, E)`, of class `C^n` at `0`, which starts at the constant disc `ι x₀`, such that
for `t ∈ [0, ε)` the disc `U t` is the only solution of `u_s + i u_t = ∇_w H (t, z, u)` with
boundary on `ι(N)`, with `u(1) = ι x₀`, and whose boundary loop bounds in `N`. -/
theorem SmoothTwoForm.IsNondegenerate.IsLagrangianEmbedding.exists_forall_Ico_isForcedDisc_iff_eq
    [I'.Boundaryless] [IsManifold I' ∞ N] [CompactSpace N]
    (hι : (SymplecticForm.isNondegenerate_constSmooth
      (imInnerSymplecticForm E)).IsLagrangianEmbedding I' ι)
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : n ≠ 0) {H : ℝ → ℂ → E → ℝ} {G : ℝ × ℂ × E → E}
    {a : E} {C : ℝ} (hC : ∀ x, ‖ι x‖ < C)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      HasGradientAt (H t z) (G (t, z, w)) w)
    (hH0 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, H 0 z w = 0)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, C ≤ ‖w‖ →
      H t z w = t * re ⟪a, w⟫_ℂ)
    (hG : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : E) C,
      ContDiffAt ℝ (n + 2 : ℕ) G (0, z, w)) (x₀ : N) :
    ∃ U : ℝ → CkHolderSpaceOn 1 α (unitBallOpens ℂ) E,
      U 0 = CkHolderSpaceOn.const 1 α (unitBallOpens ℂ) (ι x₀) ∧ ContDiffAt ℝ n U 0 ∧
      ∃ ε > 0, ∀ t ∈ Ico 0 ε, ∀ u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E,
        (IsForcedDisc ι (fun y ↦ G (t, y)) u ∧ u.closureExtend 1 = ι x₀ ∧
          HasNullHomologousBoundary ι u) ↔ u = U t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hG0 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : E) C, G (0, z, w) = 0 :=
    fun z hz w _ ↦ (hgrad 0 (by simp) z hz w).unique
      ((hasGradientAt_const w (0 : ℝ)).congr_of_eventuallyEq (.of_forall (hH0 z hz)))
  obtain ⟨U, hU0, hU, hev⟩ := hι.exists_eventually_isForcedDisc_iff_eq hα0 hα1 hn
    (isCompact_closedBall (0 : E) C) (x₀ := x₀)
    (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (hC x₀))) hG hG0
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨U, hU0, hU, min ε 1, lt_min hε one_pos, fun t ht u ↦ ?_⟩
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, (ht.2.trans_le (min_le_right _ _)).le⟩
  rw [← hεU (by simpa [abs_of_nonneg ht.1] using ht.2.trans_le (min_le_left _ _)) u]
  -- Far out the forcing is the constant `t a`, so the solutions stay in the ball of radius `C`.
  refine ⟨fun ⟨hu, hu1, hu0⟩ ↦ ⟨hu, hu1, hu0, fun z ↦ mem_closedBall_zero_iff.2 ?_⟩,
    fun ⟨hu, hu1, hu0, _⟩ ↦ ⟨hu, hu1, hu0⟩⟩
  exact hu.norm_le (fun x ↦ (hC x).le) (fun y hy w hw ↦ eq_smul_of_hasGradientAt_of_lt_norm
    (hH t ht1 y (ball_subset_closedBall hy)) (hgrad t ht1 y (ball_subset_closedBall hy) w) hw) z

end Hamiltonian

end Confinement

end TauCeti
