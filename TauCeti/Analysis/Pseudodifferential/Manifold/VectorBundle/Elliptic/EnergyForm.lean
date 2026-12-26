/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.ScalarShift
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.IdAddComp
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power

/-!
# The energy form of a nonnegative elliptic operator on a Hermitian bundle

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, `E` a smooth complex vector bundle over `M` with finite-dimensional model fibre and a
smooth Hermitian metric, and `P : Γ(E) → Γ(E)` an elliptic classical pseudodifferential operator
of order `m`, a positive integer, which is formally self-adjoint for `μ` and the metric and
nonnegative, `0 ≤ re ∫ ⟪P u, u⟫ dμ` for every smooth section `u`. Read the Sobolev spaces
`H^s(M; E)` through chart and frame data whose chart cutoffs add up to `1`, let `r + r = m`, and
let `J : H^r(M; E) → L²(E, μ)` be the inclusion (`TauCeti.sectionChartSobolevToLpSection`). For a
Laplace-type operator, `m = 2` and `r = 1`.

This file builds the **energy form** of `P` (`TauCeti.sectionEnergyForm`): the bounded
sesquilinear form `Q` on `H^r(M; E)` extending `∫ ⟪P u, v⟫ dμ` from smooth sections
(`TauCeti.sectionEnergyForm_toSectionChartSobolevSpace`), which it is the only continuous
sesquilinear form to do (`TauCeti.eq_sectionEnergyForm_of_forall_toSectionChartSobolevSpace`). It
is Hermitian and nonnegative, and Gårding's inequality holds on all of `H^r(M; E)`:
`‖u‖²_{H^r} ≤ C (re Q(u, u) + ‖J u‖²_{L²})`
(`TauCeti.IsSectionClassicalElliptic.exists_norm_sq_le_mul_re_sectionEnergyForm_add_norm_sq`).

The form solves the resolvent equations of `P` in the weak sense. For `z ∈ ℂ` off the half-line
`[0, ∞)` and `f ∈ L²(E, μ)`, there is exactly one `u ∈ H^r(M; E)` with

`Q(u, v) - conj z ⟪J u, J v⟫ = ⟪f, J v⟫` for every `v ∈ H^r(M; E)`

(`TauCeti.IsSectionClassicalElliptic.existsUnique_forall_sectionEnergyForm_sub_inner_eq`). The
diagonal `Q(u, u) - conj z ‖J u‖²` need not have coercive real part, for instance at `z = ± i`; a
rotation `w` does, `re (w (Q(u, u) - conj z ‖J u‖²)) ≥ c (re Q(u, u) + ‖J u‖²)`, and Gårding's
inequality makes the right-hand side coercive on `H^r(M; E)`. This is the complex form of the
realification argument for Lax–Milgram, and Tau Ceti's rotated sesquilinear Lax–Milgram theorem
`InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_re_mul_coercive` applies. Conversely,
**weak solutions are strong**: for every `z ∈ ℂ`, `u ∈ H^r(M; E)` solves the weak equation exactly
when `u` lies in `H^m(M; E)` and `A u - z u = f`, where `A` is the realization of `P` in
`L²(E, μ)` with domain `H^m(M; E)`
(`TauCeti.IsSectionClassicalElliptic.forall_sectionEnergyForm_sub_inner_eq_iff`). So the weak
solution of the resolvent equation is the resolvent `(A - z)⁻¹ f`, and it gains `m` orders over
`L²`.

## The construction

The realization `A₁` of `1 + P` in `L²(E, μ)` is self-adjoint with compact resolvent and bounded
below by `1`, and the domain of its square root `A₁^{1/2}` is `H^{m/2}(M; E)`
(`TauCeti.IsSectionClassicalElliptic.domain_posPow_sectionChartSobolevRealization`), with
`‖A₁^{1/2} J u‖` equivalent to `‖u‖_{H^{m/2}}`. Set
`Q(u, v) = ⟪A₁^{1/2} J u, A₁^{1/2} J v⟫ - ⟪J u, J v⟫`. For `v ∈ H^m(M; E)`,
`⟪A₁^{1/2} J u, A₁^{1/2} J v⟫ = ⟪J u, A₁ J v⟫ = ⟪J u, J v⟫ + ⟪J u, A J v⟫`, so
`Q(u, v) = ⟪J u, A J v⟫`. The weak equation tested against `v ∈ H^m(M; E)` says that
`(J u, f + z J u)` lies on the graph of the adjoint of `A`, which is `A`.

## Main results

* `TauCeti.sectionEnergyForm`: the energy form on `H^r(M; E)`, `r + r = m`.
* `TauCeti.sectionEnergyForm_apply_sectionChartSobolevInclusion`: `Q(u, v) = ⟪J u, A J v⟫` for
  `v ∈ H^m(M; E)`.
* `TauCeti.sectionEnergyForm_toSectionChartSobolevSpace`,
  `TauCeti.eq_sectionEnergyForm_of_forall_toSectionChartSobolevSpace`: `Q` is the continuous
  extension of `∫ ⟪P u, v⟫ dμ`.
* `TauCeti.conj_sectionEnergyForm`, `TauCeti.re_sectionEnergyForm_self_nonneg`: `Q` is Hermitian
  and nonnegative.
* `TauCeti.IsSectionClassicalElliptic.exists_norm_sq_le_mul_re_sectionEnergyForm_add_norm_sq`:
  Gårding's inequality on `H^r(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.existsUnique_forall_sectionEnergyForm_sub_inner_eq`: weak
  solvability of the resolvent equation off `[0, ∞)`.
* `TauCeti.IsSectionClassicalElliptic.forall_sectionEnergyForm_sub_inner_eq_iff`: weak solutions
  lie in `H^m(M; E)` and solve the equation strongly.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §6.2 (the energy estimate and
  weak solutions of elliptic equations by Lax–Milgram) and §6.3 (their regularity).
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer, 2012, Chapter 10
  (the form of a nonnegative self-adjoint operator on the domain of its square root).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace ComplexConjugate

namespace TauCeti

/-! ### The energy form -/

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {m : ℝ} (hm : 0 ≤ m)
  (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  {k : ℕ} (hk : m = k + 1)
  (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ)
  (hPnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ))
  {r : ℝ} (hr : r + r = m)

/-! #### The realization of `1 + P` -/

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℂ V] [ContinuousFiberNorm V E] in
include hP hk in
private theorem id_add_mem :
    LinearMap.id + P ∈ sectionClassicalPseudodifferentialOperators m :=
  id_add_mem_sectionClassicalPseudodifferentialOperators hP (hk.trans (Nat.cast_succ k).symm)

include hE hP hPe hk hPP in
private theorem isSelfAdjoint_id_add :
    IsSelfAdjoint (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P) hm) :=
  (hPe.id_add hk).isSelfAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hm hE
    (id_add_mem hP hk)
    (forall_integral_inner_id_add_eq hPP)

include hE hP hPe hk hPP in
private theorem hasCompactResolvent_id_add :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P) hm).HasCompactResolvent :=
  (hPe.id_add hk).hasCompactResolvent_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hE
    (id_add_mem hP hk)
    (by rw [hk]; positivity) (forall_integral_inner_id_add_eq hPP)

include hE hP hPe hk hPP hPnn hr in
/-- The image in `L²(E, μ)` of `H^r(M; E)`, `r + r = m`, lies in the domain of the square root of
the realization of `1 + P`. -/
private theorem mem_domain_posPow_half_id_add (x : sectionChartSobolevSpace he ψ t ρ hρ b r) :
    sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (by linarith : 0 ≤ r) x ∈
      ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (LinearMap.id + P) hm).posPow
          (isSelfAdjoint_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP)
          (hasCompactResolvent_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP)
          (1 / 2)).domain := by
  obtain rfl : r = ((1 / 2 : ℝ≥0) : ℝ) * m := by push_cast; linarith
  exact (isSelfAdjoint_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP)
    |>.sectionChartSobolevToLpSection_mem_domain_posPow
      (hasCompactResolvent_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP)
      (re_inner_nonneg_sectionChartSobolevRealization_id_add hm hP hPnn)
      (id_add_mem hP hk)
      (ker_sectionChartSobolevRealization_id_add hm hP hPnn) x

/-- The square root `A₁^{1/2}` of the realization of `1 + P`, applied to the image in
`L²(E, μ)` of `x ∈ H^r(M; E)`. It is a bounded operator `H^r(M; E) → L²(E, μ)`, whose norm is
equivalent to that of `H^r(M; E)`. -/
private def energyRoot :
    sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ] LpSection ℂ V E 2 μ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun x ↦ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (LinearMap.id + P) hm).posPow
          (isSelfAdjoint_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP)
          (hasCompactResolvent_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP) (1 / 2)
          ⟨_, mem_domain_posPow_half_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x⟩
      map_add' := fun x y ↦ by
        rw [← LinearPMap.map_add]
        exact congrArg _ (Subtype.ext (map_add _ x y))
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← LinearPMap.map_smul]
        exact congrArg _ (Subtype.ext (map_smul _ c x)) }
    (by
      obtain rfl : r = ((1 / 2 : ℝ≥0) : ℝ) * m := by push_cast; linarith
      obtain ⟨C, -, hC⟩ := (isSelfAdjoint_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP)
        |>.exists_norm_posPow_sectionChartSobolevToLpSection_le
          (hasCompactResolvent_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP)
          (re_inner_nonneg_sectionChartSobolevRealization_id_add hm hP hPnn)
          (id_add_mem hP hk)
          (ker_sectionChartSobolevRealization_id_add hm hP hPnn) (1 / 2)
      exact ⟨C, hC⟩)

private theorem energyRoot_apply (x : sectionChartSobolevSpace he ψ t ρ hρ b r) :
    energyRoot hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (LinearMap.id + P) hm).posPow
        (isSelfAdjoint_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP)
        (hasCompactResolvent_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP) (1 / 2)
        ⟨_, mem_domain_posPow_half_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x⟩ :=
  (rfl)

/-- The **energy form** of a nonnegative, formally self-adjoint elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(E)` of positive integer order `m` on a bundle with a
smooth Hermitian metric: the bounded sesquilinear form `Q` on `H^r(M; E)`, `r + r = m`, which is
the continuous extension of `∫ ⟪P u, v⟫ dμ` from smooth sections
(`TauCeti.sectionEnergyForm_toSectionChartSobolevSpace`,
`TauCeti.eq_sectionEnergyForm_of_forall_toSectionChartSobolevSpace`). For `v ∈ H^m(M; E)` it is
`Q(u, v) = ⟪J u, A J v⟫`, where `J : H^r(M; E) → L²(E, μ)` is the inclusion and `A` the
realization of `P` (`TauCeti.sectionEnergyForm_apply_sectionChartSobolevInclusion`). It is built
as `⟪A₁^{1/2} J u, A₁^{1/2} J v⟫ - ⟪J u, J v⟫` from the square root of the realization `A₁` of
`1 + P`. -/
def sectionEnergyForm :
    sectionChartSobolevSpace he ψ t ρ hρ b r →L⋆[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      ℂ :=
  (ContinuousLinearMap.toSesqForm
      (energyRoot hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr)).comp
      (energyRoot hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr) -
    (ContinuousLinearMap.toSesqForm (E := sectionChartSobolevSpace he ψ t ρ hρ b r)
      (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (by linarith : 0 ≤ r))).comp
      (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (by linarith : 0 ≤ r))

private theorem sectionEnergyForm_apply (x y : sectionChartSobolevSpace he ψ t ρ hρ b r) :
    sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x y =
      ⟪energyRoot hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x,
          energyRoot hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr y⟫_ℂ -
        ⟪sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (by linarith : 0 ≤ r) x,
          sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (by linarith : 0 ≤ r) y⟫_ℂ := by
  simp [sectionEnergyForm]

/-- **The energy form against `H^m(M; E)`.** For `u ∈ H^r(M; E)` and `y ∈ H^m(M; E)`, read in
`H^r(M; E)`, the energy form is `Q(u, y) = ⟪J u, A J y⟫`, where `J` is the inclusion into
`L²(E, μ)` and `A` the realization of `P` with domain `H^m(M; E)`. -/
theorem sectionEnergyForm_apply_sectionChartSobolevInclusion
    (x : sectionChartSobolevSpace he ψ t ρ hρ b r) (y : sectionChartSobolevSpace he ψ t ρ hρ b m) :
    sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x
        (sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : r ≤ m) y) =
      ⟪sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (by linarith : 0 ≤ r) x,
        sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
          ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ
            hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm y⟩⟫_ℂ := by
  -- The image `g` of `y` lies in the domain of `A₁`, where `A₁ g = g + A g`.
  obtain ⟨hf, hg⟩ := sectionChartSobolevRealization_id_add_apply hμ he ψ t ρ hρ b hψ hρψ hm hP
    ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b
      hψ hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id + P) hm y⟩
  obtain ⟨hu, hAu⟩ := LinearPMap.inner_posPow_half_posPow_half_eq_inner_apply
    (re_inner_nonneg_sectionChartSobolevRealization_id_add hm hP hPnn)
    (ker_sectionChartSobolevRealization_id_add hm hP hPnn)
    ⟨_, mem_domain_posPow_half_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x⟩
    ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b
      hψ hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id + P) hm y⟩
  have hJ := sectionChartSobolevToLpSection_sectionChartSobolevInclusion he ψ t ρ hρ b hμ hψ hρψ
    (by linarith : 0 ≤ r) (by linarith : r ≤ m) y
  rw [sectionEnergyForm_apply, energyRoot_apply, energyRoot_apply,
    show (⟨_, mem_domain_posPow_half_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr
      (sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : r ≤ m) y)⟩ :
        ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (LinearMap.id + P) hm).posPow _ _ (1 / 2)).domain) = ⟨_, hu⟩ from Subtype.ext hJ, hAu,
    hg]
  simp only [hJ, inner_add_right, add_sub_cancel_left]

/-- **The energy form extends `∫ ⟪P u, v⟫ dμ`.** On the elements of `H^r(M; E)` of two smooth
sections `u, v`, the energy form is `∫ ⟪P u, v⟫ dμ`. -/
@[simp]
theorem sectionEnergyForm_toSectionChartSobolevSpace (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr
        (toSectionChartSobolevSpace he ψ t ρ hρ b r u)
        (toSectionChartSobolevSpace he ψ t ρ hρ b r v) =
      ∫ x, ⟪P u x, v x⟫_ℂ ∂μ := by
  -- The element of `H^r(M; E)` of `v` is the inclusion of that of `H^m(M; E)`.
  have hv : toSectionChartSobolevSpace he ψ t ρ hρ b r v =
      sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : r ≤ m)
        (toSectionChartSobolevSpace he ψ t ρ hρ b m v) :=
    sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ (by linarith : 0 ≤ r)
      (by simp)
  rw [hv, sectionEnergyForm_apply_sectionChartSobolevInclusion,
    show (⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ
      hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm (toSectionChartSobolevSpace he ψ t ρ hρ b m v)⟩ :
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm).domain) =
      ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
        hρψ P hm v⟩ from Subtype.ext (by simp),
    sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm hP,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace, ContMDiffSection.inner_toLp, hPP]

/-- **The energy form is Hermitian**: `conj Q(x, y) = Q(y, x)`. -/
@[simp]
theorem conj_sectionEnergyForm (x y : sectionChartSobolevSpace he ψ t ρ hρ b r) :
    conj (sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x y) =
      sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr y x := by
  rw [sectionEnergyForm_apply, sectionEnergyForm_apply, map_sub, inner_conj_symm, inner_conj_symm]

/-- The diagonal of the energy form is real. -/
@[simp]
theorem im_sectionEnergyForm_self (x : sectionChartSobolevSpace he ψ t ρ hρ b r) :
    (sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x x).im = 0 :=
  Complex.conj_eq_iff_im.1 (conj_sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn
    hr x x)

/-- **The energy form is nonnegative**: `0 ≤ re Q(x, x)` on `H^r(M; E)`, since this holds on the
dense subspace of smooth sections. -/
theorem re_sectionEnergyForm_self_nonneg (x : sectionChartSobolevSpace he ψ t ρ hρ b r) :
    0 ≤ (sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x x).re := by
  refine (denseRange_toSectionChartSobolevSpace he ψ t ρ hρ b r).induction_on x
    (isClosed_le continuous_const (by fun_prop)) fun u ↦ ?_
  rw [sectionEnergyForm_toSectionChartSobolevSpace]
  exact hPnn u

/-- **Uniqueness of the energy form.** A bounded sesquilinear form on `H^r(M; E)` that agrees with
`∫ ⟪P u, v⟫ dμ` on smooth sections is the energy form. -/
theorem eq_sectionEnergyForm_of_forall_toSectionChartSobolevSpace
    {B : sectionChartSobolevSpace he ψ t ρ hρ b r →L⋆[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ] ℂ}
    (hB : ∀ u v, B (toSectionChartSobolevSpace he ψ t ρ hρ b r u)
      (toSectionChartSobolevSpace he ψ t ρ hρ b r v) = ∫ x, ⟪P u x, v x⟫_ℂ ∂μ) :
    B = sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr := by
  -- Both forms agree on smooth sections in each variable, which are dense.
  have h₁ : ∀ u, B (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
      sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr
        (toSectionChartSobolevSpace he ψ t ρ hρ b r u) := fun u ↦
    DFunLike.coe_injective <| ext_toSectionChartSobolevSpace
      (f := B (toSectionChartSobolevSpace he ψ t ρ hρ b r u))
      (g := sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr
        (toSectionChartSobolevSpace he ψ t ρ hρ b r u)) (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) fun v ↦ by
        rw [hB, sectionEnergyForm_toSectionChartSobolevSpace]
  exact DFunLike.coe_injective <| ext_toSectionChartSobolevSpace B.continuous
    (sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr).continuous h₁

namespace IsSectionClassicalElliptic

/-- **Gårding's inequality on `H^r(M; E)`.** There is a constant `C` such that every
`x ∈ H^r(M; E)`, `r + r = m`, satisfies `‖x‖²_{H^r} ≤ C (re Q(x, x) + ‖J x‖²_{L²})`, where `Q` is
the energy form and `J` the inclusion into `L²(E, μ)`. -/
theorem exists_norm_sq_le_mul_re_sectionEnergyForm_add_norm_sq :
    ∃ C, ∀ x : sectionChartSobolevSpace he ψ t ρ hρ b r,
      ‖x‖ ^ 2 ≤
        C * ((sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x x).re +
          ‖sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (by linarith : 0 ≤ r) x‖ ^ 2) := by
  -- `re Q(x, x) + ‖J x‖² = ‖A₁^{1/2} J x‖²`, which is equivalent to `‖x‖²_{H^r}`.
  have key : ∃ C, ∀ x : sectionChartSobolevSpace he ψ t ρ hρ b r,
      ‖x‖ ≤ C * ‖energyRoot hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x‖ := by
    obtain rfl : r = ((1 / 2 : ℝ≥0) : ℝ) * m := by push_cast; linarith
    obtain ⟨C, hC⟩ := (hPe.id_add hk).exists_norm_le_mul_norm_posPow
      (isSelfAdjoint_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP)
      (hasCompactResolvent_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP)
      (re_inner_nonneg_sectionChartSobolevRealization_id_add hm hP hPnn)
      (id_add_mem hP hk)
      (ker_sectionChartSobolevRealization_id_add hm hP hPnn) (1 / 2)
    exact ⟨C, fun x ↦ (hC x).1⟩
  obtain ⟨C, hC⟩ := key
  refine ⟨C ^ 2, fun x ↦ ?_⟩
  have hT : (⟪energyRoot hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x,
      energyRoot hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x⟫_ℂ).re =
      ‖energyRoot hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr x‖ ^ 2 :=
    RCLike.re_to_complex.symm.trans (inner_self_eq_norm_sq _)
  have hJ : (⟪sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (by linarith : 0 ≤ r) x,
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (by linarith : 0 ≤ r) x⟫_ℂ).re =
      ‖sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (by linarith : 0 ≤ r) x‖ ^ 2 :=
    RCLike.re_to_complex.symm.trans (inner_self_eq_norm_sq _)
  rw [sectionEnergyForm_apply, Complex.sub_re, hT, hJ, sub_add_cancel, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2

include hμ hψ hρψ in
private theorem denseRange_sectionChartSobolevToLpSection (hr₀ : 0 ≤ r) :
    DenseRange (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hr₀) := by
  refine DenseRange.of_comp (g := toSectionChartSobolevSpace he ψ t ρ hρ b r) ?_
  simpa only [Function.comp_def, sectionChartSobolevToLpSection_toSectionChartSobolevSpace]
    using ContMDiffSection.denseRange_toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (E := E)
      2 μ ENNReal.ofNat_ne_top

private theorem sectionChartSobolevRealization_eq_closedFormOperator :
    sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm =
      ContinuousLinearMap.closedFormOperator
        (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (by linarith : 0 ≤ r))
        (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ (by linarith : 0 ≤ r))
        (denseRange_sectionChartSobolevToLpSection hμ he ψ t ρ hρ b hψ hρψ (by linarith : 0 ≤ r))
        (sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr) := by
  refine ContinuousLinearMap.eq_closedFormOperator_of_isSelfAdjoint _ _ _ _
    (fun x y ↦ (conj_sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr
      y x).symm)
    (hPe.isSelfAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPP)
    fun w ↦ ?_
  obtain ⟨y, hy⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ
    he ψ t ρ hρ b hψ hρψ P hm).1 w.property
  obtain rfl : w = ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization
      hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm y⟩ := Subtype.ext hy.symm
  refine ⟨sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : r ≤ m) y,
    sectionChartSobolevToLpSection_sectionChartSobolevInclusion he ψ t ρ hρ b hμ hψ hρψ
      (by linarith : 0 ≤ r) (by linarith : r ≤ m) y, fun v ↦ ?_⟩
  rw [← conj_sectionEnergyForm, sectionEnergyForm_apply_sectionChartSobolevInclusion,
    inner_conj_symm]

/-- **Weak solutions of the resolvent equation are strong.** Let `A` be the realization of `P` in
`L²(E, μ)`, with domain `H^m(M; E)`, `J : H^r(M; E) → L²(E, μ)` the inclusion, `r + r = m`, and
`Q` the energy form. For every `z ∈ ℂ`, `f ∈ L²(E, μ)` and `u ∈ H^r(M; E)`,
`Q(u, v) - conj z ⟪J u, J v⟫ = ⟪f, J v⟫` holds for every `v ∈ H^r(M; E)` exactly when `u` lies in
`H^m(M; E)` and `A u - z u = f`. This is elliptic regularity for the weak resolvent equation, from
the self-adjointness of `A`. -/
theorem forall_sectionEnergyForm_sub_inner_eq_iff (z : ℂ) (f : LpSection ℂ V E 2 μ)
    (u : sectionChartSobolevSpace he ψ t ρ hρ b r) :
    (∀ v, sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr u v -
        conj z * ⟪sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
          (by linarith : 0 ≤ r) u, sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (by linarith : 0 ≤ r) v⟫_ℂ =
        ⟪f, sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
          (by linarith : 0 ≤ r) v⟫_ℂ) ↔
      ∃ y : sectionChartSobolevSpace he ψ t ρ hρ b m,
        sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : r ≤ m) y = u ∧
          sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
              ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ
                t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm y⟩ -
            z • sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm y = f := by
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
  set J := sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (by linarith : 0 ≤ r)
  have hJ := sectionChartSobolevToLpSection_sectionChartSobolevInclusion he ψ t ρ hρ b hμ hψ hρψ
    (by linarith : 0 ≤ r) (by linarith : r ≤ m)
  constructor
  · intro hu
    have hgraph : (J u, f + z • J u) ∈ A.graph := by
      dsimp only [A]
      rw [sectionChartSobolevRealization_eq_closedFormOperator hμ he ψ t ρ hρ b hψ hρψ hm hE hP
        hPe hk hPP hPnn hr, ContinuousLinearMap.mem_graph_closedFormOperator_iff]
      exact ⟨u, rfl, fun v ↦ by
        rw [inner_add_left, inner_smul_left, ← hu v, sub_add_cancel]⟩
    obtain ⟨g, hg, hAg⟩ := (A.mem_graph_iff).1 hgraph
    obtain ⟨y, hy⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ
      he ψ t ρ hρ b hψ hρψ P hm).1 g.property
    refine ⟨y, sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ
      (by linarith : 0 ≤ r) ((hJ y).trans (hy.trans hg)), ?_⟩
    have hgy : g = ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization
        hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm y⟩ := Subtype.ext hy.symm
    rw [← hgy, hAg, hy, hg, add_sub_cancel_right]
  · rintro ⟨y, rfl, hy⟩ v
    -- `Q(y, v) = conj Q(v, y) = ⟪A J y, J v⟫`.
    rw [← conj_sectionEnergyForm, sectionEnergyForm_apply_sectionChartSobolevInclusion,
      inner_conj_symm, hJ, ← hy, inner_sub_left, inner_smul_left]

/-- **Weak solvability of the resolvent equation.** For `z ∈ ℂ` off the half-line `[0, ∞)`, that
is `im z ≠ 0` or `re z < 0`, and every `f ∈ L²(E, μ)`, there is exactly one `u ∈ H^r(M; E)`,
`r + r = m`, with `Q(u, v) - conj z ⟪J u, J v⟫ = ⟪f, J v⟫` for every `v ∈ H^r(M; E)`, where `Q`
is the energy form and `J` the inclusion into `L²(E, μ)`. By
`TauCeti.IsSectionClassicalElliptic.forall_sectionEnergyForm_sub_inner_eq_iff`, this `u` lies in
`H^m(M; E)` and solves `A u - z u = f`. -/
theorem existsUnique_forall_sectionEnergyForm_sub_inner_eq {z : ℂ} (hz : z.im ≠ 0 ∨ z.re < 0)
    (f : LpSection ℂ V E 2 μ) :
    ∃! u : sectionChartSobolevSpace he ψ t ρ hρ b r, ∀ v,
      sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr u v -
          conj z * ⟪sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (by linarith : 0 ≤ r) u, sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ
              hρψ (by linarith : 0 ≤ r) v⟫_ℂ =
        ⟪f, sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
          (by linarith : 0 ≤ r) v⟫_ℂ := by
  set Q := sectionEnergyForm hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr
  set J := sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (by linarith : 0 ≤ r)
  obtain ⟨C, hC⟩ := hPe.exists_norm_sq_le_mul_re_sectionEnergyForm_add_norm_sq hμ he ψ t ρ hρ b hψ
    hρψ hm hE hP hk hPP hPnn hr
  have hC₁ : 0 < max C 1 := lt_max_of_lt_right one_pos
  have hcoercive : ∀ u, (max C 1)⁻¹ * ‖u‖ ^ 2 ≤ (Q u u).re + 1 * ‖J u‖ ^ 2 := by
    intro u
    rw [one_mul, inv_mul_le_iff₀ hC₁]
    exact (hC u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (re_sectionEnergyForm_self_nonneg hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP
        hPnn hr u) (sq_nonneg _)))
  have hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin
      (ContinuousLinearMap.scalarShiftedForm
        (V := sectionChartSobolevSpace he ψ t ρ hρ b r) J Q (-z))) := by
    rcases hz with hz | hz
    · exact ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_scalarShiftedForm
        (V := sectionChartSobolevSpace he ψ t ρ hρ b r) J (q := Q) (z := -z) («ω» := 1)
        (inv_pos.2 hC₁)
        (im_sectionEnergyForm_self hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr)
        (by simpa using hz) hcoercive
    · exact ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_scalarShiftedForm_of_neg_lt_re
        (V := sectionChartSobolevSpace he ψ t ρ hρ b r) J (q := Q) (z := -z) («ω» := 1)
        (inv_pos.2 hC₁) hcoercive (γ := 0)
        (fun u ↦ by simpa only [zero_mul, RCLike.re_to_complex] using
          re_sectionEnergyForm_self_nonneg hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk hPP hPnn hr u)
        (by simpa using hz)
  have hshift (u v : sectionChartSobolevSpace he ψ t ρ hρ b r) :
      ContinuousLinearMap.scalarShiftedForm
          (V := sectionChartSobolevSpace he ψ t ρ hρ b r) J Q (-z) u v =
        Q u v - conj z * ⟪J u, J v⟫_ℂ := by
    rw [ContinuousLinearMap.scalarShiftedForm_apply, inner_smul_left, map_neg, neg_mul,
      sub_eq_add_neg]
  obtain ⟨u, hu, huniq⟩ := InnerProductSpace.existsUnique_forall_apply_eq _ hunit
    (ContinuousLinearMap.toSesqForm J f)
  refine ⟨u, fun v ↦ ?_, fun u' hu' ↦ huniq u' fun v ↦ ?_⟩
  · simpa only [hshift, ContinuousLinearMap.toSesqForm_apply_coe,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hu v
  · simpa only [hshift, ContinuousLinearMap.toSesqForm_apply_coe,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hu' v

end IsSectionClassicalElliptic

end TauCeti
