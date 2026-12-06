/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1
public import TauCeti.MeasureTheory.Function.LpSection.RestrictScalars

/-!
# The Sobolev space `H¹` of a connection is the chart Sobolev space `H¹`

Let `M` be a closed manifold modelled on `ℝⁿ` with a smooth Riemannian metric and its Riemannian
volume `dV`, let `E` be a smooth complex vector bundle over `M` with a Hermitian metric whose real
part is a smooth Riemannian metric, and let `∇` be a complex-linear connection on `E` which is
metric for that real part. There are two Sobolev spaces of sections of `E` of order one:

* the **connection space** `H¹(E)` (`CovariantDerivative.SobolevH1 ∇`), the completion of the
  smooth sections for the norm `‖σ‖²_{H¹} = ∫ |σ|² dV + ∫ |∇σ|² dV`, a real Hilbert space with an
  injective value map into the real space `L²(E)`;
* the **chart space** `H¹(M; E)` (`TauCeti.sectionChartSobolevSpace`), the closure of the chart
  and frame readings of the smooth sections in a finite sum of Bessel potential spaces `H¹(ℝⁿ)`,
  on which the pseudodifferential operators of the bundle act.

This file shows that they are the same space with equivalent norms: there is a real-linear
isomorphism of Banach spaces `H¹(E) ≃ H¹(M; E)` (`toSectionChartSobolevSpaceEquiv`, in the
namespace `CovariantDerivative.SobolevH1`) which is the identity on smooth sections and commutes
with the inclusions of both spaces into `L²(E)`. In particular an `L²` section is the value of an
element of `H¹(E)` exactly when it lies in `H¹(M; E)`
(`exists_toLp_eq_complexToReal_iff_exists_sectionChartSobolevToLpSection_eq` in the same
namespace). This is the first-order counterpart of the identification of the domain of the form
realization of `∇*∇` with `H²(M; E)`
(`mem_domain_roughLaplacian_iff_exists_sectionChartSobolevToLpSection_eq`).

## The argument

Let `A` be the realization of `L = 1 + ∇*∇` in `L²(E, dV)` with domain `H²(M; E)`, a strictly
positive self-adjoint operator with compact resolvent. On a smooth section `u`, Green's identity
(`CovariantDerivative.SobolevH1.inner_ofSmooth_right`) gives

`‖u‖²_{H¹} = ⟪u, u + ∇*∇ u⟫_{L²} = re ⟪A u, u⟫ = ‖A^{1/2} u‖²`,

the last step by the spectral calculus (`LinearPMap.re_inner_apply_eq_norm_posPow_half_sq`). The
norm `‖A^{1/2} ·‖` is equivalent to the norm of `H¹(M; E)`, since the spectral power `A^{-1/2}`
is an isomorphism of `L²(E, dV)` onto `H¹(M; E)`
(`TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_posPow`). So the two norms are
equivalent on smooth sections, which are dense in both spaces, and the identity of the smooth
sections extends to an isomorphism (`LinearEquiv.extend`).

## Main definitions

* `CovariantDerivative.SobolevH1.toSectionChartSobolevSpaceEquiv`: the isomorphism
  `H¹(E) ≃ H¹(M; E)`.

## Main results

All in the namespace `CovariantDerivative.SobolevH1`:

* `toSectionChartSobolevSpaceEquiv_ofSmooth`,
  `toSectionChartSobolevSpaceEquiv_symm_toSectionChartSobolevSpace`: the isomorphism and its
  inverse are the identity on smooth sections.
* `complexToReal_sectionChartSobolevToLpSection_toSectionChartSobolevSpaceEquiv`,
  `toLp_toSectionChartSobolevSpaceEquiv_symm`: the isomorphism and its inverse commute with the
  values in `L²(E)`.
* `exists_toLp_eq_complexToReal_iff_exists_sectionChartSobolevToLpSection_eq`: the values of
  `H¹(E)` in `L²(E)` are the elements of `H¹(M; E)`.

## References

* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes **5**, AMS, 1999, Chapter 2 (Sobolev spaces of a compact manifold defined by covariant
  derivatives, and their description in charts).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §7 (Sobolev spaces on a compact manifold) and Chapter II, §10 (powers of positive
  elliptic operators and their Sobolev domains).
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace NNReal Distributions

noncomputable section

namespace CovariantDerivative.SobolevH1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E}
  [ContMDiffCovariantDerivative cov ∞]
  (hJ : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x), cov (Complex.I • ⇑σ) x v = Complex.I • cov σ x v)
  (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hcov : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    cov.IsMetricCompatible)
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

local instance instIsContinuousRiemannianBundleTangentSpaceSectionChartSobolev :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local instance instIsContMDiffRiemannianBundleOneTangentSpaceSectionChartSobolev :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-! ### Smooth sections -/

include hE hcov in
/-- **The `H¹` norm of a smooth section is the quadratic form of `1 + ∇*∇`.** For a smooth section
`u`, `‖u‖²_{H¹} = re ⟪A u, u⟫`, where `A` is the realization of `1 + ∇*∇` in `L²(E, dV)`. This is
Green's identity `‖u‖²_{H¹} = ⟪u, u + ∇*∇ u⟫_{L²}`. -/
private theorem norm_ofSmooth_sq_eq_re_inner (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    haveI := hE
    haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
    ‖ofSmooth cov u‖ ^ 2 = RCLike.re ⟪sectionChartSobolevRealization
      hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id +
        cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
      zero_le_two ⟨_, toLp_mem_domain_sectionChartSobolevRealization _ he ψ t ρ hρ b hψ hρψ he ψ
        t ρ hρ b hψ hρψ _ _ u⟩,
      ContMDiffSection.toLp 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) u⟫_ℂ := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  have hL := cov.id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators
    (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ
  -- The real rough Laplacian of `u` is its complex rough Laplacian.
  have hΔ : cov.smoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) u =
      cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ u :=
    (LinearMap.congr_fun (cov.restrictScalars_complexSmoothRoughLaplacian _ hJ) u).symm
  rw [← real_inner_self_eq_norm_sq, inner_ofSmooth_right hcov, hΔ,
    toLp_ofSmooth_eq_complexToReal hE, toLp_ofSmooth_eq_complexToReal hE,
    LpSection.inner_complexToReal, sectionChartSobolevRealization_toLp _ he ψ t ρ hρ b hψ hρψ he ψ
      t ρ hρ b hψ hρψ _ _ hL u, ← inner_conj_symm, RCLike.conj_re, LinearMap.add_apply,
    LinearMap.id_apply]

include hJ hE hcov hψ hρψ in
/-- **The two `H¹` norms are equivalent on smooth sections**: there is `C` with
`‖u‖_{H¹(M; E)} ≤ C ‖u‖_{H¹(E)}` and `‖u‖_{H¹(E)} ≤ C ‖u‖_{H¹(M; E)}` for every smooth section
`u`. Both are equivalent to `‖A^{1/2} u‖`, for the realization `A` of `1 + ∇*∇`. -/
private theorem exists_norm_toSectionChartSobolevSpace_le_and_norm_ofSmooth_le :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    haveI := hE
    haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖toSectionChartSobolevSpace he ψ t ρ hρ b 1 u‖ ≤ C * ‖ofSmooth cov u‖ ∧
        ‖ofSmooth cov u‖ ≤ C * ‖toSectionChartSobolevSpace he ψ t ρ hρ b 1 u‖ := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  have hP := cov.id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators
    (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ
  have hPe := cov.isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian
    (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ
  have hA := cov.isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ
    hE hcov he ψ t ρ hρ b hψ hρψ
  have h :=
    cov.hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ hE
      hcov he ψ t ρ hρ b hψ hρψ
  have hpos := fun f ↦ (sq_nonneg _).trans
    (cov.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ
      hE hcov he ψ t ρ hρ b hψ hρψ f)
  have hker := cov.ker_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian_eq_bot hJ
    hE hcov he ψ t ρ hρ b hψ hρψ
  -- The norm of `H^{(1/2) · 2}(M; E) = H¹(M; E)` is equivalent to `‖A^{1/2} ·‖`.
  obtain ⟨C, hC⟩ := hPe.exists_norm_le_mul_norm_posPow hA h hpos hP hker (1 / 2)
  refine ⟨C, fun u ↦ ?_⟩
  set x := toSectionChartSobolevSpace he ψ t ρ hρ b (((1 / 2 : ℝ≥0) : ℝ) * 2) u
  -- `‖u‖_{H¹(E)} = ‖A^{1/2} u‖`.
  obtain ⟨hu, hAu⟩ := LinearPMap.re_inner_apply_eq_norm_posPow_half_sq hpos hker
    ⟨_, toLp_mem_domain_sectionChartSobolevRealization _ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      _ _ u⟩
  rw [← norm_ofSmooth_sq_eq_re_inner hJ hE hcov he ψ t ρ hρ b hψ hρψ u] at hAu
  have hnorm := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hAu
  -- The element `x` of `H^{(1/2) · 2}(M; E)` has value `u` in `L²(E)`, and the norm of `u` in
  -- `H¹(M; E)`.
  have hx : (⟨_, hPe.sectionChartSobolevToLpSection_mem_domain_posPow hA h hpos hP hker x⟩ :
      (LinearPMap.posPow _ hA h (1 / 2)).domain) = ⟨_, hu⟩ :=
    Subtype.ext (sectionChartSobolevToLpSection_toSectionChartSobolevSpace _ _ _ _ _ _ _ _ _ _ u)
  have hx' : ‖x‖ = ‖toSectionChartSobolevSpace he ψ t ρ hρ b 1 u‖ := by
    rw [LinearMap.norm_toRangeClosure, LinearMap.norm_toRangeClosure]
    -- The orders `(1 / 2) · 2` and `1` are equal but not definitionally so.
    have key (s : ℝ) (hs : s = 1) :
        ‖sectionChartReading he ψ t ρ hρ b s u‖ = ‖sectionChartReading he ψ t ρ hρ b 1 u‖ := by
      subst hs
      rfl
    exact key _ (by norm_num)
  obtain ⟨h₁, h₂⟩ := hC x
  rw [hx, ← hnorm, hx'] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-! ### The isomorphism `H¹(E) ≃ H¹(M; E)` -/

/-- **`H¹(E)` is the chart Sobolev space `H¹(M; E)`.** On a closed manifold modelled on `ℝⁿ` with
a smooth Riemannian metric, let `∇` be a complex-linear connection on a Hermitian bundle `E`,
metric for the real part of the Hermitian metric. This is the real-linear isomorphism of Banach
spaces `H¹(E) ≃ H¹(M; E)` from the Sobolev space of `∇` onto the Sobolev space of chart and frame
data which is the identity on smooth sections (`toSectionChartSobolevSpaceEquiv_ofSmooth`): the
continuous extension (`LinearEquiv.extend`) of the identity of the smooth sections, dense in both
spaces. It commutes with the inclusions of both spaces into `L²(E)`
(`complexToReal_sectionChartSobolevToLpSection_toSectionChartSobolevSpaceEquiv`). In particular
the norms `(∫ |σ|² dV + ∫ |∇σ|² dV)^{1/2}` and `‖σ‖_{H¹(M; E)}` are equivalent. -/
def toSectionChartSobolevSpaceEquiv :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    haveI := hE
    haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
    cov.SobolevH1 ≃L[ℝ] sectionChartSobolevSpace he ψ t ρ hρ b 1 :=
  letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  haveI := hE
  haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  have hC :=
    exists_norm_toSectionChartSobolevSpace_le_and_norm_ofSmooth_le hJ hE hcov he ψ t ρ hρ b hψ hρψ
  (LinearEquiv.refl ℝ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯).extend (ofSmooth cov)
    ((toSectionChartSobolevSpace he ψ t ρ hρ b 1).restrictScalars ℝ) (denseRange_ofSmooth cov)
    ⟨hC.choose, fun u ↦ (hC.choose_spec u).1⟩
    (sectionChartReading he ψ t ρ hρ b 1).denseRange_toRangeClosure
    ⟨hC.choose, fun u ↦ (hC.choose_spec u).2⟩

/-- The isomorphism `H¹(E) ≃ H¹(M; E)` is the identity on smooth sections. -/
@[simp]
theorem toSectionChartSobolevSpaceEquiv_ofSmooth (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    haveI := hE
    haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
    toSectionChartSobolevSpaceEquiv hJ hE hcov he ψ t ρ hρ b hψ hρψ (ofSmooth cov u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b 1 u := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  unfold toSectionChartSobolevSpaceEquiv
  exact LinearEquiv.extend_eq _ _ _ _ _ _ _ u

/-- The inverse of the isomorphism `H¹(E) ≃ H¹(M; E)` is the identity on smooth sections. -/
@[simp]
theorem toSectionChartSobolevSpaceEquiv_symm_toSectionChartSobolevSpace
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    haveI := hE
    haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
    (toSectionChartSobolevSpaceEquiv hJ hE hcov he ψ t ρ hρ b hψ hρψ).symm
      (toSectionChartSobolevSpace he ψ t ρ hρ b 1 u) = ofSmooth cov u := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  rw [ContinuousLinearEquiv.symm_apply_eq, toSectionChartSobolevSpaceEquiv_ofSmooth]

/-- **The isomorphism `H¹(E) ≃ H¹(M; E)` commutes with the values in `L²(E)`**: the value in the
real space `L²(E)` of `w ∈ H¹(E)` is the image in the complex space `L²(E)` of the corresponding
element of `H¹(M; E)`. -/
@[simp]
theorem complexToReal_sectionChartSobolevToLpSection_toSectionChartSobolevSpaceEquiv :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    haveI := hE
    haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
    ∀ w : cov.SobolevH1, LpSection.complexToReal (sectionChartSobolevToLpSection
      (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) he ψ t ρ hρ b
      hasSmoothPositiveDensity_riemannianVolume hψ hρψ zero_le_one
      (toSectionChartSobolevSpaceEquiv hJ hE hcov he ψ t ρ hρ b hψ hρψ w)) = toLp cov w := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  refine fun w ↦ induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [toSectionChartSobolevSpaceEquiv_ofSmooth,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace, toLp_ofSmooth_eq_complexToReal hE]

/-- **The inverse of the isomorphism `H¹(E) ≃ H¹(M; E)` commutes with the values in `L²(E)`**:
the value in the real space `L²(E)` of the element of `H¹(E)` corresponding to `x ∈ H¹(M; E)` is
the image of `x` in the complex space `L²(E)`. -/
@[simp]
theorem toLp_toSectionChartSobolevSpaceEquiv_symm :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    haveI := hE
    haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
    ∀ x : sectionChartSobolevSpace he ψ t ρ hρ b 1,
      toLp cov ((toSectionChartSobolevSpaceEquiv hJ hE hcov he ψ t ρ hρ b hψ hρψ).symm x) =
        LpSection.complexToReal (sectionChartSobolevToLpSection
          (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) he ψ t ρ hρ b
          hasSmoothPositiveDensity_riemannianVolume hψ hρψ zero_le_one x) := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  intro x
  rw [← complexToReal_sectionChartSobolevToLpSection_toSectionChartSobolevSpaceEquiv hJ hE hcov he ψ
    t ρ hρ b hψ hρψ, ContinuousLinearEquiv.apply_symm_apply]

include hJ hE hcov in
/-- **The values of `H¹(E)` in `L²(E)` are the elements of `H¹(M; E)`.** On a closed manifold
modelled on `ℝⁿ` with a smooth Riemannian metric, for a complex-linear connection `∇` on a
Hermitian bundle `E`, metric for the real part of the Hermitian metric, an `L²` section is the
value of an element of the Sobolev space `H¹(E)` of `∇` exactly when it lies in the Sobolev space
`H¹(M; E)` of chart and frame data. -/
theorem exists_toLp_eq_complexToReal_iff_exists_sectionChartSobolevToLpSection_eq
    {f : LpSection ℂ V E 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)} :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    haveI := hE
    haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
    (∃ w : cov.SobolevH1, toLp cov w = LpSection.complexToReal f) ↔
      ∃ x : sectionChartSobolevSpace he ψ t ρ hρ b 1,
        sectionChartSobolevToLpSection (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) he ψ t ρ hρ b
          hasSmoothPositiveDensity_riemannianVolume hψ hρψ zero_le_one x = f := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  set L := toSectionChartSobolevSpaceEquiv hJ hE hcov he ψ t ρ hρ b hψ hρψ
  have hL := complexToReal_sectionChartSobolevToLpSection_toSectionChartSobolevSpaceEquiv hJ hE hcov
    he ψ t ρ hρ b hψ hρψ
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨L w, LpSection.complexToReal.injective ((hL w).trans hw)⟩,
    fun ⟨x, hx⟩ ↦ ⟨L.symm x, ?_⟩⟩
  rw [toLp_toSectionChartSobolevSpaceEquiv_symm hJ hE hcov he ψ t ρ hρ b hψ hρψ x, hx]

end CovariantDerivative.SobolevH1
