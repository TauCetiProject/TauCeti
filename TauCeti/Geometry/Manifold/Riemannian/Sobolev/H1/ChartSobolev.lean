/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Power
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H2
import TauCeti.Analysis.Pseudodifferential.Manifold.Spectrum
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.RCLike

/-!
# `H¹(M)` is the chart Sobolev space `H¹`

Let `M` be a closed manifold modelled on `ℝⁿ`, `n ≠ 0`, with a smooth Riemannian metric and its
Riemannian volume `dV`. There are two Sobolev spaces of order one on `M`:

* the **Riemannian space** `H¹(M)` (`TauCeti.Manifold.SobolevH1`), the completion of the real
  smooth functions for `‖u‖²_{H¹} = ∫ u² dV + ∫ ‖∇u‖² dV`, on which the Dirichlet form and the
  spectral theory of the Laplacian are built;
* the **chart space** `H¹` of a chart partition (`TauCeti.chartSobolevSpace`), the closure of the
  chart readings of the complex smooth functions in a finite sum of Bessel potential spaces
  `H¹(ℝⁿ)`, on which the pseudodifferential operators of `M` act.

This file shows that they agree. The complexification of real functions extends to a real-linear
map `H¹(M) → H¹` (`TauCeti.Manifold.SobolevH1.toChartSobolevSpace`) which is bounded above and
below (`TauCeti.Manifold.SobolevH1.exists_norm_le_mul_norm_toChartSobolevSpace`) and commutes with
the inclusions of both spaces into `L²(M)`
(`TauCeti.Manifold.SobolevH1.chartSobolevToLp_toChartSobolevSpace`). A real function `f ∈ L²(M)`
is the value of an element of `H¹(M)` exactly when its complexification lies in the chart space
`H¹` (`TauCeti.Manifold.SobolevH1.exists_toLp_eq_iff_exists_chartSobolevToLp_eq`).

The comparison goes through the spectral square root of `1 - Δ`, where `Δ = div grad`. The
complexification of `1 - Δ` is a formally self-adjoint elliptic classical pseudodifferential
operator of order `2`, by
`complexifyLinearMap_id_sub_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators` and
`TauCeti.isClassicalElliptic_complexifyLinearMap_id_sub_smoothLaplaceBeltrami`, so its
realization `A` in the complex space `L²(M)` with domain `H²` is self-adjoint with compact
resolvent. Its quadratic form on a complex smooth function `v` is the sum of the squared `H¹(M)`
norms of the real and imaginary parts of `v` (in the namespace `TauCeti.Manifold.SobolevH1`,
`re_inner_chartSobolevRealization_id_sub_smoothLaplaceBeltrami_toL2`), so `A` is bounded below by
`1`, and its spectral square root measures the norm of `H¹(M)`: for a real smooth function `u`,
`‖A^{1/2} u‖ = ‖u‖_{H¹}` (in the same namespace,
`norm_posPow_half_chartSobolevRealization_id_sub_smoothLaplaceBeltrami`).
Since `A^{-1/2}` is an isomorphism of `L²(M)` onto the chart space `H¹`
(`TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_posPow`), the two norms are equivalent on
smooth functions, which are dense in both spaces.

## Main definitions

* `TauCeti.Manifold.SobolevH1.toChartSobolevSpace`: the inclusion of `H¹(M)` into the chart space
  `H¹`.

## Main results

All in the namespace `TauCeti.Manifold.SobolevH1`:

* `exists_toLp_eq_iff_exists_chartSobolevToLp_eq`: the values of `H¹(M)` in `L²(M)` are the real
  functions in the chart space `H¹`.
* `exists_norm_le_mul_norm_toChartSobolevSpace`: the norms of `H¹(M)` and of the chart space `H¹`
  are equivalent.
* `norm_posPow_half_chartSobolevRealization_id_sub_smoothLaplaceBeltrami`: on smooth functions,
  the norm of `H¹(M)` is the spectral norm `‖(1 - Δ)^{1/2} u‖`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §7 (Sobolev spaces on a compact manifold) and Chapter II, §10 (powers of positive
  elliptic operators and their Sobolev domains).
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes **5**, AMS, 1999, Chapter 2 (Sobolev spaces of a compact Riemannian manifold).
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace Distributions NNReal

noncomputable section

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

attribute [local instance] Manifold.SobolevH1.instIsContinuousRiemannianBundleOfContMDiffInfty

/-- A smooth metric is `C¹`. -/
local instance instIsContMDiffRiemannianBundleOneTangentSpaceChartSobolev :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

namespace Manifold.SobolevH1

/-! ### Real and imaginary parts -/

/-- The squared norm in `H¹(M)` of a real smooth function `a` is `⟪(1 - Δ) a, a⟫_{L²}`. -/
private theorem norm_ofSmooth_sq_eq_inner (a : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) :
    ‖ofSmooth a‖ ^ 2 = ⟪toLp (ofSmooth
      ((LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M :
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) a)),
        toLp (ofSmooth a)⟫_ℝ := by
  rw [norm_sq_eq_dirichletForm_add, dirichletForm_eq_inner_negLaplacian
      (toLp_ofSmooth_mem_domain_negLaplacian a), ← toLp_ofSmooth_neg_smoothLaplaceBeltrami,
    ← real_inner_self_eq_norm_sq, ← inner_add_left, ← map_add, ← map_add]
  simp [sub_eq_add_neg, add_comm]

omit [T2Space M] in
/-- The squared norm in `L²(M)` of a complex smooth function `v` is the sum of the squared norms of
its real and imaginary parts. -/
private theorem norm_toL2_sq (v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ‖ContMDiffMap.toL2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) v‖ ^ 2 =
      ‖toLp (ofSmooth (ContMDiffMap.re v))‖ ^ 2 + ‖toLp (ofSmooth (ContMDiffMap.im v))‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, toL2_eq_ofRealCLM_compLp_add,
    Lp.re_inner_ofRealCLM_compLp_add_I_smul, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

end Manifold.SobolevH1

/-! ### The operator `1 - Δ` -/

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The complexification of `1 - Δ` is `1` plus the complexification of `-Δ`. -/
private theorem complexifyLinearMap_id_sub_smoothLaplaceBeltrami_eq :
    ContMDiffMap.complexifyLinearMap
        (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) =
      LinearMap.id +
        ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) := by
  rw [sub_eq_add_neg, map_add]
  congr 1
  ext1 f
  rw [ContMDiffMap.complexifyLinearMap_apply, LinearMap.id_apply, LinearMap.id_apply,
    LinearMap.id_apply]
  exact ContMDiffMap.ofReal_re_add_I_smul_im f

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The complexification of `1 - Δ`, where `Δ = div grad`, is a classical pseudodifferential
operator of order `2`. -/
theorem complexifyLinearMap_id_sub_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators :
    ContMDiffMap.complexifyLinearMap
        (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) ∈
      classicalPseudodifferentialOperators (n := n) (M := M) 2 := by
  rw [complexifyLinearMap_id_sub_smoothLaplaceBeltrami_eq]
  exact add_mem (classicalPseudodifferentialOperators_le 2 (by norm_num)
      id_mem_classicalPseudodifferentialOperators)
    complexifyLinearMap_neg_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **The complexification of `1 - Δ` is elliptic** of order `2`: it differs from the
complexification of `-Δ` by an operator of order `0`. -/
theorem isClassicalElliptic_complexifyLinearMap_id_sub_smoothLaplaceBeltrami :
    IsClassicalElliptic 2 (ContMDiffMap.complexifyLinearMap
      (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M)) := by
  rw [complexifyLinearMap_id_sub_smoothLaplaceBeltrami_eq, add_comm,
    isClassicalElliptic_add_iff (classicalPseudodifferentialOperators_le 1 (by norm_num)
      id_mem_classicalPseudodifferentialOperators)]
  exact isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami

/-- **The complexification of `1 - Δ` is formally self-adjoint** for the Riemannian volume. -/
theorem integral_inner_complexifyLinearMap_id_sub_smoothLaplaceBeltrami
    (u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∫ x, ⟪ContMDiffMap.complexifyLinearMap
        (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) u x, v x⟫_ℂ
        ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M =
      ∫ x, ⟪u x, ContMDiffMap.complexifyLinearMap
        (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M) v x⟫_ℂ
        ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M := by
  have h := integral_inner_complexifyLinearMap_neg_smoothLaplaceBeltrami (M := M) u v
  rw [← ContMDiffMap.inner_toL2, ← ContMDiffMap.inner_toL2] at h ⊢
  rw [complexifyLinearMap_id_sub_smoothLaplaceBeltrami_eq, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.id_apply, LinearMap.id_apply, map_add, map_add, inner_add_left,
    inner_add_right, h]

variable {ι : Type*} [Fintype ι] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)

variable [NeZero n] in
/-- **The `H²` realization of the complexification of `1 - Δ` is self-adjoint.** -/
theorem isSelfAdjoint_chartSobolevRealization_id_sub_smoothLaplaceBeltrami :
    IsSelfAdjoint (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
      (ContMDiffMap.complexifyLinearMap
        (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M)) zero_le_two) :=
  IsClassicalElliptic.isSelfAdjoint_chartSobolevRealization _ hc ψ hψ _
    isClassicalElliptic_complexifyLinearMap_id_sub_smoothLaplaceBeltrami
    integral_inner_complexifyLinearMap_id_sub_smoothLaplaceBeltrami

variable [NeZero n] in
/-- **The `H²` realization of the complexification of `1 - Δ` has compact resolvent.** -/
theorem hasCompactResolvent_chartSobolevRealization_id_sub_smoothLaplaceBeltrami :
    (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
      (ContMDiffMap.complexifyLinearMap
        (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
      zero_le_two).HasCompactResolvent :=
  IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization _ hc ψ hψ
    isClassicalElliptic_complexifyLinearMap_id_sub_smoothLaplaceBeltrami two_pos
    integral_inner_complexifyLinearMap_id_sub_smoothLaplaceBeltrami

namespace Manifold.SobolevH1

/-! ### The quadratic form of `1 - Δ` -/

/-- **The quadratic form of `1 - Δ` is the energy of the real and imaginary parts.** For a complex
smooth function `v`, the realization `A` of the complexification of `1 - Δ` satisfies
`re ⟪A v, v⟫ = ‖Re v‖²_{H¹} + ‖Im v‖²_{H¹}`, the squared norms taken in `H¹(M)`. -/
theorem re_inner_chartSobolevRealization_id_sub_smoothLaplaceBeltrami_toL2
    (v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    RCLike.re ⟪chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap
          (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M)) zero_le_two
        ⟨_, toLp_mem_domain_chartSobolevRealization _ hc ψ hψ _ _ v⟩,
      ContMDiffMap.toL2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) v⟫_ℂ =
      ‖ofSmooth (ContMDiffMap.re v)‖ ^ 2 + ‖ofSmooth (ContMDiffMap.im v)‖ ^ 2 := by
  rw [chartSobolevRealization_toLp _ hc ψ hψ _ _
      complexifyLinearMap_id_sub_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators,
    ← ContMDiffMap.toL2_apply, toL2_complexifyLinearMap, toL2_eq_ofRealCLM_compLp_add,
    Lp.re_inner_ofRealCLM_compLp_add_I_smul, norm_ofSmooth_sq_eq_inner, norm_ofSmooth_sq_eq_inner]

/-- **The realization of `1 - Δ` is bounded below by `1`**: `‖f‖² ≤ re ⟪A f, f⟫` for every `f` in
its domain `H²`. On a smooth function this compares the `L²` and `H¹(M)` norms of its real and
imaginary parts, and the smooth functions are dense in `H²`. -/
theorem norm_sq_le_re_inner_chartSobolevRealization_id_sub_smoothLaplaceBeltrami
    (f : (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
      (ContMDiffMap.complexifyLinearMap
        (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M)) zero_le_two).domain) :
    ‖(f : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))‖ ^ 2 ≤
      RCLike.re ⟪chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap
          (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M)) zero_le_two f,
        (f : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))⟫_ℂ := by
  have hP :=
    complexifyLinearMap_id_sub_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators
      (n := n) (M := M)
  obtain ⟨x, hx⟩ := (mem_domain_chartSobolevRealization_iff _ hc ψ hψ _ zero_le_two).1 f.property
  rw [chartSobolevRealization_apply _ hc ψ hψ _ zero_le_two hx, ← hx]
  -- Both sides are continuous on `H²`, in which the smooth functions are dense.
  refine (chartReading hc ψ 2).denseRange_toRangeClosure.induction_on x
    (isClosed_le (by fun_prop) (by fun_prop)) fun v ↦ ?_
  have h := re_inner_chartSobolevRealization_id_sub_smoothLaplaceBeltrami_toL2 hc ψ hψ v
  rw [chartSobolevRealization_toLp _ hc ψ hψ _ _ hP, ← ContMDiffMap.toL2_apply] at h
  rw [chartSobolevExtension_toChartSobolevSpace_of_mem hP hψ (by norm_num),
    chartSobolevSpaceZeroEquivLp_toChartSobolevSpace, chartSobolevToLp_toChartSobolevSpace,
    ← ContMDiffMap.toL2_apply, ← ContMDiffMap.toL2_apply, h, norm_toL2_sq]
  gcongr <;> exact norm_toLp_le _

/-- **The realization of `1 - Δ` is injective**, being bounded below by `1`. -/
theorem ker_chartSobolevRealization_id_sub_smoothLaplaceBeltrami_eq_bot :
    (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
      (ContMDiffMap.complexifyLinearMap
        (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
      zero_le_two).ker = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
  obtain ⟨y, rfl, hy⟩ := LinearPMap.mem_ker_iff.1 hf
  have h := norm_sq_le_re_inner_chartSobolevRealization_id_sub_smoothLaplaceBeltrami hc ψ hψ y
  rw [hy, inner_zero_left, map_zero] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (by positivity)))

/-! ### The spectral norm of `H¹(M)` -/

variable [NeZero n]

/-- **The spectral norm of `1 - Δ`.** For a complex smooth function `v`, the spectral square root
`A^{1/2}` of the realization `A` of the complexification of `1 - Δ` satisfies
`‖A^{1/2} v‖² = ‖Re v‖²_{H¹} + ‖Im v‖²_{H¹}`, the squared norms taken in `H¹(M)`. In particular
`‖A^{1/2} u‖ = ‖u‖_{H¹}` for a real smooth function `u`. -/
theorem norm_posPow_half_chartSobolevRealization_id_sub_smoothLaplaceBeltrami
    (v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ‖(chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap
          (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M)) zero_le_two).posPow
        (isSelfAdjoint_chartSobolevRealization_id_sub_smoothLaplaceBeltrami hc ψ hψ)
        (hasCompactResolvent_chartSobolevRealization_id_sub_smoothLaplaceBeltrami hc ψ hψ) (1 / 2)
        ⟨_, IsClassicalElliptic.toLp_mem_domain_posPow_chartSobolevRealization _ _
          (fun f ↦ (sq_nonneg _).trans
            (norm_sq_le_re_inner_chartSobolevRealization_id_sub_smoothLaplaceBeltrami hc ψ hψ f))
          isClassicalElliptic_complexifyLinearMap_id_sub_smoothLaplaceBeltrami
          (ker_chartSobolevRealization_id_sub_smoothLaplaceBeltrami_eq_bot hc ψ hψ) _ v⟩‖ ^ 2 =
      ‖ofSmooth (ContMDiffMap.re v)‖ ^ 2 + ‖ofSmooth (ContMDiffMap.im v)‖ ^ 2 := by
  set A := chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
    (ContMDiffMap.complexifyLinearMap
      (LinearMap.id - smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M)) zero_le_two
  have hpos : ∀ f : A.domain, 0 ≤ RCLike.re ⟪A f, (f : Lp ℂ 2 _)⟫_ℂ := fun f ↦ (sq_nonneg _).trans
    (norm_sq_le_re_inner_chartSobolevRealization_id_sub_smoothLaplaceBeltrami hc ψ hψ f)
  have hker := ker_chartSobolevRealization_id_sub_smoothLaplaceBeltrami_eq_bot hc ψ hψ
  set u : A.domain := ⟨_, toLp_mem_domain_chartSobolevRealization _ hc ψ hψ _ _ v⟩
  -- `u = A^{-1} (A u) = A^{-1/2} (A^{-1/2} (A u))`, so `‖A^{1/2} u‖² = re ⟪A u, u⟫`.
  have hu : A.negPow (isSelfAdjoint_chartSobolevRealization_id_sub_smoothLaplaceBeltrami hc ψ hψ)
      (hasCompactResolvent_chartSobolevRealization_id_sub_smoothLaplaceBeltrami hc ψ hψ) 1 (A u) =
      u := by
    rw [LinearPMap.negPow_one hpos, A.greenOperator_apply_apply_of_ker_eq_bot _ _ hker]
  obtain ⟨hu', hA'⟩ := LinearPMap.posPow_apply_of_negPow_apply_eq hpos hker
    ((LinearPMap.negPow_half_apply_negPow_half_apply hpos 1 (A u)).trans hu)
  -- The goal names the same element of the domain of `A^{1/2}` with another membership proof.
  calc _ = ‖A.posPow _ _ (1 / 2) ⟨u, hu'⟩‖ ^ 2 := rfl
    _ = _ := by
      rw [hA', ← LinearPMap.re_inner_negPow_apply_eq_norm_sq hpos, hu, ← inner_conj_symm,
        RCLike.conj_re,
        ← re_inner_chartSobolevRealization_id_sub_smoothLaplaceBeltrami_toL2 hc ψ hψ v,
        ContMDiffMap.toL2_apply]

/-! ### The inclusion of `H¹(M)` into the chart space `H¹` -/

include hψ in
/-- **The two `H¹` norms are equivalent on smooth functions.** There is `C` such that for every
complex smooth function `v`, with `E(v)² = ‖Re v‖²_{H¹} + ‖Im v‖²_{H¹}` taken in `H¹(M)`, the norm
of `v` in the chart space `H¹` is at most `C E(v)`, and `E(v)` is at most `C` times that norm.
Both are equivalent to `‖A^{1/2} v‖` for the realization `A` of `1 - Δ`. -/
private theorem exists_norm_toChartSobolevSpace_le_and_le :
    ∃ C, ∀ v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖_root_.TauCeti.toChartSobolevSpace hc ψ 1 v‖ ≤
          C * √(‖ofSmooth (ContMDiffMap.re v)‖ ^ 2 + ‖ofSmooth (ContMDiffMap.im v)‖ ^ 2) ∧
        √(‖ofSmooth (ContMDiffMap.re v)‖ ^ 2 + ‖ofSmooth (ContMDiffMap.im v)‖ ^ 2) ≤
          C * ‖_root_.TauCeti.toChartSobolevSpace hc ψ 1 v‖ := by
  have hpos := fun f ↦ (sq_nonneg _).trans
    (norm_sq_le_re_inner_chartSobolevRealization_id_sub_smoothLaplaceBeltrami hc ψ hψ f)
  -- The norm of `H^{(1/2) · 2} = H¹` is equivalent to `‖A^{1/2} ·‖`.
  obtain ⟨C, hC⟩ := isClassicalElliptic_complexifyLinearMap_id_sub_smoothLaplaceBeltrami
    |>.exists_norm_le_mul_norm_posPow
      (isSelfAdjoint_chartSobolevRealization_id_sub_smoothLaplaceBeltrami hc ψ hψ)
      (hasCompactResolvent_chartSobolevRealization_id_sub_smoothLaplaceBeltrami hc ψ hψ) hpos
      (ker_chartSobolevRealization_id_sub_smoothLaplaceBeltrami_eq_bot hc ψ hψ) (1 / 2)
  refine ⟨C, fun v ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hC (_root_.TauCeti.toChartSobolevSpace hc ψ (((1 / 2 : ℝ≥0) : ℝ) * 2) v)
  -- The orders `(1 / 2) · 2` and `1` are equal but not definitionally so.
  have key (s : ℝ) (hs : s = 1) :
      ‖chartReading hc ψ s v‖ = ‖chartReading hc ψ 1 v‖ := by
    subst hs
    rfl
  rw [LinearMap.norm_toRangeClosure, key _ (by norm_num), ← LinearMap.norm_toRangeClosure] at h₁ h₂
  simp only [_root_.TauCeti.chartSobolevToLp_toChartSobolevSpace] at h₁ h₂
  have hE := norm_posPow_half_chartSobolevRealization_id_sub_smoothLaplaceBeltrami hc ψ hψ v
  rw [← hE, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨h₁, h₂⟩

include hψ in
/-- The norm in the chart space `H¹` of a real smooth function `a` is at most `C ‖a‖_{H¹}`. -/
private theorem exists_norm_toChartSobolevSpace_ofReal_le :
    ∃ C, ∀ a : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯,
      ‖_root_.TauCeti.toChartSobolevSpace hc ψ 1 (ContMDiffMap.ofReal a)‖ ≤ C * ‖ofSmooth a‖ := by
  obtain ⟨C, hC⟩ := exists_norm_toChartSobolevSpace_le_and_le hc ψ hψ
  refine ⟨C, fun a ↦ ?_⟩
  have hre : ContMDiffMap.re (ContMDiffMap.ofReal a) = a := by
    ext x
    simp
  have him : ContMDiffMap.im (ContMDiffMap.ofReal a) = 0 := by
    ext x
    simp
  simpa [hre, him, Real.sqrt_sq (norm_nonneg _)] using (hC (ContMDiffMap.ofReal a)).1

include hψ in
/-- The norm in `H¹(M)` of the real part of a complex smooth function `v` is at most `C` times the
norm of `v` in the chart space `H¹`. -/
private theorem exists_norm_ofSmooth_re_le :
    ∃ C, ∀ v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖ofSmooth (ContMDiffMap.re v)‖ ≤ C * ‖_root_.TauCeti.toChartSobolevSpace hc ψ 1 v‖ := by
  obtain ⟨C, hC⟩ := exists_norm_toChartSobolevSpace_le_and_le hc ψ hψ
  refine ⟨C, fun v ↦ (Real.le_sqrt_of_sq_le ?_).trans (hC v).2⟩
  exact le_add_of_nonneg_right (sq_nonneg _)

include hψ in
/-- **The inclusion of `H¹(M)` into the chart space `H¹`.** On a closed manifold modelled on `ℝⁿ`,
`n ≠ 0`, with a smooth Riemannian metric, this is the real-linear map from the Riemannian Sobolev
space `H¹(M)` to the Sobolev space `H¹` of a chart partition that sends a real smooth function to
its complexification (`TauCeti.Manifold.SobolevH1.toChartSobolevSpace_ofSmooth`): the continuous
extension of the complexification, bounded in the norm of `H¹(M)`. It commutes with the inclusions
of both spaces into `L²(M)` (`TauCeti.Manifold.SobolevH1.chartSobolevToLp_toChartSobolevSpace`)
and is bounded below (`TauCeti.Manifold.SobolevH1.exists_norm_le_mul_norm_toChartSobolevSpace`). -/
def toChartSobolevSpace :
    SobolevH1 𝓘(ℝ, CoordinateSpace n) M →L[ℝ] chartSobolevSpace hc ψ 1 :=
  liftSmooth (((_root_.TauCeti.toChartSobolevSpace hc ψ 1).restrictScalars ℝ) ∘ₗ
      (ContMDiffMap.ofReal : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ →ₐ[ℝ] _).toLinearMap)
    (exists_norm_toChartSobolevSpace_ofReal_le hc ψ hψ)

/-- The inclusion `H¹(M) → H¹` sends a real smooth function to its complexification. -/
@[simp]
theorem toChartSobolevSpace_ofSmooth (a : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) :
    toChartSobolevSpace hc ψ hψ (ofSmooth a) =
      _root_.TauCeti.toChartSobolevSpace hc ψ 1 (ContMDiffMap.ofReal a) :=
  liftSmooth_ofSmooth _ _ a

/-- **The inclusion `H¹(M) → H¹` commutes with the values in `L²(M)`**: the image in `L²(M)` of
the element of the chart space `H¹` corresponding to `w ∈ H¹(M)` is the complexification of the
value of `w`. -/
@[simp]
theorem chartSobolevToLp_toChartSobolevSpace (w : SobolevH1 𝓘(ℝ, CoordinateSpace n) M) :
    chartSobolevToLp (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) hc ψ
        hasSmoothPositiveDensity_riemannianVolume hψ zero_le_one
        (toChartSobolevSpace hc ψ hψ w) =
      (RCLike.ofRealCLM (K := ℂ)).compLp (toLp w) := by
  refine induction_on w (isClosed_eq (by fun_prop)
    (((RCLike.ofRealCLM (K := ℂ)).compLpL 2 _).continuous.comp toLp.continuous)) fun a ↦ ?_
  rw [toChartSobolevSpace_ofSmooth, _root_.TauCeti.chartSobolevToLp_toChartSobolevSpace,
    ofRealCLM_compLp_toLp_ofSmooth, ContMDiffMap.toL2_apply]

/-- The real part of an element of the chart space `H¹`, as an element of `H¹(M)`: the continuous
extension of `v ↦ Re v` from complex smooth functions. -/
private def reOfChartSobolevSpace :
    chartSobolevSpace hc ψ 1 →L[ℝ] SobolevH1 𝓘(ℝ, CoordinateSpace n) M :=
  (ofSmooth ∘ₗ ContMDiffMap.re).extendOfNorm
    ((_root_.TauCeti.toChartSobolevSpace hc ψ 1).restrictScalars ℝ)

include hψ in
private theorem reOfChartSobolevSpace_toChartSobolevSpace
    (v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    reOfChartSobolevSpace hc ψ (_root_.TauCeti.toChartSobolevSpace hc ψ 1 v) =
      ofSmooth (ContMDiffMap.re v) :=
  LinearMap.extendOfNorm_eq (f := ofSmooth ∘ₗ ContMDiffMap.re)
    (e := (_root_.TauCeti.toChartSobolevSpace hc ψ 1).restrictScalars ℝ)
    (chartReading hc ψ 1).denseRange_toRangeClosure (exists_norm_ofSmooth_re_le hc ψ hψ) v

/-- The value in `L²(M)` of the real part of `x` is the real part of the image of `x`. -/
private theorem toLp_reOfChartSobolevSpace (x : chartSobolevSpace hc ψ 1) :
    toLp (reOfChartSobolevSpace hc ψ x) =
      (RCLike.reCLM (K := ℂ)).compLp
        (chartSobolevToLp (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) hc ψ
          hasSmoothPositiveDensity_riemannianVolume hψ zero_le_one x) := by
  refine (chartReading hc ψ 1).denseRange_toRangeClosure.induction_on x
    (isClosed_eq (by fun_prop) (((RCLike.reCLM (K := ℂ)).compLpL 2 _).continuous.comp
      ((chartSobolevToLp _ hc ψ _ hψ zero_le_one).continuous))) fun v ↦ ?_
  rw [reOfChartSobolevSpace_toChartSobolevSpace hc ψ hψ,
    _root_.TauCeti.chartSobolevToLp_toChartSobolevSpace, ← ContMDiffMap.toL2_apply,
    reCLM_compLp_toL2]

/-- Taking the real part is a left inverse of the inclusion `H¹(M) → H¹`. -/
private theorem reOfChartSobolevSpace_toChartSobolevSpace_apply
    (w : SobolevH1 𝓘(ℝ, CoordinateSpace n) M) :
    reOfChartSobolevSpace hc ψ (toChartSobolevSpace hc ψ hψ w) = w := by
  refine induction_on w (isClosed_eq (by fun_prop) continuous_id) fun a ↦ ?_
  rw [toChartSobolevSpace_ofSmooth, reOfChartSobolevSpace_toChartSobolevSpace hc ψ hψ]
  congr 1
  ext x
  simp

/-- **The norms of `H¹(M)` and of the chart space `H¹` are equivalent.** There is `C` such that
`‖w‖_{H¹(M)} ≤ C ‖w‖_{H¹}` and `‖w‖_{H¹} ≤ C ‖w‖_{H¹(M)}` for every `w ∈ H¹(M)`, the norm `‖w‖_{H¹}`
being that of its image in the chart space `H¹`. -/
theorem exists_norm_le_mul_norm_toChartSobolevSpace :
    ∃ C, ∀ w : SobolevH1 𝓘(ℝ, CoordinateSpace n) M,
      ‖w‖ ≤ C * ‖toChartSobolevSpace hc ψ hψ w‖ ∧ ‖toChartSobolevSpace hc ψ hψ w‖ ≤ C * ‖w‖ := by
  refine ⟨max ‖reOfChartSobolevSpace hc ψ (M := M)‖ ‖toChartSobolevSpace hc ψ hψ‖,
    fun w ↦ ⟨?_, ?_⟩⟩
  · conv_lhs => rw [← reOfChartSobolevSpace_toChartSobolevSpace_apply hc ψ hψ w]
    exact ((reOfChartSobolevSpace hc ψ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact ((toChartSobolevSpace hc ψ hψ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- **The values of `H¹(M)` are the real functions in the chart space `H¹`.** On a closed manifold
modelled on `ℝⁿ`, `n ≠ 0`, with a smooth Riemannian metric, a real function `f ∈ L²(M)` is the
value of an element of the Riemannian Sobolev space `H¹(M)` exactly when its complexification lies
in the Sobolev space `H¹` of a chart partition. -/
theorem exists_toLp_eq_iff_exists_chartSobolevToLp_eq
    {f : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)} :
    (∃ w : SobolevH1 𝓘(ℝ, CoordinateSpace n) M, toLp w = f) ↔
      ∃ x : chartSobolevSpace hc ψ 1,
        chartSobolevToLp (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) hc ψ
          hasSmoothPositiveDensity_riemannianVolume hψ zero_le_one x =
          (RCLike.ofRealCLM (K := ℂ)).compLp f := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨toChartSobolevSpace hc ψ hψ w, by rw [← hw]; simp⟩,
    fun ⟨x, hx⟩ ↦ ⟨reOfChartSobolevSpace hc ψ x, ?_⟩⟩
  simp [toLp_reOfChartSobolevSpace hc ψ hψ, hx]

end Manifold.SobolevH1

end TauCeti
