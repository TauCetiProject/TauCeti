/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Friedrichs.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.CompleteLiouville

/-!
# Essential self-adjointness of the Laplacian of a complete Riemannian manifold

Let `M` be a complete Riemannian manifold without boundary, possibly with several components, so
that its Riemannian distance is an extended metric. This file proves that the initial Laplacian
`Δ₀ = TauCeti.Manifold.initialNegLaplacian I M`, the Laplacian `Δ = -div grad` on the smooth
compactly supported functions in `L²(M, dV)`, is essentially self-adjoint, and that its closure, its
adjoint (the maximal Laplacian) and its Friedrichs extension coincide.

The proof uses the shift by `-1`. The deficiency space `ker (Δ₀† + 1)` consists of the
square-integrable weak solutions of `Δ u = -u`, which vanish by hypoellipticity and the Gaffney
cutoff argument
(`TauCeti.Manifold.ae_eq_zero_of_integral_neg_laplaceBeltrami_add_mul_smul_eq_zero`). As the
Friedrichs extension is self-adjoint and nonnegative, this forces `Δ₀†` to be equal to it.

## Main results

* `TauCeti.Manifold.deficiencySubspace_initialNegLaplacian_eq_bot`: `ker (Δ₀† + λ) = 0` for `λ > 0`.
* `TauCeti.Manifold.adjoint_initialNegLaplacian_eq_friedrichsNegLaplacian`: the maximal Laplacian is
  the Friedrichs Laplacian.
* `TauCeti.Manifold.isSelfAdjoint_closure_initialNegLaplacian`: **`Δ₀` is essentially
  self-adjoint.**
* `TauCeti.Manifold.closure_initialNegLaplacian_eq_adjoint` and
  `TauCeti.Manifold.closure_initialNegLaplacian_eq_friedrichsNegLaplacian`: the minimal Laplacian is
  the maximal Laplacian and the Friedrichs Laplacian.
* `TauCeti.Manifold.mem_domain_closure_initialNegLaplacian_iff`: the domain of the closure consists
  of the `L²` functions whose weak Laplacian is in `L²`.
* `TauCeti.Manifold.eq_friedrichsNegLaplacian_of_isSelfAdjoint`: the Friedrichs Laplacian is the
  only self-adjoint extension of `Δ₀`.

## References

* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 11.
* M. Braverman, O. Milatovic, M. Shubin, *Essential self-adjointness of Schrödinger-type
  operators on manifolds*, Russian Math. Surveys 57 (2002), arXiv:math/0201231, Corollary 2.10.
-/

public section

open Bundle ComplexConjugate MeasureTheory
open scoped ContDiff InnerProductSpace LinearPMap Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- On a complete Riemannian manifold the maximal Laplacian has no negative eigenvalues: the
deficiency space `ker (Δ₀† + λ)` of the initial Laplacian is zero for `λ > 0`. -/
theorem deficiencySubspace_initialNegLaplacian_eq_bot {lam : ℝ} (hlam : 0 < lam) :
    (initialNegLaplacian I M).deficiencySubspace ((-lam : ℝ) : ℂ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [LinearPMap.mem_deficiencySubspace_iff] at hw
  refine Lp.ext ((ae_eq_zero_of_integral_neg_laplaceBeltrami_add_mul_smul_eq_zero (I := I) hlam
    (Lp.memLp w) fun Φ hΦ hΦc ↦ ?_).trans (Lp.coeFn_zero _ _ _).symm)
  -- Test the equation with the complex test function `φ` given by the real function `Φ`.
  let φ : LieTestFunction I M := ⟨fun x ↦ (Φ x : ℂ),
    Complex.ofRealCLM.contDiff.comp_contMDiff hΦ, hΦc.comp_left (g := ((↑) : ℝ → ℂ)) rfl⟩
  let θ : LieTestFunction I M := testNegLaplacian I M φ + (lam : ℂ) • φ
  have hφ : ⇑φ = fun x ↦ (Φ x : ℂ) := LieTestFunction.coe_mk
  have hθ (x : M) : conj (θ x) = ((-laplaceBeltrami I Φ x + lam * Φ x : ℝ) : ℂ) := by
    have h : θ x = complexNegLaplacian I (fun y ↦ (Φ y : ℂ)) x + lam * Φ x := by simp [θ, hφ]
    apply Complex.ext <;> simp [h]
  have h := hw ⟨LieTestFunction.toL2 (riemannianVolume I M) φ,
    mem_domain_initialNegLaplacian_iff.2 ⟨φ, rfl⟩⟩
  rw [initialNegLaplacian_toL2] at h
  have h0 : ⟪LieTestFunction.toL2 (riemannianVolume I M) θ, w⟫_ℂ = 0 := by
    rw [← inner_conj_symm, map_eq_zero, ← neg_eq_zero, ← inner_neg_right, ← h]
    congr 1
    simp only [θ, map_add, map_smul, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
    module
  rw [L2.inner_def] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [LieTestFunction.coeFn_toL2 (riemannianVolume I M) θ] with x hx
  rw [hx, RCLike.inner_apply, hθ, Complex.real_smul, mul_comm]

/-- **The maximal Laplacian of a complete Riemannian manifold is the Friedrichs Laplacian.** -/
theorem adjoint_initialNegLaplacian_eq_friedrichsNegLaplacian :
    (initialNegLaplacian I M)† = friedrichsNegLaplacian I M :=
  isSelfAdjoint_friedrichsNegLaplacian.adjoint_eq_of_le_of_deficiencySubspace_eq_bot_of_lt
    initialNegLaplacian_le_friedrichsNegLaplacian dense_domain_initialNegLaplacian (γ := 0)
    (t := -1) (fun x ↦ by
      rw [zero_mul, inner_re_symm]
      exact re_inner_friedrichsNegLaplacian_self_nonneg x)
    (by norm_num) (deficiencySubspace_initialNegLaplacian_eq_bot one_pos)

/-- The minimal Laplacian of a complete Riemannian manifold is the Friedrichs Laplacian. -/
theorem closure_initialNegLaplacian_eq_friedrichsNegLaplacian :
    (initialNegLaplacian I M).closure = friedrichsNegLaplacian I M := by
  rw [← LinearPMap.adjoint_adjoint_eq_closure isClosable_initialNegLaplacian
      dense_domain_initialNegLaplacian,
    adjoint_initialNegLaplacian_eq_friedrichsNegLaplacian]
  exact LinearPMap.isSelfAdjoint_def.1 isSelfAdjoint_friedrichsNegLaplacian

/-- The minimal and the maximal Laplacian of a complete Riemannian manifold coincide. -/
theorem closure_initialNegLaplacian_eq_adjoint :
    (initialNegLaplacian I M).closure = (initialNegLaplacian I M)† :=
  closure_initialNegLaplacian_eq_friedrichsNegLaplacian.trans
    adjoint_initialNegLaplacian_eq_friedrichsNegLaplacian.symm

/-- **The Laplacian of a complete Riemannian manifold is essentially self-adjoint** on the smooth
compactly supported functions. -/
theorem isSelfAdjoint_closure_initialNegLaplacian :
    IsSelfAdjoint (initialNegLaplacian I M).closure := by
  rw [closure_initialNegLaplacian_eq_friedrichsNegLaplacian]
  exact isSelfAdjoint_friedrichsNegLaplacian

/-- The Friedrichs Laplacian of a complete Riemannian manifold is the only self-adjoint extension of
the Laplacian on the smooth compactly supported functions. -/
theorem eq_friedrichsNegLaplacian_of_isSelfAdjoint
    {B : Lp ℂ 2 (riemannianVolume I M) →ₗ.[ℂ] Lp ℂ 2 (riemannianVolume I M)}
    (hB : IsSelfAdjoint B) (h : initialNegLaplacian I M ≤ B) : B = friedrichsNegLaplacian I M := by
  refine LinearPMap.eq_of_le_of_isSelfAdjoint hB isSelfAdjoint_friedrichsNegLaplacian ?_
  rw [← adjoint_initialNegLaplacian_eq_friedrichsNegLaplacian, ← LinearPMap.isSelfAdjoint_def.1 hB]
  exact LinearPMap.adjoint_anti h dense_domain_initialNegLaplacian

/-- On a complete Riemannian manifold, `(u, w)` belongs to the graph of the closure of the Laplacian
on the smooth compactly supported functions exactly when `w` is the weak Laplacian of `u`:
`∫ conj(Δ φ) u dV = ∫ conj(φ) w dV` for every test function `φ`. -/
theorem mem_graph_closure_initialNegLaplacian_iff {u w : Lp ℂ 2 (riemannianVolume I M)} :
    (u, w) ∈ (initialNegLaplacian I M).closure.graph ↔
      ∀ φ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ φ → HasCompactSupport φ →
        ∫ x, conj (complexNegLaplacian I φ x) * u x ∂riemannianVolume I M =
          ∫ x, conj (φ x) * w x ∂riemannianVolume I M := by
  have hinner (φ : LieTestFunction I M) (v : Lp ℂ 2 (riemannianVolume I M)) :
      ⟪LieTestFunction.toL2 (riemannianVolume I M) φ, v⟫_ℂ =
        ∫ x, conj (φ x) * v x ∂riemannianVolume I M := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [LieTestFunction.coeFn_toL2 (riemannianVolume I M) φ] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  rw [closure_initialNegLaplacian_eq_adjoint,
    LinearPMap.mem_graph_adjoint_iff dense_domain_initialNegLaplacian]
  constructor
  · intro h φ hφ hφc
    have hz := h ⟨_, mem_domain_initialNegLaplacian_iff.2 ⟨⟨φ, hφ, hφc⟩, rfl⟩⟩
    rw [initialNegLaplacian_toL2] at hz
    simpa only [inner_conj_symm, hinner, coe_testNegLaplacian, LieTestFunction.coe_mk] using
      (congrArg conj hz).symm
  · rintro h ⟨z, hz⟩
    obtain ⟨φ, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hz
    rw [initialNegLaplacian_toL2, ← inner_conj_symm, ← inner_conj_symm u, hinner, hinner,
      coe_testNegLaplacian, h φ φ.contMDiff φ.hasCompactSupport]

/-- **The domain of the self-adjoint Laplacian of a complete Riemannian manifold** is the domain of
the maximal Laplacian: the square-integrable functions whose weak Laplacian is square-integrable. -/
theorem mem_domain_closure_initialNegLaplacian_iff {u : Lp ℂ 2 (riemannianVolume I M)} :
    u ∈ (initialNegLaplacian I M).closure.domain ↔
      ∃ w : Lp ℂ 2 (riemannianVolume I M), ∀ φ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ φ →
        HasCompactSupport φ → ∫ x, conj (complexNegLaplacian I φ x) * u x ∂riemannianVolume I M =
          ∫ x, conj (φ x) * w x ∂riemannianVolume I M := by
  simp only [LinearPMap.mem_domain_iff, mem_graph_closure_initialNegLaplacian_iff]

end TauCeti.Manifold
