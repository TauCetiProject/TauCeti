/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Microlocality
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix

/-!
# Elliptic operators between bundles shift Sobolev wave front sets exactly

Let `M` be a compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles over
`M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m` (`TauCeti.IsSectionClassicalElliptic`). Its transpose
`T ↦ T ∘ P` (`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`) acts on the real functionals on
the bundle tests of `F`, for instance on distributional sections of `F`. Every such transpose loses
at most `m` orders of microlocal Sobolev regularity
(`TauCeti.BundleTest.IsMicrolocallySobolevAt.sectionPseudodifferentialDualCLM`). This file proves
that an elliptic `P` loses exactly `m` orders, at every nonzero covector and for every real `s`
(Hörmander III, §18.1; Taylor, Lecture I, §7):

* `TauCeti.IsSectionClassicalElliptic.isMicrolocallySobolevAt_of_sectionPseudodifferentialDualCLM`:
  **microlocal elliptic regularity**, if `T ∘ P` is microlocally `H^{s - m}` at a nonzero
  covector `ξ`, then `T` is microlocally `H^s` there;
* `TauCeti.IsSectionClassicalElliptic.sobolevWaveFrontSet_sectionPseudodifferentialDualCLM`:
  `WF_{s - m}(T ∘ P) = WF_s(T)`;
* `TauCeti.IsSectionClassicalElliptic.sobolevSingularSupport_sectionPseudodifferentialDualCLM`:
  `singsupp_{s - m}(T ∘ P) = singsupp_s(T)`.

No a priori regularity of `T` is assumed.

## The argument

On a compact manifold `P` has a parametrix `Q : Γ(F) → Γ(E)` of order `-m`, with `P ∘ Q - 1` of
every order `-N`
(`IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators`).
Transposing `P ∘ Q = 1 + (P ∘ Q - 1)` gives

`T = (T ∘ P) ∘ Q - T ∘ (P ∘ Q - 1)`.

If `T ∘ P` is microlocally `H^{s - m}` at `ξ`, then `(T ∘ P) ∘ Q` is microlocally `H^s` there, since
`Q` has order `-m`. On the compact manifold `T` has a finite Sobolev order: it is `H^r` near every
point for some `r` (`TauCeti.BundleTest.exists_forall_isLocallySobolevAt`). Choosing `N ≥ s - r`,
the transpose `T ∘ (P ∘ Q - 1)` is microlocally `H^{r + N}`, hence `H^s`, at `ξ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (parametrices of elliptic operators on manifolds and the wave front sets of their values).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §7
  (microlocal regularity, `WF(u) ⊆ WF(P u) ∪ Char(P)`).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

open BundleTest

namespace IsSectionClassicalElliptic

/-- **Microlocal elliptic regularity on the Sobolev scale between bundles.** On a compact manifold,
let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`. If the
transpose `T ∘ P` of a functional `T` on the bundle tests of `F` is microlocally `H^{s - m}` at a
nonzero covector `ξ`, then `T` is microlocally `H^s` there. -/
theorem isMicrolocallySobolevAt_of_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {s : ℝ} {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : IsMicrolocallySobolevAt (s - m) (sectionPseudodifferentialDualCLM P hP T) x ξ) :
    IsMicrolocallySobolevAt s T x ξ := by
  obtain ⟨Q, hQ, hQN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  -- `T` has a finite Sobolev order `r` on the compact manifold.
  obtain ⟨r, hr⟩ := exists_forall_isLocallySobolevAt T isCompact_univ
  have hR := (hQN ⌈s - r⌉₊).1
  -- Transposing `P ∘ Q = 1 + (P ∘ Q - 1)`.
  have hT : T = sectionPseudodifferentialDualCLM Q hQ (sectionPseudodifferentialDualCLM P hP T) -
      sectionPseudodifferentialDualCLM _ hR T := by
    ext Φ
    have hΦ : sectionPseudodifferentialCLM _ hR Φ =
        sectionPseudodifferentialCLM P hP (sectionPseudodifferentialCLM Q hQ Φ) - Φ := by
      rw [← ContinuousLinearMap.comp_apply, ← sectionPseudodifferentialCLM_comp hP hQ]
      ext p
      simp
    rw [_root_.sub_apply, sectionPseudodifferentialDualCLM_apply,
      sectionPseudodifferentialDualCLM_apply, sectionPseudodifferentialDualCLM_apply, hΦ, map_sub,
      sub_sub_cancel]
  rw [hT, sub_eq_add_neg, ← neg_one_smul ℝ (sectionPseudodifferentialDualCLM _ hR T)]
  refine .add ?_ (IsMicrolocallySobolevAt.smul ?_ _)
  · -- `Q` has order `-m`, so `(T ∘ P) ∘ Q` gains back the `m` orders.
    simpa using h.sectionPseudodifferentialDualCLM hQ hξ
  · -- `P ∘ Q - 1` has order `-⌈s - r⌉₊`, so `T ∘ (P ∘ Q - 1)` is `H^s` at `ξ`.
    refine (((hr x (mem_univ x)).isMicrolocallySobolevAt ξ).sectionPseudodifferentialDualCLM hR
      hξ).mono ?_
    have := Nat.le_ceil (s - r)
    linarith

/-- **Elliptic operators between bundles shift microlocal Sobolev regularity exactly.** On a
compact manifold, for an elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order
`m`, the transpose `T ∘ P` of a functional `T` on the bundle tests of `F` is microlocally
`H^{s - m}` at a nonzero covector exactly when `T` is microlocally `H^s` there. -/
theorem isMicrolocallySobolevAt_sectionPseudodifferentialDualCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {s : ℝ} {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    IsMicrolocallySobolevAt (s - m) (sectionPseudodifferentialDualCLM P hP T) x ξ ↔
      IsMicrolocallySobolevAt s T x ξ :=
  ⟨hPe.isMicrolocallySobolevAt_of_sectionPseudodifferentialDualCLM hP hξ,
    fun h ↦ h.sectionPseudodifferentialDualCLM hP hξ⟩

/-- **Elliptic operators between bundles shift Sobolev wave front sets exactly.** On a compact
manifold, for an elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` and
a functional `T` on the bundle tests of `F`, `WF_{s - m}(T ∘ P) = WF_s(T)`. -/
theorem sobolevWaveFrontSet_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
        (sectionPseudodifferentialDualCLM P hP T) =
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s T := by
  ext p
  simp only [mem_sobolevWaveFrontSet_iff]
  exact and_congr_right fun hp ↦
    not_congr (hPe.isMicrolocallySobolevAt_sectionPseudodifferentialDualCLM_iff hP hp)

/-- **Elliptic operators between bundles shift Sobolev singular supports exactly.** On a compact
manifold, for an elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` and
a functional `T` on the bundle tests of `F`, the transpose `T ∘ P` is `H^{s - m}` near a point
exactly when `T` is `H^s` there: `singsupp_{s - m}(T ∘ P) = singsupp_s(T)`. -/
theorem sobolevSingularSupport_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) (s - m)
        (sectionPseudodifferentialDualCLM P hP T) =
      sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) s T := by
  rw [← proj_image_sobolevWaveFrontSet, ← proj_image_sobolevWaveFrontSet,
    hPe.sobolevWaveFrontSet_sectionPseudodifferentialDualCLM hP s T]

end IsSectionClassicalElliptic

end TauCeti
