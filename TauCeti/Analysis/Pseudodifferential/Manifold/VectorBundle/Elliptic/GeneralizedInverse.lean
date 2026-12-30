/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank.Projection
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Inverse
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse

/-!
# Generalized inverses of elliptic operators between bundles

Let `M` be a compact manifold modelled on `ℝⁿ`, `E` and `F` smooth complex vector bundles over `M`
with finite-dimensional model fibres, and `P : Γ(E) → Γ(F)` an elliptic classical pseudodifferential
operator of order `m` (`TauCeti.IsSectionClassicalElliptic`). A parametrix inverts `P` modulo
operators of order `-∞`. This file constructs classical pseudodifferential operators
`G : Γ(F) → Γ(E)` of order `-m` which are exact generalized inverses, `P ∘ G ∘ P = P` and
`G ∘ P ∘ G = G`, and whose kernel is any prescribed complement of the range of `P`. Neither a
measure nor metrics are needed, and `P` need not be formally self-adjoint.

## Main results

* `exists_mem_sectionClassicalPseudodifferentialOperators_comp_comp_eq` in the namespace
  `TauCeti.IsSectionClassicalElliptic`: for every complement `D` of the range of `P` there is a
  generalized inverse of order `-m` with kernel `D`. The projection `1 - G ∘ P` onto the kernel of
  `P` can be prescribed among those of order `-∞`
  (`exists_mem_sectionClassicalPseudodifferentialOperators_comp_eq_id_sub`).
* `mem_sectionClassicalPseudodifferentialOperators_iff_of_comp_comp_eq` in the same namespace: a
  linear map `G` with `P ∘ G ∘ P = P` is a classical pseudodifferential operator of order `-m`
  exactly when `1 - G ∘ P` has order `-∞`.
* `TauCeti.IsSectionClassicalElliptic.exists_forall_extendBundleDistributionCLM_comp_eq_self`: there
  is a generalized inverse `G` with `G (P u) = u` for every distributional section `u` orthogonal to
  the smooth solutions of `P v = 0`.

## The argument

The kernel of `P` is a finite-dimensional space of smooth sections, so there is a projection `e` of
order `-∞` onto it (`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_isProj`).
Linear algebra gives a linear map `G` with `G ∘ P = 1 - e` which vanishes on `D`
(`LinearMap.IsProj.exists_comp_eq_id_sub_and_ker_eq`). No continuity of `G` is known at this
point, but `G ∘ P - 1` has order `-∞`, and this alone makes `G` a classical pseudodifferential
operator of order `-m`, and `P ∘ G - 1` of order `-∞`
(`mem_sectionClassicalPseudodifferentialOperators_of_comp_sub_id_mem` and
`comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators_of_comp_sub_id_mem` in the namespace
`TauCeti.IsSectionClassicalElliptic`). On distributional sections `u = G (P u) + e u`. If `e` is the
`L²`-orthogonal projection, it is its own formal adjoint, so `e u`, tested on `⟪w, ·⟫ ρ`, is `u`
tested on `⟪e w, ·⟫ ρ` with `e w` in the kernel of `P`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (parametrices) and §19.2 (elliptic operators on a compact manifold without boundary).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001, §8
  (the kernel and range of an elliptic operator on a closed manifold).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

/-! ### Generalized inverses -/

variable [NeZero n]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

namespace IsSectionClassicalElliptic

omit [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] in
/-- **Which pseudo-inverses are pseudodifferential.** On a compact manifold of positive dimension,
let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, and
`G : Γ(F) → Γ(E)` a linear map with `P ∘ G ∘ P = P`, so that `1 - G ∘ P` is a projection onto the
kernel of `P`. Then `G` is a classical pseudodifferential operator of order `-m` exactly when this
projection has order `-∞`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_iff_of_comp_comp_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPGP : P ∘ₗ G ∘ₗ P = P) :
    G ∈ sectionClassicalPseudodifferentialOperators (-m) ↔
      G ∘ₗ P - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators := by
  refine ⟨fun hG ↦ ?_,
    hPe.mem_sectionClassicalPseudodifferentialOperators_of_comp_sub_id_mem hP⟩
  obtain ⟨R, -, -, hRP⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  -- `P (G P - 1) = 0`, so `G P - 1 = - (R P - 1) (G P - 1)` for a parametrix `R`.
  have hPG (u) : P (G (P u)) = P u := LinearMap.congr_fun hPGP u
  have h : G ∘ₗ P - LinearMap.id = -((R ∘ₗ P - LinearMap.id) ∘ₗ (G ∘ₗ P - LinearMap.id)) := by
    ext u : 1
    simp [hPG]
  rw [h]
  refine neg_mem (comp_mem_sectionSmoothingPseudodifferentialOperators_of_left (m := 0) hRP
    (sub_mem ?_ id_mem_sectionClassicalPseudodifferentialOperators))
  simpa using comp_mem_sectionClassicalPseudodifferentialOperators hG hP

omit [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] in
/-- **The generalized inverse with prescribed projections.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`,
`e : Γ(E) → Γ(E)` a projection of order `-∞` onto the kernel of `P`, and `D` a complement of the
range of `P` in `Γ(F)`. There is a classical pseudodifferential operator `G : Γ(F) → Γ(E)` of order
`-m` with `G ∘ P = 1 - e` and kernel `D`. It satisfies `P ∘ G ∘ P = P` and `G ∘ P ∘ G = G`, and
`P ∘ G - 1`, the negative of the projection onto `D` along the range of `P`, has order `-∞`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_comp_eq_id_sub
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {e : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (he : e ∈ sectionSmoothingPseudodifferentialOperators)
    (heP : LinearMap.IsProj (LinearMap.ker P) e)
    {D : Submodule ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} (hD : IsCompl (LinearMap.range P) D) :
    ∃ G ∈ sectionClassicalPseudodifferentialOperators (V := W) (E := F) (W := V) (F := E) (-m),
      G ∘ₗ P = LinearMap.id - e ∧ LinearMap.ker G = D ∧ P ∘ₗ G ∘ₗ P = P ∧ G ∘ₗ P ∘ₗ G = G ∧
        P ∘ₗ G - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators := by
  obtain ⟨G, hGP, hGD, hPGP, hGPG⟩ := heP.exists_comp_eq_id_sub_and_ker_eq hD
  have hGP' : G ∘ₗ P - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators := by
    simpa [hGP] using neg_mem he
  exact ⟨G, hPe.mem_sectionClassicalPseudodifferentialOperators_of_comp_sub_id_mem hP hGP', hGP,
    hGD, hPGP, hGPG,
    hPe.comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators_of_comp_sub_id_mem hP hGP'⟩

/-- **Elliptic operators have pseudodifferential generalized inverses.** On a compact manifold of
positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m` between complex vector bundles, and `D` any complement of its range in `Γ(F)`. There is a
classical pseudodifferential operator `G : Γ(F) → Γ(E)` of order `-m` with kernel `D`,
`P ∘ G ∘ P = P` and `G ∘ P ∘ G = G`, such that `G ∘ P - 1` and `P ∘ G - 1` have order `-∞`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_comp_comp_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {D : Submodule ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} (hD : IsCompl (LinearMap.range P) D) :
    ∃ G ∈ sectionClassicalPseudodifferentialOperators (V := W) (E := F) (W := V) (F := E) (-m),
      LinearMap.ker G = D ∧ P ∘ₗ G ∘ₗ P = P ∧ G ∘ₗ P ∘ₗ G = G ∧
        G ∘ₗ P - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators ∧
        P ∘ₗ G - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators := by
  have := hPe.finiteDimensional_ker hP
  obtain ⟨e, he, heP⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_isProj (LinearMap.ker P)
  obtain ⟨G, hG, hGP, hGD, hPGP, hGPG, hPG⟩ :=
    hPe.exists_mem_sectionClassicalPseudodifferentialOperators_comp_eq_id_sub hP he heP hD
  exact ⟨G, hG, hGD, hPGP, hGPG, by simpa [hGP] using neg_mem he, hPG⟩

end IsSectionClassicalElliptic

/-! ### Functionals and distributional sections -/

variable [∀ x, IsScalarTower ℝ ℂ (F x)]

section Riemannian

variable [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (gE : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hgE : ∀ x (v w : E x), gE.inner x (Complex.I • v) (Complex.I • w) = gE.inner x v w)

-- A smooth Riemannian metric on `M` is continuous.
local instance : IsContinuousRiemannianBundle (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞)

open BundleTest

include hgE in
/-- **The generalized inverse on distributional sections orthogonal to the kernel.** On a compact
Riemannian manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m`, `gE` a smooth fibre metric of `E` invariant under
multiplication by `i`, and `D` a complement of the range of `P` in `Γ(F)`. There is a classical
pseudodifferential operator `G : Γ(F) → Γ(E)` of order `-m` with kernel `D`, `P ∘ G ∘ P = P` and
`G ∘ P ∘ G = G`, such that `G (P u) = u` for every distributional section `u` of `E` orthogonal to
the smooth solutions `v` of `P v = 0`, that is, vanishing at the dual-density tests `⟪v, ·⟫ ρ` for
the Riemannian density `ρ`. -/
theorem IsSectionClassicalElliptic.exists_forall_extendBundleDistributionCLM_comp_eq_self
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {D : Submodule ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} (hD : IsCompl (LinearMap.range P) D) :
    ∃ (G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (hG : G ∈ sectionClassicalPseudodifferentialOperators (-m)),
      LinearMap.ker G = D ∧ P ∘ₗ G ∘ₗ P = P ∧ G ∘ₗ P ∘ₗ G = G ∧
        ∀ u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E,
          (∀ v, P v = 0 → u (dualDensityCLE gE riemannianDensitySection_ne_zero
            (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E v)) = 0) →
          (sectionPseudodifferentialCLM G hG).extendBundleDistributionCLM
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) = u := by
  have := hPe.finiteDimensional_ker hP
  obtain ⟨e, he, heP, heu⟩ :=
    exists_isProj_forall_extendBundleDistributionCLM_eq_zero gE hgE (LinearMap.ker P)
  obtain ⟨G, hG, hGP, hGD, hPGP, hGPG, -⟩ :=
    hPe.exists_mem_sectionClassicalPseudodifferentialOperators_comp_eq_id_sub hP he heP hD
  refine ⟨G, hG, hGD, hPGP, hGPG, fun u hu ↦ ?_⟩
  -- `1 = G ∘ P + e`, and `e` kills `u`.
  have he' : e ∈ sectionClassicalPseudodifferentialOperators 0 :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators _ he
  have hadd : G ∘ₗ P + e = LinearMap.id := by rw [hGP, sub_add_cancel]
  have h := congr($(extendBundleDistributionCLM_sectionPseudodifferentialCLM_add
    (comp_mem_sectionClassicalPseudodifferentialOperators hG hP) he' (hadd ▸
      id_mem_sectionClassicalPseudodifferentialOperators)) u)
  rw [_root_.add_apply, heu he' u hu, add_zero,
    extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp hG hP] at h
  simpa [hadd] using h.symm

end Riemannian

end TauCeti
