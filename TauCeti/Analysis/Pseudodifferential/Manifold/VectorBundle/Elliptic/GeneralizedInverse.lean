/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Inverse
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complex
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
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

* `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_isProj`: every finite-dimensional
  space of smooth sections is the range of a projection of order `-∞`. For a Hermitian metric it can
  be taken `L²`-orthogonal, by
  `exists_mem_sectionSmoothingPseudodifferentialOperators_isProj_forall_integral_inner_eq` in the
  namespace `TauCeti`.
* `exists_mem_sectionClassicalPseudodifferentialOperators_comp_comp_eq` in the namespace
  `TauCeti.IsSectionClassicalElliptic`: for every complement `D` of the range of `P` there is a
  generalized inverse of order `-m` with kernel `D`. The projection `1 - G ∘ P` onto the kernel of
  `P` can be prescribed among those of order `-∞`
  (`exists_mem_sectionClassicalPseudodifferentialOperators_comp_eq_id_sub`).
* `mem_sectionClassicalPseudodifferentialOperators_iff_of_comp_comp_eq` in the same namespace: a
  linear map `G` with `P ∘ G ∘ P = P` is a classical pseudodifferential operator of order `-m`
  exactly when `1 - G ∘ P` has order `-∞`.
* `sectionPseudodifferentialDualCLM_sectionPseudodifferentialDualCLM_of_comp_comp_eq` in the
  namespace `TauCeti.BundleTest`: a functional `T` on the tests of `F` which vanishes on the kernel
  of `G` is `(T ∘ P) ∘ G`.
* `TauCeti.IsSectionClassicalElliptic.exists_forall_extendBundleDistributionCLM_comp_eq_self`: there
  is a generalized inverse `G` with `G (P u) = u` for every distributional section `u` orthogonal to
  the smooth solutions of `P v = 0`.

## The argument

The kernel of `P` is a finite-dimensional space of smooth sections, so there is a projection `e` of
order `-∞` onto it. Linear algebra gives a linear map `G` with `G ∘ P = 1 - e` which vanishes on
`D` (`LinearMap.IsProj.exists_comp_eq_id_sub_and_ker_eq`). No continuity of `G` is known at this
point, but `G ∘ P - 1` has order `-∞`, and this alone makes `G` a classical pseudodifferential
operator of order `-m`
(`mem_sectionClassicalPseudodifferentialOperators_of_comp_sub_id_mem` in the namespace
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
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! ### Smoothing projections onto finite-dimensional spaces of smooth sections -/

section Hermitian

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

/-- **The `L²`-orthogonal projection onto finitely many smooth sections has order `-∞`.** On a
compact manifold with a finite measure `μ` having a smooth positive density, let `K` be a
finite-dimensional space of smooth sections of a bundle `E` with a smooth Hermitian metric. There
is an operator `e : Γ(E) → Γ(E)` of order `-∞` which is a projection onto `K` and is its own formal
adjoint, `∫ ⟪e u, v⟫ dμ = ∫ ⟪u, e v⟫ dμ`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_isProj_forall_integral_inner_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (K : Submodule ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) [FiniteDimensional ℂ K] :
    ∃ e ∈ sectionSmoothingPseudodifferentialOperators (n := n) (V := V) (E := E) (W := V) (F := E),
      LinearMap.IsProj K e ∧ ∀ u v, ∫ x, ⟪e u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, e v x⟫_ℂ ∂μ := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hE
  set K' := K.map (ContMDiffSection.toLp 2 μ)
  obtain ⟨e, he, heK⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_starProjection hμ hE K'
      fun _ ⟨u, _, hu⟩ ↦ ⟨u, hu⟩
  refine ⟨e, he, ⟨fun u ↦ ?_, fun u hu ↦ ContMDiffSection.toLp_injective 2 μ ?_⟩, fun u v ↦ ?_⟩
  · obtain ⟨w, hw, hwu⟩ := K'.starProjection_apply_mem (ContMDiffSection.toLp 2 μ u)
    rwa [ContMDiffSection.toLp_injective 2 μ (hwu.trans (heK u).symm)] at hw
  · rw [heK, K'.starProjection_eq_self_iff.2 ⟨u, hu, rfl⟩]
  · rw [← ContMDiffSection.inner_toLp, ← ContMDiffSection.inner_toLp, heK, heK,
      Submodule.inner_starProjection_left_eq_right]

end Hermitian

variable [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [mE : ∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

/-- **Finite-dimensional spaces of smooth sections have smoothing projections.** On a compact
manifold, every finite-dimensional space `K` of smooth sections of a complex vector bundle `E` is
the range of a projection `e : Γ(E) → Γ(E)` of order `-∞`. No measure or metric is involved in the
statement; `e` is the `L²`-orthogonal projection for some choice of them. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_isProj
    (K : Submodule ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) [FiniteDimensional ℂ K] :
    ∃ e ∈ sectionSmoothingPseudodifferentialOperators (n := n) (V := V) (E := E) (W := V) (F := E),
      LinearMap.IsProj K e := by
  -- The real scalar multiplication of the fibres is the restriction of the complex one.
  obtain rfl : mE = fun x ↦ Module.complexToReal (E x) :=
    funext fun x ↦ Module.ext' _ _ fun r v ↦ (algebraMap_smul ℂ r v).symm
  have : ∀ x, ContinuousConstSMul ℂ (E x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ V E x
    inferInstance
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  borelize M
  obtain ⟨μ, hμ, _⟩ := exists_hasSmoothPositiveDensity (E := CoordinateSpace n) (M := M)
  -- Choose a smooth fibre metric invariant under `i`.
  obtain ⟨g, hg⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := V) (V := E)
  let : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  let := g.complexInnerProductSpace hg
  obtain ⟨e, he, heK, -⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_isProj_forall_integral_inner_eq hμ
      (g.isContMDiffRiemannianBundle_complexInnerProductSpace hg) K
  exact ⟨e, he, heK⟩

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
/-- **A left inverse modulo order `-∞` is a right inverse modulo order `-∞`.** On a compact manifold
of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator.
If `G ∘ P - 1` has order `-∞` for a linear map `G : Γ(F) → Γ(E)`, continuous or not, then so has
`P ∘ G - 1`. -/
theorem comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators_of_comp_sub_id_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hGP : G ∘ₗ P - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators) :
    P ∘ₗ G - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators := by
  obtain ⟨R, hR, hPR, -⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  exact comp_left_sub_id_mem_sectionSmoothingPseudodifferentialOperators
    (hPe.mem_sectionClassicalPseudodifferentialOperators_of_comp_sub_id_mem hP hGP) hR hGP hPR hP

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

namespace BundleTest

omit [NeZero n] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)] in
/-- **Recovering a functional from its transpose.** On a compact manifold, let `P : Γ(E) → Γ(F)` and
`G : Γ(F) → Γ(E)` be classical pseudodifferential operators with `G ∘ P ∘ G = G`. A functional `T`
on the bundle tests of `F` which vanishes on the kernel of `G` is recovered from `T ∘ P` as
`T = (T ∘ P) ∘ G`, since `1 - P ∘ G` takes values in the kernel of `G`. -/
theorem sectionPseudodifferentialDualCLM_sectionPseudodifferentialDualCLM_of_comp_comp_eq {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hG : G ∈ sectionClassicalPseudodifferentialOperators m') (hGPG : G ∘ₗ P ∘ₗ G = G)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ}
    (hT : ∀ v, G v = 0 → T (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F v) = 0) :
    sectionPseudodifferentialDualCLM G hG (sectionPseudodifferentialDualCLM P hP T) = T := by
  ext Φ
  obtain ⟨v, rfl⟩ := (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F).surjective Φ
  have hv : G (P (G v) - v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hGPG v
  have h := hT _ hv
  rw [map_sub, map_sub, sub_eq_zero] at h
  rwa [sectionPseudodifferentialDualCLM_apply, sectionPseudodifferentialDualCLM_apply,
    sectionPseudodifferentialCLM_ofCompactSpace, sectionPseudodifferentialCLM_ofCompactSpace]

end BundleTest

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

omit [NeZero n] in
include hgE in
/-- **The smoothing projection onto the kernel, on distributional sections.** Let `gE` be a smooth
fibre metric of `E` invariant under multiplication by `i`, and `K` a finite-dimensional space of
smooth sections of `E`. There is a projection `e : Γ(E) → Γ(E)` of order `-∞` onto `K` whose action
on distributional sections kills every `u` vanishing at the dual-density tests `⟪v, ·⟫ ρ` of the
`v ∈ K`, for the Riemannian density `ρ`: the `L²`-orthogonal projection. -/
theorem BundleTest.exists_isProj_forall_extendBundleDistributionCLM_eq_zero
    (K : Submodule ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) [FiniteDimensional ℂ K] :
    ∃ e ∈ sectionSmoothingPseudodifferentialOperators (n := n) (V := V) (E := E) (W := V) (F := E),
      LinearMap.IsProj K e ∧
        ∀ {r : ℝ} (he : e ∈ sectionClassicalPseudodifferentialOperators r)
          (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E),
          (∀ v ∈ K, u (dualDensityCLE gE riemannianDensitySection_ne_zero
            (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E v)) = 0) →
          (sectionPseudodifferentialCLM e he).extendBundleDistributionCLM u = 0 := by
  -- The real scalar multiplication of the fibres is the restriction of the complex one.
  obtain rfl : mE = fun x ↦ Module.complexToReal (E x) :=
    funext fun x ↦ Module.ext' _ _ fun r v ↦ (algebraMap_smul ℂ r v).symm
  have : ∀ x, ContinuousConstSMul ℂ (E x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ V E x
    inferInstance
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  borelize M
  have hμ := hasSmoothPositiveDensity_riemannianVolume (E := CoordinateSpace n) (M := M)
  -- Install the Hermitian inner products with real part `gE`.
  let : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
  let := gE.complexInnerProductSpace hgE
  have hE := gE.isContMDiffRiemannianBundle_complexInnerProductSpace hgE
  obtain ⟨e, he, heK, hee⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_isProj_forall_integral_inner_eq hμ hE K
  refine ⟨e, he, heK, fun he' u hu ↦ ?_⟩
  have hadj := (LinearMap.isFormalAdjoint_iff_forall_integral_inner_eq hE hE).2 hee
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have hg (x : M) (v w : E x) : gE.inner x v w = inner ℝ v w := by
    rw [real_inner_eq_re_inner ℂ, gE.complexInnerProductSpace_inner hgE]
    simp
  ext Φ
  obtain ⟨t, rfl⟩ := (dualDensityCLE gE riemannianDensitySection_ne_zero).surjective Φ
  obtain ⟨w, rfl⟩ := (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E).surjective t
  rw [ContinuousLinearMap.extendBundleDistributionCLM_apply,
    densityTranspose_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint gE gE hg hg he' he' hadj]
  simpa using hu _ (heK.map_mem w)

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
