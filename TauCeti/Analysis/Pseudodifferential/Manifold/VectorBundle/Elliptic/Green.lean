/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Inverse
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
public import TauCeti.LinearAlgebra.End.GroupInverse
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Spectrum

/-!
# The Green operator of a self-adjoint elliptic operator is pseudodifferential

Let `M` be a compact manifold of positive dimension modelled on `ℝⁿ`, `μ` a finite measure on `M`
with a smooth positive density, `E` a smooth complex vector bundle over `M` with
finite-dimensional model fibre and a smooth Hermitian metric, and `P : Γ(E) → Γ(E)` an elliptic
classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(E, μ)`, with
domain `H^m(M; E)` (`TauCeti.sectionChartSobolevRealization`), is self-adjoint with compact
resolvent. This holds when `P` is formally self-adjoint and `m > 0`
(`TauCeti.IsSectionClassicalElliptic.isSelfAdjoint_sectionChartSobolevRealization`,
`TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization`); the
Laplacian `Δ = d* d` on functions and the Hodge Laplacians of elliptic complexes are examples. The
kernel of `A` may be nonzero.

The **Green operator** `G = A.greenOperator hA h` (`LinearPMap.greenOperator`) vanishes on
`ker A` and inverts `A` on its orthogonal complement, so that `A G = G A = 1 - Π` with `Π` the
orthogonal projection onto `ker A`. This file shows that `G` is a classical pseudodifferential
operator of order `-m` whose principal symbol is the inverse of that of `P`:

* `G` maps smooth sections to smooth sections, so it is given on them by a linear map
  `Q : Γ(E) → Γ(E)` with `[Q u] = G [u]`
  (`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_greenOperator`);
* any such `Q` is a classical pseudodifferential operator of order `-m`
  (`mem_sectionClassicalPseudodifferentialOperators_of_toLp_eq_greenOperator`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`);
* its principal symbol `σ_{-m}(Q)(x, ξ)` is the inverse of `σ_m(P)(x, ξ)` at every nonzero covector
  (`sectionClassicalPrincipalSymbol_comp_eq_id_and_comp_eq_id_of_toLp_eq_greenOperator`, in the
  same namespace).

For instance, on the circle the Green operator of `-∂²` multiplies the mode `e^{ikx}` by `1 / k²`
for `k ≠ 0` and kills the constants; it is a classical operator of order `-2` with principal symbol
`1 / ξ²`.

The same holds on smooth sections alone, with no `L²` realization and no sign condition on `m`.
If `P` is formally self-adjoint for `μ` and the metric, then `Γ(E) = P Γ(E) ⊕ ker P`
(`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker`), and the **group inverse** `P^#`
(`LinearMap.groupInverse`) vanishes on `ker P` and satisfies `P P^# = P^# P = 1 - Π`, where `Π`
is the projection onto `ker P` along `P Γ(E)`. Then:

* `Π` is the `L²`-orthogonal projection onto the finite-dimensional space `ker P` of smooth
  sections, so it has a smooth kernel and order `-∞`
  (`TauCeti.IsSectionClassicalElliptic.projection_mem_sectionSmoothingPseudodifferentialOperators`);
* `P^# + Π` is a left inverse of the elliptic operator `P + Π`
  (`LinearMap.groupInverse_add_projection_comp_add_projection`), so `P^#` is a classical
  pseudodifferential operator of order `-m`
  (`groupInverse_mem_sectionClassicalPseudodifferentialOperators`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`) with principal symbol `σ_m(P)⁻¹`
  (`sectionClassicalPrincipalSymbol_groupInverse_comp_eq_id_and_comp_eq_id`, in the same
  namespace).

For the Laplacian of an elliptic complex, `P^#` is the Green operator of the complex on smooth
sections and `Π` the harmonic projection.

## The argument

The kernel of `A` is a finite-dimensional space of smooth sections
(`TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_eq_map`), so `Π` is given
on smooth sections by the operator `Π' s = ∑ₖ ⟪uₖ, s⟫ uₖ` for an orthonormal basis `uₖ` of the
kernel, which has a smooth kernel and so order `-∞`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_starProjection`). From
`G A = 1 - Π`, `G Π = 0`, `Π A = 0` and `Π² = Π`,

`(Q + Π') (P + Π') = (1 - Π') + 0 + 0 + Π' = 1`

on smooth sections. Since `Π'` has order `-∞`, `P + Π'` is again elliptic of order `m`, so its left
inverse `Q + Π'` is classical of order `-m` with the inverse principal symbol
(`mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id` in the namespace
`TauCeti.IsSectionClassicalElliptic`), and so is `Q = (Q + Π') - Π'`. That `G` gains `m` orders
(`TauCeti.IsSectionClassicalElliptic.greenOperator_sectionChartSobolevRealization_mem_range_iff`)
shows that `G [u]` lies in every Sobolev space, hence is smooth, for smooth `u`.

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_greenOperator`: the Green operator preserves
  smooth sections.
* `mem_sectionClassicalPseudodifferentialOperators_of_toLp_eq_greenOperator` and
  `sectionClassicalPrincipalSymbol_comp_eq_id_and_comp_eq_id_of_toLp_eq_greenOperator`, in the
  namespace `TauCeti.IsSectionClassicalElliptic`: on smooth sections, the Green operator is a
  classical pseudodifferential operator of order `-m` with principal symbol `σ_m(P)⁻¹`.
* `TauCeti.IsSectionClassicalElliptic.projection_mem_sectionSmoothingPseudodifferentialOperators`:
  the projection onto the kernel of a formally self-adjoint elliptic operator has order `-∞`.
* `TauCeti.IsSectionClassicalElliptic.groupInverse_mem_sectionClassicalPseudodifferentialOperators`
  and `sectionClassicalPrincipalSymbol_groupInverse_comp_eq_id_and_comp_eq_id`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: its group inverse is classical of order `-m` with
  principal symbol `σ_m(P)⁻¹`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (the inverse of an elliptic operator on a compact manifold, modulo its kernel, is
  pseudodifferential).
* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §7
  (the Green operator of the Laplacian of an elliptic complex).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]

/-! ### The group inverse on smooth sections -/

section GroupInverse

variable {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {m : ℝ} (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ)
  (h : IsCompl (LinearMap.range P) (LinearMap.ker P))

include hμ hE hP hPe hPP

namespace IsSectionClassicalElliptic

/-- **The harmonic projection has order `-∞`.** On a compact manifold with a finite measure `μ`
having a smooth positive density, let `P : Γ(E) → Γ(E)` be an elliptic classical
pseudodifferential operator of order `m`, formally self-adjoint for `μ` and a smooth Hermitian
metric, so that `Γ(E) = P Γ(E) ⊕ ker P` (`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker`).
The projection `Π` onto `ker P` along `P Γ(E)` is an operator of order `-∞`: it is the
`L²`-orthogonal projection onto the finite-dimensional space `ker P` of smooth sections, given by
`Π s = ∑ₖ ⟪uₖ, s⟫ uₖ` for an orthonormal basis `uₖ` of `ker P`. -/
theorem projection_mem_sectionSmoothingPseudodifferentialOperators :
    (LinearMap.ker P).projection (LinearMap.range P) h.symm ∈
      sectionSmoothingPseudodifferentialOperators := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := hPe.finiteDimensional_ker hP
  set K := (LinearMap.ker P).map (ContMDiffSection.toLp 2 μ)
  obtain ⟨R, hR, hRK⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_starProjection hμ hE K
      fun _ ⟨u, _, hu⟩ ↦ ⟨u, hu⟩
  convert hR using 1
  refine LinearMap.ext fun s ↦ ContMDiffSection.toLp_injective 2 μ ?_
  -- `s - Π s` lies in the range of `P`, which is `L²`-orthogonal to `ker P`.
  refine (hRK s ▸ K.eq_starProjection_of_mem_orthogonal
    ⟨_, Submodule.projection_apply_mem h.symm s, rfl⟩ ?_).symm
  obtain ⟨u, hu⟩ : s - (LinearMap.ker P).projection (LinearMap.range P) h.symm s ∈
      LinearMap.range P := by
    rw [← Submodule.projection_eq_self_sub_projection]
    exact Submodule.projection_apply_mem h s
  rw [← map_sub, ← hu]
  rintro _ ⟨w, hw, rfl⟩
  rw [ContMDiffSection.inner_toLp, ← hPP, LinearMap.mem_ker.1 hw]
  simp

variable [NeZero n]

/-- **The group inverse of a self-adjoint elliptic operator is pseudodifferential.** On a compact
manifold of positive dimension with a finite measure `μ` having a smooth positive density, let
`P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order `m`, formally
self-adjoint for `μ` and a smooth Hermitian metric, so that `Γ(E) = P Γ(E) ⊕ ker P`
(`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker`). Its group inverse `G = P^#`
(`LinearMap.groupInverse`), which vanishes on `ker P` and satisfies `P G = G P = 1 - Π`, is a
classical pseudodifferential operator of order `-m`. No condition on the sign of `m` and no
`L²` realization of `P` is needed. -/
theorem groupInverse_mem_sectionClassicalPseudodifferentialOperators :
    P.groupInverse h ∈ sectionClassicalPseudodifferentialOperators (-m) := by
  have hp (r : ℝ) :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators r
      (projection_mem_sectionSmoothingPseudodifferentialOperators hμ hE hP hPe hPP h)
  -- `G + Π` is a left inverse of the elliptic operator `P + Π` of order `m`.
  simpa using sub_mem (((isSectionClassicalElliptic_add_iff (hp _)).2 hPe
    ).mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id (add_mem hP (hp m))
      (LinearMap.groupInverse_add_projection_comp_add_projection h)) (hp (-m))

/-- **The principal symbol of the group inverse.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.groupInverse_mem_sectionClassicalPseudodifferentialOperators`,
the principal symbol `σ_{-m}(G)(x, ξ) : E_x → E_x` of the group inverse `G = P^#` is the inverse of
`σ_m(P)(x, ξ)` at every nonzero covector `ξ`: their composites in both orders are the identity. -/
theorem sectionClassicalPrincipalSymbol_groupInverse_comp_eq_id_and_comp_eq_id (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol (-m) (P.groupInverse h) x ξ ∘ₗ
        sectionClassicalPrincipalSymbol m P x ξ = LinearMap.id ∧
      sectionClassicalPrincipalSymbol m P x ξ ∘ₗ
        sectionClassicalPrincipalSymbol (-m) (P.groupInverse h) x ξ = LinearMap.id := by
  have hp (r : ℝ) :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators r
      (projection_mem_sectionSmoothingPseudodifferentialOperators hμ hE hP hPe hPP h)
  -- `G + Π` is a left inverse of `P + Π`, and `Π`, of order `-∞`, changes neither principal symbol.
  have key := ((isSectionClassicalElliptic_add_iff (hp _)).2 hPe
    ).sectionClassicalPrincipalSymbol_comp_eq_id_and_comp_eq_id_of_comp_eq_id (add_mem hP (hp m))
      (LinearMap.groupInverse_add_projection_comp_add_projection h) x hξ
  rwa [sectionClassicalPrincipalSymbol_add_of_mem_sub_one (hp _),
    sectionClassicalPrincipalSymbol_add_of_mem_sub_one (hp _)] at key

end IsSectionClassicalElliptic

end GroupInverse

/-! ### The Green operator on smooth sections -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}
  {hm : 0 ≤ m}
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent)

namespace IsSectionClassicalElliptic

/-- **The Green operator preserves smooth sections.** On a compact manifold, let
`P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order `m ≥ 0` whose
realization `A` in `L²(E, μ)` is self-adjoint with compact resolvent, and let `G` be its Green
operator. There is a linear map `Q : Γ(E) → Γ(E)` with `[Q u] = G [u]` for every smooth
section `u`; that is, `G` maps the class of a smooth section to the class of a smooth section. -/
theorem exists_toLp_eq_greenOperator (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∀ u, ContMDiffSection.toLp 2 μ (Q u) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm).greenOperator hA h (ContMDiffSection.toLp 2 μ u) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- `G [u]` lies in `H^{s + m}(M; E) ⊆ H^s(M; E)` for every `s ≥ 0`, so it is smooth.
  have hsmooth (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ContMDiffSection.toLp 2 μ v =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm).greenOperator hA h (ContMDiffSection.toLp 2 μ u) :=
    (exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ hψ hρψ
      _).2 fun s hs ↦ range_sectionChartSobolevToLpSection_subset he ψ t ρ hρ b hμ hψ hρψ hs
        (le_add_of_nonneg_right hm)
        ((hPe.greenOperator_sectionChartSobolevRealization_mem_range_iff hA h hP hs _).2
          ⟨toSectionChartSobolevSpace he ψ t ρ hρ b s u,
            sectionChartSobolevToLpSection_toSectionChartSobolevSpace he ψ t ρ hρ b hμ hψ hρψ hs
              u⟩)
  choose Q hQ using hsmooth
  refine ⟨{ toFun := Q, map_add' := fun u v ↦ ?_, map_smul' := fun c u ↦ ?_ }, hQ⟩
  · exact ContMDiffSection.toLp_injective 2 μ (by simp [hQ])
  · exact ContMDiffSection.toLp_injective 2 μ (by simp [hQ])

/-- If `Q` agrees with the Green operator on smooth sections, there is an operator `R` of order
`-∞`, the projection onto the kernel, such that `P + R` is an elliptic classical operator of order
`m` with left inverse `Q + R`. -/
private theorem exists_mem_sectionSmoothingPseudodifferentialOperators_add_comp_add_eq_id
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : ∀ u, ContMDiffSection.toLp 2 μ (Q u) =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).greenOperator hA h (ContMDiffSection.toLp 2 μ u)) :
    ∃ R, (∀ r, R ∈ sectionClassicalPseudodifferentialOperators r) ∧
      P + R ∈ sectionClassicalPseudodifferentialOperators m ∧
        IsSectionClassicalElliptic m (P + R) ∧ (Q + R) ∘ₗ (P + R) = LinearMap.id := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
  have := h.finiteDimensional_ker
  -- The projection `Π` onto the kernel of `A`, a space of smooth sections, has order `-∞`.
  obtain ⟨R, hR, hRproj⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_starProjection hμ hE A.ker
      fun _ hf ↦ hPe.exists_toLp_eq_of_mem_ker_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ
        hρψ he ψ t ρ hρ b hψ hρψ hP hm hf
  have hR' (r : ℝ) :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators r hR
  refine ⟨R, hR', add_mem hP (hR' m), (isSectionClassicalElliptic_add_iff (hR' _)).2 hPe,
    LinearMap.ext fun u ↦ ContMDiffSection.toLp_injective 2 μ ?_⟩
  -- With `f = [u]`: `G (A f) + G (Π f) + Π (A f) + Π (Π f) = (f - Π f) + 0 + 0 + Π f = f`.
  set f := ContMDiffSection.toLp 2 μ u
  let x : A.domain := ⟨f, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he
    ψ t ρ hρ b hψ hρψ P hm u⟩
  have hAx : ContMDiffSection.toLp 2 μ (P u) = A x :=
    (sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm hP
      u).symm
  have hprojA : A.ker.starProjection (A x) = 0 :=
    A.ker.starProjection_apply_eq_zero_iff.2 (hA.isFormalAdjoint.apply_mem_orthogonal_ker x)
  have hGproj : A.greenOperator hA h (A.ker.starProjection f) = 0 :=
    A.greenOperator_apply_of_mem_ker hA h (A.ker.starProjection_apply_mem f)
  have hprojproj : A.ker.starProjection (A.ker.starProjection f) = A.ker.starProjection f :=
    A.ker.starProjection_eq_self_iff.2 (A.ker.starProjection_apply_mem f)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add, hQ, hRproj,
    hAx]
  rw [A.greenOperator_apply_apply hA h x, hprojA, hGproj, hprojproj]
  simp [x, f]

variable [NeZero n]

/-- **The Green operator is pseudodifferential.** On a compact manifold of positive dimension, let
`P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order `m ≥ 0` on a bundle
with a smooth Hermitian metric, whose realization `A` in `L²(E, μ)` is self-adjoint with compact
resolvent, and let `G` be its Green operator, which inverts `A` on the orthogonal complement of its
kernel and vanishes on the kernel. If `Q : Γ(E) → Γ(E)` agrees with `G` on smooth sections,
`[Q u] = G [u]`, then `Q` is a classical pseudodifferential operator of order `-m`. Such a `Q`
exists by `TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_greenOperator`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_toLp_eq_greenOperator
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : ∀ u, ContMDiffSection.toLp 2 μ (Q u) =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).greenOperator hA h (ContMDiffSection.toLp 2 μ u)) :
    Q ∈ sectionClassicalPseudodifferentialOperators (-m) := by
  obtain ⟨R, hR, hPR, hPRe, hQR⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_add_comp_add_eq_id hA h hP hPe hE hQ
  -- The left inverse `Q + R` of the elliptic `P + R` has order `-m`, and so has `Q`.
  simpa using sub_mem (hPRe.mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id hPR hQR)
    (hR _)

/-- **The principal symbol of the Green operator.** Under the hypotheses of
`mem_sectionClassicalPseudodifferentialOperators_of_toLp_eq_greenOperator`, in the same namespace,
the principal symbol `σ_{-m}(Q)(x, ξ) : E_x → E_x` of the Green operator `Q` on smooth sections is
the inverse of `σ_m(P)(x, ξ)` at every nonzero covector `ξ`: their composites in both orders are the
identity. -/
theorem sectionClassicalPrincipalSymbol_comp_eq_id_and_comp_eq_id_of_toLp_eq_greenOperator
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : ∀ u, ContMDiffSection.toLp 2 μ (Q u) =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).greenOperator hA h (ContMDiffSection.toLp 2 μ u)) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol (-m) Q x ξ ∘ₗ sectionClassicalPrincipalSymbol m P x ξ =
        LinearMap.id ∧
      sectionClassicalPrincipalSymbol m P x ξ ∘ₗ sectionClassicalPrincipalSymbol (-m) Q x ξ =
        LinearMap.id := by
  obtain ⟨R, hR, hPR, hPRe, hQR⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_add_comp_add_eq_id hA h hP hPe hE hQ
  -- `R` has order `-∞`, so adding it changes neither principal symbol.
  have key :=
    hPRe.sectionClassicalPrincipalSymbol_comp_eq_id_and_comp_eq_id_of_comp_eq_id hPR hQR x hξ
  rwa [sectionClassicalPrincipalSymbol_add_of_mem_sub_one (hR _),
    sectionClassicalPrincipalSymbol_add_of_mem_sub_one (hR _)] at key

end IsSectionClassicalElliptic

end TauCeti
