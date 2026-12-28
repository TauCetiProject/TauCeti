/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Unitary
public import TauCeti.MeasureTheory.Function.LpSection.WithDensity

/-!
# Changing the density of the realization of an operator on a vector bundle

Let `M` be a compact manifold modelled on `ℝⁿ`, `E` a smooth complex vector bundle over `M` with
Hermitian fibres, and `μ` a finite measure on `M` with a smooth positive density. Read the Sobolev
spaces `H^s(M; E)` through chart and frame data whose chart cutoffs add up to `1`. An operator
`P : Γ(E) → Γ(E)` of order `m ≥ 0` has a realization in `L²(E, μ)` with domain `H^m(M; E)`
(`TauCeti.sectionChartSobolevRealization`), and when it is self-adjoint with
compact resolvent, spectral powers `A^{-s}` (`LinearPMap.negPow`). These depend on the density:
an operator that is formally self-adjoint for one density is in general not formally self-adjoint
for another, so in general the same operator `P` does not have self-adjoint realizations for both.

This file compares the realizations for two densities `ν = |g|² μ` related by a nowhere vanishing
complex smooth function `g`, that is a unit of the ring of complex smooth functions. Any two smooth
positive densities are so related, with `g = √w` for the smooth positive ratio `w = ν / μ`
(`TauCeti.HasSmoothPositiveDensity.exists_eq_withDensity`). Multiplication by `g` is a unitary
`U : L²(E, ν) ≃ L²(E, μ)` (`TauCeti.LpSection.smulWithDensityEquiv`). If `Q` is the conjugate
operator `g P g⁻¹`, characterized by `Q (g u) = g (P u)` on smooth sections, then:

* `U` conjugates the realization `A` of `P` in `L²(E, ν)` to the realization `B` of `Q` in
  `L²(E, μ)`, `U A U⁻¹ = B`, both with domain `H^m(M; E)`
  (`TauCeti.sectionChartSobolevRealization_conj_smulWithDensityEquiv`).
* So `B` is self-adjoint, has compact resolvent, is nonnegative and injective when `A` is
  (`TauCeti.isSelfAdjoint_sectionChartSobolevRealization_of_eq_withDensity` and the following
  lemmas). For self-adjoint realizations with compact resolvent, `U` carries the Green powers
  of `A` to those of `B`, even with nontrivial kernel, giving `U A^{-s} = B^{-s} U`
  (`TauCeti.smulWithDensityEquiv_comp_negPow_sectionChartSobolevRealization`). On smooth sections,
  `A^{-s} u = v` gives `B^{-s} (g u) = g v`
  (`TauCeti.toLp_smul_eq_negPow_sectionChartSobolevRealization_of_toLp_eq_negPow`).
* On the Sobolev scale, the extension of `A^{-s}` to `H^r(M; E) → H^{r + s m}(M; E)` is the
  extension of `B^{-s}` conjugated by the multiplications by `g` and `g⁻¹`
  (`comp_comp_sectionChartSobolevExtension_smul_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow`
  in `TauCeti`).

The last point reduces the spectral powers for a density `ν` to those of a conjugate operator for
a fixed reference density `μ`. Along a family of densities `ν_y = |g_y|² μ`, it reduces the
dependence of the powers on the density to the dependence of the operators `g_y P_y g_y⁻¹` on
`y`, for which the reference density stays fixed.

The measure `ν` enters through its smooth positive density, which `|g|² μ` has whenever `μ` has
(`TauCeti.HasSmoothPositiveDensity.withDensity`).

All of these are the case `G u = g u` of the corresponding statements for a unitary acting on
smooth sections as an invertible operator `G` of order `0`
(`TauCeti.sectionChartSobolevRealization_conj_eq_of_apply_toLp_eq` and the following theorems).

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {m : ℝ} {hm : 0 ≤ m}

/-! ### Change of density -/

variable {μ ν : Measure M} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {hν : HasSmoothPositiveDensity (CoordinateSpace n) ν}
  (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ)
  (hgν : ν = μ.withDensity fun x ↦
    ENNReal.ofReal (‖(g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) x‖ ^ 2))
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
  (hPQ : ∀ u, Q ((g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • u) =
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • P u)
/-- Multiplication by a unit `g` of the ring of complex smooth functions, as an invertible operator
on smooth sections: it sends `u` to `g • u` (`smulEquiv_apply`). -/
private abbrev smulEquiv :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
  DistribMulAction.toLinearEquiv ℂ _ g

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E] in
/-- `smulEquiv g` multiplies a smooth section by `g`. -/
private theorem smulEquiv_apply (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    smulEquiv g u = (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • u := by
  rw [DistribMulAction.toLinearEquiv_apply, Units.smul_def]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E] in
/-- `smulEquiv g`, as a linear map, is multiplication by `g`. -/
private theorem coe_smulEquiv :
    (smulEquiv (V := V) (E := E) g : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) =
      (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • LinearMap.id :=
  LinearMap.ext fun u ↦ by
    rw [LinearEquiv.coe_toLinearMap, smulEquiv_apply, LinearMap.smul_apply, LinearMap.id_apply]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E] in
/-- The inverse of `smulEquiv g`, as a linear map, is multiplication by `g⁻¹`. -/
private theorem coe_smulEquiv_symm :
    ((smulEquiv (V := V) (E := E) g).symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) =
      ((g⁻¹ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ) :
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • LinearMap.id :=
  LinearMap.ext fun u ↦ by
    rw [LinearEquiv.coe_toLinearMap, DistribMulAction.toLinearEquiv_symm_apply, Units.smul_def,
      LinearMap.smul_apply, LinearMap.id_apply]

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℂ V] [ContinuousFiberNorm V E] in
/-- Multiplication by `g` has order `0`. -/
private theorem smulEquiv_mem :
    (smulEquiv (V := V) (E := E) g : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0 := by
  rw [coe_smulEquiv]
  exact smul_mem_sectionClassicalPseudodifferentialOperators
    id_mem_sectionClassicalPseudodifferentialOperators _

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℂ V] [ContinuousFiberNorm V E] in
/-- Multiplication by `g⁻¹` has order `0`. -/
private theorem smulEquiv_symm_mem :
    ((smulEquiv (V := V) (E := E) g).symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0 := by
  rw [coe_smulEquiv_symm]
  exact smul_mem_sectionClassicalPseudodifferentialOperators
    id_mem_sectionClassicalPseudodifferentialOperators _

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
include hgν in
/-- Multiplication by `g` on `L²` acts on smooth sections as `smulEquiv g`. -/
private theorem smulWithDensityEquiv_toLp_smulEquiv (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    LpSection.smulWithDensityEquiv g hgν (ContMDiffSection.toLp 2 ν u) =
      ContMDiffSection.toLp 2 μ (smulEquiv g u) := by
  rw [smulEquiv_apply, LpSection.smulWithDensityEquiv_toLp]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
include hgν in
/-- Multiplication by `g` on `L²`, as a bounded linear isomorphism, acts on smooth sections as
`smulEquiv g`. -/
private theorem toContinuousLinearEquiv_smulWithDensityEquiv_toLp_smulEquiv
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (LpSection.smulWithDensityEquiv g hgν).toContinuousLinearEquiv (ContMDiffSection.toLp 2 ν u) =
      ContMDiffSection.toLp 2 μ (smulEquiv g u) := by
  rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv, smulWithDensityEquiv_toLp_smulEquiv]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E] in
include hPQ in
/-- The hypothesis `Q (g u) = g (P u)`, for `smulEquiv g`. -/
private theorem map_smulEquiv (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    Q (smulEquiv g u) = smulEquiv g (P u) := by
  rw [smulEquiv_apply, smulEquiv_apply, hPQ]

include hgν hP hQ hPQ

/-- **Change of density.** For a unit `g` of the ring of complex smooth functions and the density
`ν = |g|² μ`, let `P` and `Q` be classical pseudodifferential operators of order `m ≥ 0` on the
smooth sections of `E` with `Q (g u) = g (P u)`, that is `Q = g P g⁻¹`. Then multiplication by `g`,
the unitary `U : L²(E, ν) ≃ L²(E, μ)`, conjugates the realization `A` of `P` in `L²(E, ν)` to the
realization `B` of `Q` in `L²(E, μ)`: `U A U⁻¹ = B`. -/
theorem sectionChartSobolevRealization_conj_smulWithDensityEquiv :
    (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).conj
        ((LpSection.smulWithDensityEquiv (F := V) (E := E) g hgν :
            LpSection ℂ V E 2 ν ≃L[ℂ] LpSection ℂ V E 2 μ) :
          LpSection ℂ V E 2 ν ≃ₗ[ℂ] LpSection ℂ V E 2 μ) =
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm :=
  sectionChartSobolevRealization_conj_eq_of_apply_toLp_eq
    (LpSection.smulWithDensityEquiv g hgν).toContinuousLinearEquiv (smulEquiv g) (smulEquiv_mem g)
    (smulEquiv_symm_mem g) (toContinuousLinearEquiv_smulWithDensityEquiv_toLp_smulEquiv g hgν)
    hP hQ (map_smulEquiv g hPQ)

/-! ### Transport of self-adjointness, positivity and the spectral powers -/

/-- Under a change of density, the realization of `Q = g P g⁻¹` in `L²(E, μ)` is self-adjoint when
the realization of `P` in `L²(E, |g|² μ)` is. -/
theorem isSelfAdjoint_sectionChartSobolevRealization_of_eq_withDensity
    (hA : IsSelfAdjoint
      (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm)) :
    IsSelfAdjoint
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm) :=
  isSelfAdjoint_sectionChartSobolevRealization_of_apply_toLp_eq _ (smulEquiv g) (smulEquiv_mem g)
    (smulEquiv_symm_mem g) (smulWithDensityEquiv_toLp_smulEquiv g hgν) hP hQ
    (map_smulEquiv g hPQ) hA

/-- Under a change of density, the realization of `Q = g P g⁻¹` in `L²(E, μ)` has compact resolvent
when the realization of `P` in `L²(E, |g|² μ)` has. -/
theorem hasCompactResolvent_sectionChartSobolevRealization_of_eq_withDensity
    (h : (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).HasCompactResolvent) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
      hm).HasCompactResolvent :=
  hasCompactResolvent_sectionChartSobolevRealization_of_apply_toLp_eq
    (LpSection.smulWithDensityEquiv g hgν).toContinuousLinearEquiv (smulEquiv g) (smulEquiv_mem g)
    (smulEquiv_symm_mem g) (toContinuousLinearEquiv_smulWithDensityEquiv_toLp_smulEquiv g hgν)
    hP hQ (map_smulEquiv g hPQ) h

/-- Under a change of density, the realization of `Q = g P g⁻¹` in `L²(E, μ)` is injective when
the realization of `P` in `L²(E, |g|² μ)` is. -/
theorem ker_sectionChartSobolevRealization_eq_bot_of_eq_withDensity
    (hker : (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm).ker = ⊥ :=
  ker_sectionChartSobolevRealization_eq_bot_of_apply_toLp_eq
    (LpSection.smulWithDensityEquiv g hgν).toContinuousLinearEquiv (smulEquiv g) (smulEquiv_mem g)
    (smulEquiv_symm_mem g) (toContinuousLinearEquiv_smulWithDensityEquiv_toLp_smulEquiv g hgν)
    hP hQ (map_smulEquiv g hPQ) hker

/-- Under a change of density, the realization of `Q = g P g⁻¹` in `L²(E, μ)` has nonnegative
quadratic form when the realization of `P` in `L²(E, |g|² μ)` has, since `U` is unitary. -/
theorem re_inner_sectionChartSobolevRealization_nonneg_of_eq_withDensity
    (hpos : ∀ u : (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).domain, 0 ≤ RCLike.re ⟪(sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ
        hρ b hψ hρψ P hm) u, (u : LpSection ℂ V E 2 ν)⟫_ℂ)
    (u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
      hm).domain) :
    0 ≤ RCLike.re ⟪(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
      hm) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ :=
  re_inner_sectionChartSobolevRealization_nonneg_of_apply_toLp_eq _ (smulEquiv g) (smulEquiv_mem g)
    (smulEquiv_symm_mem g) (smulWithDensityEquiv_toLp_smulEquiv g hgν) hP hQ
    (map_smulEquiv g hPQ) hpos u

variable {hA : IsSelfAdjoint
    (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm)}
  {h : (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent}
  {hB : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm)}
  {h' : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
    hm).HasCompactResolvent}

/-- **The spectral powers under a change of density.** For a unit `g` of the ring of complex
smooth functions and the density `ν = |g|² μ`, let `P` and `Q = g P g⁻¹` be classical
pseudodifferential operators of order `m ≥ 0`. Suppose their realizations `A` in `L²(E, ν)` and
`B` in `L²(E, μ)` are self-adjoint with compact resolvent. The hypotheses on `B` follow from
those on `A` by
`TauCeti.isSelfAdjoint_sectionChartSobolevRealization_of_eq_withDensity` and
`TauCeti.hasCompactResolvent_sectionChartSobolevRealization_of_eq_withDensity`; they are
arguments of the statement because `B^{-s}` depends on them. Then multiplication by `g`, the
unitary `U : L²(E, ν) ≃ L²(E, μ)`, carries the spectral powers of `A` to those of `B`:
`U A^{-s} = B^{-s} U` for every real `s ≥ 0`. Unitary conjugation preserves nonnegativity, so
either both Green operators are nonnegative or both Green powers vanish by convention. -/
theorem smulWithDensityEquiv_comp_negPow_sectionChartSobolevRealization (s : ℝ≥0) :
    ((LpSection.smulWithDensityEquiv (F := V) (E := E) g hgν).toContinuousLinearEquiv :
        LpSection ℂ V E 2 ν →L[ℂ] LpSection ℂ V E 2 μ) ∘L
        (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm).negPow hA h s =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
          hm).negPow hB h' s ∘L
        ((LpSection.smulWithDensityEquiv (F := V) (E := E) g hgν).toContinuousLinearEquiv :
          LpSection ℂ V E 2 ν →L[ℂ] LpSection ℂ V E 2 μ) :=
  comp_negPow_sectionChartSobolevRealization_of_apply_toLp_eq _ (smulEquiv g) (smulEquiv_mem g)
    (smulEquiv_symm_mem g) (smulWithDensityEquiv_toLp_smulEquiv g hgν) hP hQ
    (map_smulEquiv g hPQ) s

/-- **The spectral powers under a change of density, on smooth sections.** In the setting of
`TauCeti.smulWithDensityEquiv_comp_negPow_sectionChartSobolevRealization`, if smooth sections `u`
and `v` satisfy `A^{-s} u = v` in `L²(E, ν)`, then `B^{-s} (g u) = g v` in `L²(E, μ)`. -/
theorem toLp_smul_eq_negPow_sectionChartSobolevRealization_of_toLp_eq_negPow (s : ℝ≥0)
    {u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (huv : ContMDiffSection.toLp 2 ν v =
      (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).negPow hA h s (ContMDiffSection.toLp 2 ν u)) :
    ContMDiffSection.toLp 2 μ ((g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • v) =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
        hm).negPow hB h' s
        (ContMDiffSection.toLp 2 μ ((g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • u)) := by
  rw [← smulEquiv_apply g v, ← smulEquiv_apply g u]
  exact toLp_apply_eq_negPow_sectionChartSobolevRealization_of_toLp_eq_negPow _ (smulEquiv g)
    (smulEquiv_mem g) (smulEquiv_symm_mem g) (smulWithDensityEquiv_toLp_smulEquiv g hgν) hP hQ
    (map_smulEquiv g hPQ) s huv

/-- **The powers on the Sobolev scale under a change of density.** In the setting of
`TauCeti.smulWithDensityEquiv_comp_negPow_sectionChartSobolevRealization`, let
`L : H^r(M; E) → H^{r + s m}(M; E)` extend the power `B^{-s}` of the realization of `Q = g P g⁻¹` in
`L²(E, μ)` from smooth sections. Then the conjugate of `L` by the extensions of the multiplications
by `g` and `g⁻¹` extends the power `A^{-s}` of the realization of `P` in `L²(E, |g|² μ)`: if smooth
sections `u` and `v` satisfy `A^{-s} u = v`, then `g⁻¹ L (g u) = v`. Such extensions `L` exist and
are unique when `Q` is moreover elliptic, `m > 0`, and `B` is nonnegative and injective
(`existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow` in the
namespace `TauCeti.IsSectionClassicalElliptic`, applied to `Q` and the density `μ`). -/
theorem comp_comp_sectionChartSobolevExtension_smul_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow
    (s : ℝ≥0) (r : ℝ)
    (L : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))
    (hL : ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
            hm).negPow hB h' s (ContMDiffSection.toLp 2 μ u) →
        L (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v)
    {u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (huv : ContMDiffSection.toLp 2 ν v =
      (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).negPow hA h s (ContMDiffSection.toLp 2 ν u)) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
        (((g⁻¹ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ) :
          C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • LinearMap.id) (r + s * m) (r + s * m) ∘L
      L ∘L sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
        ((g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • LinearMap.id) r r)
        (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v := by
  -- The extensions are those of `smulEquiv g` and its inverse, which are these multiplications.
  rw [← coe_smulEquiv_symm g, ← coe_smulEquiv g]
  exact comp_comp_sectionChartSobolevExtension_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow _
    (smulEquiv g) (smulEquiv_mem g) (smulEquiv_symm_mem g)
    (smulWithDensityEquiv_toLp_smulEquiv g hgν) hP hQ (map_smulEquiv g hPQ) s r L hL huv

end TauCeti
