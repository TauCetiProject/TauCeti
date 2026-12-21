/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
public import TauCeti.Topology.Algebra.Module.LinearPMap.Intertwining

/-!
# Operators of order `0` intertwining realizations and their spectral powers

Let `M` be a compact manifold modelled on `ℝⁿ`, `E` a smooth complex vector bundle over `M` with
Hermitian fibres, and `μ₁`, `μ₂` finite measures on `M` with smooth positive densities. Read the
Sobolev spaces `H^s(M; E)` through chart and frame data whose chart cutoffs add up to `1`. Let `P`
and `Q` be classical pseudodifferential operators of order `m ≥ 0` on the smooth sections of `E`,
with realizations `A` in `L²(E, μ₁)` and `B` in `L²(E, μ₂)`, both with domain `H^m(M; E)`
(`TauCeti.sectionChartSobolevRealization`).

Let `K` be a classical pseudodifferential operator of order `0` on the smooth sections, for instance
a smooth bundle map, with `Q K = K P`, and `Y : L²(E, μ₁) → L²(E, μ₂)` a bounded map acting on
smooth sections as `K`.

* `Y` intertwines the realizations: it maps `H^m(M; E)` into itself, and `Y A = B Y` there
  (`TauCeti.intertwines_sectionChartSobolevRealization_of_apply_toLp_eq`).
* When `A` and `B` are self-adjoint with compact resolvent and both nonnegative, `K` intertwines
  their spectral powers: for every real `s ≥ 0`, if smooth sections `u` and `v` satisfy
  `A^{-s} u = v`, then `B^{-s} (K u) = K v`
  (`TauCeti.toLp_apply_eq_negPow_sectionChartSobolevRealization_of_toLp_eq_negPow`). Indeed the
  extension `Y` of `K` to `L²` intertwines the realizations, so `Y A^{-s} = B^{-s} Y`
  (`LinearPMap.Intertwines.comp_negPow`).

**Changes of Hermitian metric.** Let `G` be a smooth bundle automorphism of `E`. The Hermitian
metric `h_G(u, v) = h(G u, G v)` makes `G` a unitary from `L²(E, h_G)` onto `L²(E, h)`, which
conjugates the realization of `P` for `h_G` to the realization of `G P G⁻¹` for `h`. Suppose that
`P` is self-adjoint and nonnegative for both metrics, that is, the realizations `A` of `P` and `B`
of `Q = G P G⁻¹` for `h` are. Then `K = G` satisfies `Q K = K P`, so the last statement says
`G⁻¹ B^{-s} G = A^{-s}` on smooth sections: the spectral powers of `P` do not depend on the metric
for which it is realized as a nonnegative self-adjoint operator. With `K` multiplication by a
nowhere vanishing smooth function, the same applies to changes of density.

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
  {P Q K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {m : ℝ} {hm : 0 ≤ m}
  {μ₁ μ₂ : Measure M} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
  (hμ₁ : HasSmoothPositiveDensity (CoordinateSpace n) μ₁)
  (hμ₂ : HasSmoothPositiveDensity (CoordinateSpace n) μ₂)
  {Y : LpSection ℂ V E 2 μ₁ →L[ℂ] LpSection ℂ V E 2 μ₂}

/-! ### Intertwining the realizations -/

include hψ hρψ in
/-- A bounded map `Y : L²(E, μ₁) → L²(E, μ₂)` acting on smooth sections as an operator `K` of
order `0` acts on the image of `H^s(M; E)`, `s ≥ 0`, as the extension of `K`. -/
private theorem comp_sectionChartSobolevToLpSection_eq
    (hK : K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hY : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      Y (ContMDiffSection.toLp 2 μ₁ u) = ContMDiffSection.toLp 2 μ₂ (K u))
    {s : ℝ} (hs : 0 ≤ s) :
    Y ∘L sectionChartSobolevToLpSection μ₁ he ψ t ρ hρ b hμ₁ hψ hρψ hs =
      sectionChartSobolevToLpSection μ₂ he ψ t ρ hρ b hμ₂ hψ hρψ hs ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b K s s := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace, hY,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hK hψ hρψ (by linarith) u,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace]

/-- **Operators of order `0` intertwine realizations.** Let `Y : L²(E, μ₁) → L²(E, μ₂)` be a
bounded map, between the `L²` spaces of two measures with smooth positive densities, acting on
smooth sections as a classical pseudodifferential operator `K` of order `0`, for instance a smooth
bundle map. Let `P` and `Q` be classical pseudodifferential operators of order `m ≥ 0` on the
smooth sections of `E` with `Q (K u) = K (P u)`. Then `Y` intertwines the realizations of `P` in
`L²(E, μ₁)` and of `Q` in `L²(E, μ₂)`, both with domain `H^m(M; E)`: it maps the domain of the
first into that of the second, and `Y (A x) = B (Y x)` there. -/
theorem intertwines_sectionChartSobolevRealization_of_apply_toLp_eq
    (hK : K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hY : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      Y (ContMDiffSection.toLp 2 μ₁ u) = ContMDiffSection.toLp 2 μ₂ (K u))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hPQ : ∀ u, Q (K u) = K (P u)) :
    (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).Intertwines
      (sectionChartSobolevRealization hμ₂ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm) Y := by
  have hm' := comp_sectionChartSobolevToLpSection_eq hμ₁ hμ₂ hK hY hm (he := he) (ψ := ψ) (t := t)
    (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ)
  have h0 := comp_sectionChartSobolevToLpSection_eq hμ₁ hμ₂ hK hY le_rfl (he := he) (ψ := ψ)
    (t := t) (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ)
  rw [sectionChartSobolevToLpSection_zero, sectionChartSobolevToLpSection_zero] at h0
  -- On `H^m(M; E)`, the extensions of `K P` and of `Q K` agree, since `K P = Q K`.
  have hcomm : sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b K 0 0 ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P m 0 =
      sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b Q m 0 ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b K m m := by
    rw [sectionChartSobolevExtension_comp_of_mem hP hK hψ hρψ hψ hρψ (by linarith) (by linarith),
      sectionChartSobolevExtension_comp_of_mem hK hQ hψ hρψ hψ hρψ (by linarith) (by linarith)]
    congr 1
    ext u : 1
    simp [hPQ]
  have hmem (x : sectionChartSobolevSpace he ψ t ρ hρ b m) :
      Y (sectionChartSobolevToLpSection μ₁ he ψ t ρ hρ b hμ₁ hψ hρψ hm x) =
        sectionChartSobolevToLpSection μ₂ he ψ t ρ hρ b hμ₂ hψ hρψ hm
          (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b K m m x) :=
    congr($hm' x)
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ₁ he ψ t ρ hρ b hψ hρψ he ψ
      t ρ hρ b hψ hρψ P hm).1 y.property
    rw [← hx, hmem]
    exact sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ₂ he ψ t ρ hρ
      b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm _
  · obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ₁ he ψ t ρ hρ b hψ hρψ he ψ
      t ρ hρ b hψ hρψ P hm).1 y.property
    rw [sectionChartSobolevRealization_apply hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm hx,
      sectionChartSobolevRealization_apply hμ₂ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm
        (x := sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b K m m x)
        (by rw [← hmem, hx])]
    exact congr($h0 _).trans congr(sectionChartSobolevSpaceZeroEquivLpSection μ₂ he ψ t ρ hρ b
      hμ₂ hψ hρψ ($hcomm x))

/-! ### Intertwining the spectral powers -/

variable {hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm)}
  {h : (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent}
  {hB : IsSelfAdjoint
    (sectionChartSobolevRealization hμ₂ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm)}
  {h' : (sectionChartSobolevRealization hμ₂ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
    hm).HasCompactResolvent}

include hψ hρψ in
/-- **Operators of order `0` intertwine spectral powers, on smooth sections.** Let `P`, `Q` and
`K` be classical pseudodifferential operators on the smooth sections of `E`, of orders `m ≥ 0`,
`m` and `0`, with `Q (K u) = K (P u)`, and suppose that the realizations `A` of `P` in `L²(E, μ₁)`
and `B` of `Q` in `L²(E, μ₂)` are self-adjoint with compact resolvent, with Green operators both
nonnegative or both not. If smooth sections `u` and `v` satisfy `A^{-s} u = v`, then
`B^{-s} (K u) = K v`.

For a smooth bundle automorphism `K = G` of `E` and `Q = G P G⁻¹`, with `μ₁ = μ₂`, this says that
the spectral powers of `P` agree with those for the Hermitian metric `h(G ·, G ·)`, read through
the unitary `G`, whenever `P` is nonnegative and self-adjoint for both metrics. -/
theorem toLp_apply_eq_negPow_sectionChartSobolevRealization_of_toLp_eq_negPow
    (hK : K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hPQ : ∀ u, Q (K u) = K (P u))
    (hG : 0 ≤ (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).greenOperator hA h ↔
      0 ≤ (sectionChartSobolevRealization hμ₂ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
        hm).greenOperator hB h') (s : ℝ≥0) {u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (huv : ContMDiffSection.toLp 2 μ₁ v =
      (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).negPow hA h s (ContMDiffSection.toLp 2 μ₁ u)) :
    ContMDiffSection.toLp 2 μ₂ (K v) =
      (sectionChartSobolevRealization hμ₂ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
        hm).negPow hB h' s (ContMDiffSection.toLp 2 μ₂ (K u)) := by
  -- The extension of `K` to `L²`, read through `H⁰(M; E) ≃ L²(E, μᵢ)`.
  set Y : LpSection ℂ V E 2 μ₁ →L[ℂ] LpSection ℂ V E 2 μ₂ :=
    (sectionChartSobolevSpaceZeroEquivLpSection μ₂ he ψ t ρ hρ b hμ₂ hψ hρψ :
        sectionChartSobolevSpace he ψ t ρ hρ b 0 →L[ℂ] LpSection ℂ V E 2 μ₂) ∘L
      sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b K 0 0 ∘L
        ((sectionChartSobolevSpaceZeroEquivLpSection μ₁ he ψ t ρ hρ b hμ₁ hψ hρψ).symm :
          LpSection ℂ V E 2 μ₁ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b 0)
  have hY (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      Y (ContMDiffSection.toLp 2 μ₁ w) = ContMDiffSection.toLp 2 μ₂ (K w) := by
    simp only [Y, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      sectionChartSobolevSpaceZeroEquivLpSection_symm_toLp]
    rw [sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hK hψ hρψ (by rw [sub_zero]),
      sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace]
  rw [← hY, ← hY, huv, ← ContinuousLinearMap.comp_apply,
    (intertwines_sectionChartSobolevRealization_of_apply_toLp_eq hμ₁ hμ₂ hK hY hP hQ
      hPQ).comp_negPow hG s, ContinuousLinearMap.comp_apply]

end TauCeti
