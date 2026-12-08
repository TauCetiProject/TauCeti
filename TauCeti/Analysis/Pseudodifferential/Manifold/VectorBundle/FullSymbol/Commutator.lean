/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Commutator
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FullSymbol.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FullSymbol.PrincipalSymbol
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The commutator formula between bundles from full symbols

Let `P` and `Q` be classical pseudodifferential operators of orders `m'` and `m` on the sections of
a smooth complex vector bundle `E` over a manifold modelled on `ℝⁿ`. Their principal symbols are
endomorphisms of the fibres, and the commutator `⁅P, Q⁆ = P ∘ Q - Q ∘ P` drops to order
`m' + m - 1` exactly when they commute at every covector
(`TauCeti.lie_mem_sectionClassicalPseudodifferentialOperators_sub_one_iff`). This file computes the
principal symbol of order `m' + m - 1` of `⁅P, Q⁆` in that case, from full symbols `a` of `P` and
`b` of `Q` in a chart `e` and one frame `t` of `E` (`TauCeti.HasSectionChartFullSymbol`). At a
point `y` of the chart target and a frequency `η`, read in the chart and the frame, it is

`-i ∑ⱼ (∂_{ξⱼ} a_{m'} ∂_{xⱼ} b_m - ∂_{ξⱼ} b_m ∂_{xⱼ} a_{m'}) + [a_{m'}, b_{m-1}] + [a_{m'-1}, b_m]`

at `(y, η)`, where `a_{m'}`, `a_{m'-1}` and `b_m`, `b_{m-1}` are the first two homogeneous terms of
`a` and `b` (`TauCeti.HasSectionChartFullSymbol.sectionClassicalPrincipalSymbol_lie_apply`). This is
the Euclidean commutator formula `TauCeti.ClassicalSymbol.exists_inclusion_eq_sharpCommutator`
derived for the operators themselves. Commuting principal symbols do not remove the commutators of
the principal terms with the subprincipal terms: the formula involves the full symbols, not only
the principal symbols of `P` and `Q`. When the full symbol of `P` is central, as for a scalar
symbol times the identity, these commutators vanish and the formula is `-i` times the Poisson
bracket of the principal symbols
(`TauCeti.HasSectionChartFullSymbol.sectionClassicalPrincipalSymbol_lie_apply_of_forall_commute`).

## The argument

Fix cutoffs in the chart: `φ` equal to `1` near `y` and `χ` equal to `1` near the support of `φ`.
Up to order `-∞`, the compressions `φ (P ∘ Q) φ` and `φ (Q ∘ P) φ` are the chart quantizations by
`φ` and `φ` of `a # (χ b)` and of `b # (χ a)`
(`TauCeti.HasSectionChartFullSymbol.smul_comp_comp_smul_sub_sectionChartQuantization_sharp_mem`).
Since `(χ a) # (χ b) = χ · (a # (χ b))`, as the left factor of `#` only enters at the position
where the symbol is taken (`TauCeti.Symbol.coefficient_sharp_of_coefficient_eq_smul`), and since
`χ` is invisible to the chart quantization by `φ`
(`OpenPartialHomeomorph.sectionChartQuantization_smulLeft`), `φ ⁅P, Q⁆ φ` is the chart quantization
of the commutator symbol `(χ a) # (χ b) - (χ b) # (χ a)` of the compactly supported symbols `χ a`
and `χ b`, up to order `-∞`. On the chart target the
principal symbols of `a` and `b` are those of `P` and `Q` read in the chart and the frame
(`TauCeti.HasSectionChartFullSymbol.coefficient_principal_apply`), so those of `χ a` and `χ b`
commute everywhere, and the Euclidean commutator formula gives a classical symbol of order
`m' + m - 1` whose principal symbol is the displayed one for `χ a` and `χ b`. Its value at `(y, η)`
is the one for `a` and `b`, because `χ = 1` near `y`. Finally the principal symbol of `⁅P, Q⁆` is
read off its compression by `φ`
(`TauCeti.sectionClassicalPrincipalSymbol_apply_of_smul_comp_comp_smul_sub_mem`).

## Main results

* `TauCeti.HasSectionChartFullSymbol.sectionClassicalPrincipalSymbol_lie_apply`: the principal
  symbol of order `m' + m - 1` of a commutator with commuting principal symbols, in a chart and a
  frame, from the full symbols of the two operators.
* `TauCeti.HasSectionChartFullSymbol.sectionClassicalPrincipalSymbol_lie_apply_of_forall_commute`:
  the Poisson bracket formula, when one of the full symbols is central, as for a scalar symbol
  times the identity.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem 18.1.8
  and Definition 18.1.20 (with the bundle version in §18.1).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (2.5)–(2.7)
  and §8.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Distributions Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {m m' : ℝ} {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {t : Trivialization V (π V E)} [MemTrivializationAtlas t] {hE : e.source ⊆ t.baseSet}
  {a : ClassicalSymbol n V V m'} {b : ClassicalSymbol n V V m}

/-- On the chart target, the principal symbols of full symbols of operators with commuting
principal symbols commute. -/
private theorem comp_coefficient_principal_comm
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m')
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (ha : HasSectionChartFullSymbol P he t hE t hE a)
    (hb : HasSectionChartFullSymbol Q he t hE t hE b)
    (hPQ : ∀ x ξ, Commute (sectionClassicalPrincipalSymbol m' P x ξ)
      (sectionClassicalPrincipalSymbol m Q x ξ))
    {y : CoordinateSpace n} (hy : y ∈ e.target) (η : CoordinateSpace n) :
    (a.principal.coefficient (y, η)).comp (b.principal.coefficient (y, η)) =
      (b.principal.coefficient (y, η)).comp (a.principal.coefficient (y, η)) := by
  have hz : e.symm y ∈ t.baseSet := hE (e.map_target hy)
  ext v
  have h := LinearMap.congr_fun (hPQ (e.symm y)
    ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm y)))).eq
    (t.symmL ℂ (e.symm y) v)
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply] at h
  simp only [ContinuousLinearMap.comp_apply, ha.coefficient_principal_apply hP hy,
    hb.coefficient_principal_apply hQ hy, t.symmL_continuousLinearMapAt hz, h]

/-- **The localized commutator.** Let `χ` be equal to `1` near the support of `φ`, and let `c₀`
be a classical symbol of order `m' + m - 1` whose inclusion is the commutator symbol
`(χ a) # (χ b) - (χ b) # (χ a)`. Then `φ ⁅P, Q⁆ φ` and the chart quantization of `c₀` by `φ` and
`φ` in the frame `t` differ by an operator of order `-∞`. -/
private theorem smul_lie_comp_smul_sub_sectionChartQuantization_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m')
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (ha : HasSectionChartFullSymbol P he t hE t hE a)
    (hb : HasSectionChartFullSymbol Q he t hE t hE b) {φ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hχ : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1) {c₀ : ClassicalSymbol n V V (m' + m - 1)}
    (hc₀ : ClassicalSymbol.inclusion 1 (by simp) c₀ = ClassicalSymbol.sharpCommutator
      (ClassicalSymbol.smulLeft (Complex.ofRealCLM.contDiff.comp χ.contDiff) a)
      (ClassicalSymbol.smulLeft (Complex.ofRealCLM.contDiff.comp χ.contDiff) b)
      (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ a
        (χ.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)))
      (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ b
        (χ.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)))) :
    e.complexCutoffPullback he φ 1 • (⁅P, Q⁆ ∘ₗ (e.complexCutoffPullback he φ 1 • LinearMap.id)) -
      e.sectionChartQuantization he t t φ φ ((e.symm_image_tsupport_subset_source φ).trans hE)
        ((e.symm_image_tsupport_subset_source φ).trans hE) c₀ ∈
      sectionSmoothingPseudodifferentialOperators := by
  set θ : CoordinateSpace n → ℂ := Complex.ofRealCLM ∘ χ
  have hθ : ContDiff ℝ ∞ θ := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hθc : HasCompactSupport θ := χ.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)
  have hA := ClassicalSymbol.hasCompactSpatialSupport_smulLeft hθ a hθc
  have hB := ClassicalSymbol.hasCompactSpatialSupport_smulLeft hθ b hθc
  have hφE := (e.symm_image_tsupport_subset_source φ).trans hE
  have hθφ : ∀ y' ∈ tsupport φ, θ y' = 1 := fun y' hy' ↦ by simp [θ, hχ.self_of_nhdsSet y' hy']
  -- Since `(χ a) # (χ b) = χ · (a # (χ b))` and `χ = 1` on the support of `φ`, the chart
  -- quantization of `c₀` is that of `a # (χ b)` minus that of `b # (χ a)`.
  have hop : e.sectionChartQuantization he t t φ φ hφE hφE c₀ =
      e.sectionChartQuantization he t t φ φ hφE hφE (a.sharp _ hB) -
        e.sectionChartQuantization he t t φ φ hφE hφE (b.sharp _ hA) := by
    rw [← e.sectionChartQuantization_smulLeft he t t φ φ hφE hφE (a.sharp _ hB) hθ hθφ,
      ← e.sectionChartQuantization_smulLeft he t t φ φ hφE hφE (b.sharp _ hA) hθ hθφ,
      e.sectionChartQuantization_eq_add he t t φ φ hφE hφE
        (ClassicalSymbol.smulLeft hθ (a.sharp _ hB)) (b := c₀)
        (c := ClassicalSymbol.smulLeft hθ (b.sharp _ hA)) ?_, add_sub_cancel_right]
    have hc := congrArg (fun c ↦ c.toSymbol.coefficient) hc₀
    simp only [ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion] at hc
    funext ⟨y', ξ'⟩
    have hs {μ : ℝ} (c : Symbol n V V μ) (ξ'' : CoordinateSpace n) :
        (Symbol.smulLeft hθ c).coefficient (y', ξ'') = θ y' • c.coefficient (y', ξ'') :=
      Symbol.coefficient_smulLeft hθ c (y', ξ'')
    simp only [hc, Pi.add_apply, ClassicalSymbol.coefficient_toSymbol_sharpCommutator,
      ClassicalSymbol.toSymbol_smulLeft, Symbol.coefficient_smulLeft,
      ClassicalSymbol.toSymbol_sharp]
    rw [Symbol.coefficient_sharp_of_coefficient_eq_smul _ (hs a.toSymbol),
      Symbol.coefficient_sharp_of_coefficient_eq_smul _ (hs b.toSymbol)]
    module
  -- Up to order `-∞`, `φ (P ∘ Q) φ` and `φ (Q ∘ P) φ` are those chart quantizations.
  rw [hop, Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.sub_comp,
    smul_sub]
  convert sub_mem (ha.smul_comp_comp_smul_sub_sectionChartQuantization_sharp_mem hP hQ hb hχ)
    (hb.smul_comp_comp_smul_sub_sectionChartQuantization_sharp_mem hQ hP ha hχ) using 1
  abel

/-- **The commutator formula between bundles.** Let `P` and `Q` be classical pseudodifferential
operators of orders `m'` and `m` on the sections of `E` whose principal symbols commute at every
covector, so that `⁅P, Q⁆` has order `m' + m - 1`, and let `a` and `b` be full symbols of `P` and
`Q` in the chart `e` and the frame `t`. Then at every point `y` of the chart target and every
frequency `η`, the principal symbol of order `m' + m - 1` of `⁅P, Q⁆` at `z = e⁻¹ y` and the
covector `⟪η, ·⟫ ∘ de_z`, read in the frame `t`, is

`-i ∑ⱼ (∂_{ξⱼ} a_{m'} ∂_{xⱼ} b_m - ∂_{ξⱼ} b_m ∂_{xⱼ} a_{m'}) + [a_{m'}, b_{m-1}] + [a_{m'-1}, b_m]`

at `(y, η)`, for the first two homogeneous terms `a_{m'}`, `a_{m'-1}` of `a` and `b_m`, `b_{m-1}`
of `b`. -/
theorem HasSectionChartFullSymbol.sectionClassicalPrincipalSymbol_lie_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m')
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (ha : HasSectionChartFullSymbol P he t hE t hE a)
    (hb : HasSectionChartFullSymbol Q he t hE t hE b)
    (hPQ : ∀ x ξ, Commute (sectionClassicalPrincipalSymbol m' P x ξ)
      (sectionClassicalPrincipalSymbol m Q x ξ))
    {y : CoordinateSpace n} (hy : y ∈ e.target) (η : CoordinateSpace n) (v : V) :
    t.continuousLinearMapAt ℂ (e.symm y) (sectionClassicalPrincipalSymbol (m' + m - 1) ⁅P, Q⁆
        (e.symm y) ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm y)))
        (t.symmL ℂ (e.symm y) v)) =
      (-Complex.I • ∑ j,
          ((((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient (y, η)).comp
            ((b.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient (y, η))) -
          (((b.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient (y, η)).comp
            ((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient (y, η)))) +
        ((a.principal.coefficient (y, η)).comp ((b.term 1).coefficient (y, η)) -
          ((b.term 1).coefficient (y, η)).comp (a.principal.coefficient (y, η))) +
        (((a.term 1).coefficient (y, η)).comp (b.principal.coefficient (y, η)) -
          (b.principal.coefficient (y, η)).comp ((a.term 1).coefficient (y, η)))) v := by
  have hz := e.map_target hy
  have hzt : e.symm y ∈ t.baseSet := hE hz
  -- Cutoffs in the chart: `φ = 1` near `y` and `χ = 1` near the support of `φ`.
  obtain ⟨φ, hφ⟩ := TestFunction.exists_eventually_eq_one_nhds (Ω := ⟨e.target, e.open_target⟩)
    (n := ⊤) hy
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨e.target, e.open_target⟩)
    (n := ⊤) φ.hasCompactSupport.isCompact φ.tsupport_subset
  have hχy : ∀ᶠ y' in 𝓝 y, χ y' = 1 :=
    hχ.filter_mono (nhds_le_nhdsSet (subset_tsupport _ (by simp [hφ.self_of_nhds])))
  set θ : CoordinateSpace n → ℂ := Complex.ofRealCLM ∘ χ
  have hθ : ContDiff ℝ ∞ θ := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hθc : HasCompactSupport θ := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hθy : ∀ᶠ y' in 𝓝 y, θ y' = 1 := hχy.mono fun y' h ↦ by simp [θ, h]
  -- The compactly supported symbols `χ a` and `χ b`, whose principal symbols commute.
  set A := ClassicalSymbol.smulLeft hθ a
  set B := ClassicalSymbol.smulLeft hθ b
  have hA := ClassicalSymbol.hasCompactSpatialSupport_smulLeft hθ a hθc
  have hB := ClassicalSymbol.hasCompactSpatialSupport_smulLeft hθ b hθc
  have hAB : ∀ z, (A.principal.coefficient z).comp (B.principal.coefficient z) =
      (B.principal.coefficient z).comp (A.principal.coefficient z) := by
    rintro ⟨y', η'⟩
    simp only [A, B, ClassicalSymbol.coefficient_principal_smulLeft,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    by_cases hy' : χ y' = 0
    · simp [θ, hy']
    · rw [comp_coefficient_principal_comm hP hQ ha hb hPQ
        (χ.tsupport_subset (subset_tsupport _ hy')) η']
  obtain ⟨c₀, hc₀, hσ₀⟩ := ClassicalSymbol.exists_inclusion_eq_sharpCommutator A B hA hB hAB
  -- Up to order `-∞`, `φ ⁅P, Q⁆ φ` is the chart quantization of `c₀` by `φ` and `φ`.
  have hφE := (e.symm_image_tsupport_subset_source φ).trans hE
  have hlie :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      (m' + m - 1 - 1) (smul_lie_comp_smul_sub_sectionChartQuantization_mem hP hQ ha hb hχ hc₀)
  -- Read the principal symbol of `⁅P, Q⁆` off this compression.
  have h := sectionClassicalPrincipalSymbol_apply_of_smul_comp_comp_smul_sub_mem
    ((lie_mem_sectionClassicalPseudodifferentialOperators_sub_one_iff hP hQ).2 hPQ) hφE hφE hlie hz
    ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm y)))
    (t.symmL ℂ (e.symm y) v)
  rw [toDual_symm_innerSL_comp_mvfderiv_comp_inverse
      (IsManifold.maximalAtlas_subset_of_le (by simp) he) hz, e.right_inv hy,
    hφ.self_of_nhds, t.continuousLinearMapAt_symmL hzt] at h
  simp only [mul_one, Complex.ofReal_one, one_smul] at h
  rw [h, ← t.symmL_apply (R := ℂ) hzt, t.continuousLinearMapAt_symmL hzt, hσ₀]
  -- At `(y, η)` the data of `χ a` and `χ b` are those of `a` and `b`, since `χ = 1` near `y`.
  simp only [A, B, ClassicalSymbol.coefficient_principal_smulLeft,
    ClassicalSymbol.coefficient_term_smulLeft, hθy.self_of_nhds, one_smul,
    ClassicalSymbol.coefficient_spatialDeriv_principal_smulLeft_of_eventually_eq_one hθ _ hθy,
    ClassicalSymbol.coefficient_frequencyDeriv_principal_smulLeft]

/-- **The Poisson bracket formula between bundles for a central full symbol.** If, in addition to
the hypotheses of `TauCeti.HasSectionChartFullSymbol.sectionClassicalPrincipalSymbol_lie_apply`,
every value of the full symbol `a` of `P` in the chart and the frame commutes with every operator on
`V`, as for a scalar symbol times the identity, then the principal symbol of order `m' + m - 1` of
`⁅P, Q⁆`, read in the frame at `(y, η)`, is

`-i ∑ⱼ (∂_{ξⱼ} a_{m'} ∂_{xⱼ} b_m - ∂_{xⱼ} a_{m'} ∂_{ξⱼ} b_m)`,

`-i` times the Poisson bracket of the principal symbols: the commutators with the subprincipal terms
vanish, since all homogeneous terms of `a` are central as well. -/
theorem HasSectionChartFullSymbol.sectionClassicalPrincipalSymbol_lie_apply_of_forall_commute
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m')
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (ha : HasSectionChartFullSymbol P he t hE t hE a)
    (hb : HasSectionChartFullSymbol Q he t hE t hE b)
    (hPQ : ∀ x ξ, Commute (sectionClassicalPrincipalSymbol m' P x ξ)
      (sectionClassicalPrincipalSymbol m Q x ξ))
    (hc : ∀ z (T : V →L[ℂ] V), Commute (a.toSymbol.coefficient z) T)
    {y : CoordinateSpace n} (hy : y ∈ e.target) (η : CoordinateSpace n) (v : V) :
    t.continuousLinearMapAt ℂ (e.symm y) (sectionClassicalPrincipalSymbol (m' + m - 1) ⁅P, Q⁆
        (e.symm y) ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm y)))
        (t.symmL ℂ (e.symm y) v)) =
      (-Complex.I • ∑ j,
          ((((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient (y, η)).comp
            ((b.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient (y, η))) -
          (((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient (y, η)).comp
            ((b.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient (y, η))))) v := by
  -- The homogeneous terms of `a` and the spatial derivatives of its principal symbol are central.
  have hterm (k : ℕ) (T : V →L[ℂ] V) :
      ((a.term k).coefficient (y, η)).comp T = T.comp ((a.term k).coefficient (y, η)) :=
    (ClassicalSymbol.commute_coefficient_term (fun q ↦ hc q T) k (y, η)).eq
  have hx (j : Fin n) (T : V →L[ℂ] V) :
      ((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient (y, η)).comp T =
        T.comp ((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient (y, η)) := by
    rw [← ClassicalSymbol.principal_spatialDeriv, ClassicalSymbol.coefficient_principal]
    exact (ClassicalSymbol.commute_coefficient_term (fun q ↦ by
      simpa using Symbol.commute_coefficient_spatialDeriv (fun q' ↦ hc q' T) j q) 0 (y, η)).eq
  rw [ha.sectionClassicalPrincipalSymbol_lie_apply hP hQ hb hPQ hy η v,
    ClassicalSymbol.coefficient_principal, hterm 0, hterm 1, sub_self, sub_self, add_zero,
    add_zero]
  simp only [← hx]

end TauCeti
