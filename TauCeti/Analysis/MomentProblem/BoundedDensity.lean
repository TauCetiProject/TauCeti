/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MomentProblem.Positivstellensatz
import TauCeti.Analysis.MomentProblem.SupportFromMoments
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# Bounded densities from polynomial inequalities

Let `Q(g)` be an Archimedean quadratic module of real polynomials, and let `μ` and `ν` be finite
measures carried by the compact set `K(g)`. For `c ≥ 0` the inequality `ν ≤ c μ` of measures holds
exactly when `∫ q dν ≤ c ∫ q dμ` for all `q ∈ Q(g)`. Consequently `ν` has a bounded density with
respect to `μ` exactly when such an inequality holds on `Q(g)` for some real `c`.

One direction is clear, since the elements of `Q(g)` are nonnegative on `K(g)`. For the other, the
functional `p ↦ c ∫ p dμ - ∫ p dν` is nonnegative on `Q(g)`, so by Putinar's theorem in its moment
form it is integration against a measure `ρ` carried by `K(g)`. The measures `ν + ρ` and `c μ`
have the same moments and `c μ` is carried by a compact set, so they are equal, and
`ν ≤ ν + ρ = c μ`.

Both criteria also hold for any Archimedean quadratic module or preprime in finitely many
variables, with the common nonnegativity set in place of `K(g)`.

## Main results

* `TauCeti.forall_integral_eval_le_iff_le_smul`: domination of measures, `ν ≤ c μ`, tested on
  `Q(g)`, with the same constant.
* `TauCeti.exists_bounded_density_iff`: existence of a bounded density, tested on `Q(g)`.

## References

* J. B. Lasserre, *Moments, Positive Polynomials and Their Applications*, Imperial College Press,
  2010, Theorem 3.12 (b), p. 67.
* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Corollary 12.29, p. 297 (for the preordering of a compact set).
-/

public section

open MeasureTheory MvPolynomial
open scoped NNReal

namespace TauCeti

variable {ι : Type*} {k : ℕ} {g : Fin k → MvPolynomial ι ℝ} {μ ν : Measure (ι → ℝ)}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- On the common nonnegativity set of an Archimedean quadratic module or preprime,
testing domination on its polynomials suffices, with the same constant. -/
theorem forall_integral_eval_le_iff_le_smul_of_isArchimedeanCone
    [Finite ι] {Q : Set (MvPolynomial ι ℝ)}
    (hQ : IsQuadraticModule Q ∨ IsPreprime Q) (hA : IsArchimedeanCone Q)
    (hμ : μ {x | ∀ q ∈ Q, 0 ≤ eval x q}ᶜ = 0) (hν : ν {x | ∀ q ∈ Q, 0 ≤ eval x q}ᶜ = 0) {c : ℝ≥0} :
    (∀ q ∈ Q, ∫ x, eval x q ∂ν ≤ c * ∫ x, eval x q ∂μ) ↔ ν ≤ c • μ := by
  have hK : IsCompact {x | ∀ q ∈ Q, 0 ≤ eval x q} := by
    refine isCompact_of_isArchimedeanCone hA ?_ fun _ hx ↦ hx
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun q _ ↦ isClosed_le continuous_const (continuous_eval q)
  -- polynomials are integrable for finite measures carried by the compact nonnegativity set
  have hint {σ : Measure (ι → ℝ)} [IsFiniteMeasure σ] (hσ : σ {x | ∀ q ∈ Q, 0 ≤ eval x q}ᶜ = 0)
      (p : MvPolynomial ι ℝ) : Integrable (fun x ↦ eval x p) σ := by
    have hm : ∀ᵐ x ∂σ, x ∈ {y | ∀ q ∈ Q, 0 ≤ eval y q} := by
      rw [ae_iff]
      exact hσ
    rw [← Measure.restrict_eq_self_of_ae_mem hm]
    exact (continuous_eval p).continuousOn.integrableOn_compact hK
  have hcμ : (c • μ) {x | ∀ q ∈ Q, 0 ≤ eval x q}ᶜ = 0 := by simp [hμ]
  refine ⟨fun h ↦ ?_, fun h q hq ↦ ?_⟩
  · let L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ :=
      { toFun p := c * ∫ x, eval x p ∂μ - ∫ x, eval x p ∂ν
        map_add' p q := by
          simp only [map_add]
          rw [integral_add (hint hμ p) (hint hμ q), integral_add (hint hν p) (hint hν q)]
          ring
        map_smul' r p := by
          simp only [smul_eval, integral_const_mul, RingHom.id_apply, smul_eq_mul]
          ring }
    obtain ⟨ρ, -, hρL⟩ :=
      isMomentFunctional_iff.1 <| (isMomentFunctional_iff_of_isArchimedeanCone hQ hA L).2
        fun q hq ↦ sub_nonneg.2 (h q hq)
    have heq : c • μ = ν + ρ := by
      refine Measure.ext_of_forall_integral_eval_eq_of_support hK hcμ
        (fun p ↦ (hint hν p).add_measure (hρL p).1) fun p ↦ ?_
      rw [integral_add_measure (hint hν p) (hρL p).1, (hρL p).2, integral_smul_nnreal_measure]
      simp [L, NNReal.smul_def]
    exact heq ▸ Measure.le_add_right le_rfl
  · have h0 : 0 ≤ᵐ[c • μ] fun x ↦ eval x q := by
      filter_upwards [mem_ae_iff.2 hcμ] with x hx using hx q hq
    refine (integral_mono_measure h h0 (hint hcμ q)).trans_eq ?_
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

/-- A bounded density exists precisely when the integral inequalities hold on the
Archimedean quadratic module or preprime for some real constant. -/
theorem exists_bounded_density_iff_of_isArchimedeanCone [Finite ι] {Q : Set (MvPolynomial ι ℝ)}
    (hQ : IsQuadraticModule Q ∨ IsPreprime Q) (hA : IsArchimedeanCone Q)
    (hμ : μ {x | ∀ q ∈ Q, 0 ≤ eval x q}ᶜ = 0) (hν : ν {x | ∀ q ∈ Q, 0 ≤ eval x q}ᶜ = 0) :
    (∃ c : ℝ, ∀ q ∈ Q, ∫ x, eval x q ∂ν ≤ c * ∫ x, eval x q ∂μ) ↔
      ∃ φ : (ι → ℝ) → ℝ, Measurable φ ∧ (∃ c : ℝ, ∀ x, 0 ≤ φ x ∧ φ x ≤ c) ∧
        ν = μ.withDensity fun x ↦ ENNReal.ofReal (φ x) := by
  constructor
  · rintro ⟨c, hc⟩
    have hle : ν ≤ c.toNNReal • μ :=
      (forall_integral_eval_le_iff_le_smul_of_isArchimedeanCone hQ hA hμ hν).1 fun q hq ↦
        (hc q hq).trans <| mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal c) <|
          integral_nonneg_of_ae <| by filter_upwards [mem_ae_iff.2 hμ] with x hx using hx q hq
    have hle' : ν ≤ ENNReal.ofReal c.toNNReal • μ := by
      rwa [ENNReal.ofReal_coe_nnreal, ← ENNReal.smul_def]
    obtain ⟨φ, hφ, hφ0, hφc, hνφ⟩ :=
      Measure.exists_eq_withDensity_of_le_smul c.toNNReal.coe_nonneg hle'
    exact ⟨φ, hφ, ⟨c.toNNReal, fun x ↦ ⟨hφ0 x, hφc x⟩⟩, hνφ⟩
  · rintro ⟨φ, -, ⟨c, hφ⟩, rfl⟩
    refine ⟨c.toNNReal,
      (forall_integral_eval_le_iff_le_smul_of_isArchimedeanCone hQ hA hμ hν).2 ?_⟩
    calc μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)) ≤ μ.withDensity fun _ ↦ ENNReal.ofReal c :=
          withDensity_mono (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (hφ x).2)
      _ = c.toNNReal • μ := by rw [withDensity_const, ENNReal.smul_def, ENNReal.ofNNReal_toNNReal]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem eq_zero_or_finite_of_basicClosedSet
    (hA : IsArchimedeanCone (quadraticModuleOf g))
    (hμ : μ (basicClosedSet g)ᶜ = 0) (hν : ν (basicClosedSet g)ᶜ = 0) :
    (μ = 0 ∧ ν = 0) ∨ (Finite ι ∧ μ {x | ∀ q ∈ quadraticModuleOf g, 0 ≤ eval x q}ᶜ = 0 ∧
      ν {x | ∀ q ∈ quadraticModuleOf g, 0 ≤ eval x q}ᶜ = 0) := by
  rcases (basicClosedSet g).eq_empty_or_nonempty with hempty | hne
  · rw [hempty, Set.compl_empty, Measure.measure_univ_eq_zero] at hμ hν
    exact .inl ⟨hμ, hν⟩
  simp only [forall_mem_quadraticModuleOf_eval_nonneg_iff, Set.ofPred_mem_eq]
  exact .inr ⟨hA.finite_of_nonempty_basicClosedSet hne, hμ, hν⟩

/-- **Domination of measures tested on a quadratic module.** Let `Q(g)` be Archimedean and let `μ`
and `ν` be finite measures carried by `K(g)`. For `c ≥ 0`, `ν ≤ c μ` exactly when
`∫ q dν ≤ c ∫ q dμ` for all `q ∈ Q(g)`. -/
theorem forall_integral_eval_le_iff_le_smul (hA : IsArchimedeanCone (quadraticModuleOf g))
    (hμ : μ (basicClosedSet g)ᶜ = 0) (hν : ν (basicClosedSet g)ᶜ = 0) {c : ℝ≥0} :
    (∀ q ∈ quadraticModuleOf g, ∫ x, eval x q ∂ν ≤ c * ∫ x, eval x q ∂μ) ↔ ν ≤ c • μ := by
  rcases eq_zero_or_finite_of_basicClosedSet hA hμ hν with ⟨rfl, rfl⟩ | ⟨_, hμ, hν⟩
  · simp
  exact forall_integral_eval_le_iff_le_smul_of_isArchimedeanCone
    (.inl (isQuadraticModule_quadraticModuleOf g)) hA hμ hν

/-- **Bounded density criterion** (Lasserre, Theorem 3.12 (b)). Let `Q(g)` be Archimedean and let
`μ` and `ν` be finite measures carried by `K(g)`. Then `ν` has a measurable density with values in
some interval `[0, c]` with respect to `μ` exactly when, for some real `c`,
`∫ q dν ≤ c ∫ q dμ` for all `q ∈ Q(g)`. -/
theorem exists_bounded_density_iff (hA : IsArchimedeanCone (quadraticModuleOf g))
    (hμ : μ (basicClosedSet g)ᶜ = 0) (hν : ν (basicClosedSet g)ᶜ = 0) :
    (∃ c : ℝ, ∀ q ∈ quadraticModuleOf g, ∫ x, eval x q ∂ν ≤ c * ∫ x, eval x q ∂μ) ↔
      ∃ φ : (ι → ℝ) → ℝ, Measurable φ ∧ (∃ c : ℝ, ∀ x, 0 ≤ φ x ∧ φ x ≤ c) ∧
        ν = μ.withDensity fun x ↦ ENNReal.ofReal (φ x) := by
  rcases eq_zero_or_finite_of_basicClosedSet hA hμ hν with ⟨rfl, rfl⟩ | ⟨_, hμ, hν⟩
  · exact ⟨fun _ ↦ ⟨0, measurable_zero, ⟨0, by simp⟩, by simp⟩, fun _ ↦ ⟨0, by simp⟩⟩
  exact exists_bounded_density_iff_of_isArchimedeanCone
    (.inl (isQuadraticModule_quadraticModuleOf g)) hA hμ hν

end TauCeti
