/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Finite spectral resolutions of normal and self-adjoint operators

A bounded normal operator `a` on a complex Hilbert space is the operator-norm limit of finite
combinations `∑ c • P(B_c)` of its spectral projections, with each `c` in the spectrum of `a` and
the sets `B_c` partitioning the spectrum. The same approximants work simultaneously for the whole
continuous functional calculus: replacing each coefficient `c` by `f c` gives finite sums
`∑ f c • P(B_c)` converging to `f(a)` in operator norm, for every `f` continuous on the spectrum.

For a self-adjoint operator the coefficients are real, so the approximants are finite
*resolutions of the identity*: pairwise orthogonal projections `P t` commuting with `a`, labelled
by finitely many points `t` of the real spectrum and summing to the identity. The exported
statement records only these properties, not that the `P t` are spectral projections of `a`.
Such resolutions turn questions about functions of `a`, for instance the norm of a Schur
multiplier `X ↦ ∑ φ(s, t) P s X Q t` applied to commutators and quasicommutators of self-adjoint
operators, into questions about finite families of orthogonal projections, and the operator-norm
convergence lets the finite estimates pass to the limit.

The approximants are the Borel functional calculi of simple functions on the spectrum with values
in the spectrum (`MeasureTheory.SimpleFunc.approxOn`), which converge uniformly to the coordinate
function. Composing with a function `f` uniformly continuous on the compact spectrum preserves the
uniform convergence, and the Borel calculus is continuous for the supremum norm.

## Main statements

* `ContinuousLinearMap.exists_seq_tendsto_sum_smul_spectralPVM_proj`: for a normal operator `a`,
  simple functions `sₙ` on the spectrum with values in the spectrum such that
  `∑_{c ∈ range sₙ} f c • P(sₙ ⁻¹' {c}) → f(a)` for every `f` continuous on the spectrum.
* `IsSelfAdjoint.exists_seq_tendsto_sum_smul_cfc`: a self-adjoint operator has finite
  resolutions of the identity `(Pₙ t)_{t ∈ σₙ}` by pairwise orthogonal projections commuting with
  it, labelled by points of its real spectrum, with
  `∑_{t ∈ σₙ} f t • Pₙ t → f(a)` for every real `f` continuous on the spectrum.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill (1991), Theorem 12.23.
* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer (1990), §IX.2.
-/

public section

noncomputable section

open MeasureTheory TauCeti Filter Topology

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Finite spectral sums approximate the continuous functional calculus.** For a normal
operator `a` there are simple functions `sₙ` on its spectrum, with values in the spectrum, such
that for every `f` continuous on the spectrum the finite sums `∑_{c ∈ range sₙ} f c • P(sₙ ⁻¹' {c})`
of spectral projections converge to `f(a)` in operator norm. For `f = id` these sums converge to
`a` itself. -/
theorem exists_seq_tendsto_sum_smul_spectralPVM_proj (a : H →L[ℂ] H) [IsStarNormal a] :
    ∃ s : ℕ → SimpleFunc (spectrum ℂ a) ℂ, (∀ n z, s n z ∈ spectrum ℂ a) ∧
      ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ a) →
        Tendsto (fun n ↦ ∑ c ∈ (s n).range,
          f c • a.spectralPVM.proj (s n ⁻¹' {c}) ((s n).measurableSet_fiber c)) atTop
          (𝓝 (cfc f a)) := by
  -- On a zero space the spectrum is empty and every operator is `0`.
  rcases subsingleton_or_nontrivial H with hH | hH
  · refine ⟨fun _ ↦ SimpleFunc.const _ 0, fun n z ↦ absurd z.property (by simp), fun f _ ↦ ?_⟩
    exact tendsto_const_nhds.congr fun n ↦ Subsingleton.elim _ _
  obtain ⟨y₀, h₀⟩ := Complex.nonempty_spectrum a
  have hK := spectrum.isCompact (𝕜 := ℂ) a
  let s : ℕ → SimpleFunc (spectrum ℂ a) ℂ :=
    SimpleFunc.approxOn Subtype.val measurable_subtypeVal (spectrum ℂ a) y₀ h₀
  have hs (n : ℕ) (z : spectrum ℂ a) : s n z ∈ spectrum ℂ a := SimpleFunc.approxOn_mem _ h₀ n z
  refine ⟨s, hs, fun f hf ↦ ?_⟩
  -- The simple approximants of the coordinate function converge to it uniformly, and so do
  -- their compositions with `f`, which is uniformly continuous on the compact spectrum. The limit
  -- `z ↦ f z` produced by `comp_tendstoUniformly` is `domRestrict f` by definition.
  have hunif : TendstoUniformly (fun n z ↦ f (s n z)) ((spectrum ℂ a).domRestrict f) atTop :=
    (hK.uniformContinuousOn_of_continuous hf).comp_tendstoUniformly hs (fun z ↦ z.property)
      (SimpleFunc.tendstoUniformly_approxOn measurable_subtypeVal h₀ hK.totallyBounded
        fun z ↦ subset_closure z.property)
  have hlim : Tendsto (fun n ↦ BoundedBorelFunction.ofSimpleFunc ((s n).map f)) atTop (𝓝
      (BoundedBorelFunction.ofContinuousMap ⟨(spectrum ℂ a).domRestrict f, hf.domRestrict⟩)) := by
    rw [BoundedBorelFunction.tendsto_iff_tendstoUniformly]
    simpa [Function.comp_def] using hunif
  have := (a.continuous_borelCalculus.tendsto _).comp hlim
  rw [borelCalculus_ofContinuousMap_domRestrict a f hf] at this
  simpa only [Function.comp_def, ← integral_spectralPVM, ProjValMeasure.integral_ofSimpleFunc_map]
    using this

end ContinuousLinearMap

namespace IsSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Finite resolutions of the identity approximating a self-adjoint operator.** For a bounded
self-adjoint operator `a` there are finite sets `σₙ` of points of its real spectrum and orthogonal
projections `Pₙ t`, pairwise orthogonal and commuting with `a`, such that `∑_{t ∈ σₙ} Pₙ t = 1`
and, for every real function `f` continuous on the spectrum, `∑_{t ∈ σₙ} f t • Pₙ t → f(a)` in
operator norm. For `f = id` this approximates `a` by the finite sums `∑_{t ∈ σₙ} t • Pₙ t`. The
statement does not record that the `Pₙ t` are spectral projections of `a`. -/
theorem exists_seq_tendsto_sum_smul_cfc {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) :
    ∃ (σ : ℕ → Finset ℝ) (P : ℕ → ℝ → H →L[ℂ] H),
      (∀ n, ∀ t ∈ σ n, t ∈ spectrum ℝ a) ∧ (∀ n t, IsStarProjection (P n t)) ∧
      (∀ n, Pairwise fun t u ↦ P n t * P n u = 0) ∧ (∀ n, ∑ t ∈ σ n, P n t = 1) ∧
      (∀ n t, Commute a (P n t)) ∧
      ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ a) →
        Tendsto (fun n ↦ ∑ t ∈ σ n, f t • P n t) atTop (𝓝 (cfc f a)) := by
  have := ha.isStarNormal
  obtain ⟨s, hs, hlim⟩ := a.exists_seq_tendsto_sum_smul_spectralPVM_proj
  -- The values of `sₙ` lie in the spectrum, so they are real.
  have hre (n : ℕ) (c : ℂ) (hc : c ∈ (s n).range) : ((c.re : ℝ) : ℂ) = c := by
    obtain ⟨z, rfl⟩ := SimpleFunc.mem_range.mp hc
    exact (ha.mem_spectrum_eq_re (hs n z)).symm
  have hsum (n : ℕ) (F : ℂ → H →L[ℂ] H) :
      ∑ t ∈ (s n).range.image Complex.re, F t = ∑ c ∈ (s n).range, F c := by
    rw [Finset.sum_image fun c hc c' hc' h ↦ by rw [← hre n c hc, ← hre n c' hc', h]]
    exact Finset.sum_congr rfl fun c hc ↦ by rw [hre n c hc]
  have hmaps : Set.MapsTo Complex.re (spectrum ℂ a) (spectrum ℝ a) := fun z hz ↦
    (spectrum.algebraMap_mem_iff ℂ).1 (ha.mem_spectrum_eq_re hz ▸ hz)
  refine ⟨fun n ↦ (s n).range.image Complex.re,
    fun n t ↦ a.spectralPVM.proj (s n ⁻¹' {(t : ℂ)}) ((s n).measurableSet_fiber _),
    fun n t ht ↦ ?_, fun n t ↦ a.spectralPVM.isStarProjection_proj _ _,
    fun n t u htu ↦ a.spectralPVM.proj_mul_eq_zero_of_disjoint _ _
      ((Set.disjoint_singleton.mpr (Complex.ofReal_injective.ne htu)).preimage _),
    fun n ↦ by rw [hsum n fun c ↦ a.spectralPVM.proj (s n ⁻¹' {c}) ((s n).measurableSet_fiber c),
      ProjValMeasure.sum_proj_preimage_singleton],
    fun n t ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨z, rfl⟩ := SimpleFunc.mem_range.mp hc
    exact hmaps (hs n z)
  · beta_reduce
    rw [← ContinuousLinearMap.borelCalculus_indicator]
    exact a.commute_borelCalculus _
  -- Pass to the complex continuous functional calculus of `t ↦ f (re t)`.
  have hg : ContinuousOn (fun z : ℂ ↦ (f z.re : ℂ)) (spectrum ℂ a) :=
    Complex.continuous_ofReal.comp_continuousOn
      (hf.comp Complex.continuous_re.continuousOn hmaps)
  rw [cfc_real_eq_complex f ha]
  refine (hlim _ hg).congr fun n ↦ ?_
  rw [← hsum n]
  simp [Complex.coe_smul]

end IsSelfAdjoint
