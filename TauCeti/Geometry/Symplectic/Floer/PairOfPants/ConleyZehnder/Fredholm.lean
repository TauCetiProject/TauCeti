/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries.Path
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.AsymptoticLoop
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Frame

/-!
# The Fredholm property of a Cauchy–Riemann operator along a pair of pants in a manifold

Let `u : S → M` be a map of the pair of pants `S = ℂ ∖ {0, 1}` into a manifold with a two-form `σ`,
whose loops converge to loops `γ_0`, `γ_1` along the inputs and `γ_∞` along the output, and let `χ`
be a symplectic frame along `u` modelled on a complex inner product space `F` with the form
`Im ⟪·, ·⟫`, with asymptotic frames `ρ_q`. Read in `χ`, a Cauchy–Riemann operator along `u` is given
by a field `C` of coefficients on conformal jets. This file proves that it is Fredholm
`W^{1,2}_0(S, F) → L²(S, F)` when, in the positive end chart of every end `q`, it approaches
`∂s + i (∂t - S_q(t))` for loops `S_q` whose propagators are carried by `ρ_q` to families `Φ_q`
along the `γ_q` with nondegenerate ends
(`TauCeti.Floer.IsPairOfPantsFrame.isFredholm_jetOperator`).

Neither caps of the loops nor the first Chern class enter. The index in terms of capped ends is
`TauCeti.Floer.IsPairOfPantsFrame.isFredholm_and_index_eq_two_mul_chern_add_grading`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.Cap`.

## Main results

* `TauCeti.Floer.IsPairOfPantsFrame.isFredholm_jetOperator`: the Fredholm property.
* `TauCeti.Floer.IsPairOfPantsFrame.not_hasEigenvalue_dysonSeriesLeft`: the return maps of the `S_q`
  do not have the eigenvalue `1`.
-/

public section

noncomputable section

open Complex Function Set Filter MeasureTheory
  TauCeti.ThricePuncturedSphere TauCeti.ConformalSobolev TauCeti.SymplecticForm
open scoped Topology Manifold ENNReal InnerProductSpace

namespace TauCeti.Floer

open SmoothTwoForm

local notation "𝕀" => unitInterval

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The propagator of a continuous path of infinitesimally symplectic maps for `Im ⟪·, ·⟫`
preserves `Im ⟪·, ·⟫`. -/
theorem imInnerSymplecticForm_propagatorPath_apply {S : ℝ → F →L[ℝ] F} (hS : Continuous S)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (t : 𝕀) (v w : F) :
    imInnerSymplecticForm F (propagatorPath hS t v) (propagatorPath hS t w) =
      imInnerSymplecticForm F v w := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  rw [propagatorPath_apply]
  exact apply_dysonSeriesLeft_apply_dysonSeriesLeft hS
    (imInnerSymplecticForm F).toBilinForm.toContinuousBilinearMap
    (fun t v w ↦ by simpa [imInnerSymplecticForm_apply] using hSω t v w) t v w

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-! ### Trivialized families at the inputs and at the output -/

section Loop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  {σ : SmoothTwoForm I M}
  {x : M} {γ : Path x x} {ρ : ∀ t, F ≃L[ℝ] TangentSpace I (γ t)}
  {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)} {S : ℝ → F →L[ℝ] F}

omit [FiniteDimensional ℂ F] [FiniteDimensional ℝ E] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
/-- If a periodic frame carries the propagator of `S` to a family `Φ` along the loop and `Φ(1)`
fixes no nonzero vector, the return map of `S` does not have the eigenvalue `1`. -/
private theorem not_hasEigenvalue_dysonSeriesLeft_of_input (hρp : ∀ v, (ρ 0 v : E) = ρ 1 v)
    (hS : ∀ (t : 𝕀) v, ρ t (dysonSeriesLeft S t v) = Φ t (ρ 0 v)) (hΦ₁ : ∀ v, Φ 1 v = v → v = 0) :
    ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv₁ : dysonSeriesLeft S ((1 : 𝕀) : ℝ) v = v := by simpa using hv.apply_eq_smul
  refine hv.2 ((ρ 0).map_eq_zero_iff.1 (hΦ₁ _ ?_))
  have h₁ := hS 1 v
  rw [hv₁] at h₁
  exact h₁.symm.trans (hρp v).symm

omit [FiniteDimensional ℂ F] [FiniteDimensional ℝ E] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
/-- If a periodic frame, read backwards along the loop, carries the propagator of `S` to the
reversal of a family `Φ` which starts at the identity and whose end `Φ(1)` fixes no nonzero vector,
the return map of `S` does not have the eigenvalue `1`. -/
private theorem not_hasEigenvalue_dysonSeriesLeft_of_output (hρp : ∀ v, (ρ 0 v : E) = ρ 1 v)
    (hS : ∀ (t : 𝕀) v w, ρ 1 v = Φ 1 w →
      ρ (unitInterval.symm t) (dysonSeriesLeft S t v) = Φ (unitInterval.symm t) w)
    (hΦ₀ : ∀ v, Φ 0 v = v) (hΦ₁ : ∀ v, Φ 1 v = v → v = 0) :
    ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv₁ : dysonSeriesLeft S ((1 : 𝕀) : ℝ) v = v := by simpa using hv.apply_eq_smul
  let w := (Φ 1).symm (ρ 1 v)
  have hw : ρ 1 v = Φ 1 w := ((Φ 1).apply_symm_apply _).symm
  have h₁ := hS 1 v w hw
  rw [hv₁, unitInterval.symm_one, hΦ₀] at h₁
  refine hv.2 ((ρ 0).map_eq_zero_iff.1 (h₁.trans (hΦ₁ w ?_)))
  exact (hw.symm.trans (hρp v).symm).trans h₁

end Loop

/-! ### The Fredholm property -/

section Fredholm

omit [FiniteDimensional ℝ E]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  {σ : SmoothTwoForm I M}
  [T2Space M] {u : ℝ × ℝ → M} {y : Puncture → M} {γ : ∀ q, Path (y q) (y q)}
  {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)} {ρ : ∀ q t, F ≃L[ℝ] TangentSpace I (γ q t)}
  {Φ : ∀ q t, TangentSpace I (γ q 0) ≃L[ℝ] TangentSpace I (γ q t)} {S : Puncture → ℝ → F →L[ℝ] F}

omit [FiniteDimensional ℂ F] in
/-- If the asymptotic frames of a frame along a pair of pants carry the propagators of the `S_q` to
families `Φ_q` along the asymptotic loops whose ends `Φ_q(1)` fix no nonzero vector, read backwards
at the output, the return maps of the `S_q` do not have the eigenvalue `1`. -/
theorem IsPairOfPantsFrame.not_hasEigenvalue_dysonSeriesLeft
    (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u γ χ ρ)
    (hΦ₀ : ∀ q v, Φ q 0 v = v) (hΦ₁ : ∀ q v, Φ q 1 v = v → v = 0)
    (hSi : ∀ q, q ≠ .inf → ∀ (t : 𝕀) v, ρ q t (dysonSeriesLeft (S q) t v) = Φ q t (ρ q 0 v))
    (hSo : ∀ (t : 𝕀) v w, ρ .inf 1 v = Φ .inf 1 w →
      ρ .inf (unitInterval.symm t) (dysonSeriesLeft (S .inf) t v) =
        Φ .inf (unitInterval.symm t) w) (q : Puncture) :
    ¬ Module.End.HasEigenvalue ((dysonSeriesLeft (S q) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 := by
  rcases eq_or_ne q .inf with rfl | hq
  · exact not_hasEigenvalue_dysonSeriesLeft_of_output (hχ.apply_zero_eq_apply_one _)
      hSo (hΦ₀ _) (hΦ₁ _)
  · exact not_hasEigenvalue_dysonSeriesLeft_of_input (hχ.apply_zero_eq_apply_one _)
      (hSi q hq) (hΦ₁ _)

/-- **A Cauchy–Riemann operator along a pair of pants with nondegenerate ends is Fredholm.** Let `u`
be a map of the pair of pants `S` into a manifold with asymptotic loops `γ_q`, and let `χ` be a
symplectic frame along `u`, modelled on a complex inner product space `F` with the form
`Im ⟪·, ·⟫`, with asymptotic frames `ρ_q`. Let `Φ_q` be families of linear isomorphisms along the
`γ_q` which start at the identity and whose ends `Φ_q(1)` fix no nonzero vector. Let `S_q` be
one-periodic `C³` loops of infinitesimally symplectic maps of `F` whose propagators are carried by
`ρ_q` to `Φ_q` at the inputs, and to the reversal of `Φ_∞` at the output.

Let `C` be an essentially bounded field of operators on the conformal jets `(√w ξ, ∂s ξ, ∂t ξ)` over
`S`, for the cylindrical weight `w`, with principal part `∂s + i ∂t`, which in the positive end
chart of every end `q` approaches the model of `∂s + i (∂t - S_q(t))`. Then its realization
`W^{1,2}_0(S, F) → L²(S, F)` is Fredholm.

The index is computed in
`TauCeti.Floer.IsPairOfPantsFrame.isFredholm_and_index_eq_two_mul_chern_add_grading`, for loops with
caps and a homomorphism on `H₂(M; ℤ)` representing the first Chern class; neither is needed here. -/
theorem IsPairOfPantsFrame.isFredholm_jetOperator
    (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u γ χ ρ)
    (hΦ₀ : ∀ q v, Φ q 0 v = v) (hΦ₁ : ∀ q v, Φ q 1 v = v → v = 0)
    (hSs : ∀ q, ContDiff ℝ 3 (S q)) (hSp : ∀ q, Periodic (S q) 1)
    (hSω : ∀ q t v w, (⟪S q t v, w⟫_ℂ).im + (⟪v, S q t w⟫_ℂ).im = 0)
    (hSi : ∀ q, q ≠ .inf → ∀ (t : 𝕀) v, ρ q t (dysonSeriesLeft (S q) t v) = Φ q t (ρ q 0 v))
    (hSo : ∀ (t : 𝕀) v w, ρ .inf 1 v = Φ .inf 1 w →
      ρ .inf (unitInterval.symm t) (dysonSeriesLeft (S .inf) t v) =
        Φ .inf (unitInterval.symm t) w)
    {C : ℝ × ℝ → F × F × F →L[ℝ] F}
    (hC : MemLp C ∞ (volume.restrict thricePuncturedSphereReal))
    (hprin : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, ∀ b d : F,
      C z (0, b, d) = b + Complex.I • d)
    (hend : ∀ q, ∀ ε > 0, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(C (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
        endModelCoeff q (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (S q) (s, t)‖ < ε) :
    ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) C).comp
      (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm :=
  (isFredholm_jetOperator_comp_subtypeL_and_index_eq_sum_conleyZehnderIndex_sub hC hprin hSs hSp hSω
    (hχ.not_hasEigenvalue_dysonSeriesLeft hΦ₀ hΦ₁ hSi hSo) hend
    (fun q ↦ propagatorPath (hSs q).continuous)
    (fun q ↦ imInnerSymplecticForm_propagatorPath_apply (hSs q).continuous (hSω q))
    fun _ t ↦ propagatorPath_apply _ t).1

end Fredholm

end TauCeti.Floer
