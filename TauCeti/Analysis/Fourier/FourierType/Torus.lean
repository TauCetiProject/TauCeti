/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Fourier.FourierType.Basic
public import TauCeti.Analysis.Fourier.PeriodicSinc
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FourierType.Duality
import TauCeti.Analysis.Fourier.FourierType.SequenceSpace
import TauCeti.Analysis.Fourier.HausdorffYoung.UnitAddTorus
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.LatticeCube
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Fourier type on the torus and on the lattice

Let `X` be a complex Banach space, `d` a finite index type and `1 ≤ p, q ≤ ∞`. On the torus
`𝕋ᵈ = (ℝ / ℤ)ᵈ` with its Haar probability measure, a constant `A` is a *torus bound* for `X` at
`(p, q)` (`TauCeti.TorusBound X d p q A`) if the Fourier coefficients of every `f ∈ Lᵖ(𝕋ᵈ; X)`
satisfy `‖f̂‖_{ℓ^q(ℤᵈ; X)} ≤ A ‖f‖_{Lᵖ(𝕋ᵈ; X)}`. It is a *lattice bound* for `X` at `(p, q)`
(`TauCeti.LatticeBound X d p q A`) if every trigonometric polynomial `P = ∑ₙ eₙ • c n` with
finitely supported coefficients `c : ℤᵈ →₀ X` satisfies `‖P‖_{L^q(𝕋ᵈ; X)} ≤ A ‖c‖_{ℓᵖ(ℤᵈ; X)}`.
For `q = p'` the conjugate exponent, these are the Fourier type bounds of `X` on the compact group
`𝕋ᵈ` and on its dual group `ℤᵈ`. For the scalar field the constant `1` is both a torus and a
lattice bound when `1 ≤ p ≤ 2`, by the Hausdorff–Young inequality on the torus
(`TauCeti.torusBound_complex`, `TauCeti.latticeBound_complex`). Every complex normed space has the
constant `1` as a torus and a lattice bound at `(1, ∞)` (`TauCeti.torusBound_one_top`,
`TauCeti.latticeBound_one_top`).

For `p < ∞` a torus bound for a Banach space can be tested on trigonometric polynomials, because
these are dense in `Lᵖ(𝕋ᵈ; X)`. There it is the inequality
`‖c‖_{ℓ^q(ℤᵈ; X)} ≤ A ‖∑ₙ eₙ • c n‖_{Lᵖ(𝕋ᵈ; X)}`, a lattice bound in the reverse direction
(`TauCeti.torusBound_iff_forall_finsupp`).

This file compares these bounds with the Fourier bounds `TauCeti.FourierBound X (ℝᵈ) p q A` of the
Euclidean Fourier transform.

* `TauCeti.latticeBound_strongDual_iff_torusBound`: for conjugate exponents `p` and `q`, the
  lattice bounds of the dual `X⋆` are exactly the torus bounds of `X`. Pairing the Fourier
  coefficients of `f` with finitely many functionals `c n` is integrating `f` against the
  trigonometric polynomial `∑ₙ e₋ₙ • c n`. The finitely supported sequences norm `ℓ^q(ℤᵈ; X)`, and
  the simple functions norm `L^q(𝕋ᵈ; X⋆)`, so Hölder's inequality on either side gives the bound
  on the other.
* `TauCeti.latticeBound_iff_torusBound_strongDual`: dually, the lattice bounds of `X` are exactly
  the torus bounds of `X⋆`. Here the finitely supported sequences with values in `X` norm
  `ℓ^q(ℤᵈ; X⋆)`, and the simple functions with values in `X⋆` norm `L^q(𝕋ᵈ; X)`.
* `TauCeti.FourierBound.latticeBound`: for conjugate exponents `1 < p < ∞` and `q`, a Fourier bound
  `A` for `X` on `ℝᵈ` gives the lattice bound `C_q^(-d/q) A`, where `C_q > 0` is the infimum over a
  period of the periodized `q`-th powers of `sinc` (`TauCeti.sincLower`). The function equal to
  `c k` on the lattice cube `[0, 1]ᵈ - k` has `Lᵖ` norm `‖c‖_p`
  (`TauCeti.eLpNorm_finsupp_sum_indicator_Ioc`), and the `L^q` norm of its Fourier transform is at
  least `C_q^(d/q) ‖∑ₙ eₙ • c n‖_q`
  (`TauCeti.sincLower_rpow_mul_eLpNorm_le_eLpNorm_fourier_sum_indicator_cube`).
* `TauCeti.FourierBound.torusBound`: under the same hypotheses, `A` gives the torus bound
  `C_q^(-d/q) A`. The Fourier bound passes to the dual `X⋆` (`TauCeti.FourierBound.strongDual`),
  gives a lattice bound for `X⋆`, and hence a torus bound for `X`.
* `TauCeti.TorusBound.fourierBound`: conversely, for conjugate exponents `p < ∞` and `q`, a torus
  bound `A` for `X` is a Fourier bound for `X` on `ℝᵈ`. If `f` vanishes outside the unit cube
  `(0, 1]ᵈ`, the values `𝓕 f (w + n)`, `n ∈ ℤᵈ`, are the Fourier coefficients on the torus of
  `x ↦ 𝐞 ⟪x, -w⟫ • f x` (`TauCeti.UnitAddTorus.mFourierCoeff_comp_toEuclideanSpaceIoc`), so the
  torus bound controls `∑ₙ ‖𝓕 f (w + n)‖ ^ q`. The lattice translates of the unit cube tile `ℝᵈ`,
  so integrating over `w` in the unit cube gives `‖𝓕 f‖_q ≤ A ‖f‖_p`. For conjugate exponents a
  translation and a dilation change both sides of this bound by the same factor, which reaches
  every `f` with bounded support, and truncation together with Fatou's lemma every
  `f ∈ L¹ ∩ Lᵖ`.
* `TauCeti.LatticeBound.fourierBound`: a lattice bound `A` for `X` is a torus bound for `X⋆`, hence
  a Fourier bound for `X⋆`, and hence for `X` (`TauCeti.FourierBound.of_strongDual`).
* `TauCeti.exists_fourierBound_iff_exists_torusBound`,
  `TauCeti.exists_fourierBound_iff_exists_latticeBound`: for conjugate exponents `1 < p < ∞` and
  `q`, a Fourier bound on `ℝᵈ`, a torus bound and a lattice bound exist together.

The resulting comparison of the optimal constants, such as
`F_d(X) ≤ F_{𝕋ᵈ}(X) ≤ C_q^(-d/q) F_d(X)` and `F_{ℤᵈ}(X) = F_{𝕋ᵈ}(X⋆)`, is in
`TauCeti.Analysis.Fourier.FourierType.Norm`.

The same comparison determines the torus and lattice bounds of `ℓʳ`. At `p = 1` every space has
them, so for conjugate exponents `p < ∞` and `q` they transfer the Euclidean characterisation
`TauCeti.FourierBound.exists_fourierBound_lp_iff`.

* `TauCeti.TorusBound.exists_torusBound_lp_iff`, `TauCeti.LatticeBound.exists_latticeBound_lp_iff`:
  if a nonzero `X` has a torus (lattice) bound at conjugate exponents `(p, q)` with `p < ∞` on a
  torus (lattice) of positive dimension and `ι` is countably infinite, then `ℓʳ(ι; X)` has one if
  and only if `p ≤ r ≤ q`.
* `TauCeti.exists_torusBound_lp_complex_iff`, `TauCeti.exists_latticeBound_lp_complex_iff`: for
  `1 ≤ p ≤ 2` with conjugate exponent `q`, the scalar space `ℓʳ(ι)` has a torus (lattice) bound at
  `(p, q)` if and only if `p ≤ r ≤ q`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Section 2.4, on Fourier type and the passage between
  `ℝᵈ`, the torus and the lattice.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set UnitAddTorus
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {d : Type*} [Fintype d] {X : Type*} [NormedAddCommGroup X]

/-! ### Torus and lattice bounds -/

/-- `A` is a *torus bound* for the complex normed space `X` at the exponents `(p, q)` on the torus
`𝕋ᵈ = (ℝ / ℤ)ᵈ` with its Haar probability measure: the Fourier coefficients of every
`f ∈ Lᵖ(𝕋ᵈ; X)` satisfy `‖f̂‖_{ℓ^q(ℤᵈ; X)} ≤ A ‖f‖_{Lᵖ(𝕋ᵈ; X)}`. For `q = p'` the conjugate exponent
this says that the Fourier coefficient map `Lᵖ(𝕋ᵈ; X) → ℓ^{p'}(ℤᵈ; X)` is bounded with norm at
most `A`.

The notion is meant for Banach spaces. For an incomplete `X` the Bochner integral vanishes, so
every Fourier coefficient is `0` and every `A` (even `0`) is a torus bound. As for
`TauCeti.FourierBound`, the predicate itself does not assume `[CompleteSpace X]` because its body
does not use it; the results below that need the Fourier coefficients to be meaningful assume
it. -/
def TorusBound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (d : Type*) [Fintype d]
    (p q : ℝ≥0∞) (A : ℝ≥0) : Prop :=
  ∀ f : UnitAddTorus d → X, MemLp f p →
    eLpNorm (mFourierCoeff f) q Measure.count ≤ A * eLpNorm f p volume

/-- `A` is a *lattice bound* for the complex normed space `X` at the exponents `(p, q)` on the
lattice `ℤᵈ`: every trigonometric polynomial `P = ∑ₙ eₙ • c n` on the torus `𝕋ᵈ` with finitely
supported coefficients `c : ℤᵈ →₀ X` satisfies `‖P‖_{L^q(𝕋ᵈ; X)} ≤ A ‖c‖_{ℓᵖ(ℤᵈ; X)}`. This is
the bound for the Fourier transform `ℓᵖ(ℤᵈ; X) → L^q(𝕋ᵈ; X)` of the lattice, on finitely
supported sequences. -/
def LatticeBound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (d : Type*) [Fintype d]
    (p q : ℝ≥0∞) (A : ℝ≥0) : Prop :=
  ∀ c : (d → ℤ) →₀ X,
    eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun n x ↦ mFourier n t • x) q volume ≤
      A * eLpNorm c p Measure.count

variable [NormedSpace ℂ X] {p q : ℝ≥0∞} {A B : ℝ≥0}

/-- Unfolding `TauCeti.TorusBound`: `A` is a torus bound exactly when `‖f̂‖_q ≤ A ‖f‖_p` for every
`f ∈ Lᵖ(𝕋ᵈ; X)`. -/
theorem torusBound_iff : TorusBound X d p q A ↔ ∀ f : UnitAddTorus d → X, MemLp f p →
    eLpNorm (mFourierCoeff f) q Measure.count ≤ A * eLpNorm f p volume :=
  Iff.rfl

/-- A torus bound bounds the Fourier coefficients: `‖f̂‖_q ≤ A ‖f‖_p` for `f ∈ Lᵖ(𝕋ᵈ; X)`. -/
theorem TorusBound.eLpNorm_mFourierCoeff_le (h : TorusBound X d p q A) {f : UnitAddTorus d → X}
    (hf : MemLp f p) : eLpNorm (mFourierCoeff f) q Measure.count ≤ A * eLpNorm f p volume :=
  h f hf

/-- A larger constant is again a torus bound. -/
theorem TorusBound.mono (h : TorusBound X d p q A) (hAB : A ≤ B) : TorusBound X d p q B :=
  fun f hf ↦ (h f hf).trans (by gcongr)

/-- Unfolding `TauCeti.LatticeBound`: `A` is a lattice bound exactly when `‖∑ₙ eₙ • c n‖_q ≤
A ‖c‖_p` for every finitely supported `c : ℤᵈ →₀ X`. -/
theorem latticeBound_iff : LatticeBound X d p q A ↔ ∀ c : (d → ℤ) →₀ X,
    eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun n x ↦ mFourier n t • x) q volume ≤
      A * eLpNorm c p Measure.count :=
  Iff.rfl

/-- A lattice bound bounds the trigonometric polynomials: `‖∑ₙ eₙ • c n‖_q ≤ A ‖c‖_p`. -/
theorem LatticeBound.eLpNorm_finsupp_sum_mFourier_smul_le (h : LatticeBound X d p q A)
    (c : (d → ℤ) →₀ X) :
    eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun n x ↦ mFourier n t • x) q volume ≤
      A * eLpNorm c p Measure.count :=
  h c

/-- A larger constant is again a lattice bound. -/
theorem LatticeBound.mono (h : LatticeBound X d p q A) (hAB : A ≤ B) : LatticeBound X d p q B :=
  fun c ↦ (h c).trans (by gcongr)

/-- **Lattice bounds pass to subspaces.** A lattice bound for a complex normed space `Y` is a
lattice bound for every complex normed space `X` that embeds into `Y` by a linear isometry
`J : X →ₗᵢ[ℂ] Y`. -/
theorem LatticeBound.of_linearIsometry {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (J : X →ₗᵢ[ℂ] Y) (h : LatticeBound Y d p q A) : LatticeBound X d p q A := by
  intro c
  have hJ (t : UnitAddTorus d) : ((c.mapRange J J.map_zero).sum fun n y ↦ mFourier n t • y) =
      J (c.sum fun n x ↦ mFourier n t • x) := by
    rw [Finsupp.sum_mapRange_index fun _ ↦ smul_zero _]
    simp [Finsupp.sum]
  have hc := h (c.mapRange J J.map_zero)
  have hcJ : ⇑(c.mapRange J J.map_zero) = fun n ↦ J (c n) := funext fun _ ↦ Finsupp.mapRange_apply
  rwa [hcJ, J.eLpNorm_comp, funext hJ, J.eLpNorm_comp] at hc

/-- **Hausdorff–Young on the torus.** For conjugate exponents `1 ≤ p ≤ 2` and `q`, the constant
`1` is a torus bound for the scalar field. -/
theorem torusBound_complex [p.HolderConjugate q] (hp : p ≤ 2) : TorusBound ℂ d p q 1 := by
  refine fun f _ ↦ ?_
  rw [ENNReal.coe_one, one_mul, ← ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)]
  exact UnitAddTorus.eLpNorm_mFourierCoeff_le f (ENNReal.HolderConjugate.one_le p q) hp

/-- **Hausdorff–Young on the lattice.** For conjugate exponents `1 ≤ p ≤ 2` and `q`, the constant
`1` is a lattice bound for the scalar field. -/
theorem latticeBound_complex [p.HolderConjugate q] (hp : p ≤ 2) : LatticeBound ℂ d p q 1 := by
  refine fun c ↦ ?_
  rw [ENNReal.coe_one, one_mul, ← ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)]
  exact UnitAddTorus.eLpNorm_sum_mFourier_smul_le c.support c
    (ENNReal.HolderConjugate.one_le p q) hp

/-- Every complex normed space has the torus bound `1` at `(1, ∞)`: each Fourier coefficient is
bounded by the `L¹` norm, `‖f̂ n‖ ≤ ‖f‖₁`. -/
theorem torusBound_one_top : TorusBound X d 1 ∞ 1 := fun f _ ↦ by
  simpa using UnitAddTorus.eLpNorm_mFourierCoeff_top_le f

/-- Every complex normed space has the lattice bound `1` at `(1, ∞)`: a trigonometric polynomial
is bounded by the `ℓ¹` norm of its coefficients, `‖∑ₙ eₙ • c n‖_∞ ≤ ‖c‖₁`. -/
theorem latticeBound_one_top : LatticeBound X d 1 ∞ 1 := fun c ↦ by
  simpa [Finsupp.sum] using UnitAddTorus.eLpNorm_sum_mFourier_smul_top_le c.support c

/-! ### Testing torus bounds on trigonometric polynomials -/

/-- Every element of the span of the classes `t ↦ eₙ(t) x` in `Lᵖ(𝕋ᵈ; X)` is the class of a
trigonometric polynomial. Mathlib's monomials `mFourierLp` live in `Lᵖ` of the product of the Haar
measures. -/
private theorem exists_ae_eq_finsupp_sum_mFourier_smul_of_mem_span [Fact (1 ≤ p)]
    {g : Lp X p (Measure.pi fun _ : d ↦ AddCircle.haarAddCircle)}
    (hg : g ∈ Submodule.span ℂ {f | ∃ φ ∈ range (mFourierLp p), ∃ x : X,
      (ContinuousLinearMap.toSpanSingleton ℂ x).compLp φ = f}) :
    ∃ c : (d → ℤ) →₀ X, g =ᵐ[Measure.pi fun _ ↦ AddCircle.haarAddCircle]
      fun t ↦ c.sum fun n x ↦ mFourier n t • x := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨_, ⟨n, rfl⟩, x, rfl⟩ := hg
    refine ⟨Finsupp.single n x, ?_⟩
    filter_upwards [ContinuousLinearMap.coeFn_compLp (.toSpanSingleton ℂ x) (mFourierLp p n),
      coeFn_mFourierLp p n] with t h₁ h₂
    rw [h₁, h₂, ContinuousLinearMap.toSpanSingleton_apply]
    exact (Finsupp.sum_single_index (h := fun n x ↦ mFourier n t • x) (smul_zero _)).symm
  | zero =>
    refine ⟨0, ?_⟩
    filter_upwards [Lp.coeFn_zero X p (Measure.pi fun _ : d ↦ AddCircle.haarAddCircle)] with t h
    rw [h, Finsupp.sum_zero_index, Pi.zero_apply]
  | add g₁ g₂ _ _ h₁ h₂ =>
    obtain ⟨c₁, h₁⟩ := h₁
    obtain ⟨c₂, h₂⟩ := h₂
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [Lp.coeFn_add g₁ g₂, h₁, h₂] with t h h₁ h₂
    rw [h, Pi.add_apply, h₁, h₂, Finsupp.sum_add_index' (by simp) (by simp)]
  | smul a g _ h =>
    obtain ⟨c, h⟩ := h
    refine ⟨a • c, ?_⟩
    filter_upwards [Lp.coeFn_smul a g, h] with t h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
    simp only [smul_comm a]

/-- **Torus bounds are tested on trigonometric polynomials.** For `1 ≤ p < ∞`, `A` is a torus bound
for a complex Banach space `X` at `(p, q)` exactly when `‖c‖_{ℓ^q(ℤᵈ; X)} ≤ A ‖∑ₙ eₙ • c n‖_p` for
every finitely supported `c : ℤᵈ →₀ X`. Trigonometric polynomials are dense in `Lᵖ(𝕋ᵈ; X)`, and
the bound passes to the limit by Fatou's lemma on `ℤᵈ`. -/
theorem torusBound_iff_forall_finsupp [CompleteSpace X] [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    TorusBound X d p q A ↔ ∀ c : (d → ℤ) →₀ X, eLpNorm c q Measure.count ≤
      A * eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun n x ↦ mFourier n t • x) p volume := by
  have hcoeff (c : (d → ℤ) →₀ X) :
      mFourierCoeff (fun t ↦ c.sum fun n x ↦ mFourier n t • x) = c := by
    ext m
    simp [Finsupp.sum, eq_comm]
  have hmem (c : (d → ℤ) →₀ X) :
      MemLp (fun t : UnitAddTorus d ↦ c.sum fun n x ↦ mFourier n t • x) p :=
    (by unfold Finsupp.sum; fun_prop : Continuous fun t : UnitAddTorus d ↦
      c.sum fun n x ↦ mFourier n t • x).memLp_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨fun h c ↦ hcoeff c ▸ h.eLpNorm_mFourierCoeff_le (hmem c), fun h f hf ↦ ?_⟩
  -- Approximate `f` in `Lᵖ` by trigonometric polynomials.
  obtain ⟨c, hc⟩ : ∃ c : ℕ → (d → ℤ) →₀ X, Tendsto (fun k ↦
      eLpNorm ((fun t ↦ (c k).sum fun n x ↦ mFourier n t • x) - f) p volume) atTop (𝓝 0) := by
    rw [UnitAddTorus.volume_eq_pi_haarAddCircle] at hf ⊢
    obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.1 <|
      Submodule.dense_iff_topologicalClosure_eq_top.2
        (Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top_of_span_eq_top hp
          (span_mFourierLp_closure_eq_top hp)) (hf.toLp f)
    choose c hc using fun k ↦ exists_ae_eq_finsupp_sum_mFourier_smul_of_mem_span (hg k)
    exact ⟨c, ((Lp.tendsto_Lp_iff_tendsto_eLpNorm g f hf).1 hlim).congr fun k ↦
      eLpNorm_congr_ae ((hc k).sub .rfl)⟩
  -- Their coefficients converge at every frequency, by the `ℓ^∞` bound.
  have hlim (n : d → ℤ) : Tendsto (fun k ↦ c k n) atTop (𝓝 (mFourierCoeff f n)) := by
    refine tendsto_iff_edist_tendsto_0.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hc (fun _ ↦ zero_le) fun k ↦ ?_
    rw [← hcoeff (c k), eDist_eq_eNorm_sub, ← mFourierCoeff_sub ((hmem (c k)).integrable Fact.out)
      (hf.integrable Fact.out)]
    exact (UnitAddTorus.eNorm_mFourierCoeff_le_eLpNorm_one _ n).trans
      (eLpNorm_le_eLpNorm_of_exponent_le Fact.out)
  have hnorm := tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := (0 : UnitAddTorus d → X))
    (by simpa only [eLpNorm_sub_comm] using hc)
  simp only [sub_zero] at hnorm
  calc eLpNorm (mFourierCoeff f) q Measure.count
      ≤ atTop.liminf fun k ↦ eLpNorm (c k) q Measure.count :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ .of_discrete) _ .of_discrete (ae_of_all _ hlim)
    _ ≤ atTop.liminf fun k ↦
          A * eLpNorm (fun t ↦ (c k).sum fun n x ↦ mFourier n t • x) p volume :=
        liminf_le_liminf (.of_forall fun k ↦ h (c k))
    _ = A * eLpNorm f p volume :=
        (ENNReal.Tendsto.const_mul hnorm (.inr ENNReal.coe_ne_top)).liminf_eq

/-! ### From Euclidean space to the lattice -/

/-- **Euclidean Fourier bounds give lattice bounds.** For conjugate exponents `1 < p < ∞` and `q`,
a Fourier bound `A` for the complex Banach space `X` on `ℝᵈ` gives the lattice bound
`C_q^(-d/q) A` on `ℤᵈ`, where `C_q > 0` is the infimum over a period of the periodized `q`-th
powers of `sinc` (`TauCeti.sincLower`). -/
theorem FourierBound.latticeBound [CompleteSpace X] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ∞)
    (h : FourierBound X (EuclideanSpace ℝ d) p q A) :
    LatticeBound X d p q
      (A * (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)).toNNReal) := by
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  have hC : 0 < sincLower q.toReal := sincLower_pos (by
    simpa using ENNReal.toReal_strict_mono hq_top hq)
  refine fun c ↦ ?_
  -- The function `f` equal to `c k` on the cube `[0, 1]ᵈ - k` satisfies
  -- `C_q^(d/q) ‖∑ₙ eₙ • c n‖_q ≤ ‖𝓕 f‖_q ≤ A ‖f‖_p = A ‖c‖_p`.
  have hcube := sincLower_rpow_mul_eLpNorm_le_eLpNorm_fourier_sum_indicator_cube one_pos
    (ENNReal.HolderConjugate.inv_add_inv_eq_one p q) hq hq_top c
  simp only [div_one, Real.one_rpow, one_smul] at hcube
  have hfourier := h.eLpNorm_fourier_le (memLp_one_iff_integrable.1
    (memLp_finsupp_sum_indicator_Icc 1 c)) (memLp_finsupp_sum_indicator_Icc p c)
  rw [eLpNorm_congr_ae (finsupp_sum_indicator_Icc_ae_eq c),
    eLpNorm_finsupp_sum_indicator_Ioc (zero_lt_one.trans hp).ne' hp_top] at hfourier
  -- Divide by `C_q^(d/q)`.
  have hinv : ENNReal.ofReal (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)) *
      ENNReal.ofReal (sincLower q.toReal ^ ((Fintype.card d : ℝ) / q.toReal)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hC, neg_div, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  calc eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun n x ↦ mFourier n t • x) q volume
      = ENNReal.ofReal (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)) *
          (ENNReal.ofReal (sincLower q.toReal ^ ((Fintype.card d : ℝ) / q.toReal)) *
            eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun n x ↦ mFourier n t • x) q volume) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)) *
          (A * eLpNorm c p Measure.count) :=
        mul_le_mul_of_nonneg_left (hcube.trans hfourier) zero_le
    _ = ↑(A * (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)).toNNReal) *
          eLpNorm c p Measure.count := by
        rw [ENNReal.coe_mul, ENNReal.ofReal]
        ring

/-! ### Duality between the torus and the lattice -/

/-- The trigonometric polynomial with the reflected coefficients `n ↦ c (-n)`. -/
private theorem finsupp_sum_mFourier_neg_smul {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (c : (d → ℤ) →₀ E) (t : UnitAddTorus d) :
    (c.sum fun n x ↦ mFourier (-n) t • x) =
      (c.equivMapDomain (Equiv.neg _)).sum fun n x ↦ mFourier n t • x := by
  simp only [Finsupp.sum_equivMapDomain, Equiv.neg_apply]

/-- The common estimate behind the passage from lattice bounds to torus bounds. Let `B` be a
contractive bilinear pairing of `E` with `F`, and `A` a lattice bound for `F` at conjugate
exponents `(p, q)`. Then pairing the Fourier coefficients of `f ∈ Lᵖ(𝕋ᵈ; E)` with an integrable
simple function `g : ℤᵈ → F` gives at most `A ‖f‖_p ‖g‖_p`: the pairing is the integral of
`B (f t)` against a trigonometric polynomial with coefficients `g (-n)`, which Hölder's inequality
and the lattice bound estimate. -/
private theorem enorm_integral_count_apply_mFourierCoeff_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [p.HolderConjugate q] (h : LatticeBound F d p q A) (B : E →L[ℂ] F →L[ℂ] ℂ)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) {f : UnitAddTorus d → E} (hf : MemLp f p)
    (g : SimpleFunc (d → ℤ) F) (hg : Integrable g Measure.count) :
    ‖∫ n, B (mFourierCoeff f n) (g n) ∂Measure.count‖ₑ ≤
      A * eLpNorm f p volume * eLpNorm g p Measure.count := by
  have hfi : Integrable f := hf.integrable (ENNReal.HolderConjugate.one_le p q)
  -- The test function `g` is finitely supported.
  have hfin : (Function.support g).Finite := Measure.count_apply_lt_top.1
    (g.measure_support_lt_top_of_integrable hg)
  set c : (d → ℤ) →₀ F := Finsupp.ofSupportFinite g hfin
  have hgc : ∫ n, B (mFourierCoeff f n) (g n) ∂Measure.count =
      c.sum fun n y ↦ B (mFourierCoeff f n) y := by
    rw [Finsupp.sum, ← Finsupp.ofSupportFinite_coe (hf := hfin)]
    exact integral_count_eq_sum fun n hn ↦ by
      rw [Finsupp.notMem_support_iff.1 hn, map_zero]
  rw [hgc, B.finsupp_sum_apply_mFourierCoeff hfi c]
  simp_rw [finsupp_sum_mFourier_neg_smul]
  calc ‖∫ t, B (f t) ((c.equivMapDomain (Equiv.neg _)).sum fun n y ↦ mFourier n t • y)‖ₑ
      ≤ eLpNorm (fun t ↦ B (f t) ((c.equivMapDomain (Equiv.neg _)).sum
          fun n y ↦ mFourier n t • y)) 1 volume :=
        (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    -- Hölder's inequality for the pairing `B`.
    _ ≤ 1 * eLpNorm f p volume * eLpNorm (fun t ↦ (c.equivMapDomain (Equiv.neg _)).sum
          fun n y ↦ mFourier n t • y) q volume :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun x y ↦ B x y) 1 B.continuous₂
          (ae_of_all _ fun t ↦ by simpa using hB _ _) zero_lt_one
    _ ≤ 1 * eLpNorm f p volume *
          (A * eLpNorm (c.equivMapDomain (Equiv.neg _)) p Measure.count) := by
        gcongr
        exact h _
    _ = A * eLpNorm f p volume * eLpNorm g p Measure.count := by
        rw [eLpNorm_equivMapDomain_count, Finsupp.ofSupportFinite_coe]
        ring

/-- **Lattice bounds give torus bounds for the dual.** For conjugate exponents `p` and `q`, a
lattice bound `A` for a complex normed space `X` at `(p, q)` is a torus bound for its dual `X⋆` at
`(p, q)`. -/
theorem LatticeBound.torusBound_strongDual [p.HolderConjugate q] (h : LatticeBound X d p q A) :
    TorusBound (StrongDual ℂ X) d p q A := by
  intro f hf
  -- Test the Fourier coefficients against the integrable simple functions `g : ℤᵈ → X`.
  refine StronglyMeasurable.of_discrete.aestronglyMeasurable
    |>.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le (p := p) fun g hg ↦ ?_
  simpa using enorm_integral_count_apply_mFourierCoeff_le h (.id ℂ (StrongDual ℂ X))
    (fun φ x ↦ φ.le_opNorm x) hf g hg

variable [CompleteSpace X]

/-- **Lattice bounds for the dual give torus bounds.** For conjugate exponents `p` and `q`, a
lattice bound `A` for the dual `X⋆` of a complex Banach space `X` at `(p, q)` is a torus bound
for `X` at `(p, q)`. -/
theorem TorusBound.of_latticeBound_strongDual [p.HolderConjugate q]
    (h : LatticeBound (StrongDual ℂ X) d p q A) : TorusBound X d p q A := by
  intro f hf
  -- Test the Fourier coefficients against the integrable simple functions `g : ℤᵈ → X⋆`.
  refine StronglyMeasurable.of_discrete.aestronglyMeasurable
    |>.eLpNorm_le_of_forall_enorm_integral_apply_le (Y := (⊤ : Submodule ℂ (StrongDual ℂ X)))
      (fun x r hr ↦ ?_) (q' := p) fun g _ hg ↦ ?_
  · obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector'' ℂ x
    exact ⟨φ, Submodule.mem_top, hφ, by simpa [hφx] using hr⟩
  calc ‖∫ n, g n (mFourierCoeff f n) ∂Measure.count‖ₑ
      = ‖∫ n, ContinuousLinearMap.apply ℂ ℂ (mFourierCoeff f n) (g n) ∂Measure.count‖ₑ := by
        simp only [ContinuousLinearMap.apply_apply]
    _ ≤ A * eLpNorm f p volume * eLpNorm g p Measure.count :=
        enorm_integral_count_apply_mFourierCoeff_le h _
          (fun x φ ↦ by simpa [mul_comm] using φ.le_opNorm x) hf g hg

/-- **Torus bounds give lattice bounds for the dual.** For conjugate exponents `p` and `q`, a torus
bound `A` for a complex Banach space `X` at `(p, q)` is a lattice bound for its dual `X⋆` at
`(p, q)`. -/
theorem TorusBound.latticeBound_strongDual [p.HolderConjugate q] (h : TorusBound X d p q A) :
    LatticeBound (StrongDual ℂ X) d p q A := by
  intro c
  have hcont : Continuous fun t : UnitAddTorus d ↦ c.sum fun n φ ↦ mFourier n t • φ :=
    continuous_finsetSum _ fun n _ ↦ (mFourier n).continuous.smul continuous_const
  -- Test the trigonometric polynomial against the integrable simple functions `g : 𝕋ᵈ → X`.
  refine hcont.aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le
    (p := p) fun g hg ↦ ?_
  have hpair := (ContinuousLinearMap.apply ℂ ℂ).finsupp_sum_apply_mFourierCoeff hg
    (c.equivMapDomain (Equiv.neg _))
  simp only [ContinuousLinearMap.apply_apply, Finsupp.sum_equivMapDomain, Equiv.neg_apply,
    neg_neg] at hpair
  rw [← hpair, Finsupp.sum, ← integral_count_eq_sum fun n hn ↦ by
    rw [Finsupp.notMem_support_iff.1 hn, zero_apply]]
  calc ‖∫ n, c n (mFourierCoeff g (-n)) ∂Measure.count‖ₑ
      ≤ eLpNorm (fun n ↦ c n (mFourierCoeff g (-n))) 1 Measure.count :=
        (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    -- Hölder's inequality on `ℤᵈ` for the pairing of `X⋆` with `X`.
    _ ≤ 1 * eLpNorm c p Measure.count *
          eLpNorm (fun n ↦ mFourierCoeff g (-n)) q Measure.count :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun (φ : StrongDual ℂ X) x ↦ φ x) 1
          isBoundedBilinearMap_apply.continuous
          (ae_of_all _ fun n ↦ by simpa using (c n).le_opNorm (mFourierCoeff g (-n))) zero_lt_one
    _ ≤ 1 * eLpNorm c p Measure.count * (A * eLpNorm g p volume) := by
        rw [eLpNorm_comp_neg_count]
        gcongr
        exact h.eLpNorm_mFourierCoeff_le (g.memLp_of_isFiniteMeasure p volume)
    _ = A * eLpNorm c p Measure.count * eLpNorm g p volume := by ring

/-- **Torus–lattice duality.** For conjugate exponents `p` and `q`, the lattice bounds for the dual
`X⋆` of a complex Banach space `X` at `(p, q)` are exactly its torus bounds at `(p, q)`. -/
theorem latticeBound_strongDual_iff_torusBound [p.HolderConjugate q] :
    LatticeBound (StrongDual ℂ X) d p q A ↔ TorusBound X d p q A :=
  ⟨TorusBound.of_latticeBound_strongDual, TorusBound.latticeBound_strongDual⟩

omit [CompleteSpace X] in
/-- **Torus bounds for the dual give lattice bounds.** For conjugate exponents `p` and `q`, a torus
bound `A` for the dual `X⋆` of a complex normed space `X` at `(p, q)` is a lattice bound for `X` at
`(p, q)`. -/
theorem LatticeBound.of_torusBound_strongDual [p.HolderConjugate q]
    (h : TorusBound (StrongDual ℂ X) d p q A) : LatticeBound X d p q A :=
  -- `A` is a lattice bound for `X⋆⋆`, into which `X` embeds isometrically.
  h.latticeBound_strongDual.of_linearIsometry (NormedSpace.inclusionInDoubleDualLi ℂ)

omit [CompleteSpace X] in
/-- **Lattice–torus duality.** For conjugate exponents `p` and `q`, the lattice bounds of a complex
normed space `X` at `(p, q)` are exactly the torus bounds of its dual `X⋆` at `(p, q)`. -/
theorem latticeBound_iff_torusBound_strongDual [p.HolderConjugate q] :
    LatticeBound X d p q A ↔ TorusBound (StrongDual ℂ X) d p q A :=
  ⟨LatticeBound.torusBound_strongDual, LatticeBound.of_torusBound_strongDual⟩

/-! ### From Euclidean space to the torus -/

/-- **Euclidean Fourier bounds give torus bounds.** For conjugate exponents `1 < p < ∞` and `q`, a
Fourier bound `A` for the complex Banach space `X` on `ℝᵈ` gives the torus bound `C_q^(-d/q) A`
on `𝕋ᵈ`, where `C_q > 0` is the infimum over a period of the periodized `q`-th powers of `sinc`
(`TauCeti.sincLower`). -/
theorem FourierBound.torusBound [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p)
    (hp_top : p ≠ ∞) (h : FourierBound X (EuclideanSpace ℝ d) p q A) :
    TorusBound X d p q
      (A * (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)).toNNReal) :=
  .of_latticeBound_strongDual ((h.strongDual hp_top).latticeBound hp hp_top)

/-! ### From the torus to Euclidean space -/

section TorusToEuclidean

open TauCeti.UnitAddTorus
open scoped RealInnerProductSpace

omit [CompleteSpace X] in
/-- For `f ∈ Lᵖ(ℝᵈ; X)` vanishing outside the unit cube `(0, 1]ᵈ`, a torus bound `A` bounds the
values of `𝓕 f` on every translate `w + ℤᵈ` of the lattice: `‖𝓕 f (w + ·)‖_{ℓ^q(ℤᵈ)} ≤ A ‖f‖_p`. -/
private theorem TorusBound.eLpNorm_fourier_add_latticePoint_le (h : TorusBound X d p q A)
    {f : EuclideanSpace ℝ d → X} (hfp : MemLp f p)
    (hsupp : ∀ v, v ∉ {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1} → f v = 0)
    (w : EuclideanSpace ℝ d) :
    eLpNorm (fun n : d → ℤ ↦ 𝓕 f (w + latticePoint n)) q Measure.count ≤
      A * eLpNorm f p volume := by
  -- These values are the Fourier coefficients of `F = 𝐞 ⟪·, -w⟫ • f`, read on the torus.
  set F : EuclideanSpace ℝ d → X := fun v ↦ 𝐞 ⟪v, -w⟫ • f v
  have hF0 : ∀ v, v ∉ {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1} → F v = 0 :=
    fun v hv ↦ by simp [F, hsupp v hv]
  have hFm : AEStronglyMeasurable F volume := by
    simp only [F, Circle.smul_def]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hfp.aestronglyMeasurable
  have hFf : eLpNorm F p volume = eLpNorm f p volume :=
    eLpNorm_congr_norm_ae hFm hfp.aestronglyMeasurable (ae_of_all _ fun v ↦ by simp [F])
  have hFp : MemLp F p volume := hfp.congr_norm hFm (ae_of_all _ fun v ↦ by simp [F])
  have hcoeff : mFourierCoeff (fun t : UnitAddTorus d ↦ F (toEuclideanSpaceIoc t)) =
      fun n ↦ 𝓕 f (w + latticePoint n) := by
    ext n
    rw [mFourierCoeff_comp_toEuclideanSpaceIoc hF0, fourier_fourierChar_smul, sub_neg_eq_add,
      add_comm]
  have key := h _ ((hFp.restrict _).comp_measurePreserving
    measurePreserving_toEuclideanSpaceIoc_volume)
  rwa [Function.comp_def, eLpNorm_comp_toEuclideanSpaceIoc p hFm hF0, hFf, hcoeff] at key

omit [CompleteSpace X] in
/-- **The torus bound on the unit cube.** For integrable `f ∈ Lᵖ(ℝᵈ; X)` vanishing outside the
unit cube `(0, 1]ᵈ`, a torus bound `A` bounds the Fourier transform: `‖𝓕 f‖_q ≤ A ‖f‖_p`. -/
private theorem TorusBound.eLpNorm_fourier_le_of_forall_notMem_cube (h : TorusBound X d p q A)
    (hq0 : q ≠ 0) {f : EuclideanSpace ℝ d → X} (hf : Integrable f) (hfp : MemLp f p)
    (hsupp : ∀ v, v ∉ {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1} → f v = 0) :
    eLpNorm (𝓕 f) q volume ≤ A * eLpNorm f p volume := by
  have hbound := h.eLpNorm_fourier_add_latticePoint_le hfp hsupp
  have hcont := hf.continuous_fourier
  rcases eq_or_ne q ∞ with rfl | hq
  · -- At `q = ∞`, the value `𝓕 f w` is the term `n = 0` of the lattice bound at `w`.
    rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun w ↦ ?_)
    have hw := hbound w
    rw [eLpNorm_count_top] at hw
    have h0 := (le_iSup (fun n : d → ℤ ↦ ‖𝓕 f (w + latticePoint n)‖ₑ) 0).trans hw
    have hzero : latticePoint (0 : d → ℤ) = 0 := by
      ext i
      simp
    rwa [hzero, add_zero] at h0
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  -- Unfold `ℝᵈ` into the lattice translates of the unit cube, and integrate the bound on the
  -- translates `w + ℤᵈ` over `w` in the unit cube.
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hcont.aestronglyMeasurable,
    lintegral_eq_setLIntegral_tsum_add_latticePoint
      (hcont.aestronglyMeasurable.eNorm.pow_const _)]
  calc (∫⁻ v in {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1},
        ∑' n : d → ℤ, ‖𝓕 f (v + latticePoint n)‖ₑ ^ q.toReal) ^ (1 / q.toReal)
      ≤ (∫⁻ _ in {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1},
          (A * eLpNorm f p volume) ^ q.toReal) ^ (1 / q.toReal) := by
        gcongr with w
        have hw := hbound w
        rw [eLpNorm_count_eq_tsum hq0 hq] at hw
        calc ∑' n : d → ℤ, ‖𝓕 f (w + latticePoint n)‖ₑ ^ q.toReal
            = ((∑' n : d → ℤ, ‖𝓕 f (w + latticePoint n)‖ₑ ^ q.toReal) ^ (1 / q.toReal)) ^
                q.toReal := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'.ne', ENNReal.rpow_one]
          _ ≤ _ := ENNReal.rpow_le_rpow hw hq'.le
    _ = A * eLpNorm f p volume := by
        rw [setLIntegral_const, volume_setOf_forall_mem_Ioc, mul_one, ← ENNReal.rpow_mul,
          mul_one_div_cancel hq'.ne', ENNReal.rpow_one]

omit [CompleteSpace X] in
/-- **The torus bound on bounded supports.** For integrable `f ∈ Lᵖ(ℝᵈ; X)` vanishing outside the
closed ball of radius `R`, a torus bound `A` at conjugate exponents bounds the Fourier transform:
`‖𝓕 f‖_q ≤ A ‖f‖_p`. -/
private theorem TorusBound.eLpNorm_fourier_le_of_forall_lt_norm [p.HolderConjugate q]
    (h : TorusBound X d p q A) {f : EuclideanSpace ℝ d → X} (hf : Integrable f)
    (hfp : MemLp f p) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ v, R < ‖v‖ → f v = 0) :
    eLpNorm (𝓕 f) q volume ≤ A * eLpNorm f p volume := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le q p)).ne'
  -- Translate by `a = (R + 1, …, R + 1)` and dilate by `c = 2 R + 2`: the function
  -- `k y = g (c • y)`, `g x = f (x - a)`, vanishes outside the unit cube.
  set a : EuclideanSpace ℝ d := WithLp.toLp 2 fun _ ↦ R + 1
  set c : ℝ := 2 * R + 2
  have hc : 0 < c := by positivity
  set g : EuclideanSpace ℝ d → X := fun x ↦ f (x - a)
  have hgi : Integrable g := hf.comp_sub_right a
  have hgf : eLpNorm g p volume = eLpNorm f p volume := eLpNorm_comp_sub_right f a
  have hkp : MemLp (fun y ↦ g (c • y)) p volume := by
    have hk := Measure.eLpNorm_comp_inv_smul volume g (inv_ne_zero hc.ne') p
    simp only [inv_inv] at hk
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le p q)).ne'
    exact (memLp_iff_eLpNorm_of_ne_zero hp0).2
      (hk ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hgf ▸ hfp.eLpNorm_lt_top))
  have hk := h.eLpNorm_fourier_le_of_forall_notMem_cube hq0 (hgi.comp_smul hc.ne') hkp
    (forall_notMem_cube_comp_smul_sub hR hsupp)
  -- Undo the dilation, then the translation, which does not change `‖𝓕 g‖`.
  have hg := eLpNorm_fourier_comp_inv_smul_le hc hk
  simp only [smul_inv_smul₀ hc.ne'] at hg
  have hFg : eLpNorm (𝓕 g) q volume = eLpNorm (𝓕 f) q volume := by
    refine eLpNorm_congr_norm_ae hgi.continuous_fourier.aestronglyMeasurable
      hf.continuous_fourier.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    simp only [g, fourier_comp_sub_const, Circle.norm_smul]
  rwa [hFg, hgf] at hg

open Filter Topology Metric in
/-- **Torus bounds give Euclidean Fourier bounds.** For conjugate exponents `p < ∞` and `q`, a
torus bound `A` for the complex Banach space `X` at `(p, q)` is a Fourier bound for `X` on `ℝᵈ` at
`(p, q)`. -/
theorem TorusBound.fourierBound [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (h : TorusBound X d p q A) : FourierBound X (EuclideanSpace ℝ d) p q A := by
  refine fourierBound_of_forall_eLpNorm_fourier_le hp fun f hf hfp ↦ ?_
  -- Truncate `f` to the balls of radius `N`, on which the bound holds.
  set fN : ℕ → EuclideanSpace ℝ d → X :=
    fun N ↦ (closedBall (0 : EuclideanSpace ℝ d) N).indicator f
  have hfN (N : ℕ) : eLpNorm (𝓕 (fN N)) q volume ≤ A * eLpNorm f p volume := by
    have hB : NullMeasurableSet (closedBall (0 : EuclideanSpace ℝ d) N) :=
      measurableSet_closedBall.nullMeasurableSet
    refine (h.eLpNorm_fourier_le_of_forall_lt_norm (hf.indicator measurableSet_closedBall)
      (hfp.indicator hB) N.cast_nonneg fun v hv ↦ ?_).trans ?_
    · exact indicator_of_notMem (by simpa using hv) f
    · gcongr
      exact eLpNorm_indicator_le f hB
  -- The Fourier transforms of the truncations converge pointwise.
  have hlim (ξ : EuclideanSpace ℝ d) : Tendsto (fun N ↦ 𝓕 (fN N) ξ) atTop (𝓝 (𝓕 f ξ)) := by
    have hset (N : ℕ) : 𝓕 (fN N) ξ =
        ∫ v in closedBall (0 : EuclideanSpace ℝ d) N, 𝐞 (-⟪v, ξ⟫) • f v := by
      rw [Real.fourier_eq, ← integral_indicator measurableSet_closedBall]
      congr 1
      ext v
      by_cases hv : v ∈ closedBall (0 : EuclideanSpace ℝ d) N <;> simp [fN, hv]
    simp_rw [hset]
    rw [Real.fourier_eq, ← setIntegral_univ, ← iUnion_closedBall_nat]
    exact tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_closedBall)
      (fun _ _ hNM ↦ closedBall_subset_closedBall (Nat.cast_le.2 hNM))
      (hf.fourierChar_smul (by fun_prop)).integrableOn
  -- Fatou's lemma for the `L^q` seminorm.
  calc eLpNorm (𝓕 f) q volume
      ≤ atTop.liminf fun N ↦ eLpNorm (𝓕 (fN N)) q volume :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm
          (fun N ↦ (hf.indicator measurableSet_closedBall).continuous_fourier.aestronglyMeasurable)
          _ hf.continuous_fourier.aestronglyMeasurable (ae_of_all _ hlim)
    _ ≤ A * eLpNorm f p volume := liminf_le_of_frequently_le' (Frequently.of_forall hfN)

/-- **Lattice bounds give Euclidean Fourier bounds.** For conjugate exponents `p < ∞` and `q`, a
lattice bound `A` for the complex Banach space `X` at `(p, q)` is a Fourier bound for `X` on `ℝᵈ`
at `(p, q)`. -/
theorem LatticeBound.fourierBound [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (h : LatticeBound X d p q A) : FourierBound X (EuclideanSpace ℝ d) p q A :=
  -- `A` is a torus bound for `X⋆`, hence a Fourier bound for `X⋆`, hence for `X`.
  .of_strongDual hp (h.torusBound_strongDual.fourierBound hp)

end TorusToEuclidean

/-! ### Existence of the bounds -/

/-- For conjugate exponents `1 < p < ∞` and `q`, a complex Banach space has a Fourier bound on
`ℝᵈ` at `(p, q)` exactly when it has a torus bound at `(p, q)`. -/
theorem exists_fourierBound_iff_exists_torusBound [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ∞) :
    (∃ A, FourierBound X (EuclideanSpace ℝ d) p q A) ↔ ∃ A, TorusBound X d p q A :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, h.torusBound hp hp_top⟩, fun ⟨_, h⟩ ↦ ⟨_, h.fourierBound hp_top⟩⟩

/-- For conjugate exponents `1 < p < ∞` and `q`, a complex Banach space has a Fourier bound on
`ℝᵈ` at `(p, q)` exactly when it has a lattice bound at `(p, q)`. -/
theorem exists_fourierBound_iff_exists_latticeBound [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ∞) :
    (∃ A, FourierBound X (EuclideanSpace ℝ d) p q A) ↔ ∃ A, LatticeBound X d p q A :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, h.latticeBound hp hp_top⟩, fun ⟨_, h⟩ ↦ ⟨_, h.fourierBound hp_top⟩⟩

/-! ### Torus and lattice bounds of `ℓʳ` -/

section LpSpace

variable [Nonempty d] {ι : Type*} {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **Torus bounds of `ℓʳ(ι; X)`.** Let `X` be a nonzero Banach space with a torus bound at the
conjugate exponents `(p, q)`, `p < ∞`, on a torus `𝕋ᵈ` of positive dimension, and `ι` countably
infinite. Then `ℓʳ(ι; X)` has a torus bound at `(p, q)` if and only if `p ≤ r ≤ q`. -/
theorem TorusBound.exists_torusBound_lp_iff [Nontrivial X] [Countable ι] [Infinite ι]
    [p.HolderConjugate q] (hp : p ≠ ∞) (h : TorusBound X d p q A) :
    (∃ B, TorusBound (_root_.lp (fun _ : ι ↦ X) r) d p q B) ↔ p ≤ r ∧ r ≤ q := by
  rcases (ENNReal.HolderConjugate.one_le p q).eq_or_lt with rfl | hp1
  · -- At `p = 1` the exponent `q` is `∞`, where every space has the torus bound `1`.
    obtain rfl : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).2 rfl
    exact iff_of_true ⟨1, torusBound_one_top⟩ ⟨Fact.out, le_top⟩
  · have : Fact (1 ≤ p) := ⟨hp1.le⟩
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    rw [← exists_fourierBound_iff_exists_torusBound hp1 hp]
    exact (h.fourierBound hp).exists_fourierBound_lp_iff
      (ENNReal.HolderConjugate.inv_add_inv_eq_one p q)

/-- **Lattice bounds of `ℓʳ(ι; X)`.** Let `X` be a nonzero Banach space with a lattice bound at the
conjugate exponents `(p, q)`, `p < ∞`, on a lattice `ℤᵈ` of positive rank, and `ι` countably
infinite. Then `ℓʳ(ι; X)` has a lattice bound at `(p, q)` if and only if `p ≤ r ≤ q`. -/
theorem LatticeBound.exists_latticeBound_lp_iff [Nontrivial X] [Countable ι] [Infinite ι]
    [p.HolderConjugate q] (hp : p ≠ ∞) (h : LatticeBound X d p q A) :
    (∃ B, LatticeBound (_root_.lp (fun _ : ι ↦ X) r) d p q B) ↔ p ≤ r ∧ r ≤ q := by
  rcases (ENNReal.HolderConjugate.one_le p q).eq_or_lt with rfl | hp1
  · -- At `p = 1` the exponent `q` is `∞`, where every space has the lattice bound `1`.
    obtain rfl : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).2 rfl
    exact iff_of_true ⟨1, latticeBound_one_top⟩ ⟨Fact.out, le_top⟩
  · have : Fact (1 ≤ p) := ⟨hp1.le⟩
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    rw [← exists_fourierBound_iff_exists_latticeBound hp1 hp]
    exact (h.fourierBound hp).exists_fourierBound_lp_iff
      (ENNReal.HolderConjugate.inv_add_inv_eq_one p q)

/-- **Torus bounds of scalar `ℓʳ`.** For `1 ≤ p ≤ 2` with conjugate exponent `q`, a torus `𝕋ᵈ` of
positive dimension and a countably infinite `ι`, the space `ℓʳ(ι)` has a torus bound at `(p, q)`
if and only if `p ≤ r ≤ q`. -/
theorem exists_torusBound_lp_complex_iff [Countable ι] [Infinite ι] [p.HolderConjugate q]
    (hp₂ : p ≤ 2) :
    (∃ B, TorusBound (_root_.lp (fun _ : ι ↦ ℂ) r) d p q B) ↔ p ≤ r ∧ r ≤ q :=
  (torusBound_complex hp₂).exists_torusBound_lp_iff (hp₂.trans_lt ENNReal.ofNat_lt_top).ne

/-- **Lattice bounds of scalar `ℓʳ`.** For `1 ≤ p ≤ 2` with conjugate exponent `q`, a lattice
`ℤᵈ` of positive rank and a countably infinite `ι`, the space `ℓʳ(ι)` has a lattice bound at
`(p, q)` if and only if `p ≤ r ≤ q`. -/
theorem exists_latticeBound_lp_complex_iff [Countable ι] [Infinite ι] [p.HolderConjugate q]
    (hp₂ : p ≤ 2) :
    (∃ B, LatticeBound (_root_.lp (fun _ : ι ↦ ℂ) r) d p q B) ↔ p ≤ r ∧ r ≤ q :=
  (latticeBound_complex hp₂).exists_latticeBound_lp_iff (hp₂.trans_lt ENNReal.ofNat_lt_top).ne

end LpSpace

end TauCeti
