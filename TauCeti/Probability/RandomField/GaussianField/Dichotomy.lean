/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomField.GaussianField.Law
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Constructions.Cylinder.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Measure.MutuallySingular
import TauCeti.Probability.Distributions.Gaussian.FeldmanHajek.Basic
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.LpSequence
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The Feldman–Hájek dichotomy on path space

Two Gaussian laws on the path space `D → ℝ`, with the product σ-algebra, are either equivalent or
mutually singular. The index set `D` is arbitrary and carries no topology, the means and
covariances are arbitrary, and the laws may be degenerate.

The proof reduces the statement to the Feldman–Hájek dichotomy for Gaussian measures on a separable
Hilbert space. An event of the path space depends on countably many coordinates, so it is enough to
compare the restrictions of the two laws to the countable subsets of `D`. If `D` is countable, there
are weights `c t > 0` for which `∑ₜ (c t * x t) ^ 2` converges for almost every path `x` under
both laws. The map `x ↦ (c t * x t)ₜ` then sends both laws to Gaussian measures on `ℓ²(D)`, and it
has a measurable left inverse, so equivalence and mutual singularity of the images carry over to
the two laws.

## Main results

* `ProbabilityTheory.IsGaussianProcess.equivalent_or_mutuallySingular`: two measures on `D → ℝ`
  under which the coordinates form a Gaussian process are equivalent or mutually singular.
* `TauCeti.gaussianFieldLaw_equiv_or_mutuallySingular`: the same for the Gaussian field laws with
  given means and covariances.

The statement of `gaussianFieldLaw_equiv_or_mutuallySingular` is adapted from the theorem of the
same name in `MSSS/Geostatistics/Equivalence.lean` of B. Braams, `lean-MSSS`,
<https://github.com/bjbraams/lean-MSSS>, which assumes positive semidefinite covariances.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer Series in
  Statistics, Springer, 1999, §4.2, Theorem 4, p. 117.
* J. Feldman, *Equivalence and perpendicularity of Gaussian processes*, Pacific J. Math. 8 (1958),
  699–708.
* J. Hájek, *On a property of normal distributions of any stochastic process*, Czechoslovak Math.
  J. 8 (1958), 610–618.
-/

public section

open MeasureTheory
open scoped ENNReal lp

namespace ProbabilityTheory

variable {D : Type*} {μ ν : Measure (D → ℝ)}

/-- For countable `D` and two measures on `D → ℝ` with square-integrable coordinates there are
weights `c t > 0` for which `(c t * x t)ₜ` is square-summable for almost every path `x` under both
measures. -/
private theorem exists_pos_ae_memℓp [Countable D]
    (hμ : ∀ t, MemLp (fun x : D → ℝ ↦ x t) 2 μ) (hν : ∀ t, MemLp (fun x : D → ℝ ↦ x t) 2 ν) :
    ∃ c : D → ℝ, (∀ t, 0 < c t) ∧ (∀ᵐ x ∂μ, Memℓp (fun t ↦ c t * x t) 2) ∧
      ∀ᵐ x ∂ν, Memℓp (fun t ↦ c t * x t) 2 := by
  obtain ⟨c, hc, hsum⟩ := TauCeti.exists_pos_forall_summable_mul (X := Unit)
    (F := fun t _ ↦ ∫ x, x t ^ 2 ∂μ + ∫ x, x t ^ 2 ∂ν) fun _ ↦ continuous_const
  have key {ρ : Measure (D → ℝ)} (hρ : ∀ t, MemLp (fun x : D → ℝ ↦ x t) 2 ρ)
      (hle : ∀ t, ∫ x, x t ^ 2 ∂ρ ≤ ∫ x, x t ^ 2 ∂μ + ∫ x, x t ^ 2 ∂ν) :
      ∀ᵐ x ∂ρ, Memℓp (fun t ↦ √(c t) * x t) 2 := by
    have hint (t : D) : Integrable (fun x : D → ℝ ↦ c t * x t ^ 2) ρ :=
      (hρ t).integrable_sq.const_mul _
    filter_upwards [ae_summable_of_summable_integral
      (fun t ↦ .of_forall fun x ↦ mul_nonneg (hc t).le (sq_nonneg (x t))) hint
      (.of_nonneg_of_le (fun t ↦ integral_nonneg fun x ↦ mul_nonneg (hc t).le (sq_nonneg (x t)))
        (fun t ↦ by grw [integral_const_mul, hle t]; exact (hc t).le) (hsum ()))] with x hx
    refine memℓp_gen (hx.congr fun t ↦ ?_)
    simp [mul_pow, Real.sq_sqrt (hc t).le]
  exact ⟨fun t ↦ √(c t), fun t ↦ Real.sqrt_pos.2 (hc t),
    key hμ fun t ↦ le_add_of_nonneg_right (integral_nonneg fun x ↦ sq_nonneg (x t)),
    key hν fun t ↦ le_add_of_nonneg_left (integral_nonneg fun x ↦ sq_nonneg (x t))⟩

/-- The dichotomy for a countable index set. -/
private theorem IsGaussianProcess.equivalent_or_mutuallySingular_of_countable [Countable D]
    (hμ : IsGaussianProcess (fun t (x : D → ℝ) ↦ x t) μ)
    (hν : IsGaussianProcess (fun t (x : D → ℝ) ↦ x t) ν) :
    (μ ≪ ν ∧ ν ≪ μ) ∨ μ ⟂ₘ ν := by
  classical
  let _ : MeasurableSpace ℓ²(D, ℝ) := borel _
  have : BorelSpace ℓ²(D, ℝ) := ⟨rfl⟩
  have := lp.separableSpace (E := fun _ : D ↦ ℝ) (p := 2) ENNReal.ofNat_ne_top
  have := UniformSpace.secondCountable_of_separable ℓ²(D, ℝ)
  obtain ⟨c, hc, hcμ, hcν⟩ := exists_pos_ae_memℓp
    (fun t ↦ (hμ.hasGaussianLaw_eval t).memLp_two) fun t ↦ (hν.hasGaussianLaw_eval t).memLp_two
  -- The weighted embedding `T` of almost every path, and a measurable left inverse `G`.
  let T (x : D → ℝ) : ℓ²(D, ℝ) := if h : Memℓp (fun t ↦ c t * x t) 2 then ⟨_, h⟩ else 0
  let G (y : ℓ²(D, ℝ)) (t : D) : ℝ := (c t)⁻¹ * y t
  have hT {x : D → ℝ} (hx : Memℓp (fun t ↦ c t * x t) 2) (t : D) : T x t = c t * x t := by
    simp [T, hx]
  have hG : Measurable G := .of_eval fun t ↦
    ((lp.lipschitzWith_one_eval 2 t).continuous.measurable).const_mul _
  have key {ρ : Measure (D → ℝ)} (hρ : IsGaussianProcess (fun t (x : D → ℝ) ↦ x t) ρ)
      (hcρ : ∀ᵐ x ∂ρ, Memℓp (fun t ↦ c t * x t) 2) :
      HasGaussianLaw T ρ ∧ (ρ.map T).map G = ρ := by
    have hTρ : HasGaussianLaw T ρ := IsGaussianProcess.hasGaussianLaw_lp ENNReal.ofNat_ne_top <|
      (hρ.smul c).congr fun t ↦ hcρ.mono fun x hx ↦ (hT hx t).symm
    refine ⟨hTρ, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hTρ.aemeasurable]
    refine (Measure.map_congr (hcρ.mono fun x hx ↦ ?_)).trans Measure.map_id
    ext t
    simp [G, hT hx, (hc t).ne']
  obtain ⟨hTμ, hGμ⟩ := key hμ hcμ
  obtain ⟨hTν, hGν⟩ := key hν hcν
  have := hTμ.isGaussian_map
  have := hTν.isGaussian_map
  obtain ⟨h₁, h₂⟩ | h := IsGaussian.equivalent_or_mutuallySingular (μ.map T) (ν.map T)
  · refine .inl ⟨?_, ?_⟩
    · simpa only [hGμ, hGν] using h₁.map hG
    · simpa only [hGμ, hGν] using h₂.map hG
  · exact .inr (h.of_map hTμ.aemeasurable hTν.aemeasurable)

/-- **The Feldman–Hájek dichotomy on path space.** Let `μ` and `ν` be two measures on `D → ℝ` under
which the coordinates form a Gaussian process. Then `μ` and `ν` are either equivalent or mutually
singular. The index set `D` may be uncountable, and the laws may be degenerate. -/
theorem IsGaussianProcess.equivalent_or_mutuallySingular
    (hμ : IsGaussianProcess (fun t (x : D → ℝ) ↦ x t) μ)
    (hν : IsGaussianProcess (fun t (x : D → ℝ) ↦ x t) ν) :
    (μ ≪ ν ∧ ν ≪ μ) ∨ μ ⟂ₘ ν := by
  have hmeas (I : Set D) : Measurable (I.domRestrict : (D → ℝ) → I → ℝ) := by fun_prop
  -- The coordinate process of the restriction of a law to `I`.
  have hmap {ρ : Measure (D → ℝ)} (hρ : IsGaussianProcess (fun t (x : D → ℝ) ↦ x t) ρ)
      (I : Set D) : IsGaussianProcess (fun t (x : I → ℝ) ↦ x t) (ρ.map I.domRestrict) :=
    ((hρ.restrict I).isGaussianFieldLaw_map (hmeas I).aemeasurable).isGaussianProcess
  refine or_iff_not_imp_right.2 fun h ↦ ?_
  have hI (I : Set D) (hI : I.Countable) := by
    have := hI.to_subtype
    exact ((hmap hμ I).equivalent_or_mutuallySingular_of_countable (hmap hν I)).resolve_right
      fun hs ↦ h (hs.of_map (hmeas I).aemeasurable (hmeas I).aemeasurable)
  exact ⟨Measure.absolutelyContinuous_iff_forall_countable_map_domRestrict.2 fun I h ↦ (hI I h).1,
    Measure.absolutelyContinuous_iff_forall_countable_map_domRestrict.2 fun I h ↦ (hI I h).2⟩

end ProbabilityTheory

namespace TauCeti

open ProbabilityTheory

/-- **The Feldman–Hájek dichotomy for Gaussian field laws.** For any index set `D`, any means
`m₀`, `m₁` and any covariances `K₀`, `K₁`, the Gaussian field laws with these parameters are either
equivalent or mutually singular. A kernel that is not positive semidefinite is allowed: the law is
then the Dirac mass at the mean. -/
theorem gaussianFieldLaw_equiv_or_mutuallySingular {D : Type*} (m₀ m₁ : D → ℝ)
    (K₀ K₁ : D → D → ℝ) :
    (gaussianFieldLaw m₀ K₀ ≪ gaussianFieldLaw m₁ K₁ ∧
        gaussianFieldLaw m₁ K₁ ≪ gaussianFieldLaw m₀ K₀) ∨
      gaussianFieldLaw m₀ K₀ ⟂ₘ gaussianFieldLaw m₁ K₁ := by
  obtain ⟨_, -, h₀⟩ := exists_isGaussianFieldLaw_gaussianFieldLaw m₀ K₀
  obtain ⟨_, -, h₁⟩ := exists_isGaussianFieldLaw_gaussianFieldLaw m₁ K₁
  exact h₀.isGaussianProcess.equivalent_or_mutuallySingular h₁.isGaussianProcess

end TauCeti
