/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.ClassSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.RealAndFinitePoints

/-!
# Class decomposition of integrals over the adelic Bessel quotient

Let `Y` be a grading of a framed hermitian space `V` over a CM field `E`, with adelic Bessel group
`R(𝔸) = V.besselGroup Y ≃ₜ* R_∞ × R_f`, rational points `R(E) = V.besselRationalPoints Y`, and a
unitary level `K ≤ G_f`. Suppose finitely many finite points `h : C → R_f` index the double cosets
of `R(E)` and `J' = R_f ∩ K`, and each class `i : C` carries a measurable cutoff `β i` on `R_∞`
for the stabilizer of `h i · J'` in `R(E)`.

Then `[R] / J'` decomposes into the disjoint union of these class quotients: there is a constant
`vol > 0` (independent of the integrand) such that for every measurable function `F` on
`R(𝔸)` that is left `R(E)`-invariant, right `J'`-invariant, and integrable over `[R]`, each slice
`x ↦ (β i x).toReal • F (x, h i)` is integrable on `R_∞` and
`∫_{[R]} F = vol • ∑ i, ∫_{R_∞} (β i x).toReal • F (x, h i) dν₁`
(`TauCeti.FramedHermitianSpace.exists_integral_cutoffMeasure_besselRationalPoints_eq_sum`).

## Main results

* `TauCeti.FramedHermitianSpace.exists_integral_cutoffMeasure_besselRationalPoints_eq_sum`:
  the class decomposition of integrals over `[R] = R(E) \ R(𝔸)` for right `J'`-invariant functions.

## Attribution

Adapted from `New.Filling.Fits.exists_integral_besselMeasure_eq_sum` in
`src/New/Spanning/Unfolding/SeriesPeriod.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open MeasureTheory Measure NumberField TauCeti adelicUnitaryGroup
open scoped ENNReal

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)
  [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)]
  [MeasurableSpace (V.besselInfinite Y)] [BorelSpace (V.besselInfinite Y)]

/-- **Class decomposition of integrals over `[R] = R(E) \ R(𝔸)`.**
Let `K` be a unitary level of `G_f`, let `J' = R_f ∩ K`, and suppose finitely many finite points
`h : C → R_f` index the double cosets of `R(E)` and `J'`, with cutoffs `β i` on `R_∞` for the
stabilizer of `h i · J'` in `R(E)`. Then there is `vol > 0` such that for every normed space `W`
over `ℝ` with its Borel σ-algebra and every measurable `F : R(𝔸) → W` that is left `R(E)`-invariant,
right `J'`-invariant, and integrable over `[R]`, each slice `x ↦ (β i x).toReal • F (x, h i)` is
integrable on `R_∞` and
`∫_{[R]} F = vol • ∑ i, ∫_{R_∞} (β i x).toReal • F (x, h i) dν₁`. -/
theorem exists_integral_cutoffMeasure_besselRationalPoints_eq_sum {C : Type*} [Fintype C]
    (μ : Measure (V.besselGroup Y)) [μ.IsHaarMeasure]
    (ν₁ : Measure (V.besselInfinite Y)) [ν₁.IsHaarMeasure]
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : IsUnitaryLevel K)
    (h : C → V.besselFinite Y) (β : C → V.besselInfinite Y → ℝ≥0∞)
    (hβ_meas : ∀ i, Measurable (β i))
    (h_cover : ∀ r : V.besselGroup Y, ∃ γ ∈ V.besselRationalPoints Y, ∃ i : C,
      (h i : finiteAdelicUnitaryGroup E ι)⁻¹ * finitePart E s (γ * r) ∈ K)
    (h_disj : ∀ (i j : C) (γ : adelicUnitaryGroup E s), γ ∈ V.besselRationalPoints Y →
      (h i : finiteAdelicUnitaryGroup E ι)⁻¹ * finitePart E s γ *
        (h j : finiteAdelicUnitaryGroup E ι) ∈ K → i = j)
    (hβ_one : ∀ (i : C) (x : V.besselInfinite Y),
      ∑' u : classStabilizer (V.besselProdEquiv Y).toMulEquiv
        ((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y))
        (K.comap (V.besselFinite Y).subtype) (h i),
        β i (((V.besselProdEquiv Y).symm u.val).1 * x) = 1) :
    ∃ vol : ℝ, 0 < vol ∧ ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
      [MeasurableSpace W] [BorelSpace W] {F : V.besselGroup Y → W},
      Measurable F →
      (∀ γ ∈ (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y), ∀ r, F (γ * r) = F r) →
      (∀ (r : V.besselGroup Y) (k : V.besselFinite Y), (k : finiteAdelicUnitaryGroup E ι) ∈ K →
        F (r * V.besselProdEquiv Y (1, k)) = F r) →
      Integrable F (((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure μ) →
        (∀ i : C, Integrable (fun x : V.besselInfinite Y ↦
          (β i x).toReal • F (V.besselProdEquiv Y (x, h i))) ν₁) ∧
        ∫ r, F r ∂((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure μ =
          vol • ∑ i : C, ∫ x : V.besselInfinite Y,
            (β i x).toReal • F (V.besselProdEquiv Y (x, h i)) ∂ν₁ := by
  let Γ := (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)
  have : Countable Γ := Γ.countable_of_discreteTopology
  let J : Subgroup (V.besselFinite Y) := K.comap (V.besselFinite Y).subtype
  have hJo : IsOpen (J : Set (V.besselFinite Y)) := hK.isOpen.preimage continuous_subtypeVal
  have hJc : IsCompact (J : Set (V.besselFinite Y)) :=
    (V.isClosed_besselFinite Y).isClosedEmbedding_subtypeVal.isCompact_preimage hK.isCompact
  have h_cov : ∀ r : V.besselGroup Y, ∃ (γ : Γ) (i : C),
      (h i)⁻¹ * ((V.besselProdEquiv Y).symm (γ * r)).2 ∈ J := by
    intro r
    obtain ⟨γ, hγ, i, hi⟩ := h_cover r
    refine ⟨⟨⟨γ, V.besselRationalPoints_le_besselGroup Y hγ⟩, hγ⟩, i, ?_⟩
    simpa [J, Subgroup.mem_subgroupOf] using hi
  have h_dj : ∀ (i j : C) (γ : Γ),
      (h i)⁻¹ * ((V.besselProdEquiv Y).symm γ).2 * h j ∈ J → i = j := by
    intro i j γ hγ
    exact h_disj i j γ.val.val γ.property (by simpa [J, Subgroup.mem_subgroupOf] using hγ)
  obtain ⟨vol, hvol, h_eq⟩ := exists_integral_cutoffMeasure_eq_sum (V.besselProdEquiv Y) μ ν₁
    (Γ := Γ) hJo hJc h β hβ_meas h_cov h_dj hβ_one
  exact ⟨vol, hvol, fun hF hF_left hF_right hF_int ↦
    h_eq hF (fun γ r ↦ hF_left γ.val γ.property r) hF_right hF_int⟩

end TauCeti.FramedHermitianSpace
