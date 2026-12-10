/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Basic
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
import TauCeti.Analysis.Fourier.FourierType.SequenceSpace
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.DisjointIndicator
import TauCeti.MeasureTheory.Function.Lp.Linfty.DisjointIndicator
import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Lebesgue

/-!
# Fourier type of Lebesgue spaces

For conjugate exponents `p, q` and `p ≤ r ≤ q`, the scalar Lebesgue space `Lʳ(μ)` has Fourier
bound `1` at `(p, q)` on every finite-dimensional real inner product space. The measure `μ` is
arbitrary. At `p = 1`, the bound holds for every Banach fibre, including `r = ∞`.

For `p > 1`, apply `ContinuousLinearMap.hasTensorExtension_Lp` to the scalar Fourier operator.
The two mixed-norm interchanges in that construction preserve its norm bound. The elementary
tensor formula identifies the resulting operator with the Bochner Fourier integral on
`L¹ ∩ Lᵖ`, by `TauCeti.fourierBound_iff_hasTensorExtension`.

Conversely, let `V` be nonzero, let `1 ≤ r < ∞` and `p < ∞`, and let `Lʳ(μ)` be
infinite-dimensional. Then `Lʳ(μ)` contains an isometric copy of the sequence space `ℓʳ`, spanned
by normalized indicators of pairwise disjoint sets
(`TauCeti.exists_linearIsometry_lp_Lp_of_not_finiteDimensional`). For `p < ∞`, Fourier bounds pass
to subspaces (`TauCeti.FourierBound.of_linearIsometry`), and `ℓʳ` has no Fourier bound
at `(p, q)` when `r < p` or `q < r` (`TauCeti.not_fourierBound_lp_of_lt`,
`TauCeti.not_fourierBound_lp_of_gt`), so `Lʳ(μ)` has none either
(`TauCeti.not_fourierBound_Lp_of_lt`, `TauCeti.not_fourierBound_Lp_of_gt`).
Both obstructions hold for `Lʳ(μ; X)` with any nonzero complex Banach space `X`, which contains
`ℓʳ(X)` along the same indicators.
For conjugate exponents, an infinite-dimensional `Lʳ(μ)` with `r < ∞` therefore has a Fourier bound
at `(p, q)` exactly when `p ≤ r ≤ q` (`TauCeti.exists_fourierBound_Lp_iff`); there a Fourier bound
forces `p ≤ 2` (`TauCeti.FourierBound.le_two`), so `p < ∞` is automatic. For `1 ≤ p ≤ 2` this
says that it has Fourier type `p` exactly when `p ≤ min(r, r')`, as `ℓʳ` does. The dimension
hypothesis cannot be dropped: for a Dirac measure `μ`, `Lʳ(μ)` is isometric to `ℂ`, which has
Fourier bound `1` at all conjugate exponents with `p ≤ 2` (`TauCeti.fourierBound_complex`).

At `r = ∞` an infinite-dimensional space has Fourier type `1` only. If the scalar space `L∞(μ)` is
infinite-dimensional, it contains disjoint indicators of sets of positive measure, so `L∞(μ; X)`
contains an isometric copy of `ℓ∞(ℕ; X)`
(`TauCeti.exists_linearIsometry_lp_top_Lp_top_of_not_finiteDimensional`). For `q < ∞` that
sequence space has no Fourier bound at `(p, q)` on a nonzero space `V`
(`TauCeti.not_fourierBound_lp_of_gt`), and Fourier bounds pass to subspaces
(`TauCeti.FourierBound.of_linearIsometry`). The same holds for the endpoint
`TauCeti.linftySigma` of classes with σ-finite support, whose disjoint sets can be chosen inside a
single σ-finite support. For conjugate exponents, an infinite-dimensional scalar `L∞` therefore has
a Fourier bound at `(p, q)` exactly when `q = ∞`, that is, `p = 1`
(`TauCeti.exists_fourierBound_Lp_top_iff`, `TauCeti.exists_fourierBound_linftySigma_iff`). The
same Dirac example shows that the dimension hypothesis is needed here too.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.4 (Fourier type of Lebesgue spaces).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {V α : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace α]
  {μ : Measure α} {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- **Fourier type of `Lʳ`.** For conjugate exponents `p, q` and `p ≤ r ≤ q`, the scalar
Lebesgue space `Lʳ(μ)` has Fourier bound `1` at `(p, q)`, for any measure `μ`. In particular
`‖𝓕 f‖_{L^q(V; Lʳ(μ))} ≤ ‖f‖_{Lᵖ(V; Lʳ(μ))}` on `L¹ ∩ Lᵖ`. -/
theorem fourierBound_Lp (hpr : p ≤ r) (hrq : r ≤ q) (hpq : p⁻¹ + q⁻¹ = 1) :
    FourierBound (Lp ℂ r μ) V p q 1 := by
  have : p.HolderConjugate q := ENNReal.holderTriple_iff p q 1 |>.2 (by rwa [inv_one])
  by_cases hp : p = 1
  · have hq : q = ∞ := by simpa [hp] using hpq
    subst p q
    exact fourierBound_one_top
  have hp₂ : p ≤ 2 := by
    by_contra h
    exact h ((hpr.trans hrq).trans (ENNReal.HolderConjugate.le_two (le_of_not_ge h)))
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp
  obtain ⟨T, hT, hTF⟩ := fourierBound_iff.1 (fourierBound_complex (V := V) hp₂ hpq)
  exact (fourierBound_iff_hasTensorExtension hp_top hTF).2
    ⟨T.hasTensorExtension_Lp μ hpr hrq hq_top,
      (T.norm_tensorExtension_Lp_le hpr hrq hq_top).trans hT⟩

section Lr

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]

/-- **`Lʳ` has no Fourier bound at `(p, q)` for `r < p`.** For `p < ∞`, a nonzero space `V` and a
nonzero complex Banach space `X`, if the scalar Lebesgue space `Lʳ(μ)` is infinite-dimensional and
`r < p`, then `Lʳ(μ; X)` has no Fourier bound at `(p, q)`. -/
theorem not_fourierBound_Lp_of_lt [Nontrivial V] (hdim : ¬ FiniteDimensional ℂ (Lp ℂ r μ))
    (hp : p ≠ ∞) (hrp : r < p) {A : ℝ≥0} : ¬ FourierBound (Lp X r μ) V p q A := fun h ↦ by
  obtain ⟨J⟩ := exists_linearIsometry_lp_Lp_of_not_finiteDimensional (E := X) (ι := ℕ)
    hrp.ne_top hdim
  exact not_fourierBound_lp_of_lt hrp (h.of_linearIsometry J hp)

/-- **`Lʳ` has no Fourier bound at `(p, q)` for `q < r`.** For `p < ∞`, `r < ∞`, a nonzero space
`V` and a nonzero complex Banach space `X`, if the scalar Lebesgue space `Lʳ(μ)` is
infinite-dimensional and `q < r`, then `Lʳ(μ; X)` has no Fourier bound at `(p, q)`. -/
theorem not_fourierBound_Lp_of_gt [Nontrivial V] (hdim : ¬ FiniteDimensional ℂ (Lp ℂ r μ))
    (hp : p ≠ ∞) (hr : r ≠ ∞) (hqr : q < r) {A : ℝ≥0} :
    ¬ FourierBound (Lp X r μ) V p q A := fun h ↦ by
  obtain ⟨J⟩ := exists_linearIsometry_lp_Lp_of_not_finiteDimensional (E := X) (ι := ℕ) hr hdim
  exact not_fourierBound_lp_of_gt hqr (h.of_linearIsometry J hp)

/-- **Fourier type of an infinite-dimensional `Lʳ`.** For conjugate exponents `p, q`, `r < ∞` and
a nonzero space `V`, an infinite-dimensional scalar Lebesgue space `Lʳ(μ)` has a Fourier bound at
`(p, q)` if and only if `p ≤ r ≤ q`. -/
theorem exists_fourierBound_Lp_iff [Nontrivial V] (hr : r ≠ ∞) (hpq : p⁻¹ + q⁻¹ = 1)
    (hdim : ¬ FiniteDimensional ℂ (Lp ℂ r μ)) :
    (∃ A, FourierBound (Lp ℂ r μ) V p q A) ↔ p ≤ r ∧ r ≤ q := by
  refine ⟨fun ⟨A, h⟩ ↦ ?_, fun ⟨hpr, hrq⟩ ↦ ⟨1, fourierBound_Lp hpr hrq hpq⟩⟩
  have : Nontrivial (Lp ℂ r μ) := not_subsingleton_iff_nontrivial.1 fun _ ↦ hdim inferInstance
  have hp : p ≠ ∞ := ((h.le_two hpq).trans_lt ENNReal.ofNat_lt_top).ne
  exact ⟨not_lt.1 fun hrp ↦ not_fourierBound_Lp_of_lt hdim hp hrp h,
    not_lt.1 fun hqr ↦ not_fourierBound_Lp_of_gt hdim hp hr hqr h⟩

end Lr

section Linfty

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {A : ℝ≥0}

/-- **An infinite-dimensional `L∞` has no Fourier bound for `q < ∞`.** If the scalar space `L∞(μ)`
is infinite-dimensional, then for `p, q < ∞`, a nonzero complex Banach space `X` and a nonzero
space `V`, the Bochner space `L∞(μ; X)` has no Fourier bound at `(p, q)`. -/
theorem not_fourierBound_Lp_top [Nontrivial X] [Nontrivial V] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (h : ¬ FiniteDimensional ℂ (Lp ℂ ∞ μ)) : ¬ FourierBound (Lp X ∞ μ) V p q A := fun hA ↦
  let ⟨J⟩ := exists_linearIsometry_lp_top_Lp_top_of_not_finiteDimensional (ι := ℕ) (E := X) h
  not_fourierBound_lp_of_gt (ι := ℕ) hq.lt_top (hA.of_linearIsometry J hp)

/-- **An infinite-dimensional `L∞` with σ-finite support has no Fourier bound for `q < ∞`.** If
the scalar space `TauCeti.linftySigma ℂ ℂ μ` is infinite-dimensional, then for `p, q < ∞`, a
nonzero complex Banach space `X` and a nonzero space `V`, the space `TauCeti.linftySigma ℂ X μ`
has no Fourier bound at `(p, q)`. -/
theorem not_fourierBound_linftySigma [Nontrivial X] [Nontrivial V] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (h : ¬ FiniteDimensional ℂ (linftySigma ℂ ℂ μ)) :
    ¬ FourierBound (linftySigma ℂ X μ) V p q A := fun hA ↦
  let ⟨J⟩ := exists_linearIsometry_lp_top_linftySigma_of_not_finiteDimensional (ι := ℕ) (E := X) h
  not_fourierBound_lp_of_gt (ι := ℕ) hq.lt_top (hA.of_linearIsometry J hp)

/-- **Fourier type of an infinite-dimensional `L∞`.** For conjugate exponents `p, q` and a nonzero
space `V`, an infinite-dimensional scalar space `L∞(μ)` has a Fourier bound at `(p, q)` if and
only if `q = ∞`, that is, `p = 1`. -/
theorem exists_fourierBound_Lp_top_iff [Nontrivial V] (hpq : p⁻¹ + q⁻¹ = 1)
    (h : ¬ FiniteDimensional ℂ (Lp ℂ ∞ μ)) :
    (∃ A, FourierBound (Lp ℂ ∞ μ) V p q A) ↔ q = ∞ :=
  have : Nontrivial (Lp ℂ ∞ μ) := not_subsingleton_iff_nontrivial.1 fun _ ↦ h inferInstance
  exists_fourierBound_iff_eq_top_of_forall_not_fourierBound hpq fun _ hp hq ↦
    not_fourierBound_Lp_top hp hq h

/-- **Fourier type of an infinite-dimensional `L∞` with σ-finite support.** For conjugate
exponents `p, q` and a nonzero space `V`, if the scalar space `TauCeti.linftySigma ℂ ℂ μ` is
infinite-dimensional, it has a Fourier bound at `(p, q)` if and only if `q = ∞`, that is,
`p = 1`. -/
theorem exists_fourierBound_linftySigma_iff [Nontrivial V] (hpq : p⁻¹ + q⁻¹ = 1)
    (h : ¬ FiniteDimensional ℂ (linftySigma ℂ ℂ μ)) :
    (∃ A, FourierBound (linftySigma ℂ ℂ μ) V p q A) ↔ q = ∞ :=
  have : Nontrivial (linftySigma ℂ ℂ μ) :=
    not_subsingleton_iff_nontrivial.1 fun _ ↦ h inferInstance
  exists_fourierBound_iff_eq_top_of_forall_not_fourierBound hpq fun _ hp hq ↦
    not_fourierBound_linftySigma hp hq h

end Linfty

end TauCeti
