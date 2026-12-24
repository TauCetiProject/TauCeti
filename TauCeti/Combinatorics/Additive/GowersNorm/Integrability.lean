/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Combinatorics.Additive.GowersNorm.DiscreteCube
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Integrability of products over the discrete cube

Gowers norms, box norms and directional box norms of dimension `k` are integrals of products
`∏ ω, conjPow ω (F ω (v ω x))` over the `2 ^ k` vertices `ω` of the cube `ι → Bool`, where
`k = |ι|` and each `v ω` is a measure-preserving map. This file shows that such a product is
integrable as soon as every `F ω` lies in `L^(2 ^ k)`, with

`∫ ‖∏ ω, conjPow ω (F ω (v ω x))‖ ≤ ∏ ω, ‖F ω‖_{L^(2 ^ k)}`.

This is the generalized Hölder inequality with `2 ^ k` exponents all equal to `2 ^ k`
(`TauCeti.integral_prod_norm_le_prod_eLpNorm`), after the measure-preserving changes of variables
`F ω ↦ F ω ∘ v ω`, which do not change `Lᵖ` norms; the conjugations `conjPow ω` do not change
norms either. Nothing is assumed about the maps `v ω` jointly: they need not be independent or
injective.

The results are then specialized to the three shapes of cube that the norms use:

* the cube `x + ω · h` of a Gowers norm, and more generally `x + g ω z` for measurable maps
  `g ω` and a point `(x, z)` drawn from `μ ⊗ P`, where `μ` is a right-invariant measure on an
  additive monoid and `P` is a probability measure; this covers the cubes
  `x + ∑ i, select ω y⁰ y¹ i` of directional box norms as well;
* the box vertices `select ω x⁰ x¹` of a box norm, for two independent samples `x⁰`, `x¹` of a
  finite product of probability measures.

Along the way, `TauCeti.DiscreteCube.shift ω` is measurable, the map
`(x⁰, x¹) ↦ select ω x⁰ x¹` is measurable and measure-preserving (for σ-finite factors,
quasi-measure-preserving), and the directional cube point `(y⁰, y¹) ↦ ∑ i, select ω y⁰ y¹ i` is
measurable.

The dimension enters the statements through a hypothesis `Fintype.card ι = k`, so that for the
cube `Fin k → Bool` the exponent is literally `2 ^ k` (take `Fintype.card_fin k`).

## Main results

* `TauCeti.DiscreteCube.integrable_prod_conjPow_comp`,
  `TauCeti.DiscreteCube.integral_norm_prod_conjPow_comp_le`: the general statement.
* `TauCeti.DiscreteCube.integrable_prod_conjPow_add_comp`,
  `TauCeti.DiscreteCube.integral_norm_prod_conjPow_add_comp_le`: cubes `x + g ω z`.
* `TauCeti.DiscreteCube.integrable_prod_conjPow_add_shift`,
  `TauCeti.DiscreteCube.integral_norm_prod_conjPow_add_shift_le`: Gowers cubes `x + ω · h`.
* `TauCeti.DiscreteCube.integrable_prod_conjPow_add_sum_select`,
  `TauCeti.DiscreteCube.integral_norm_prod_conjPow_add_sum_select_le`: directional cubes
  `x + ∑ i, select ω y⁰ y¹ i`.
* `TauCeti.DiscreteCube.integrable_prod_conjPow_select`,
  `TauCeti.DiscreteCube.integral_norm_prod_conjPow_select_le`: box vertices `select ω x⁰ x¹`.

## References

* B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B.
* N. Kravitz, B. Kuca and J. Leng, *Quantitative concatenation for polynomial box norms*, §3.3.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti.DiscreteCube

variable {ι : Type*} [Fintype ι]

/-! ### Measurability of the cube maps -/

/-- The shift `h ↦ ω · h` is measurable. -/
@[fun_prop]
theorem measurable_shift {G : Type*} [AddCommMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (ω : ι → Bool) : Measurable (shift ω : (ι → G) → G) := by
  simp_rw [funext (shift_apply ω)]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  cases ω i <;> simp [measurable_pi_apply]

section Select

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

omit [Fintype ι] in
/-- The box vertex `(x⁰, x¹) ↦ select ω x⁰ x¹` is measurable. -/
@[fun_prop]
theorem measurable_select (ω : ι → Bool) :
    Measurable fun x : (∀ i, X i) × (∀ i, X i) ↦ select ω x.1 x.2 := by
  simp_rw [select_eq_piecewise]
  exact measurable_piecewise_snd_fst

/-- **The box vertices have the product distribution.** If `x⁰` and `x¹` are independent samples
of a finite product of probability measures, so is the vertex `select ω x⁰ x¹` of the box they
span. -/
theorem measurePreserving_select (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (ω : ι → Bool) :
    MeasurePreserving (fun x : (∀ i, X i) × (∀ i, X i) ↦ select ω x.1 x.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  simp_rw [select_eq_piecewise]
  exact measurePreserving_piecewise μ {i | ω i = true}

/-- For σ-finite factors, the box vertex `(x⁰, x¹) ↦ select ω x⁰ x¹` pulls null sets of the product
measure back to null sets. For probability measures it is measure-preserving, by
`TauCeti.DiscreteCube.measurePreserving_select`. -/
theorem quasiMeasurePreserving_select (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (ω : ι → Bool) :
    QuasiMeasurePreserving (fun x : (∀ i, X i) × (∀ i, X i) ↦ select ω x.1 x.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  rcases eq_zero_or_neZero (Measure.pi μ) with h | h
  · rw [h]
    exact ⟨(measurable_select ω).aemeasurable, by simp⟩
  have hne (i : ι) : NeZero (μ i) := ⟨fun hi ↦ NeZero.ne (Measure.pi μ) <|
    Measure.measure_univ_eq_zero.1 <| by
      rw [Measure.pi_univ, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]⟩
  -- Replace each factor by an equivalent probability measure.
  have h₁ : Measure.pi μ ≪ Measure.pi fun i ↦ (μ i).toFinite :=
    .pi fun i ↦ absolutelyContinuous_toFinite (μ i)
  have h₂ : Measure.pi (fun i ↦ (μ i).toFinite) ≪ Measure.pi μ :=
    .pi fun i ↦ toFinite_absolutelyContinuous (μ i)
  exact (measurePreserving_select (fun i ↦ (μ i).toFinite) ω).quasiMeasurePreserving.mono
    (h₁.prod h₁) h₂

end Select

/-- The directional cube point `(y⁰, y¹) ↦ ∑ i, select ω y⁰ y¹ i` is measurable. -/
@[fun_prop]
theorem measurable_sum_select {G : Type*} [AddCommMonoid G] [MeasurableSpace G]
    [MeasurableAdd₂ G] (ω : ι → Bool) :
    Measurable fun y : (ι → G) × (ι → G) ↦ ∑ i, select ω y.1 y.2 i := by
  fun_prop

/-! ### Products over the cube of functions composed with measure-preserving maps -/

/-- The `2 ^ k` reciprocal exponents `(2 ^ k)⁻¹`, one for each vertex of the cube of dimension
`k = |ι|`, sum to `1`. -/
private theorem sum_inv_two_pow_card [DecidableEq ι] {k : ℕ} (hk : Fintype.card ι = k) :
    ∑ _ω : ι → Bool, ((2 : ℝ≥0∞) ^ k)⁻¹ = 1 := by
  simp [hk, ENNReal.mul_inv_cancel]

variable [DecidableEq ι] {k : ℕ} {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {P : Measure Ω} {Q : Measure Y}

/-- **Integrability of products over the cube.** If every `v ω : Ω → Y` carries `P` to `Q` and
every `F ω` lies in `L^(2 ^ k)(Q)`, then `x ↦ ∏ ω, conjPow ω (F ω (v ω x))` is
`P`-integrable. -/
theorem integrable_prod_conjPow_comp (hk : Fintype.card ι = k) {v : (ι → Bool) → Ω → Y}
    (hv : ∀ ω, MeasurePreserving (v ω) P Q) {F : (ι → Bool) → Y → ℂ}
    (hF : ∀ ω, MemLp (F ω) (2 ^ k) Q) :
    Integrable (fun x ↦ ∏ ω, conjPow ω (F ω (v ω x))) P := by
  refine integrable_fun_prod_of_memLp (fun ω _ ↦ ?_) (sum_inv_two_pow_card hk)
  have h := (hF ω).comp_measurePreserving (hv ω)
  exact h.congr_norm ((continuous_conjPow ω).comp_aestronglyMeasurable h.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ (norm_conjPow ω _).symm)

/-- **Hölder's inequality for products over the cube.** If every `v ω : Ω → Y` carries `P` to
`Q` and every `F ω` lies in `L^(2 ^ k)(Q)`, then the integral of the norm of
`x ↦ ∏ ω, conjPow ω (F ω (v ω x))` is at most `∏ ω, ‖F ω‖_{L^(2 ^ k)(Q)}`. -/
theorem integral_norm_prod_conjPow_comp_le (hk : Fintype.card ι = k) {v : (ι → Bool) → Ω → Y}
    (hv : ∀ ω, MeasurePreserving (v ω) P Q) {F : (ι → Bool) → Y → ℂ}
    (hF : ∀ ω, MemLp (F ω) (2 ^ k) Q) :
    ∫ x, ‖∏ ω, conjPow ω (F ω (v ω x))‖ ∂P ≤
      ∏ ω, (eLpNorm (F ω) (2 ^ k) Q).toReal := by
  simp_rw [norm_prod, norm_conjPow]
  refine (integral_prod_norm_le_prod_eLpNorm (f := fun ω x ↦ F ω (v ω x))
    (fun ω _ ↦ (hF ω).comp_measurePreserving (hv ω)) (sum_inv_two_pow_card hk)).trans_eq ?_
  exact Finset.prod_congr rfl fun ω _ ↦ by
    rw [← Function.comp_def, eLpNorm_comp_measurePreserving (hF ω).aestronglyMeasurable (hv ω)]

/-! ### The cubes of Gowers norms and directional box norms -/

section AddComp

variable {G : Type*} [AddMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G] {μ : Measure G}
  [SFinite μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure P] {g : (ι → Bool) → Ω → G}

/-- For a right-invariant measure `μ`, a probability measure `P` and measurable maps
`g ω : Ω → G`, the product `∏ ω, conjPow ω (f ω (x + g ω z))` is integrable against `μ ⊗ P`
when every `f ω` lies in `L^(2 ^ k)(μ)`. -/
theorem integrable_prod_conjPow_add_comp (hk : Fintype.card ι = k)
    (hg : ∀ ω, Measurable (g ω)) {f : (ι → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    Integrable (fun z : G × Ω ↦ ∏ ω, conjPow ω (f ω (z.1 + g ω z.2))) (μ.prod P) :=
  integrable_prod_conjPow_comp hk (fun ω ↦ measurePreserving_add_comp μ P (hg ω)) hf

/-- For a right-invariant measure `μ`, a probability measure `P` and measurable maps
`g ω : Ω → G`, the integral against `μ ⊗ P` of the norm of
`∏ ω, conjPow ω (f ω (x + g ω z))` is at most `∏ ω, ‖f ω‖_{L^(2 ^ k)(μ)}`. -/
theorem integral_norm_prod_conjPow_add_comp_le (hk : Fintype.card ι = k)
    (hg : ∀ ω, Measurable (g ω))
    {f : (ι → Bool) → G → ℂ} (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    ∫ z : G × Ω, ‖∏ ω, conjPow ω (f ω (z.1 + g ω z.2))‖ ∂(μ.prod P) ≤
      ∏ ω, (eLpNorm (f ω) (2 ^ k) μ).toReal :=
  integral_norm_prod_conjPow_comp_le hk (fun ω ↦ measurePreserving_add_comp μ P (hg ω)) hf

end AddComp

section Shift

variable {G : Type*} [AddCommMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G] {μ : Measure G}
  [SFinite μ] [μ.IsAddRightInvariant] {P : Measure (ι → G)} [IsProbabilityMeasure P]

/-- **Integrability for the Gowers cube.** For a right-invariant measure `μ` and a probability
measure `P` on `ι → G`, such as `Measure.pi fun _ ↦ μ` for a probability measure `μ`, the product
`∏ ω, conjPow ω (f ω (x + ω · h))` is integrable against `μ ⊗ P` when every `f ω` lies in
`L^(2 ^ k)(μ)`. -/
theorem integrable_prod_conjPow_add_shift (hk : Fintype.card ι = k) {f : (ι → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    Integrable (fun z : G × (ι → G) ↦ ∏ ω, conjPow ω (f ω (z.1 + shift ω z.2))) (μ.prod P) :=
  integrable_prod_conjPow_add_comp hk (fun ω ↦ measurable_shift ω) hf

/-- **Hölder's inequality for the Gowers cube.** For a right-invariant measure `μ` and a
probability measure `P` on `ι → G`, the integral against `μ ⊗ P` of the norm of
`∏ ω, conjPow ω (f ω (x + ω · h))` is at most `∏ ω, ‖f ω‖_{L^(2 ^ k)(μ)}`. -/
theorem integral_norm_prod_conjPow_add_shift_le (hk : Fintype.card ι = k) {f : (ι → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    ∫ z : G × (ι → G), ‖∏ ω, conjPow ω (f ω (z.1 + shift ω z.2))‖ ∂(μ.prod P) ≤
      ∏ ω, (eLpNorm (f ω) (2 ^ k) μ).toReal :=
  integral_norm_prod_conjPow_add_comp_le hk (fun ω ↦ measurable_shift ω) hf

end Shift

section SumSelect

variable {G : Type*} [AddCommMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G] {μ : Measure G}
  [SFinite μ] [μ.IsAddRightInvariant] {P : Measure ((ι → G) × (ι → G))} [IsProbabilityMeasure P]

/-- **Integrability for directional cubes.** For a right-invariant measure `μ` and a probability
measure `P` on pairs `(y⁰, y¹)` of points of `ι → G`, such as the product of two copies of
`Measure.pi ν` for directions `ν i`, the product `∏ ω, conjPow ω (f ω (x + ∑ i, select ω y⁰ y¹ i))`
is integrable against `μ ⊗ P` when every `f ω` lies in `L^(2 ^ k)(μ)`. -/
theorem integrable_prod_conjPow_add_sum_select (hk : Fintype.card ι = k) {f : (ι → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    Integrable (fun z : G × ((ι → G) × (ι → G)) ↦
      ∏ ω, conjPow ω (f ω (z.1 + ∑ i, select ω z.2.1 z.2.2 i))) (μ.prod P) :=
  integrable_prod_conjPow_add_comp hk (P := P) (μ := μ) (fun ω ↦ measurable_sum_select ω) hf

/-- **Hölder's inequality for directional cubes.** For a right-invariant measure `μ` and a
probability measure `P` on pairs `(y⁰, y¹)` of points of `ι → G`, the integral against `μ ⊗ P` of
the norm of `∏ ω, conjPow ω (f ω (x + ∑ i, select ω y⁰ y¹ i))` is at most
`∏ ω, ‖f ω‖_{L^(2 ^ k)(μ)}`. -/
theorem integral_norm_prod_conjPow_add_sum_select_le (hk : Fintype.card ι = k)
    {f : (ι → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    ∫ z : G × ((ι → G) × (ι → G)),
        ‖∏ ω, conjPow ω (f ω (z.1 + ∑ i, select ω z.2.1 z.2.2 i))‖ ∂(μ.prod P) ≤
      ∏ ω, (eLpNorm (f ω) (2 ^ k) μ).toReal :=
  integral_norm_prod_conjPow_add_comp_le hk (P := P) (μ := μ) (fun ω ↦ measurable_sum_select ω) hf

end SumSelect

/-! ### The boxes of box norms -/

section Box

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
  [∀ i, IsProbabilityMeasure (μ i)]

/-- **Integrability for boxes.** For a finite product `Measure.pi μ` of probability measures, the
product `∏ ω, conjPow ω (F ω (select ω x⁰ x¹))` over the vertices of the box spanned by two
independent samples `x⁰`, `x¹` is integrable when every `F ω` lies in
`L^(2 ^ k)(Measure.pi μ)`. -/
theorem integrable_prod_conjPow_select (hk : Fintype.card ι = k) {F : (ι → Bool) → (∀ i, X i) → ℂ}
    (hF : ∀ ω, MemLp (F ω) (2 ^ k) (Measure.pi μ)) :
    Integrable (fun x : (∀ i, X i) × (∀ i, X i) ↦ ∏ ω, conjPow ω (F ω (select ω x.1 x.2)))
      ((Measure.pi μ).prod (Measure.pi μ)) :=
  integrable_prod_conjPow_comp hk (fun ω ↦ measurePreserving_select μ ω) hF

/-- **Hölder's inequality for boxes.** For a finite product `Measure.pi μ` of probability
measures, the integral of the norm of `∏ ω, conjPow ω (F ω (select ω x⁰ x¹))` over two
independent samples `x⁰`, `x¹` is at most `∏ ω, ‖F ω‖_{L^(2 ^ k)(Measure.pi μ)}`. -/
theorem integral_norm_prod_conjPow_select_le (hk : Fintype.card ι = k)
    {F : (ι → Bool) → (∀ i, X i) → ℂ}
    (hF : ∀ ω, MemLp (F ω) (2 ^ k) (Measure.pi μ)) :
    ∫ x : (∀ i, X i) × (∀ i, X i), ‖∏ ω, conjPow ω (F ω (select ω x.1 x.2))‖
        ∂((Measure.pi μ).prod (Measure.pi μ)) ≤
      ∏ ω, (eLpNorm (F ω) (2 ^ k) (Measure.pi μ)).toReal :=
  integral_norm_prod_conjPow_comp_le hk (fun ω ↦ measurePreserving_select μ ω) hF

end Box

end TauCeti.DiscreteCube
