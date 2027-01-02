/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.GroupTheory.Complement.Local
public import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.Complement
import TauCeti.MeasureTheory.Measure.Haar.Prod.Subgroup

/-!
# Haar measure in Iwasawa coordinates `G = N M K`

Let `G` be a second countable locally compact Hausdorff group, `P = N ⋊ M` a closed subgroup of `G`
which is the semidirect product of closed subgroups `N` and `M`, and `K` a compact subgroup with
`G = P K`. Let `χ(m)` be the factor by which conjugation by `m ∈ M` scales the Haar measures of `N`
(`Subgroup.conjHaarChar`). For left Haar measures `dn`, `dm` and `dk` of `N`, `M` and `K`, this file
proves that `χ(m)⁻¹ dn dm dk` is a left Haar measure of `G` in the coordinates
`(n, m, k) ↦ n * m * k`. In other words

`∫_G f(x) dx = c ∫_K ∫_M χ(m)⁻¹ ∫_N f(n m k) dn dm dk`

for a constant `c > 0`. None of the groups needs to be unimodular. The coordinates are not unique:
the fibres of `(n, m, k) ↦ n * m * k` are the orbits of `P ∩ K`.

The subgroup `P` has to be closed. For example, let `α` be irrational and let `G = ℤ × ℝ/ℤ`, with
the discrete subgroups `N = {(n, n α)}` and `M = ℤ × 0`, which meet trivially, and the compact
subgroup `K = 0 × ℝ/ℤ`. Then `G = N M K`, but `N M` is not closed, and the measure `dn dm dk` is
infinite on `K`.

## Main results

* `Subgroup.IsLocalComplement.isHaarMeasure_map_mul_mul`: `χ(m)⁻¹ dn dm dk` is a left Haar measure.
* `Subgroup.IsLocalComplement.exists_haar_eq_smul_map_mul_mul`: every left Haar measure of `G` is a
  positive multiple of it.
* `Subgroup.IsLocalComplement.exists_lintegral_eq_mul_lintegral_mul_mul`,
  `Subgroup.IsLocalComplement.exists_integral_eq_smul_integral_mul_mul`: the integration formula for
  nonnegative measurable functions and for integrable functions.
* `Subgroup.IsLocalComplement.lintegral_mul_mul_mul_right_eq_modularCharacter_mul`,
  `Subgroup.IsLocalComplement.integral_mul_mul_mul_right_eq_modularCharacter_smul`: right
  translation by `g` multiplies the iterated integral by the modular character of `G` at `g`.

## References

* A. W. Knapp, *Lie groups beyond an introduction*, second edition (2002), §VIII.3–4.
-/

public section

open MeasureTheory MeasureTheory.Measure Set Subgroup
open scoped ENNReal NNReal Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {N M P K : Subgroup G}

namespace MeasureTheory.Measure

/-- The integral of a nonnegative function against a measure `w(m) dn dm dk` in the coordinates
`(n, m, k) ↦ n * m * k`, as an iterated integral. -/
theorem lintegral_map_mul_mul_withDensity (ν : Measure N) (μ : Measure M) (κ : Measure K)
    [SFinite ν] [SFinite μ] [SFinite κ] {w : M → ℝ≥0∞} (hw : Measurable w) {f : G → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂(((ν.prod (μ.withDensity w)).prod κ).map fun x ↦ (x.1.1 * x.1.2 * x.2 : G)) =
      ∫⁻ k, ∫⁻ m, w m * ∫⁻ n, f (n * m * k) ∂ν ∂μ ∂κ := by
  rw [lintegral_map hf (by fun_prop), lintegral_prod_symm _ (by fun_prop)]
  refine lintegral_congr fun k ↦ ?_
  rw [lintegral_prod_symm _ (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ hw
    (by fun_prop)]
  simp_rw [Pi.mul_apply]

/-- The integral of an integrable function against a measure `w(m) dn dm dk` in the coordinates
`(n, m, k) ↦ n * m * k`, as an iterated integral. -/
theorem integral_map_mul_mul_withDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure N) (μ : Measure M) (κ : Measure K) [SFinite ν] [SFinite μ] [SFinite κ]
    {w : M → ℝ≥0} (hw : Measurable w) {f : G → E}
    (hf : Integrable f
      (((ν.prod (μ.withDensity fun m ↦ w m)).prod κ).map fun x ↦ (x.1.1 * x.1.2 * x.2 : G))) :
    ∫ x, f x ∂(((ν.prod (μ.withDensity fun m ↦ w m)).prod κ).map
        fun x ↦ (x.1.1 * x.1.2 * x.2 : G)) =
      ∫ k, ∫ m, (w m : ℝ) • ∫ n, f (n * m * k) ∂ν ∂μ ∂κ := by
  have hΦ : Measurable fun x : (N × M) × K ↦ (x.1.1 * x.1.2 * x.2 : G) := by fun_prop
  have hint : Integrable (fun x : (N × M) × K ↦ f (x.1.1 * x.1.2 * x.2)) _ :=
    (integrable_map_measure hf.aestronglyMeasurable hΦ.aemeasurable).1 hf
  rw [integral_map hΦ.aemeasurable hf.aestronglyMeasurable, integral_prod_symm _ hint]
  refine integral_congr_ae ?_
  filter_upwards [hint.prod_left_ae] with k hk
  exact (integral_prod_symm _ hk).trans (integral_withDensity_eq_integral_smul hw _)

end MeasureTheory.Measure

namespace Subgroup.IsLocalComplement

variable [T2Space G] [LocallyCompactSpace N] [LocallyCompactSpace M] [LocallyCompactSpace P]
  [CompactSpace K]

omit [LocallyCompactSpace N] [LocallyCompactSpace M] [LocallyCompactSpace P] [T2Space G]
  [CompactSpace K] in
/-- The coordinates `(n, m, k) ↦ n * m * k` factor through the coordinates `(p, k) ↦ p * k`. -/
private theorem map_mul_mul_eq (h : N.IsLocalComplement M P) (ν : Measure N) (μ : Measure M)
    (κ : Measure K) [SFinite κ] :
    ((ν.prod μ).prod κ).map (fun x ↦ (x.1.1 * x.1.2 * x.2 : G)) =
      (((ν.prod μ).map fun x : N × M ↦ inclusion h.left_le x.1 * inclusion h.right_le x.2).prod
        κ).map fun x ↦ (x.1 : G) * x.2 := by
  have := continuous_inclusion h.left_le
  have := continuous_inclusion h.right_le
  nth_rw 2 [← Measure.map_id (μ := κ)]
  rw [Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_map (by fun_prop)
    (by fun_prop)]
  exact congrArg (Measure.map · _) <| funext fun x ↦ by simp

/-- **Haar measure in Iwasawa coordinates**: let `G = P K` with `K` compact and `P = N ⋊ M` closed.
Every left Haar measure of `G` is a positive multiple of `χ(m)⁻¹ dn dm dk` in the coordinates
`(n, m, k) ↦ n * m * k`, where `dn`, `dm` and `dk` are left Haar measures of `N`, `M` and `K` and
`χ(m)` is the factor by which conjugation by `m` scales `dn`. -/
theorem exists_haar_eq_smul_map_mul_mul (h : N.IsLocalComplement M P)
    (hMN : M ≤ normalizer (N : Set G)) (hPK : (P : Set G) * (K : Set G) = univ) (μG : Measure G)
    [μG.IsHaarMeasure] (ν : Measure N) (μ : Measure M) (κ : Measure K) [ν.IsHaarMeasure]
    [μ.IsHaarMeasure] [κ.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ μG = c •
      ((ν.prod (μ.withDensity fun m ↦ (N.conjHaarChar (inclusion hMN m) : ℝ≥0∞)⁻¹)).prod κ).map
        fun x ↦ (x.1.1 * x.1.2 * x.2 : G) := by
  have := h.isHaarMeasure_map_mul_prod_withDensity hMN ν μ
  rw [h.map_mul_mul_eq]
  exact P.exists_haar_eq_smul_map_prod K hPK μG _ κ

/-- **The left Haar measure in Iwasawa coordinates**: let `G = P K` with `K` compact and `P = N ⋊ M`
closed. Then `χ(m)⁻¹ dn dm dk` is a left Haar measure of `G` in the coordinates
`(n, m, k) ↦ n * m * k`, where `dn`, `dm` and `dk` are left Haar measures of `N`, `M` and `K` and
`χ(m)` is the factor by which conjugation by `m` scales `dn`. -/
theorem isHaarMeasure_map_mul_mul (h : N.IsLocalComplement M P)
    (hMN : M ≤ normalizer (N : Set G)) (hPK : (P : Set G) * (K : Set G) = univ) (ν : Measure N)
    (μ : Measure M) (κ : Measure K) [ν.IsHaarMeasure] [μ.IsHaarMeasure] [κ.IsHaarMeasure] :
    (((ν.prod (μ.withDensity fun m ↦ (N.conjHaarChar (inclusion hMN m) : ℝ≥0∞)⁻¹)).prod κ).map
      fun x ↦ (x.1.1 * x.1.2 * x.2 : G)).IsHaarMeasure := by
  have := h.isHaarMeasure_map_mul_prod_withDensity hMN ν μ
  rw [h.map_mul_mul_eq]
  exact P.isHaarMeasure_map_prod K hPK _ κ

/-- **The Iwasawa integration formula** for nonnegative measurable functions: let `G = P K` with `K`
compact and `P = N ⋊ M` closed. Then `∫_G f(x) dx = c ∫_K ∫_M χ(m)⁻¹ ∫_N f(n m k) dn dm dk` for a
constant `c > 0`, where `χ(m)` is the factor by which conjugation by `m` scales `dn`. -/
theorem exists_lintegral_eq_mul_lintegral_mul_mul (h : N.IsLocalComplement M P)
    (hMN : M ≤ normalizer (N : Set G)) (hPK : (P : Set G) * (K : Set G) = univ) (μG : Measure G)
    [μG.IsHaarMeasure] (ν : Measure N) (μ : Measure M) (κ : Measure K) [ν.IsHaarMeasure]
    [μ.IsHaarMeasure] [κ.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μG = c * ∫⁻ k, ∫⁻ m, (N.conjHaarChar (inclusion hMN m) : ℝ≥0∞)⁻¹ *
        ∫⁻ n, f (n * m * k) ∂ν ∂μ ∂κ := by
  obtain ⟨c, hc, hμ⟩ := h.exists_haar_eq_smul_map_mul_mul hMN hPK μG ν μ κ
  have hχ := (h.continuous_conjHaarChar_inclusion hMN).measurable
  refine ⟨c, hc, fun f hf ↦ ?_⟩
  rw [hμ, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    lintegral_map_mul_mul_withDensity ν μ κ (by fun_prop) hf]

/-- **The Iwasawa integration formula** for integrable functions: let `G = P K` with `K` compact and
`P = N ⋊ M` closed. Then `∫_G f(x) dx = c ∫_K ∫_M χ(m)⁻¹ ∫_N f(n m k) dn dm dk` for a constant
`c > 0`, where `χ(m)` is the factor by which conjugation by `m` scales `dn`. -/
theorem exists_integral_eq_smul_integral_mul_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : N.IsLocalComplement M P) (hMN : M ≤ normalizer (N : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (μG : Measure G) [μG.IsHaarMeasure] (ν : Measure N)
    (μ : Measure M) (κ : Measure K) [ν.IsHaarMeasure] [μ.IsHaarMeasure] [κ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ f : G → E, Integrable f μG →
      ∫ x, f x ∂μG = c • ∫ k, ∫ m, (N.conjHaarChar (inclusion hMN m) : ℝ)⁻¹ •
        ∫ n, f (n * m * k) ∂ν ∂μ ∂κ := by
  obtain ⟨c, hc, hμ⟩ := h.exists_haar_eq_smul_map_mul_mul hMN hPK μG ν μ κ
  have hχ := (h.continuous_conjHaarChar_inclusion hMN).measurable
  simp_rw [← ENNReal.coe_inv (conjHaarChar_pos _).ne'] at hμ
  refine ⟨c, hc, fun f hf ↦ ?_⟩
  rw [hμ] at hf
  have hf' := (integrable_smul_measure (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top).1 hf
  rw [hμ, integral_smul_nnreal_measure, NNReal.smul_def,
    integral_map_mul_mul_withDensity ν μ κ
      (w := fun m ↦ (N.conjHaarChar (inclusion hMN m))⁻¹) (by fun_prop) hf']
  simp_rw [NNReal.coe_inv]

/-- **Right translation in the Iwasawa integral** of nonnegative measurable functions: let `G = P K`
with `K` compact and `P = N ⋊ M` closed. Right translation of `f` by `g` multiplies
`∫_K ∫_M χ(m)⁻¹ ∫_N f(n m k) dn dm dk` by the modular character of `G` at `g`. In particular the
iterated integral is right invariant if `G` is unimodular. -/
theorem lintegral_mul_mul_mul_right_eq_modularCharacter_mul [LocallyCompactSpace G]
    (h : N.IsLocalComplement M P) (hMN : M ≤ normalizer (N : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (ν : Measure N) (μ : Measure M) (κ : Measure K)
    [ν.IsHaarMeasure] [μ.IsHaarMeasure] [κ.IsHaarMeasure] {f : G → ℝ≥0∞} (hf : Measurable f)
    (g : G) :
    ∫⁻ k, ∫⁻ m, (N.conjHaarChar (inclusion hMN m) : ℝ≥0∞)⁻¹ *
        ∫⁻ n, f (n * m * k * g) ∂ν ∂μ ∂κ =
      modularCharacter g * ∫⁻ k, ∫⁻ m, (N.conjHaarChar (inclusion hMN m) : ℝ≥0∞)⁻¹ *
        ∫⁻ n, f (n * m * k) ∂ν ∂μ ∂κ := by
  obtain ⟨c, hc, hμ⟩ := h.exists_lintegral_eq_mul_lintegral_mul_mul hMN hPK haar ν μ κ
  rw [← ENNReal.mul_right_inj (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top, mul_left_comm,
    ← hμ f hf, ← hμ (fun x ↦ f (x * g)) (by fun_prop),
    TauCeti.lintegral_mul_right_eq_modularCharacter_mul_of_regular]

/-- **Right translation in the Iwasawa integral** of integrable functions: let `G = P K` with `K`
compact and `P = N ⋊ M` closed. Right translation of `f` by `g` multiplies
`∫_K ∫_M χ(m)⁻¹ ∫_N f(n m k) dn dm dk` by the modular character of `G` at `g`. In particular the
iterated integral is right invariant if `G` is unimodular. -/
theorem integral_mul_mul_mul_right_eq_modularCharacter_smul [LocallyCompactSpace G] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (h : N.IsLocalComplement M P)
    (hMN : M ≤ normalizer (N : Set G)) (hPK : (P : Set G) * (K : Set G) = univ) {μG : Measure G}
    [μG.IsHaarMeasure] (ν : Measure N) (μ : Measure M) (κ : Measure K) [ν.IsHaarMeasure]
    [μ.IsHaarMeasure] [κ.IsHaarMeasure] {f : G → E} (hf : Integrable f μG) (g : G) :
    ∫ k, ∫ m, (N.conjHaarChar (inclusion hMN m) : ℝ)⁻¹ • ∫ n, f (n * m * k * g) ∂ν ∂μ ∂κ =
      (modularCharacter g : ℝ) • ∫ k, ∫ m, (N.conjHaarChar (inclusion hMN m) : ℝ)⁻¹ •
        ∫ n, f (n * m * k) ∂ν ∂μ ∂κ := by
  obtain ⟨c, hc, hμ⟩ := h.exists_integral_eq_smul_integral_mul_mul (E := E) hMN hPK μG ν μ κ
  have hfg : Integrable (fun x ↦ f (x * g)) μG := by
    have hg : Integrable f (μG.map (· * g)) := by
      rw [map_right_mul_eq_modularCharacter_smul_of_regular]
      exact hf.smul_measure_nnreal
    exact hg.comp_measurable (measurable_mul_const g)
  have hI := TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular (μ := μG) f g
  rw [hμ _ hfg, hμ f hf, smul_comm] at hI
  exact smul_right_injective E hc.ne' hI

end Subgroup.IsLocalComplement
