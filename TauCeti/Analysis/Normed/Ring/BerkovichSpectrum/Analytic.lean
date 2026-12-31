/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.ResidueField
public import TauCeti.Topology.Algebra.Ring.Analytic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Analytic seminormed rings and their Berkovich spectra

A commutative seminormed ring `A` is analytic (`TauCeti.IsAnalyticRing A`) when its topologically
nilpotent elements generate the unit ideal. This file characterizes analyticity on the Berkovich
spectrum `M(A)`: the following are equivalent.

* `A` is analytic.
* Every point `x ∈ M(A)` is nonzero on some topologically nilpotent element.
* Every point `x ∈ M(A)` takes a value strictly between `0` and `1`.
* The completed residue field `ℋ(x)` at every point `x ∈ M(A)` is nondiscrete: it contains an
  element of norm greater than `1`.

The last condition is Scholze's definition of an analytic Banach ring, and the third is
Kedlaya–Liu's freedom from trivial spectrum. No completeness, nonarchimedean or normalization
hypothesis is needed.

A point takes a value less than `1` on every topologically nilpotent element
(`TauCeti.Spectrum.apply_lt_one_of_isTopologicallyNilpotent`), which together with `x 1 = 1` gives
the forward implications. Conversely, if the topologically nilpotent elements lie in a maximal
ideal `p`, every element outside `p` has norm at least `1`, since an element of norm less than `1`
is topologically nilpotent. So the seminorm that is `0` on `p` and `1` off `p` is dominated by the
norm: it is a point of `M(A)`, the trivial point `TauCeti.Spectrum.trivialPoint` at `p`, whose
values all lie in `{0, 1}` and whose completed residue field is discrete.

## Main definitions and results

* `TauCeti.Spectrum.trivialPoint`: the point that is `0` on a prime ideal `p` and `1` off it,
  when every element outside `p` has norm at least `1`.
* `TauCeti.Spectrum.apply_lt_one_of_isTopologicallyNilpotent`: points are less than `1` on
  topologically nilpotent elements.
* `TauCeti.exists_spectrum_forall_apply_eq_zero_or_eq_one_of_not_isAnalyticRing`: a ring that is
  not analytic has a point whose values all lie in `{0, 1}`.
* `TauCeti.isAnalyticRing_iff_forall_exists_isTopologicallyNilpotent_apply_ne_zero`,
  `TauCeti.isAnalyticRing_iff_forall_exists_apply_pos_lt_one`,
  `TauCeti.isAnalyticRing_iff_forall_exists_one_lt_norm_residueField`: the characterizations.

## References

* P. Scholze, *Berkovich motives*, preprint, 2024, Definition 2.17,
  <https://people.mpim-bonn.mpg.de/scholze/BerkovichMotives.pdf>.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Remark 2.3.9.
-/

public section

open Filter Topology

namespace TauCeti

namespace Spectrum

/-- A point of the Berkovich spectrum takes a value less than `1` on every topologically nilpotent
element. -/
theorem apply_lt_one_of_isTopologicallyNilpotent {A : Type*} [SeminormedRing A] (x : Spectrum A)
    {t : A} (ht : IsTopologicallyNilpotent t) : x t < 1 := by
  have h : Tendsto (fun n : ℕ ↦ x t ^ n) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ pow_nonneg (apply_nonneg x t) n)
      (fun n ↦ (map_pow x t n).symm ▸ x.apply_le_norm (t ^ n))
      (tendsto_zero_iff_norm_tendsto_zero.1 ht)
  exact (abs_lt.1 (tendsto_pow_atTop_nhds_zero_iff.1 h)).2

variable {A : Type*} [SeminormedCommRing A]

/-- The *trivial point* at a prime ideal `p`: the multiplicative seminorm that is `0` on `p` and
`1` off `p`. It is dominated by the norm, hence a point of the Berkovich spectrum, as soon as every
element outside `p` has norm at least `1`. -/
noncomputable def trivialPoint (p : Ideal A) [p.IsPrime] (hp : ∀ a ∉ p, 1 ≤ ‖a‖) :
    Spectrum A where
  toMulRingSeminorm := by
    classical exact (1 : MulRingSeminorm (A ⧸ p)).comp (Ideal.Quotient.mk p)
  apply_le_norm' a := by
    by_cases ha : a ∈ p
    · simp [MulRingSeminorm.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    · have hne : Ideal.Quotient.mk p a ≠ 0 := fun h ↦ ha (Ideal.Quotient.eq_zero_iff_mem.1 h)
      simpa [MulRingSeminorm.comp_apply, hne] using hp a ha

variable {p : Ideal A} [p.IsPrime] {hp : ∀ a ∉ p, 1 ≤ ‖a‖} {a : A}

/-- The trivial point at `p` vanishes on `p`. -/
@[simp]
theorem trivialPoint_apply_of_mem (ha : a ∈ p) : trivialPoint p hp a = 0 := by
  rw [← coe_toMulRingSeminorm]
  simp [trivialPoint, MulRingSeminorm.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha]

/-- The trivial point at `p` is `1` off `p`. -/
@[simp]
theorem trivialPoint_apply_of_notMem (ha : a ∉ p) : trivialPoint p hp a = 1 := by
  rw [← coe_toMulRingSeminorm]
  have hne : Ideal.Quotient.mk p a ≠ 0 := fun h ↦ ha (Ideal.Quotient.eq_zero_iff_mem.1 h)
  simp [trivialPoint, MulRingSeminorm.comp_apply, hne]

end Spectrum

open Spectrum

variable {A : Type*} [SeminormedCommRing A]

/-- If a seminormed ring is not analytic, its Berkovich spectrum has a point whose values all lie
in `{0, 1}` and which vanishes on every topologically nilpotent element: the trivial point at a
maximal ideal containing the topologically nilpotent elements. -/
theorem exists_spectrum_forall_apply_eq_zero_or_eq_one_of_not_isAnalyticRing
    (h : ¬IsAnalyticRing A) :
    ∃ x : Spectrum A, (∀ t, IsTopologicallyNilpotent t → x t = 0) ∧
      ∀ a, x a = 0 ∨ x a = 1 := by
  obtain ⟨p, hpm, hle⟩ := Ideal.exists_le_maximal _ (mt isAnalyticRing_iff.2 h)
  have hmem (t : A) (ht : IsTopologicallyNilpotent t) : t ∈ p := hle (Ideal.subset_span ht)
  have hp (a : A) (ha : a ∉ p) : 1 ≤ ‖a‖ := by
    by_contra! h1
    exact ha (hmem a (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1))
  refine ⟨trivialPoint p hp, fun t ht ↦ trivialPoint_apply_of_mem (hmem t ht), fun a ↦ ?_⟩
  by_cases ha : a ∈ p
  · exact .inl (trivialPoint_apply_of_mem ha)
  · exact .inr (trivialPoint_apply_of_notMem ha)

/-- A seminormed ring is analytic if and only if every point of its Berkovich spectrum is nonzero
on some topologically nilpotent element. -/
theorem isAnalyticRing_iff_forall_exists_isTopologicallyNilpotent_apply_ne_zero :
    IsAnalyticRing A ↔ ∀ x : Spectrum A, ∃ t, IsTopologicallyNilpotent t ∧ x t ≠ 0 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hx
    have hker := isAnalyticRing_iff_forall_ideal.1 h x.toMulRingSeminorm.ker fun t ht ↦
      x.toMulRingSeminorm.mem_ker.2 (by simpa using hx t ht)
    have h1 : (1 : A) ∈ x.toMulRingSeminorm.ker := hker ▸ Submodule.mem_top
    simp [MulRingSeminorm.mem_ker] at h1
  · by_contra hA
    obtain ⟨x, hx, -⟩ := exists_spectrum_forall_apply_eq_zero_or_eq_one_of_not_isAnalyticRing hA
    obtain ⟨t, ht, hxt⟩ := h x
    exact hxt (hx t ht)

/-- **Freedom from trivial spectrum.** A seminormed ring is analytic if and only if every point of
its Berkovich spectrum takes a value strictly between `0` and `1`. -/
theorem isAnalyticRing_iff_forall_exists_apply_pos_lt_one :
    IsAnalyticRing A ↔ ∀ x : Spectrum A, ∃ a, 0 < x a ∧ x a < 1 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨t, ht, hxt⟩ :=
      isAnalyticRing_iff_forall_exists_isTopologicallyNilpotent_apply_ne_zero.1 h x
    exact ⟨t, (apply_nonneg x t).lt_of_ne' hxt, x.apply_lt_one_of_isTopologicallyNilpotent ht⟩
  · by_contra hA
    obtain ⟨x, -, hx⟩ := exists_spectrum_forall_apply_eq_zero_or_eq_one_of_not_isAnalyticRing hA
    obtain ⟨a, ha0, ha1⟩ := h x
    rcases hx a with hxa | hxa <;> linarith

/-- **Analytic rings are those with nondiscrete residue fields.** A seminormed ring is analytic if
and only if the completed residue field `ℋ(x)` at every point `x` of its Berkovich spectrum
contains an element of norm greater than `1`, that is, carries a nontrivial norm. -/
theorem isAnalyticRing_iff_forall_exists_one_lt_norm_residueField :
    IsAnalyticRing A ↔ ∀ x : Spectrum A, ∃ z : x.toMulRingSeminorm.ResidueField, 1 < ‖z‖ := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, ha0, ha1⟩ := isAnalyticRing_iff_forall_exists_apply_pos_lt_one.1 h x
    refine ⟨(x.toMulRingSeminorm.residueMap a)⁻¹, ?_⟩
    rw [norm_inv, MulRingSeminorm.norm_residueMap, coe_toMulRingSeminorm]
    exact (one_lt_inv₀ ha0).2 ha1
  · by_contra hA
    obtain ⟨x, -, hx⟩ := exists_spectrum_forall_apply_eq_zero_or_eq_one_of_not_isAnalyticRing hA
    obtain ⟨z, hz⟩ := h x
    -- The norms of the dense quotients `a / b` lie in the closed set `{0, 1}`, hence so do all
    -- norms of `ℋ(x)`.
    have hz01 : ‖z‖ = 0 ∨ ‖z‖ = 1 := by
      refine x.toMulRingSeminorm.denseRange_residueMap_div.induction_on z
        ((isClosed_eq continuous_norm continuous_const).union
          (isClosed_eq continuous_norm continuous_const)) fun c ↦ ?_
      simp only [norm_div, MulRingSeminorm.norm_residueMap, coe_toMulRingSeminorm]
      rcases hx c.1 with h1 | h1 <;> rcases hx c.2 with h2 | h2 <;> simp [h1, h2]
    rcases hz01 with h0 | h0 <;> linarith

end TauCeti
