/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.Different
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield

/-!
# The lattice of imaginary parts of skew-hermitian integers

Let `E` be a CM field with maximal real subfield `E⁺`, and for each infinite place `v` of `E` let
`φ_v` be a complex embedding at `v`. For `t : InfinitePlace E → ℝ`, the vectors
`v ↦ t v * Im φ_v(s)`, for the integers `s` of `E` with `star s = -s`, form a group
`NumberField.IsCMField.skewImLattice φ t`. If `E` contains a square root `ι` of `-1`, then
`s = ι a` with `a` an integer of `E⁺`, and `Im φ_v(ι a) = ± φ_v(a)`: the group is the Minkowski
lattice of `E⁺`, rescaled by `± t v` at `v`. When `E / E⁺` has trivial different, `|d_E| = d_{E⁺}²`,
so its covolume is `∏ v, |t v| * √√|d_E|`.

These lattices are the coordinates of the centre of a Heisenberg group over `E`: the entries
`e_a ↦ e*_a` of the unipotent isometries of a split hermitian form are skew-hermitian.

## Main results

* `NumberField.IsCMField.mem_skewImLattice_iff`: the points of `skewImLattice φ t` are the rescaled
  embeddings of the integers of `E⁺`.
* `NumberField.IsCMField.exists_fundamentalDomain_skewImLattice`: a measurable strict fundamental
  domain of volume `∏ v, |t v| * √√|d_E|`.

## References

Adapted from `New.Filling.imSkewLattice`, `New.Filling.mem_imSkewLattice_iff_exists_real` and
`New.Filling.exists_fundamental_domain_im_skew` in
`src/Lib/General/NumberTheory/LatticeCovolumes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There `E`
contains a primitive 5040th root of unity and `φ` is a CM type; here `ι² = -1`, the relative
different is trivial, and `φ_v` is any embedding at `v`.
-/

public section

noncomputable section

open NumberField NumberField.InfinitePlace MeasureTheory Matrix ZSpan

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation3 "E⁺" => maximalRealSubfield E

/-- The group of the vectors `v ↦ t v * Im φ_v(s)` over the infinite places, for the integers `s` of
the CM field `E` with `star s = -s`, where `φ_v` is a complex embedding at `v`. -/
def skewImLattice (φ : InfinitePlace E → E →+* ℂ) (t : InfinitePlace E → ℝ) :
    AddSubgroup (InfinitePlace E → ℝ) :=
  (skewAdjoint (𝓞 E)).map
    (AddMonoidHom.mk' (fun (s : 𝓞 E) (v : InfinitePlace E) ↦ t v * (φ v (s : E)).im)
      fun s s' ↦ by
        funext v
        simp only [map_add, Complex.add_im, mul_add, Pi.add_apply])

variable {φ : InfinitePlace E → E →+* ℂ}

/-- An embedding at `v` agrees with `v.embedding` on the maximal real subfield, where both are
real. -/
theorem apply_coe_maximalRealSubfield (hφ : ∀ v, InfinitePlace.mk (φ v) = v) (v : InfinitePlace E)
    (a : E⁺) : φ v (a : E) = v.embedding (a : E) := by
  have h_real := (mem_maximalRealSubfield_iff_star_eq (φ v) (a : E)).1 a.property
  rcases mk_eq_iff.1 ((hφ v).trans (mk_embedding v).symm) with h | h
  · rw [h]
  · rw [← h, ComplexEmbedding.conjugate_coe_eq]
    rw [← Complex.star_def]
    exact h_real.symm

omit [IsCMField E] in
/-- A square root `ι` of `-1` goes to `± i` under every complex embedding. -/
theorem re_apply_eq_zero_and_abs_im_eq_one (ψ : E →+* ℂ) {ι : 𝓞 E} (hι : ι * ι = -1) :
    (ψ (ι : E)).re = 0 ∧ |(ψ (ι : E)).im| = 1 := by
  have h_sq : ψ (ι : E) * ψ (ι : E) = .I * .I := by
    -- the coercion of `ι * ι = -1` to `E`
    rw [← map_mul, show (ι : E) * (ι : E) = ((ι * ι : 𝓞 E) : E) from rfl, hι, Complex.I_mul_I]
    simp
  rcases mul_self_eq_mul_self_iff.1 h_sq with h | h <;> simp [h]

/-- If `ι² = -1`, the group `skewImLattice φ t` consists of the vectors
`v ↦ t v * Im φ_v(ι) * Re Φ_v(a)`, for `a` an integer of the maximal real subfield. -/
theorem mem_skewImLattice_iff (hφ : ∀ v, InfinitePlace.mk (φ v) = v) {ι : 𝓞 E}
    (hι : ι * ι = -1) {t : InfinitePlace E → ℝ} (l : InfinitePlace E → ℝ) :
    l ∈ skewImLattice φ t ↔ ∃ a : 𝓞 E⁺,
      (fun v ↦ t v * ((φ v (ι : E)).im * (v.embedding ((a : E⁺) : E)).re)) = l := by
  have hι_unit : IsUnit ι := isUnit_of_mul_isUnit_left (y := -ι) (by simp [hι])
  have hι_star : star ι = -ι := by
    rw [star_eq_ringOfIntegersComplexConj]
    exact ringOfIntegersComplexConj_eq_neg_of_sq_eq_neg_one (by rw [sq, hι])
  have hι_re (v : InfinitePlace E) : (φ v (ι : E)).re = 0 :=
    (re_apply_eq_zero_and_abs_im_eq_one (φ v) hι).1
  -- substitute `s = ι a`: then `star s = -s` says that `a` is fixed by complex conjugation
  have h_skew (a : 𝓞 E) : star (ι * a) = -(ι * a) ↔ star a = a := by
    rw [star_mul', hι_star, neg_mul, neg_inj, mul_right_inj' hι_unit.ne_zero]
  have h_real (a : 𝓞 E) :
      star a = a ↔ ∃ a₀ : 𝓞 E⁺, algebraMap (𝓞 E⁺) (𝓞 E) a₀ = a := by
    rw [star_eq_ringOfIntegersComplexConj, ringOfIntegersComplexConj_eq_self_iff]
    rfl
  have h_val (a₀ : 𝓞 E⁺) : (fun v ↦ t v * (φ v ((ι * algebraMap (𝓞 E⁺) (𝓞 E) a₀ : 𝓞 E) : E)).im) =
      fun v ↦ t v * ((φ v (ι : E)).im * (v.embedding ((a₀ : E⁺) : E)).re) := by
    funext v
    -- the coercions of `ι a₀` to `E` multiply
    rw [show ((ι * algebraMap (𝓞 E⁺) (𝓞 E) a₀ : 𝓞 E) : E) = (ι : E) * ((a₀ : E⁺) : E) from rfl,
      map_mul, Complex.mul_im, hι_re, zero_mul, zero_add,
      apply_coe_maximalRealSubfield hφ v (a₀ : E⁺)]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨a, rfl⟩ : ι ∣ s := hι_unit.dvd
    obtain ⟨a₀, rfl⟩ := (h_real a).1 ((h_skew a).1 hs)
    exact ⟨a₀, (h_val a₀).symm⟩
  · rintro ⟨a₀, rfl⟩
    exact ⟨_, (h_skew _).2 ((h_real _).2 ⟨a₀, rfl⟩), h_val a₀⟩

open scoped Classical in
/-- Let `E` have trivial relative different over its maximal real subfield, let `ι² = -1` and let
all `t v` be nonzero. Then `skewImLattice φ t` has a measurable strict fundamental domain of volume
`∏ v, |t v| * √√|d_E|`. -/
theorem exists_fundamentalDomain_skewImLattice (hφ : ∀ v, InfinitePlace.mk (φ v) = v) {ι : 𝓞 E}
    (hι : ι * ι = -1) (hd : differentIdeal (𝓞 E⁺) (𝓞 E) = ⊤) {t : InfinitePlace E → ℝ}
    (ht : ∀ v, t v ≠ 0) :
    ∃ F : Set (InfinitePlace E → ℝ), MeasurableSet F ∧
      volume.real F = (∏ v, |t v|) * √√|(discr E : ℝ)| ∧
      ∀ x, ∃! l : skewImLattice φ t, (l : InfinitePlace E → ℝ) + x ∈ F := by
  -- the lattice is the Minkowski lattice of `E⁺`, identified with `ℝ^f` by `f`, rescaled by the
  -- diagonal entries `t v * Im φ_v(ι) = ± t v`
  obtain ⟨f, hf_meas, hf⟩ := exists_measurePreserving_mixedSpace_maximalRealSubfield (E := E)
  have hΦ (v : InfinitePlace E) := re_apply_eq_zero_and_abs_im_eq_one (φ v) hι
  have h_det : (diagonal fun v ↦ t v * (φ v (ι : E)).im).toLin'.det ≠ 0 := by
    simp [Finset.prod_eq_zero_iff, ht, ← abs_pos, hΦ]
  let scale := (diagonal fun v ↦ t v * (φ v (ι : E)).im).toLin'.equivOfDetNeZero h_det
  let b : Module.Basis _ ℝ (InfinitePlace E → ℝ) :=
    ((mixedEmbedding.latticeBasis E⁺).map f).map scale
  refine ⟨fundamentalDomain b, fundamentalDomain_measurableSet b, ?_, fun x ↦ ?_⟩
  · -- the volume scales by `|det|`, `f` preserves it, and `|d_E| = d_{E⁺} ^ 2`
    let F₀ := fundamentalDomain (mixedEmbedding.latticeBasis E⁺)
    have h_image : fundamentalDomain b = (scale : (InfinitePlace E → ℝ) →ₗ[ℝ] _) '' (f '' F₀) := by
      rw [LinearEquiv.coe_toLinearMap, map_fundamentalDomain, map_fundamentalDomain]
    have h_abs_det : |LinearMap.det (scale : (InfinitePlace E → ℝ) →ₗ[ℝ] _)| = ∏ v, |t v| := by
      simp [scale, Finset.abs_prod, abs_mul, hΦ]
    have h_pres : volume (f '' F₀) = volume F₀ := by
      rw [map_fundamentalDomain,
        ← hf_meas.measure_preimage (fundamentalDomain_measurableSet _).nullMeasurableSet,
        ← map_fundamentalDomain, f.injective.preimage_image]
    have h_vol : volume.real (fundamentalDomain b) = (∏ v, |t v|) * volume.real F₀ := by
      rw [h_image, Measure.real, volume.addHaar_image_linearMap, h_pres, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), h_abs_det, Measure.real]
    have h_discr : |(discr E : ℝ)| = (discr E⁺ : ℝ) ^ 2 := by
      exact_mod_cast abs_discr_eq_discr_maximalRealSubfield_sq_of_differentIdeal_eq_top hd
    rw [h_vol, Measure.real, mixedEmbedding.volume_fundamentalDomain_latticeBasis, h_discr,
      Real.sqrt_sq_eq_abs]
    simp [IsTotallyReal.nrComplexPlaces_eq_zero, Int.norm_eq_abs]
  · have h_lattice (l : InfinitePlace E → ℝ) :
        l ∈ Submodule.span ℤ (Set.range b) ↔ l ∈ skewImLattice φ t := by
      simp [mem_skewImLattice_iff hφ hι, b, scale, ← ZSpan.map,
        mixedEmbedding.mem_span_latticeBasis, mul_assoc, hf, mulVec_diagonal, funext_iff (g := l),
        exists_exists_eq_and]
    exact (Equiv.subtypeEquivRight h_lattice).existsUnique_congr_right.1
      (exist_unique_vadd_mem_fundamentalDomain b x)

end NumberField.IsCMField
