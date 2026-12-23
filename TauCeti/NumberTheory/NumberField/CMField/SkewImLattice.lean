/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.CMField.Different
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# The lattice of imaginary parts of skew-hermitian integers

Let `E` be a CM field with maximal real subfield `E⁺`, and for each infinite place `v` of `E` let
`φ_v` be a complex embedding at `v`. For `t : InfinitePlace E → ℝ`, the vectors
`v ↦ t v * Im φ_v(s)`, for the integers `s` of `E` with `star s = -s`, form a group
`TauCeti.NumberField.IsCMField.skewImLattice φ t`. If `ι` is a unit of `𝓞_E` with `star ι = -ι`, for
instance a square root of `-1`, then `s = ι a` with `a` an integer of `E⁺`, and
`Im φ_v(ι a) = Im φ_v(ι) φ_v(a)`: the group is the Minkowski lattice of `E⁺`, rescaled by
`t v * Im φ_v(ι)` at `v`. When moreover all `t v` are nonzero, its covolume is
`∏ v, |t v| * √|d_{E⁺}|`, as `∏ v, |Im φ_v(ι)| = |N_{E/ℚ}(ι)|^{1/2} = 1`. When also `E / E⁺`
has trivial different, `|d_E| = d_{E⁺}²`, so the covolume is `∏ v, |t v| * √√|d_E|`.

These lattices are the coordinates of the centre of a Heisenberg group over `E`. If `e` and `e*` are
isotropic vectors of a hermitian space with pairing `1`, the unipotent radical of the stabilizer of
the line `E e` is a Heisenberg group, and its central elements send `e*` to `e* + s e`, with
`star s = -s`, and fix `e` and the orthogonal complement of `e` and `e*`. The lattice records the
imaginary parts of the integral `s`.

## Main results

* `TauCeti.NumberField.IsCMField.mem_skewImLattice`: the points of `skewImLattice φ t` are the
  vectors `v ↦ t v * Im φ_v(s)` for the integers `s` with `star s = -s`.
* `TauCeti.NumberField.IsCMField.mem_skewImLattice_iff_exists_maximalRealSubfield`: for a unit `ι`
  with `star ι = -ι`, they are the rescaled embeddings of the integers of `E⁺`.
* `TauCeti.NumberField.IsCMField.prod_abs_im_apply_eq_one`: for such `ι`,
  `∏ v, |Im φ_v(ι)| = 1`.
* `TauCeti.NumberField.IsCMField.exists_fundamentalDomain_skewImLattice`: if such a unit `ι` exists
  and all `t v ≠ 0`, a bounded measurable fundamental domain of volume `∏ v, |t v| * √|d_{E⁺}|`,
  which is also a strict fundamental domain.
* `TauCeti.NumberField.IsCMField.exists_fundamentalDomain_skewImLattice_of_differentIdeal_eq_top`:
  if moreover `E / E⁺` has trivial different, the volume is `∏ v, |t v| * √√|d_E|`.

## References

Adapted from `New.Filling.imSkewLattice`, `New.Filling.mem_imSkewLattice_iff_exists_real` and
`New.Filling.exists_fundamental_domain_im_skew` in
`src/Lib/General/NumberTheory/LatticeCovolumes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There `E`
contains a primitive 5040th root of unity and `φ` is a CM type; here `ι` is a unit with
`star ι = -ι`, `φ_v` is any
embedding at `v`, and the covolume is stated with `d_{E⁺}` (with `d_E` when the relative different
is trivial).
-/

public section

noncomputable section

open NumberField NumberField.InfinitePlace NumberField.IsCMField MeasureTheory Matrix ZSpan

namespace TauCeti.NumberField.IsCMField

section General

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]

local notation3 "E⁺" => maximalRealSubfield E

/-- The group of the vectors `v ↦ t v * Im φ_v(s)` over the infinite places, for the integers `s` of
the CM field `E` with `star s = -s`, where `φ_v` is a complex embedding at `v`. -/
def skewImLattice (φ : InfinitePlace E → E →+* ℂ) (t : InfinitePlace E → ℝ) :
    AddSubgroup (InfinitePlace E → ℝ) :=
  (skewAdjoint (𝓞 E)).map <| AddMonoidHom.pi fun v ↦ (AddMonoidHom.mulLeft (t v)).comp
    (Complex.imAddGroupHom.comp ((φ v).comp (algebraMap (𝓞 E) E)).toAddMonoidHom)

variable {φ : InfinitePlace E → E →+* ℂ}

/-- A vector lies in `skewImLattice φ t` if and only if it is `v ↦ t v * Im φ_v(s)` for an integer
`s` of `E` with `star s = -s`. -/
@[simp]
theorem mem_skewImLattice {t l : InfinitePlace E → ℝ} :
    l ∈ skewImLattice φ t ↔
      ∃ s : 𝓞 E, star s = -s ∧ (fun v ↦ t v * (φ v (s : E)).im) = l := by
  simp only [skewImLattice, AddSubgroup.mem_map, skewAdjoint.mem_iff]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  have h : (AddMonoidHom.pi fun v ↦ (AddMonoidHom.mulLeft (t v)).comp (Complex.imAddGroupHom.comp
      ((φ v).comp (algebraMap (𝓞 E) E)).toAddMonoidHom)) s =
        fun v ↦ t v * (φ v (s : E)).im := by
    funext v
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.pi_apply, AddMonoidHom.coe_comp,
      AddMonoidHom.coe_mulLeft, Complex.coe_imAddGroupHom, AddMonoidHom.coe_ofClass,
      RingHom.coe_comp, Function.comp_apply, RingOfIntegers.coe_eq_algebraMap]
  rw [h]

/-- For an integer `s` with `star s = -s`, the vector `v ↦ t v * Im φ_v(s)` lies in
`skewImLattice φ t`. -/
theorem mul_im_mem_skewImLattice (φ : InfinitePlace E → E →+* ℂ) (t : InfinitePlace E → ℝ)
    {s : 𝓞 E} (hs : star s = -s) : (fun v ↦ t v * (φ v (s : E)).im) ∈ skewImLattice φ t :=
  mem_skewImLattice.2 ⟨s, hs, rfl⟩

/-- An integer `ι` with `star ι = -ι` is sent to its negative by complex conjugation. -/
private theorem complexConj_coe_eq_neg {ι : 𝓞 E} (hι_star : star ι = -ι) :
    complexConj E (ι : E) = -ι := by
  rw [← coe_ringOfIntegersComplexConj, ← star_eq_ringOfIntegersComplexConj, hι_star]
  simp only [RingOfIntegers.coe_eq_algebraMap, map_neg]

/-- If `ι` is a unit with `star ι = -ι` and each `φ_v` is an embedding at `v`, the group
`skewImLattice φ t` consists of the vectors `v ↦ t v * Im φ_v(ι) * Re v.embedding(a)`, for `a` an
integer of the maximal real subfield. Here `v.embedding(a) = φ_v(a)` is real. -/
theorem mem_skewImLattice_iff_exists_maximalRealSubfield (hφ : ∀ v, InfinitePlace.mk (φ v) = v)
    {ι : 𝓞 E} (hι_unit : IsUnit ι) (hι_star : star ι = -ι) {t : InfinitePlace E → ℝ}
    (l : InfinitePlace E → ℝ) :
    l ∈ skewImLattice φ t ↔ ∃ a : 𝓞 E⁺,
      (fun v ↦ t v * ((φ v (ι : E)).im * (v.embedding ((a : E⁺) : E)).re)) = l := by
  have hι_re (v : InfinitePlace E) : (φ v (ι : E)).re = 0 :=
    re_complexEmbedding_eq_zero_of_complexConj_eq_neg (complexConj_coe_eq_neg hι_star) (φ v)
  -- substitute `s = ι a`: then `star s = -s` says that `a` is fixed by complex conjugation
  have h_skew (a : 𝓞 E) : star (ι * a) = -(ι * a) ↔ star a = a := by
    rw [star_mul', hι_star, neg_mul, neg_inj, mul_right_inj' hι_unit.ne_zero]
  have h_real (a : 𝓞 E) :
      star a = a ↔ ∃ a₀ : 𝓞 E⁺, algebraMap (𝓞 E⁺) (𝓞 E) a₀ = a := by
    rw [star_eq_ringOfIntegersComplexConj, ringOfIntegersComplexConj_eq_self_iff,
      Set.mem_range]
  have h_coe (a₀ : 𝓞 E⁺) :
      ((ι * algebraMap (𝓞 E⁺) (𝓞 E) a₀ : 𝓞 E) : E) = (ι : E) * ((a₀ : E⁺) : E) := by
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]
    rw [← IsScalarTower.algebraMap_apply (𝓞 E⁺) (𝓞 E) E,
      IsScalarTower.algebraMap_apply (𝓞 E⁺) E⁺ E, Algebra.algebraMap_ofSubsemiring_apply]
  have h_val (a₀ : 𝓞 E⁺) : (fun v ↦ t v * (φ v ((ι * algebraMap (𝓞 E⁺) (𝓞 E) a₀ : 𝓞 E) : E)).im) =
      fun v ↦ t v * ((φ v (ι : E)).im * (v.embedding ((a₀ : E⁺) : E)).re) := by
    funext v
    rw [h_coe, map_mul, Complex.mul_im, hι_re, zero_mul, zero_add,
      re_apply_eq_re_embedding (hφ v)]
  rw [mem_skewImLattice]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨a, rfl⟩ : ι ∣ s := hι_unit.dvd
    obtain ⟨a₀, rfl⟩ := (h_real a).1 ((h_skew a).1 hs)
    exact ⟨a₀, (h_val a₀).symm⟩
  · rintro ⟨a₀, rfl⟩
    exact ⟨_, (h_skew _).2 ((h_real _).2 ⟨a₀, rfl⟩), h_val a₀⟩

end General

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {φ : InfinitePlace E → E →+* ℂ}

local notation3 "E⁺" => maximalRealSubfield E

/-- If `ι` is a unit with `star ι = -ι` and each `φ_v` is an embedding at `v`, then
`∏ v, |Im φ_v(ι)| = 1`: here `φ_v(ι)` is purely imaginary, so `|Im φ_v(ι)| = v ι`, and
`(∏ v, v ι)² = |N_{E/ℚ}(ι)| = 1` as every place of `E` is complex. -/
theorem prod_abs_im_apply_eq_one (hφ : ∀ v, InfinitePlace.mk (φ v) = v) {ι : 𝓞 E}
    (hι_unit : IsUnit ι) (hι_star : star ι = -ι) : ∏ v, |(φ v (ι : E)).im| = 1 := by
  have hι_im (v : InfinitePlace E) : |(φ v (ι : E)).im| = v (ι : E) := by
    rw [Complex.abs_im_eq_norm.2 (re_complexEmbedding_eq_zero_of_complexConj_eq_neg
      (complexConj_coe_eq_neg hι_star) _)]
    conv_rhs => rw [← hφ v, InfinitePlace.apply]
  have h := InfinitePlace.prod_eq_abs_norm (ι : E)
  simp only [IsTotallyComplex.mult_eq, Finset.prod_pow] at h
  rw [← _root_.NumberField.RingOfIntegers.coe_norm, NumberField.isUnit_iff_norm.1 hι_unit,
    Rat.cast_one] at h
  simp only [hι_im]
  exact (pow_eq_one_iff_of_nonneg (Finset.prod_nonneg fun v _ ↦ apply_nonneg v _)
    two_ne_zero).1 h

/-- Let `ι` be a unit with `star ι = -ι`, let `f` identify the mixed space of `E⁺` with `ℝ^f`
through the real parts of the embeddings, and let `g` multiply the coordinate at `v` by
`t v * Im φ_v(ι)`. Then the `ℤ`-span of the image under `g ∘ f` of the lattice basis of `E⁺` is
`skewImLattice φ t`. -/
private theorem mem_span_map_latticeBasis_iff (hφ : ∀ v, InfinitePlace.mk (φ v) = v) {ι : 𝓞 E}
    (hι_unit : IsUnit ι) (hι_star : star ι = -ι) {t : InfinitePlace E → ℝ}
    (f : mixedEmbedding.mixedSpace E⁺ ≃ₗ[ℝ] (InfinitePlace E → ℝ))
    (hf : ∀ a : E⁺, f (mixedEmbedding E⁺ a) = fun v ↦ (v.embedding (a : E)).re)
    (g : (InfinitePlace E → ℝ) ≃ₗ[ℝ] (InfinitePlace E → ℝ))
    (hg : ∀ y, g y = fun v ↦ t v * (φ v (ι : E)).im * y v) (l : InfinitePlace E → ℝ) :
    l ∈ Submodule.span ℤ (Set.range (((mixedEmbedding.latticeBasis E⁺).map f).map g)) ↔
      l ∈ skewImLattice φ t := by
  have hf_span : Submodule.span ℤ (Set.range ((mixedEmbedding.latticeBasis E⁺).map f)) =
      (mixedEmbedding.integerLattice E⁺).map (f.restrictScalars ℤ : _ →ₗ[ℤ] _) := by
    simp_rw [← mixedEmbedding.span_latticeBasis, Submodule.map_span, LinearEquiv.coe_toLinearMap,
      LinearEquiv.restrictScalars_apply, Module.Basis.coe_map, Set.range_comp]
  rw [← ZSpan.map _ g, hf_span,
    mem_skewImLattice_iff_exists_maximalRealSubfield hφ hι_unit hι_star]
  simp only [Submodule.mem_map, LinearMap.mem_range, exists_exists_eq_and]
  refine exists_congr fun a ↦ ?_
  simp only [LinearEquiv.restrictScalars_toLinearMap, AlgHom.toLinearMap_apply,
    RingHom.toIntAlgHom_coe, RingHom.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_toLinearMap, hf, hg, RingOfIntegers.coe_eq_algebraMap, mul_assoc]

open scoped Classical in
/-- Let `ι` be a unit with `star ι = -ι` and let all `t v` be nonzero. Then `skewImLattice φ t`
has a bounded measurable fundamental domain `F` of volume `∏ v, |t v| * √|d_{E⁺}|`, which is also a
strict fundamental domain: every `x` has exactly one translate `l + x` in `F`. -/
theorem exists_fundamentalDomain_skewImLattice (hφ : ∀ v, InfinitePlace.mk (φ v) = v) {ι : 𝓞 E}
    (hι_unit : IsUnit ι) (hι_star : star ι = -ι) {t : InfinitePlace E → ℝ} (ht : ∀ v, t v ≠ 0) :
    ∃ F : Set (InfinitePlace E → ℝ), MeasurableSet F ∧ Bornology.IsBounded F ∧
      volume.real F = (∏ v, |t v|) * √|(discr E⁺ : ℝ)| ∧
      IsAddFundamentalDomain (skewImLattice φ t) F volume ∧
      ∀ x, ∃! l : skewImLattice φ t, (l : InfinitePlace E → ℝ) + x ∈ F := by
  -- the lattice is the Minkowski lattice of `E⁺`, identified with `ℝ^f` by `f`, rescaled by the
  -- diagonal entries `t v * Im φ_v(ι)`, where `φ_v(ι)` is purely imaginary
  obtain ⟨f, hf_meas, hf⟩ := exists_measurePreserving_mixedSpace_maximalRealSubfield (E := E)
  have h_prod := prod_abs_im_apply_eq_one hφ hι_unit hι_star
  have hι_ne (v : InfinitePlace E) : (φ v (ι : E)).im ≠ 0 :=
    abs_ne_zero.1 (Finset.prod_ne_zero_iff.1 (h_prod ▸ one_ne_zero) v (Finset.mem_univ v))
  have h_det : (diagonal fun v ↦ t v * (φ v (ι : E)).im).toLin'.det ≠ 0 := by
    simp [Finset.prod_eq_zero_iff, ht, hι_ne]
  let scale := (diagonal fun v ↦ t v * (φ v (ι : E)).im).toLin'.equivOfDetNeZero h_det
  let b₀ : Module.Basis _ ℝ (InfinitePlace E → ℝ) := (mixedEmbedding.latticeBasis E⁺).map f
  let b := b₀.map scale
  have h_lattice := mem_span_map_latticeBasis_iff hφ hι_unit hι_star (t := t) f hf scale
    fun y ↦ funext fun v ↦ by simp [scale, mulVec_diagonal]
  have h_unique (x : InfinitePlace E → ℝ) :
      ∃! l : skewImLattice φ t, l +ᵥ x ∈ fundamentalDomain b :=
    (Equiv.subtypeEquivRight h_lattice).existsUnique_congr_right.1
      (exist_unique_vadd_mem_fundamentalDomain b x)
  refine ⟨fundamentalDomain b, fundamentalDomain_measurableSet b, fundamentalDomain_isBounded b,
    ?_, .mk' (fundamentalDomain_measurableSet b).nullMeasurableSet h_unique, fun x ↦ ?_⟩
  · -- the volume scales by `|det|` and `f` preserves it
    have h_abs_det : |LinearMap.det (scale : (InfinitePlace E → ℝ) →ₗ[ℝ] _)| = ∏ v, |t v| := by
      simp [scale, Finset.abs_prod, abs_mul, Finset.prod_mul_distrib, h_prod]
    have h_pres : volume.real (fundamentalDomain b₀) =
        volume.real (fundamentalDomain (mixedEmbedding.latticeBasis E⁺)) := by
      rw [← hf_meas.measureReal_preimage (fundamentalDomain_measurableSet b₀).nullMeasurableSet,
        ← map_fundamentalDomain, f.injective.preimage_image]
    have h_vol : volume.real (fundamentalDomain b) = (∏ v, |t v|) *
        volume.real (fundamentalDomain (mixedEmbedding.latticeBasis E⁺)) := by
      rw [measureReal_fundamentalDomain b volume b₀, b₀.coe_map scale,
        ← LinearEquiv.coe_toLinearMap, Module.Basis.det_comp,
        Module.Basis.det_self, mul_one, h_abs_det, h_pres]
    rw [h_vol, Measure.real, mixedEmbedding.volume_fundamentalDomain_latticeBasis]
    simp [Int.norm_eq_abs]
  · simpa only [AddSubgroup.vadd_def, vadd_eq_add] using h_unique x

open scoped Classical in
/-- Let `E` have trivial relative different over its maximal real subfield, let `ι` be a unit with
`star ι = -ι` and let all `t v` be nonzero. Then `skewImLattice φ t` has a bounded measurable
fundamental domain `F` of volume `∏ v, |t v| * √√|d_E|`, which is also a strict fundamental
domain. -/
theorem exists_fundamentalDomain_skewImLattice_of_differentIdeal_eq_top
    (hφ : ∀ v, InfinitePlace.mk (φ v) = v) {ι : 𝓞 E} (hι_unit : IsUnit ι) (hι_star : star ι = -ι)
    (hd : differentIdeal (𝓞 E⁺) (𝓞 E) = ⊤) {t : InfinitePlace E → ℝ} (ht : ∀ v, t v ≠ 0) :
    ∃ F : Set (InfinitePlace E → ℝ), MeasurableSet F ∧ Bornology.IsBounded F ∧
      volume.real F = (∏ v, |t v|) * √√|(discr E : ℝ)| ∧
      IsAddFundamentalDomain (skewImLattice φ t) F volume ∧
      ∀ x, ∃! l : skewImLattice φ t, (l : InfinitePlace E → ℝ) + x ∈ F := by
  have h_discr : |(discr E : ℝ)| = (discr E⁺ : ℝ) ^ 2 := by
    exact_mod_cast abs_discr_eq_discr_maximalRealSubfield_sq_of_differentIdeal_eq_top hd
  rw [h_discr, Real.sqrt_sq_eq_abs]
  exact exists_fundamentalDomain_skewImLattice hφ hι_unit hι_star ht

end TauCeti.NumberField.IsCMField
