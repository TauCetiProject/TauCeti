/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Elements of spectral radius zero, and closed sets avoiding the spectrum

The spectral radius of an element vanishes exactly when its quasispectrum, or in a unital
algebra its spectrum, is contained in `{0}`. In a complex Banach algebra these are the
quasinilpotent elements, by Gelfand's formula. Both statements are algebraic: they need a
norm only on the scalars, and no completeness.

For the same reason a nonunital algebra homomorphism, with no continuity assumption, does not
increase spectral radii: it can only shrink quasispectra.

Finally, in a normed algebra with summable geometric series, such as a complete one, a closed set
avoiding the spectrum of an element also avoids the spectra of all nearby elements
(`spectrum.eventually_disjoint_of_isClosed`), a consequence of the upper hemicontinuity of the
spectrum; over any normed field the same holds for compact subsets of the resolvent set
(`IsCompact.eventually_subset_resolventSet`), since invertibility is an open condition, and on
such a set the resolvents of nearby elements converge uniformly
(`IsCompact.tendstoUniformlyOn_resolvent`). Moreover the spectrum of an element `k` lies within
`‖k - 1‖` of `1` (`spectrum.norm_sub_one_le_of_mem`).
When the algebra also carries an isometric star involution, the spectrum of `a + star a` lies
within `2 * ‖a - 1‖` of `2` (`spectrum.norm_sub_two_le_of_mem_add_star`), so its real spectrum
is strictly positive whenever `‖a - 1‖ < 1` (`spectrum.pos_of_mem_add_star_of_norm_sub_one_lt`).
We also record injectivity and zero-character characterizations for
`NonUnitalAlgHom.toStrongDual`.

## Main results

* `TauCeti.spectralRadius_eq_zero_iff` and
  `TauCeti.spectralRadius_eq_zero_iff_spectrum_subset_singleton_zero`: spectral radius vanishes
  iff the (quasi)spectrum lies in `{0}`.
* `TauCeti.spectralRadius_lt_iff_of_isCompact`: a positive strict upper bound on the norms of
  all points of a compact spectrum is a strict upper bound on the spectral radius, and conversely.
* `TauCeti.spectralRadius_lt_of_isCompact_of_isUnit`: a compact spectrum has spectral radius less
  than `r > 0` when `μ - a` is invertible for every `μ` with `r ≤ ‖μ‖ₑ`.
* `NonUnitalAlgHom.spectralRadius_apply_le`: nonunital algebra homomorphisms do not increase
  spectral radii.
* `spectrum.eventually_disjoint_of_isClosed`: upper hemicontinuity for closed sets avoiding the
  spectrum, over a proper field of scalars.
* `IsCompact.eventually_subset_resolventSet`: a compact subset of the resolvent set of `a` lies in
  the resolvent sets of all elements near `a`, over any normed field.
* `IsCompact.tendstoUniformlyOn_resolvent`: resolvents of nearby elements converge uniformly on
  compact subsets of the resolvent set.
* `spectrum.norm_sub_one_le_of_mem`: `‖t - 1‖ ≤ ‖k - 1‖` for `t ∈ spectrum 𝕜 k`.
* `spectrum.norm_sub_two_le_of_mem_add_star`: `‖t - 2‖ ≤ 2 * ‖a - 1‖` for
  `t ∈ spectrum 𝕜 (a + star a)`.
* `spectrum.pos_of_mem_add_star_of_norm_sub_one_lt`: `0 < t` for `t ∈ spectrum ℝ (a + star a)`
  when `‖a - 1‖ < 1`.

## Provenance

* `IsCompact.eventually_subset_resolventSet` generalizes D. Boffi, *Finite element approximation
  of eigenvalue problems*, Acta Numerica 19 (2010), Theorem 9.1, from norm-convergent sequences of
  operators to neighbourhoods of an element of a normed algebra.
* `spectrum.norm_sub_two_le_of_mem_add_star` and `spectrum.pos_of_mem_add_star_of_norm_sub_one_lt`
  generalize `pos_of_mem_spectrum_add_star` from
  `grh/src/Lib/General/LinearAlgebra/MatricesNearIdentity.lean` of
  [grh-lean](https://github.com/lsernau/grh-lean) (commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

variable {𝕜 A : Type*} [NormedField 𝕜]

/-- The spectral radius of an element vanishes exactly when its quasispectrum is contained
in `{0}`. -/
theorem spectralRadius_eq_zero_iff [NonUnitalRing A] [Module 𝕜 A] {a : A} :
    spectralRadius 𝕜 a = 0 ↔ quasispectrum 𝕜 a ⊆ {0} := by
  simp [spectralRadius_def, Set.subset_def]

/-- In a unital algebra, the spectral radius of an element vanishes exactly when its spectrum
is contained in `{0}`. -/
theorem spectralRadius_eq_zero_iff_spectrum_subset_singleton_zero [Ring A] [Algebra 𝕜 A]
    {a : A} :
    spectralRadius 𝕜 a = 0 ↔ spectrum 𝕜 a ⊆ {0} := by
  rw [spectralRadius_eq_zero_iff, quasispectrum_eq_spectrum_union_zero, Set.union_subset_iff,
    and_iff_left subset_rfl]

open scoped ENNReal in
/-- For a compact spectrum and a positive bound `r`, the spectral radius is less than `r`
exactly when every spectral value has norm less than `r`. The spectrum may be empty. -/
theorem spectralRadius_lt_iff_of_isCompact [Ring A] [Algebra 𝕜 A] {a : A} {r : ℝ≥0∞}
    (hr : 0 < r) (hs : IsCompact (spectrum 𝕜 a)) :
    spectralRadius 𝕜 a < r ↔ ∀ z ∈ spectrum 𝕜 a, ‖z‖ₑ < r := by
  -- Adjoining zero gives a nonempty compact set without changing the bound.
  rw [spectralRadius_def, quasispectrum_eq_spectrum_union_zero, ← sSup_image,
    (hs.union isCompact_singleton).sSup_lt_iff_of_continuous (by simp)
      continuous_eNorm.continuousOn]
  simp [hr]

open scoped ENNReal in
/-- For a compact spectrum and a positive bound `r`, the spectral radius is less than `r` when
`μ - a` is invertible for every scalar `μ` with `r ≤ ‖μ‖ₑ`. -/
theorem spectralRadius_lt_of_isCompact_of_isUnit [Ring A] [Algebra 𝕜 A] {a : A} {r : ℝ≥0∞}
    (hr : 0 < r) (hs : IsCompact (spectrum 𝕜 a))
    (h : ∀ μ : 𝕜, r ≤ ‖μ‖ₑ → IsUnit (algebraMap 𝕜 A μ - a)) :
    spectralRadius 𝕜 a < r :=
  (spectralRadius_lt_iff_of_isCompact hr hs).mpr fun μ hμ ↦
    lt_of_not_ge fun hle ↦ spectrum.mem_iff.mp hμ (h μ hle)

end TauCeti

namespace NonUnitalAlgHom

/-- A nonunital algebra homomorphism, not assumed continuous, does not increase spectral radii,
since it can only shrink quasispectra. -/
theorem spectralRadius_apply_le {F 𝕜 A B : Type*} [NormedField 𝕜]
    [NonUnitalRing A] [NonUnitalRing B] [Module 𝕜 A] [Module 𝕜 B] [FunLike F A B]
    [NonUnitalAlgHomClass F 𝕜 A B] (φ : F) (a : A) :
    spectralRadius 𝕜 (φ a) ≤ spectralRadius 𝕜 a :=
  biSup_mono fun _ hk ↦ NonUnitalAlgHom.quasispectrum_apply_subset φ a hk

section StrongDual

variable {𝕜 A : Type*} [NormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [HasSummableGeomSeries A]

/-- `NonUnitalAlgHom.toStrongDual` is injective. -/
theorem toStrongDual_injective :
    Function.Injective (toStrongDual (𝕜 := 𝕜) (A := A)) := fun _ _ h =>
  DFunLike.ext _ _ fun a => congrArg (fun f : StrongDual 𝕜 A => f a) h

@[simp]
theorem toStrongDual_inj {φ ψ : A →ₙₐ[𝕜] 𝕜} :
    φ.toStrongDual = ψ.toStrongDual ↔ φ = ψ :=
  toStrongDual_injective.eq_iff

@[simp]
theorem toStrongDual_zero :
    (0 : A →ₙₐ[𝕜] 𝕜).toStrongDual = 0 := by
  ext; simp

@[simp]
theorem toStrongDual_eq_zero {φ : A →ₙₐ[𝕜] 𝕜} :
    φ.toStrongDual = 0 ↔ φ = 0 := by
  rw [← toStrongDual_zero, toStrongDual_inj]

end StrongDual

end NonUnitalAlgHom

open Topology in
/-- If a closed set avoids the spectrum of an element of a normed algebra with summable geometric
series (for instance a complete one), it avoids the spectra of all nearby elements: the spectrum is
upper hemicontinuous. -/
theorem spectrum.eventually_disjoint_of_isClosed {𝕜 A : Type*} [NormedField 𝕜] [ProperSpace 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [HasSummableGeomSeries A] {F : Set 𝕜} (hF : IsClosed F)
    {a : A} (h : Disjoint F (spectrum 𝕜 a)) : ∀ᶠ b in 𝓝 a, Disjoint F (spectrum 𝕜 b) := by
  have hmem : Fᶜ ∈ 𝓝ˢ (spectrum 𝕜 a) := hF.isOpen_compl.mem_nhdsSet.2 h.subset_compl_left
  filter_upwards [(upperHemicontinuous_spectrum 𝕜 A).upperHemicontinuousAt a _ hmem] with b hb
  exact Set.subset_compl_iff_disjoint_left.mp (subset_of_mem_nhdsSet hb)

open Topology in
/-- A compact subset of the resolvent set of `a` lies in the resolvent sets of all nearby
elements (no spurious modes). Unlike `spectrum.eventually_disjoint_of_isClosed`, this needs no
properness of the scalar field. It generalizes the statement for a norm-convergent sequence of
operators in D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19
(2010), Theorem 9.1. -/
theorem IsCompact.eventually_subset_resolventSet {𝕜 A : Type*} [NormedField 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [HasSummableGeomSeries A] {K : Set 𝕜} (hK : IsCompact K)
    {a : A} (h : K ⊆ resolventSet 𝕜 a) : ∀ᶠ b in 𝓝 a, K ⊆ resolventSet 𝕜 b := by
  refine hK.eventually_forall_of_forall_eventually (P := fun b z ↦ z ∈ resolventSet 𝕜 b) ?_
  intro z hz
  have hc : Continuous (fun p : A × 𝕜 ↦ algebraMap 𝕜 A p.2 - p.1) := by fun_prop
  exact (Units.isOpen.preimage hc).eventually_mem (x := (a, z)) (h hz)

open Filter Topology in
/-- **Uniform convergence of resolvents.** On a compact subset `K` of the resolvent set of `a`, the
resolvents of elements near `a` converge uniformly to the resolvent of `a`. By
`IsCompact.eventually_subset_resolventSet`, `K` also lies in the resolvent sets of the nearby
elements. -/
theorem IsCompact.tendstoUniformlyOn_resolvent {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [HasSummableGeomSeries A] {a : A} {K : Set 𝕜} (hK : IsCompact K)
    (h : K ⊆ resolventSet 𝕜 a) :
    TendstoUniformlyOn (fun b : A ↦ resolvent b) (resolvent a) (𝓝 a) K := by
  set s := {b : A | K ⊆ resolventSet 𝕜 b}
  have hs : s ∈ 𝓝 a := hK.eventually_subset_resolventSet h
  have hcont : ContinuousOn (fun p : A × 𝕜 ↦ resolvent p.1 p.2) (s ×ˢ K) := by
    rintro ⟨b, z⟩ ⟨hb, hz⟩
    have hu := spectrum.mem_resolventSet_iff.1 (hb hz)
    refine ContinuousAt.continuousWithinAt ?_
    exact (NormedRing.inverse_continuousAt hu.unit).comp_of_eq (by fun_prop) hu.unit_spec.symm
  intro u hu
  obtain ⟨v, hv, hvu⟩ := hK.mem_uniformity_of_prod (f := fun b z ↦ resolvent b z) hcont
    (mem_of_mem_nhds hs) (symm_le_uniformity hu)
  rw [nhdsWithin_eq_nhds.2 hs] at hv
  exact Filter.mem_of_superset hv fun b hb z hz ↦ hvu b hb z hz

/-- The spectrum of an element `k` of a normed algebra with summable geometric series (for instance
a complete one) lies within `‖k - 1‖` of `1`. -/
theorem spectrum.norm_sub_one_le_of_mem {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [HasSummableGeomSeries A] {k : A} {t : 𝕜} (ht : t ∈ spectrum 𝕜 k) :
    ‖t - 1‖ ≤ ‖k - 1‖ := by
  have h : t - 1 ∈ spectrum 𝕜 (k - algebraMap 𝕜 A 1) := by
    rw [← spectrum.sub_singleton_eq]
    exact Set.sub_mem_sub ht rfl
  rw [map_one] at h
  exact spectrum.norm_le_norm_of_mem h

/-- In a normed star-algebra with summable geometric series and isometric star, every spectral value
of `a + star a` lies within `2 * ‖a - 1‖` of `2`. -/
theorem spectrum.norm_sub_two_le_of_mem_add_star {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [HasSummableGeomSeries A] [StarRing A] [NormedStarGroup A] {a : A} {t : 𝕜}
    (ht : t ∈ spectrum 𝕜 (a + star a)) :
    ‖t - 2‖ ≤ 2 * ‖a - 1‖ := by
  have h : t - 2 ∈ spectrum 𝕜 (a + star a - algebraMap 𝕜 A 2) := by
    rw [← spectrum.sub_singleton_eq]
    exact Set.sub_mem_sub ht rfl
  have hsub : a + star a - algebraMap 𝕜 A 2 = (a - 1) + star (a - 1) := by
    rw [map_ofNat, star_sub, star_one, ← one_add_one_eq_two]
    abel
  rw [hsub] at h
  calc ‖t - 2‖ ≤ ‖(a - 1) + star (a - 1)‖ := spectrum.norm_le_norm_of_mem h
    _ ≤ ‖a - 1‖ + ‖star (a - 1)‖ := norm_add_le _ _
    _ = 2 * ‖a - 1‖ := by rw [norm_star, two_mul]

/-- In a real normed star-algebra with summable geometric series and isometric star, if
`‖a - 1‖ < 1`, then every element of `spectrum ℝ (a + star a)` is strictly positive. -/
theorem spectrum.pos_of_mem_add_star_of_norm_sub_one_lt {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [HasSummableGeomSeries A] [StarRing A] [NormedStarGroup A] {a : A}
    (ha : ‖a - 1‖ < 1) {t : ℝ} (ht : t ∈ spectrum ℝ (a + star a)) :
    0 < t := by
  have h : |t - 2| ≤ 2 * ‖a - 1‖ := by
    simpa only [Real.norm_eq_abs] using spectrum.norm_sub_two_le_of_mem_add_star ht
  linarith [(abs_le.1 h).1]
