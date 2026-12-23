/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Rational
public import TauCeti.RingTheory.Huber.Normed

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField
import TauCeti.RingTheory.Huber.OpenIdeal

/-!
# Traces of rational subsets of the adic spectrum on the Berkovich spectrum

Let `A` be a seminormed commutative ring and `A⁺` a subring on which every point of the Berkovich
spectrum `M(A)` is at most one. A point of `M(A)` is then a continuous valuation, and this gives a
map `M(A) → Spa(A, A⁺)` of sets. It is usually not continuous: rational subsets are open in
`Spa(A, A⁺)`, but their traces on `M(A)` are closed.

These traces are the rational subspaces of `M(A)`. If some unit of `A` has the same value `c < 1`
at every point of `M(A)`, they form a basis of closed neighborhoods, and finitely many of their
interiors cover a given compact set inside a given open set. No base field is assumed. A unit `u`
with `‖u‖ < 1` and `‖u‖ * ‖u⁻¹‖ ≤ 1` has this property, by
`TauCeti.Spectrum.apply_eq_norm_of_norm_mul_norm_inv_le_one`. An example is `T` in `ℤ_p((T))`, with
the `T`-adic norm.

## Main definitions

* `TauCeti.Spectrum.toSpa`: the map `M(A) → Spa(A, A⁺)`.

## Main results

* `TauCeti.Spectrum.apply_le_one_of_isPowerBounded`: if `A` has a pseudouniformiser, points are at
  most one on power-bounded elements, so `A⁺` can be any subring of `A°`.
* `TauCeti.Spectrum.vle_toSpa`: the valuation of `toSpa x` compares elements by their values at `x`.
* `TauCeti.Spectrum.preimage_toSpa_rationalSubset`: the trace of `R(T/s)`.
* `TauCeti.Spectrum.isRationalSubset_iff_exists_preimage_toSpa_eq`: the rational subspaces of `M(A)`
  are the traces of the rational subsets of `Spa(A, A⁺)`.
* `TauCeti.Spectrum.isClosed_preimage_toSpa`: these traces are closed.
* `TauCeti.Spectrum.nhds_basis_preimage_toSpa`: the traces that are neighborhoods of a point form a
  basis at this point.
* `TauCeti.Spectrum.exists_finset_spaRationalFamily_of_isCompact`: finitely many interiors of
  traces cover a compact set, subordinate to a given open cover.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: Foundations*, arXiv:1301.0792v5 (2015),
  Definitions 2.4.6, 2.4.8 and 2.4.12.
-/

public section

open Set Topology

namespace TauCeti.Spectrum

/-- In a ring with a pseudouniformiser, every point of the Berkovich spectrum is at most one on the
power-bounded elements. -/
theorem apply_le_one_of_isPowerBounded {A : Type*} [SeminormedRing A] {ϖ a : A}
    (hϖ : Huber.IsPseudoUniformizer ϖ) (ha : Huber.IsPowerBounded a) (x : Spectrum A) :
    x a ≤ 1 := by
  obtain ⟨C, hC⟩ := hϖ.isBounded_iff_forall_norm_le.mp (Huber.isPowerBounded_iff.mp ha)
  by_contra! hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hlt
  rw [← map_pow] at hn
  exact hn.not_ge ((x.apply_le_norm _).trans (hC _ (mem_range_self n)))

variable {A : Type*} [SeminormedCommRing A] {Aplus : Subring A}

/-- The map `M(A) → Spa(A, A⁺)` of sets, if every point of `M(A)` is at most one on `A⁺`. It sends
`x` to the pullback of the norm of the completed residue field at `x`. -/
noncomputable def toSpa (h : ∀ x : Spectrum A, ∀ a ∈ Aplus, x a ≤ 1) (x : Spectrum A) :
    ValuationSpectrum.spa Aplus :=
  haveI := x.isUltrametricDist_residueField_of_forall_natCast_le_one
    fun n ↦ h x n (natCast_mem Aplus n)
  ValuationSpectrum.spaComap x.toMulRingSeminorm.residueMap
    (AddMonoidHomClass.continuous_of_bound x.toMulRingSeminorm.residueMap 1
      fun a ↦ by simpa using x.apply_le_norm a)
    Aplus (Huber.powerBoundedSubring x.toMulRingSeminorm.ResidueField)
    (fun a ha ↦ by simpa using h x a ha)
    (ValuationSpectrum.normSpaPoint x.toMulRingSeminorm.ResidueField)

variable (h : ∀ x : Spectrum A, ∀ a ∈ Aplus, x a ≤ 1)

/-- The valuation of `toSpa h x` compares two elements by their values at `x`. -/
@[simp]
theorem vle_toSpa (x : Spectrum A) (a b : A) :
    (toSpa h x).val.toValuativeRel.vle a b ↔ x a ≤ x b := by
  have := x.isUltrametricDist_residueField_of_forall_natCast_le_one
    fun n ↦ h x n (natCast_mem Aplus n)
  rw [toSpa, ValuationSpectrum.spaComap_val, ValuationSpectrum.coe_normSpaPoint,
    ValuationSpectrum.comap_ofValuation, ValuationSpectrum.vle_ofValuation]
  simp only [Valuation.comap_apply, NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnNorm,
    MulRingSeminorm.norm_residueMap, coe_toMulRingSeminorm]

/-- The trace of the rational subset `R(T/s)` of `Spa(A, A⁺)` on `M(A)` is given by the same
inequalities. -/
theorem preimage_toSpa_rationalSubset (T : Finset A) (s : A) :
    toSpa h ⁻¹' (Subtype.val ⁻¹' ValuationSpectrum.rationalSubset Aplus T s) =
      rationalSubset (T : Set A) s := by
  ext x
  have hs : x s ≤ 0 ↔ x s = 0 := ⟨fun hle ↦ hle.antisymm (apply_nonneg x s), fun he ↦ he.le⟩
  simp only [mem_preimage, ValuationSpectrum.mem_rationalSubset_iff, (toSpa h x).property,
    true_and, vle_toSpa, map_zero, hs, mem_rationalSubset_iff, Finset.mem_coe, ne_eq]

variable {h} in
/-- Every rational subspace of `M(A)` is the trace of a rational subset of `Spa(A, A⁺)`. -/
theorem IsRationalSubset.exists_preimage_toSpa_eq {U : Set (Spectrum A)}
    (hU : IsRationalSubset U) :
    ∃ V ∈ ValuationSpectrum.spaRationalFamily Aplus, toSpa h ⁻¹' V = U := by
  classical
  obtain ⟨s, g, hs, hg, rfl⟩ := isRationalSubset_iff.mp hU
  refine ⟨_, ValuationSpectrum.mem_spaRationalFamily_iff.mpr
    ⟨insert g hs.toFinset, g, ?_, rfl⟩, ?_⟩
  · rw [Finset.coe_insert, hs.coe_toFinset, hg]
    exact isOpen_univ
  · rw [ValuationSpectrum.rationalSubset_insert_self, preimage_toSpa_rationalSubset,
      hs.coe_toFinset]

/-- If `A` has a pseudouniformiser, the rational subspaces of `M(A)` are exactly the traces of the
rational subsets of `Spa(A, A⁺)`. -/
theorem isRationalSubset_iff_exists_preimage_toSpa_eq {ϖ : A} (hϖ : Huber.IsPseudoUniformizer ϖ)
    {U : Set (Spectrum A)} :
    IsRationalSubset U ↔
      ∃ V ∈ ValuationSpectrum.spaRationalFamily Aplus, toSpa h ⁻¹' V = U := by
  refine ⟨fun hU ↦ hU.exists_preimage_toSpa_eq, ?_⟩
  rintro ⟨V, hV, rfl⟩
  obtain ⟨T, s, hT, rfl⟩ := ValuationSpectrum.mem_spaRationalFamily_iff.mp hV
  rw [preimage_toSpa_rationalSubset]
  exact isRationalSubset_iff.mpr ⟨T, s, T.finite_toSet, top_unique <|
    (hϖ.eq_top_of_isOpen hT).ge.trans (Ideal.span_mono (subset_insert _ _)), rfl⟩

/-- If `A` has a pseudouniformiser, the traces on `M(A)` of the rational subsets of `Spa(A, A⁺)` are
closed. -/
theorem isClosed_preimage_toSpa {ϖ : A} (hϖ : Huber.IsPseudoUniformizer ϖ)
    {V : Set (ValuationSpectrum.spa Aplus)} (hV : V ∈ ValuationSpectrum.spaRationalFamily Aplus) :
    IsClosed (toSpa h ⁻¹' V) :=
  ((isRationalSubset_iff_exists_preimage_toSpa_eq h hϖ).mpr ⟨V, hV, rfl⟩).isClosed

variable {u : A} {c : ℝ}

/-- **Rational subsets of the adic spectrum encircle every Berkovich point.** If a unit has the same
value `c < 1` at every point of `M(A)`, the traces of rational subsets of `Spa(A, A⁺)` that are
neighborhoods of `x` form a basis at `x`. -/
theorem nhds_basis_preimage_toSpa (hu : IsUnit u) (hc : c < 1) (huc : ∀ x : Spectrum A, x u = c)
    (x : Spectrum A) :
    (𝓝 x).HasBasis (fun V : Set (ValuationSpectrum.spa Aplus) ↦
      V ∈ ValuationSpectrum.spaRationalFamily Aplus ∧ toSpa h ⁻¹' V ∈ 𝓝 x) (toSpa h ⁻¹' ·) := by
  refine ⟨fun W ↦ ⟨fun hW ↦ ?_, fun ⟨_, hV, hsub⟩ ↦ Filter.mem_of_superset hV.2 hsub⟩⟩
  obtain ⟨U, ⟨hU, hx⟩, hsub⟩ :=
    (nhds_basis_isRationalSubset_of_isUnit hu hc huc x).mem_iff.mp hW
  obtain ⟨V, hV, rfl⟩ := hU.exists_preimage_toSpa_eq (h := h)
  exact ⟨V, ⟨hV, hx⟩, hsub⟩

/-- **Rational subsets of the adic spectrum encircle compact sets.** If a unit has the same value
`c < 1` at every point of `M(A)`, a compact set covered by open sets `W i` is covered by the
interiors of the traces of finitely many rational subsets of `Spa(A, A⁺)`, where each trace is
contained in some `W i`. -/
theorem exists_finset_spaRationalFamily_of_isCompact (hu : IsUnit u) (hc : c < 1)
    (huc : ∀ x : Spectrum A, x u = c) {ι : Type*} {W : ι → Set (Spectrum A)}
    (ho : ∀ i, IsOpen (W i)) {K : Set (Spectrum A)} (hK : IsCompact K) (hKW : K ⊆ ⋃ i, W i) :
    ∃ S : Finset (Set (ValuationSpectrum.spa Aplus)),
      (∀ V ∈ S, V ∈ ValuationSpectrum.spaRationalFamily Aplus ∧ ∃ i, toSpa h ⁻¹' V ⊆ W i) ∧
      K ⊆ ⋃ V ∈ S, interior (toSpa h ⁻¹' V) := by
  obtain ⟨S, hS, hKS⟩ := exists_finset_isRationalSubset_of_isCompact hu hc huc ho hK hKW
  have hex (U) (hU : U ∈ S) :
      ∃ V ∈ ValuationSpectrum.spaRationalFamily Aplus, toSpa h ⁻¹' V = U :=
    (hS U hU).1.exists_preimage_toSpa_eq
  choose! V hV hVU using hex
  classical
  refine ⟨S.image V, ?_, hKS.trans <| iUnion₂_subset fun U hU ↦ ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun U hU ↦ ⟨hV U hU, by simpa only [hVU U hU] using (hS U hU).2⟩
  · conv_lhs => rw [← hVU U hU]
    exact subset_biUnion_of_mem (u := fun V ↦ interior (toSpa h ⁻¹' V))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem V hU))

end TauCeti.Spectrum
