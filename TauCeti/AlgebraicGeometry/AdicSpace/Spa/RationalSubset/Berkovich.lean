/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Berkovich
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Rational

/-!
# Traces of rational subsets of the adic spectrum on the Berkovich spectrum

Let `A` be a seminormed commutative ring and `A⁺` a subring on which every point of the Berkovich
spectrum `M(A)` is at most one. The trace on `M(A)` of a rational subset of `Spa(A, A⁺)` is its
preimage under the map `M(A) → Spa(A, A⁺)` of `TauCeti.Spectrum.toSpa`.

Every rational subspace of `M(A)` is such a trace. If `A` has a pseudouniformiser, the converse
holds: the traces are exactly the rational subspaces, and they are closed. The map
`M(A) → Spa(A, A⁺)` is then usually not continuous, since rational subsets are open in
`Spa(A, A⁺)`.

If some unit of `A` has the same value `c < 1` at every point of `M(A)`, the traces that are
neighborhoods of a point form a basis at this point, and finitely many interiors of traces cover a
given compact set inside a given open set. No base field is assumed. A unit `u` with `ρ u < 1` and
`ρ u * ρ u⁻¹ ≤ 1` for the spectral seminorm `ρ` of `A` has this property, by
`TauCeti.Spectrum.apply_eq_smoothingFun_of_mul_inv_le_one`. An example is `T` in `ℤ_p((T))`, with
the `T`-adic norm.

## Main results

* `TauCeti.Spectrum.preimage_toSpa_rationalSubset`: the trace of `R(T/s)`; its simp form is
  `TauCeti.Spectrum.preimage_toSpa_basicOpenFinset`.
* `TauCeti.Spectrum.IsRationalSubset.exists_mem_spaRationalFamily_preimage_toSpa_eq`: every rational
  subspace of `M(A)` is the trace of a rational subset of `Spa(A, A⁺)`.
* `TauCeti.Spectrum.isRationalSubset_iff_exists_mem_spaRationalFamily_preimage_toSpa_eq`: if `A` has
  a pseudouniformiser, the rational subspaces of `M(A)` are exactly the traces of the rational
  subsets of `Spa(A, A⁺)`.
* `TauCeti.Spectrum.isClosed_preimage_toSpa_of_mem_spaRationalFamily`: if `A` has a
  pseudouniformiser, these traces are closed.
* `TauCeti.Spectrum.nhds_basis_preimage_toSpa_spaRationalFamily`: if a unit has the same value
  `c < 1` at every point, the traces that are neighborhoods of a point form a basis at this point.
* `TauCeti.Spectrum.exists_finite_spaRationalFamily_refinement_of_isCompact`: under the same
  hypothesis, finitely many interiors of traces cover a compact set, subordinate to a given open
  cover.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: Foundations*, arXiv:1301.0792v5 (2015),
  Definitions 2.4.3, 2.4.6, 2.4.8, 2.4.12 and 2.4.14.
-/

public section

open Set Topology

namespace TauCeti.Spectrum

variable {A : Type*} [SeminormedCommRing A] {Aplus : Subring A}
  (h : ∀ x : Spectrum A, ∀ a ∈ Aplus, x a ≤ 1)

/-- The trace of the rational subset `R(T/s)` of `Spa(A, A⁺)` on `M(A)` is given by the same
inequalities. The simp form is `TauCeti.Spectrum.preimage_toSpa_basicOpenFinset`. -/
theorem preimage_toSpa_rationalSubset (T : Finset A) (s : A) :
    (fun x ↦ toSpa x (h x)) ⁻¹'
        (Subtype.val ⁻¹' ValuationSpectrum.rationalSubset Aplus T s) =
      rationalSubset (T : Set A) s := by
  ext x
  have hs : x s ≤ 0 ↔ x s = 0 := ⟨fun hle ↦ hle.antisymm (apply_nonneg x s), fun he ↦ he.le⟩
  simp only [mem_preimage, ValuationSpectrum.mem_rationalSubset_iff, (toSpa x (h x)).property,
    true_and, vle_toSpa, map_zero, hs, mem_rationalSubset_iff, Finset.mem_coe, ne_eq]

/-- The simp form of `TauCeti.Spectrum.preimage_toSpa_rationalSubset`: `simp` first rewrites the
rational subset of `Spa(A, A⁺)` by `TauCeti.ValuationSpectrum.val_preimage_rationalSubset`. -/
@[simp]
theorem preimage_toSpa_basicOpenFinset (T : Finset A) (s : A) :
    (fun x ↦ toSpa x (h x)) ⁻¹' (Subtype.val ⁻¹' ValuationSpectrum.basicOpenFinset T s) =
      rationalSubset (T : Set A) s := by
  rw [← ValuationSpectrum.val_preimage_rationalSubset, preimage_toSpa_rationalSubset]

variable {h} in
/-- Every rational subspace of `M(A)` is the trace of a rational subset of `Spa(A, A⁺)`. The proof
adds the denominator to the numerators, as in Kedlaya–Liu, *Relative p-adic Hodge theory:
Foundations*, Definition 2.4.3. -/
theorem IsRationalSubset.exists_mem_spaRationalFamily_preimage_toSpa_eq {U : Set (Spectrum A)}
    (hU : IsRationalSubset U) :
    ∃ V ∈ ValuationSpectrum.spaRationalFamily Aplus, (fun x ↦ toSpa x (h x)) ⁻¹' V = U := by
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
theorem isRationalSubset_iff_exists_mem_spaRationalFamily_preimage_toSpa_eq {ϖ : A}
    (hϖ : Huber.IsPseudoUniformizer ϖ) {U : Set (Spectrum A)} :
    IsRationalSubset U ↔
      ∃ V ∈ ValuationSpectrum.spaRationalFamily Aplus, (fun x ↦ toSpa x (h x)) ⁻¹' V = U := by
  refine ⟨fun hU ↦ hU.exists_mem_spaRationalFamily_preimage_toSpa_eq, ?_⟩
  rintro ⟨V, hV, rfl⟩
  obtain ⟨T, s, hT, rfl⟩ := ValuationSpectrum.mem_spaRationalFamily_iff.mp hV
  have htop := hϖ.eq_top_of_mem_nhds_zero (hT.mem_nhds (Ideal.zero_mem _))
  rw [preimage_toSpa_rationalSubset]
  exact isRationalSubset_iff.mpr ⟨T, s, T.finite_toSet,
    top_unique (htop.ge.trans (Ideal.span_mono (subset_insert _ _))), rfl⟩

/-- If `A` has a pseudouniformiser, the traces on `M(A)` of the rational subsets of `Spa(A, A⁺)` are
closed. -/
theorem isClosed_preimage_toSpa_of_mem_spaRationalFamily {ϖ : A} (hϖ : Huber.IsPseudoUniformizer ϖ)
    {V : Set (ValuationSpectrum.spa Aplus)} (hV : V ∈ ValuationSpectrum.spaRationalFamily Aplus) :
    IsClosed ((fun x ↦ toSpa x (h x)) ⁻¹' V) :=
  ((isRationalSubset_iff_exists_mem_spaRationalFamily_preimage_toSpa_eq h hϖ).mpr
    ⟨V, hV, rfl⟩).isClosed

variable {u : A} {c : ℝ}

/-- **Rational subsets of the adic spectrum encircle every Berkovich point.** If a unit has the same
value `c < 1` at every point of `M(A)`, the traces of rational subsets of `Spa(A, A⁺)` that are
neighborhoods of `x` form a basis at `x`. -/
theorem nhds_basis_preimage_toSpa_spaRationalFamily (hu : IsUnit u) (hc : c < 1)
    (huc : ∀ x : Spectrum A, x u = c) (x : Spectrum A) :
    (𝓝 x).HasBasis (fun V : Set (ValuationSpectrum.spa Aplus) ↦
      V ∈ ValuationSpectrum.spaRationalFamily Aplus ∧ (fun x ↦ toSpa x (h x)) ⁻¹' V ∈ 𝓝 x)
      (fun V ↦ (fun x ↦ toSpa x (h x)) ⁻¹' V) := by
  refine (nhds_basis_isRationalSubset_of_isUnit hu hc huc x).to_hasBasis' (fun U hU ↦ ?_)
    fun _ hV ↦ hV.2
  obtain ⟨V, hV, rfl⟩ := hU.1.exists_mem_spaRationalFamily_preimage_toSpa_eq (h := h)
  exact ⟨V, ⟨hV, hU.2⟩, Subset.rfl⟩

/-- **Rational subsets of the adic spectrum encircle compact sets.** If a unit has the same value
`c < 1` at every point of `M(A)`, a compact set covered by open sets `W i` is covered by the
interiors of the traces of finitely many rational subsets of `Spa(A, A⁺)`, where each trace is
contained in some `W i`. Compare the covers by interiors in Kedlaya–Liu, *Relative p-adic Hodge
theory: Foundations*, Definition 2.4.14. -/
theorem exists_finite_spaRationalFamily_refinement_of_isCompact (hu : IsUnit u) (hc : c < 1)
    (huc : ∀ x : Spectrum A, x u = c) {ι : Type*} {W : ι → Set (Spectrum A)}
    (ho : ∀ i, IsOpen (W i)) {K : Set (Spectrum A)} (hK : IsCompact K) (hKW : K ⊆ ⋃ i, W i) :
    ∃ S : Finset (Set (ValuationSpectrum.spa Aplus)),
      (∀ V ∈ S, V ∈ ValuationSpectrum.spaRationalFamily Aplus ∧
        ∃ i, (fun x ↦ toSpa x (h x)) ⁻¹' V ⊆ W i) ∧
      K ⊆ ⋃ V ∈ S, interior ((fun x ↦ toSpa x (h x)) ⁻¹' V) := by
  obtain ⟨S, hS, hKS⟩ :=
    exists_finite_isRationalSubset_refinement_of_isCompact hu hc huc ho hK hKW
  have hex (U) (hU : U ∈ S) :
      ∃ V ∈ ValuationSpectrum.spaRationalFamily Aplus, (fun x ↦ toSpa x (h x)) ⁻¹' V = U :=
    (hS U hU).1.exists_mem_spaRationalFamily_preimage_toSpa_eq
  choose! V hV hVU using hex
  classical
  refine ⟨S.image V, ?_, ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun U hU ↦ ⟨hV U hU, by simpa only [hVU U hU] using (hS U hU).2⟩
  · rw [Finset.set_biUnion_finset_image]
    exact hKS.trans (iUnion₂_mono fun U hU ↦ (congrArg interior (hVU U hU)).ge)

end TauCeti.Spectrum
