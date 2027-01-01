/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
public import TauCeti.RingTheory.MvPolynomial.SamuelJet.Semicontinuity
import TauCeti.AlgebraicGeometry.AffineScheme.ClosedPoint

/-!
# Hilbert–Samuel functions on the closed points of a smooth scheme

On a smooth scheme over a characteristic-zero field, the Hilbert–Samuel functions of a
closed subscheme have closed pointwise and lexicographic upper loci on the closed points.
Near each closed point they have finite image and are bounded above by the value at that point.

The closed-point residue extension is allowed to be nontrivial. The completed stalk of the
smooth ambient scheme is the power series ring in its centered étale coordinates. Its Taylor
coefficients are computed by the divided partial derivatives in those coordinates.

References include Bennett, *On the characteristic functions of a local ring*, and
Bierstone–Milman, *Canonical desingularization in characteristic zero by blowing up the
maximum strata of a local invariant*, §§3, 7, and 9.
-/

public section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {k : Type u} [Field k] [hchar : CharZero k] {X : Scheme.{u}}

local notation "𝒞" => {p : X // IsClosed (Set.singleton p)}
local notation "H[" I "," p "]" =>
  Ideal.localQuotientHilbertSamuel (Scheme.IdealSheafData.stalkIdeal I p)

private noncomputable def chartClosedPrime (U : X.affineOpens) (a : {p : 𝒞 // p.val ∈ U.val}) :
    {p : PrimeSpectrum Γ(X, U) // p.asIdeal.IsMaximal} :=
  ⟨U.property.primeIdealOf ⟨a.val.val, a.property⟩,
    U.property.isMaximal_primeIdealOf_of_isClosed_singleton ⟨a.val, a.property⟩ a.val.property⟩

private theorem continuous_chartClosedPrime (U : X.affineOpens) :
    Continuous (chartClosedPrime U) := by
  have h : Continuous (fun a : {p : 𝒞 // p.val ∈ U.val} ↦
      (⟨a.val.val, a.property⟩ : U.val)) :=
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  exact (U.property.isoSpec.hom.continuous.comp h).subtype_mk _

private theorem chartHilbertSamuel_eq (I : X.IdealSheafData) (U : X.affineOpens)
    (a : {p : 𝒞 // p.val ∈ U.val}) :
    H[I,a.val.val] =
      ((I.ideal U).map (algebraMap Γ(X, U)
        (Localization.AtPrime (chartClosedPrime U a).val.asIdeal))).localQuotientHilbertSamuel := by
  funext n
  let := X.presheaf.algebra_section_stalk ⟨a.val.val, a.property⟩
  let := U.property.isLocalization_stalk ⟨a.val.val, a.property⟩
  rw [I.stalkIdeal_eq_map_localization U a.val.val a.property,
    Ideal.localQuotientHilbertSamuel_map_ringEquiv]
  -- The chart map is defined by this prime ideal of the affine open.
  rfl

private theorem isClosed_of_local_affine_cover {s : Set 𝒞}
    (h : ∀ a : 𝒞, ∃ U : X.affineOpens, a.val ∈ U.val ∧
      IsClosed ((Subtype.val : {p : 𝒞 // p.val ∈ U.val} → 𝒞) ⁻¹' s)) : IsClosed s := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun a ha ↦ ?_
  obtain ⟨U, haU, hs⟩ := h a
  let W : Set 𝒞 := {p | p.val ∈ U.val}
  have hw : IsOpen W := U.val.isOpen.preimage continuous_subtypeVal
  let i : W → 𝒞 := Subtype.val
  have hO : IsOpen (i '' (i ⁻¹' s)ᶜ) := hw.isOpenEmbedding_subtypeVal.isOpenMap _ hs.isOpen_compl
  refine Filter.mem_of_superset (hO.mem_nhds ⟨⟨a, haU⟩, ha, rfl⟩) ?_
  rintro _ ⟨b, hb, rfl⟩
  exact hb

variable (I : X.IdealSheafData) (f : X ⟶ Spec (.of k)) [hf : Smooth f]

include hchar hf f

omit hchar in
private theorem isClosed_stalk_hilbertSamuel_of_charts (P : (ℕ → ℕ∞) → Prop)
    (h : ∀ (U : X.affineOpens) (n : ℕ) (z : Fin n → Γ(X, U)),
      let := f.sectionsAlgebra U.val
      ∀ (_hft : Algebra.FiniteType k Γ(X, U))
        (_hz : (MvPolynomial.aeval (R := k) z).toRingHom.FormallyEtale),
          IsClosed {p : {p : PrimeSpectrum Γ(X, U) // p.asIdeal.IsMaximal} |
            P (((I.ideal U).map (algebraMap Γ(X, U)
              (Localization.AtPrime p.val.asIdeal))).localQuotientHilbertSamuel)}) :
    IsClosed {a : 𝒞 | P (H[I,a.val])} := by
  refine isClosed_of_local_affine_cover fun a ↦ ?_
  obtain ⟨U, n, z, ha, hft, hz⟩ := Smooth.exists_isAffineOpen_etale_aeval f a.val
  refine ⟨U, ha, ?_⟩
  have hp := (h U n z hft hz).preimage (continuous_chartClosedPrime U)
  convert hp using 1
  ext q
  simp [chartHilbertSamuel_eq I U q]

/-- Each pointwise Hilbert–Samuel upper locus is closed in the subspace of closed points. -/
theorem isClosed_le_localQuotientHilbertSamuel (b : ℕ → ℕ∞) :
    IsClosed {a : 𝒞 | b ≤ H[I,a.val]} :=
  isClosed_stalk_hilbertSamuel_of_charts I f (b ≤ ·) fun U _ z hft hz ↦ by
    let : Algebra k Γ(X, U) := f.sectionsAlgebra U.val
    let : Algebra.FiniteType k Γ(X, U) := hft
    exact PrimeSpectrum.isClosed_le_localQuotientHilbertSamuel_atPrime_pointwise (I.ideal U) z hz b

/-- A pointwise upper locus on closed points is the trace of an ambient closed subset. -/
theorem exists_isClosed_trace_le_localQuotientHilbertSamuel (b : ℕ → ℕ∞) :
    ∃ Z : Set X, IsClosed Z ∧ (Subtype.val : 𝒞 → X) ⁻¹' Z = {a : 𝒞 | b ≤ H[I,a.val]} := by
  let s : Set X := {p | IsClosed (Set.singleton p)}
  have hi : Topology.IsInducing (Subtype.val : s → X) := Topology.IsInducing.subtypeVal
  exact hi.isClosed_iff.mp (I.isClosed_le_localQuotientHilbertSamuel f b)

/-- Each lexicographic Hilbert–Samuel upper locus is closed in the subspace of closed points. -/
theorem isClosed_le_toLex_localQuotientHilbertSamuel (b : ℕ → ℕ∞) :
    IsClosed {a : 𝒞 | toLex b ≤ toLex (H[I,a.val])} :=
  isClosed_stalk_hilbertSamuel_of_charts I f (fun H ↦ toLex b ≤ toLex H) fun U _ z hft hz ↦ by
    let : Algebra k Γ(X, U) := f.sectionsAlgebra U.val
    let : Algebra.FiniteType k Γ(X, U) := hft
    exact PrimeSpectrum.isClosed_le_toLex_localQuotientHilbertSamuel_atPrime (I.ideal U) z hz b

/-- The Hilbert–Samuel function has finite image on the closed points of a neighborhood of
each closed point. -/
theorem exists_finite_range_localQuotientHilbertSamuel (a : 𝒞) :
    ∃ U : X.Opens, a.val ∈ U ∧
      (Set.range fun p : {p : 𝒞 // p.val ∈ U} ↦ H[I,p.val.val]).Finite := by
  obtain ⟨U, _, z, ha, hft, hz⟩ := Smooth.exists_isAffineOpen_etale_aeval f a.val
  let : Algebra k Γ(X, U) := f.sectionsAlgebra U.val
  let : Algebra.FiniteType k Γ(X, U) := hft
  refine ⟨U.val, ha, (PrimeSpectrum.finite_range_localQuotientHilbertSamuel_atPrime
    (I.ideal U) z hz).subset ?_⟩
  rintro _ ⟨p, rfl⟩
  exact ⟨chartClosedPrime U p, (chartHilbertSamuel_eq I U p).symm⟩

open scoped Topology in
/-- Near each closed point, the Hilbert–Samuel function is pointwise bounded by the value at
that point. -/
theorem eventually_localQuotientHilbertSamuel_le (a : 𝒞) :
    ∀ᶠ p in 𝓝 a, H[I,p.val] ≤ H[I,a.val] := by
  obtain ⟨U, ha, hfin⟩ := I.exists_finite_range_localQuotientHilbertSamuel f a
  let W : Set 𝒞 := {p | p.val ∈ U}
  let i : W → 𝒞 := Subtype.val
  let g (p : W) := H[I,p.val.val]
  have hlocal := TauCeti.eventually_le_of_finite_range_of_isClosed_preimage_Ici g hfin
    (fun b _ ↦ (I.isClosed_le_localQuotientHilbertSamuel f b).preimage continuous_subtypeVal)
    ⟨a, ha⟩
  obtain ⟨O, hO, ho, haO⟩ := mem_nhds_iff.mp hlocal
  have hw : IsOpen W := U.isOpen.preimage continuous_subtypeVal
  have him : IsOpen (i '' O) := hw.isOpenEmbedding_subtypeVal.isOpenMap _ ho
  refine Filter.mem_of_superset (him.mem_nhds ⟨⟨a, ha⟩, haO, rfl⟩) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hO hp

end AlgebraicGeometry.Scheme.IdealSheafData
