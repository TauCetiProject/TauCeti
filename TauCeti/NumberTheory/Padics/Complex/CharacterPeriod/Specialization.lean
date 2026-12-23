/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.CharacterPeriod.Basic
public import TauCeti.NumberTheory.Padics.Complex.FontaineTheta

/-!
# Specializing an unramified character period to the p-adic complex numbers

The Witt-vector period for a character trivial on inertia near the identity specializes via
Fontaine's theta map to a nonzero period in the p-adic complex numbers. On the open subgroup
fixing the coefficient ring, the tensor Galois action on the Witt-vector factor agrees under
theta with the usual Galois action on the p-adic complex numbers.

This provides the period existence direction of the local character criterion near the
identity, using the existing construction of unramified Witt-vector periods in
`TauCeti.NumberTheory.Padics.Complex.CharacterPeriod.Basic`. A finite image on inertia implies
triviality on inertia near the identity by continuity of the character.

## Main results

* `TauCeti.PadicComplexInt.exists_padicComplex_period_of_character`: a nonzero p-adic complex
  period for a continuous character trivial on inertia near the identity.
* `TauCeti.PadicComplexInt.exists_padicComplex_period_of_finite_inertia_character`: the same
  conclusion for a continuous character with finite image on inertia.

## Provenance

The theta specialization adapts `New.Period.exists_period_of_character` in
`src/Lib/PadicHodge/Characters.lean` of `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
The finite-inertia corollary is proved here using the finite-image neighborhood argument.

## References

* B. Conrad, *Lifting global representations with local properties* (preprint, 2011), Appendix B.
* J.-P. Serre, *Abelian `ℓ`-adic representations and elliptic curves* (1968), III, Appendix.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory*, Theorem 2.2.7
  and §14.
-/

public section

open Filter Topology TensorProduct
open scoped TensorProduct WittVector

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

/-- A continuous character trivial on inertia near the identity has a nonzero period in
the p-adic complex numbers, transforming by the inverse character near the identity. -/
theorem exists_padicComplex_period_of_character
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : IsOpenEmbedding j)
    {ν : Γ →* (PadicAlgCl p)ˣ} (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1) :
    ∃ y : ℂ_[p], y ≠ 0 ∧ ∀ᶠ g : Γ in 𝓝 1,
      j g • y = algebraMap (PadicAlgCl p) ℂ_[p] (ν g⁻¹ : PadicAlgCl p) * y := by
  obtain ⟨O, z, hz, -, hrel⟩ := exists_period_of_character hj hν hν_inertia
  let y := fontaineThetaTensor O z
  refine ⟨y, (hz.map (fontaineThetaTensor O)).ne_zero, ?_⟩
  have hj₁ : ContinuousAt j (1 : Γ) := hj.continuous.continuousAt
  have hfix₁ : ∀ᶠ s in 𝓝 (j 1), ∀ o : O.val, s (o : PadicAlgCl p) = (o : PadicAlgCl p) := by
    simpa only [map_one] using O.eventually_fixed
  have hfix : ∀ᶠ g : Γ in 𝓝 1, ∀ o : O.val, j g (o : PadicAlgCl p) = o :=
    hj₁.eventually hfix₁
  refine (hfix.and hrel).mono ?_
  rintro g ⟨hfix, o, ho, ho'⟩
  calc
    j g • y = fontaineThetaTensor O
        (TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv (j g)).toRingHom) z) :=
      (fontaineThetaTensor_mapTensor_eq_smul_of_fixed_coeffRing O (j g) hfix z).symm
    _ = _ := by
      rw [ho, map_mul, fontaineThetaTensor_one_tmul, ho']

/-- A continuous character with finite image on inertia has a nonzero period in the p-adic
complex numbers near the identity. -/
theorem exists_padicComplex_period_of_finite_inertia_character
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : IsOpenEmbedding j)
    {ν : Γ →* (PadicAlgCl p)ˣ} (hν : Continuous ν)
    (hfin : (ν '' (j ⁻¹' ((PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : Set _))).Finite) :
    ∃ y : ℂ_[p], y ≠ 0 ∧ ∀ᶠ g : Γ in 𝓝 1,
      j g • y = algebraMap (PadicAlgCl p) ℂ_[p] (ν g⁻¹ : PadicAlgCl p) * y := by
  let I := (PadicAlgCl.integerValuationSubring p).inertiaGroup
    (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
  let S := ν '' (j ⁻¹' (I : Set _))
  have hclosed : IsClosed (S \ {1}) := (hfin.sdiff : (S \ {1}).Finite).isClosed
  have hnhds : (S \ {1})ᶜ ∈ 𝓝 (1 : (PadicAlgCl p)ˣ) :=
    hclosed.isOpen_compl.mem_nhds (by simp)
  have hnear : ν ⁻¹' (S \ {1})ᶜ ∈ 𝓝 (1 : Γ) :=
    hν.continuousAt.preimage_mem_nhds (by simpa only [map_one] using hnhds)
  refine exists_padicComplex_period_of_character hj hν (Filter.mem_of_superset hnear ?_)
  intro g hg hgI
  have hgI' : (j g)⁻¹ ∈ I := by
    exact (ValuationSubring.mem_inertiaGroup_iff _ _).mpr hgI
  have hgI'' : j g ∈ I := by simpa only [inv_inv] using I.inv_mem hgI'
  by_contra hne
  exact hg ⟨⟨g, hgI'', rfl⟩, hne⟩

end TauCeti.PadicComplexInt
