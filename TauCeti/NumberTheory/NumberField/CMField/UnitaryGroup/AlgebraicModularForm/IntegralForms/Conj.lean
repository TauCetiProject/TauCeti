/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.Pairing
public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic

/-!
# Transport of integral forms between a prime-adic pair and its conjugate

A prime-adic pair `ι` (`TauCeti.PrimePadicIso`) carries a ring isomorphism
`ι.iso : ℂ ≃+* PadicAlgCl ι.prime`, and its conjugate `ι.conj` keeps the prime and precomposes the
isomorphism with complex conjugation. Integrality of a coinduced function `φ` at the conjugate pair,
`φ ∈ Φ.integralFormsAt μ e ι.conj.prime ι.conj.iso.toRingHom`, is therefore the same condition as
integrality at the original pair along `ι.iso ∘ conj`,
`φ ∈ Φ.integralFormsAt μ e ι.prime (ι.iso.toRingHom.comp (starRingEnd ℂ))`
(`TauCeti.CMType.mem_integralFormsAt_conj_iff`). This identification turns the pairing bound
`TauCeti.CMType.norm_map_inner_le_one_of_mem_integralFormsAt`, which needs a vector integral for
`j ∘ conj` against one integral for `j`, into a bound phrased symmetrically at the pair `ι` and its
conjugate (`TauCeti.CMType.norm_iso_inner_le_one_of_mem_integralFormsAt`), and likewise for the
unweighted class inner product on forms of a fixed level and character
(`TauCeti.CMType.norm_iso_inner_le_one_of_mem_integralFormsOfLevel`).

## Main results

* `TauCeti.CMType.mem_integralFormsAt_conj_iff`: integrality at the conjugate pair is integrality at
  the pair along `ι.iso ∘ conj`.
* `TauCeti.CMType.norm_iso_inner_le_one_of_mem_integralFormsAt`: `‖ι.iso ⟪φ g, φ' g⟫_ℂ‖ ≤ 1` for
  every finite adelic point `g`, when `φ` is integral at `ι.conj` and `φ'` is integral at `ι`, at a
  common base point.
* `TauCeti.CMType.norm_iso_inner_le_one_of_mem_integralFormsOfLevel`: `‖ι.iso ⟪φ, φ'⟫_ℂ‖ ≤ 1` for
  the unweighted class inner product on forms of level `K` and character `χ`, when `φ` is integral
  at `ι.conj` and `φ'` is integral at `ι`, provided `Γ \ G / K` is finite.

## Provenance

This makes explicit the identification of the integral forms at a place with those at its conjugate
that `New.Data.targetLattice` of `New/Reduction/IntegralTargetForms.lean` uses definitionally, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open NumberField Representation TauCeti.DualWeylModule
open TauCeti.finiteAdelicUnitaryGroup
open scoped InnerProductSpace

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  (Φ : CMType E) [DecidableEq (InfinitePlace E)]
  {μ : InfinitePlace E → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
  {e : InfinitePlace E → ℤ}

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e

/-- Integrality of a coinduced function at the conjugate pair `ι.conj` is the same condition as
integrality at `ι` along the embedding `ι.iso ∘ conj`: the conjugate pair keeps the prime
(`TauCeti.PrimePadicIso.conj_prime`) and composes the embedding with complex conjugation. -/
theorem mem_integralFormsAt_conj_iff (ι : PrimePadicIso) (d : finiteAdelicUnitaryGroup E (Fin n))
    {φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)} :
    φ ∈ Φ.integralFormsAt μ e ι.conj.prime ι.conj.iso.toRingHom d ↔
      φ ∈ Φ.integralFormsAt μ e ι.prime (ι.iso.toRingHom.comp (starRingEnd ℂ)) d := by
  -- Unfolding `ι.conj` to the record update exposes the prime as `ι.prime` and the embedding as
  -- `ι.iso` precomposed with `Complex.conjAe`, which is complex conjugation definitionally.
  rw [PrimePadicIso.conj_def]
  exact Iff.rfl

/-- **Pairing integrality at a pair and its conjugate.** If `φ` is integral at the conjugate pair
`ι.conj` and `φ'` is integral at the pair `ι`, at a common base point `d`, then
`‖ι.iso ⟪φ g, φ' g⟫_ℂ‖ ≤ 1` for every finite adelic point `g`. -/
theorem norm_iso_inner_le_one_of_mem_integralFormsAt (ι : PrimePadicIso)
    {d : finiteAdelicUnitaryGroup E (Fin n)}
    {φ φ' : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ)}
    (hφ : φ ∈ Φ.integralFormsAt μ e ι.conj.prime ι.conj.iso.toRingHom d)
    (hφ' : φ' ∈ Φ.integralFormsAt μ e ι.prime ι.iso.toRingHom d)
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    ‖ι.iso ⟪φ.val g, φ'.val g⟫_ℂ‖ ≤ 1 :=
  Φ.norm_map_inner_le_one_of_mem_integralFormsAt ι.prime ι.iso.toRingHom
    ((Φ.mem_integralFormsAt_conj_iff ι d).mp hφ) hφ' g

/-- **Class-pairing integrality at a pair and its conjugate.** Assume there are only finitely many
double cosets `Γ \ G / K`. If the forms `φ` and `φ'` of level `K` and character `χ` are integral at
the conjugate pair `ι.conj` and at the pair `ι` respectively, at a common base point, then their
unweighted class inner product satisfies `‖ι.iso ⟪φ, φ'⟫_ℂ‖ ≤ 1`. -/
theorem norm_iso_inner_le_one_of_mem_integralFormsOfLevel (ι : PrimePadicIso)
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {χ : K →* ℂ}
    [Fintype (DoubleCoset.Quotient
      ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (K : Set (finiteAdelicUnitaryGroup E (Fin n))))]
    {d : finiteAdelicUnitaryGroup E (Fin n)}
    {φ φ' : (X).algebraicModularFormsOfLevel ρ K χ}
    (hφ : φ.val ∈ Φ.integralFormsAt μ e ι.conj.prime ι.conj.iso.toRingHom d)
    (hφ' : φ'.val ∈ Φ.integralFormsAt μ e ι.prime ι.iso.toRingHom d) :
    letI := (X).levelClassNormedAddCommGroup ρ K χ
    letI := (X).levelClassInnerProductSpace ρ K χ
    ‖ι.iso ⟪φ, φ'⟫_ℂ‖ ≤ 1 :=
  Φ.norm_map_levelClassInnerProductSpace_inner_le_one ι.prime ι.iso.toRingHom
    ((Φ.mem_integralFormsAt_conj_iff ι d).mp hφ) hφ'

end TauCeti.CMType
