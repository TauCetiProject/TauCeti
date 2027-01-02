/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Involution
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Cartan.Basic
import TauCeti.GroupTheory.DoubleCoset.Inv

/-!
# The Chevalley involution and the Cartan decomposition

Let `O` be a discrete valuation ring with fraction field `K`, and `𝒢` the split semisimple Chevalley
group scheme of a Chevalley datum. By the Cartan decomposition, `𝒢(K)` is the union of the double
cosets `𝒢(O) π^l 𝒢(O)` of the cocharacters `l` of the split torus. The Chevalley involution `τ` maps
`𝒢(O)` to itself and inverts the torus. So `τ g⁻¹` lies in the double coset of `g` for every `g`.
This is the condition on `τ` in Gelfand's trick. Unlike the opposition by the longest Weyl element,
`τ` needs no assumption on the type or the isogeny class.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.exists_chevalleyInvolution_inv_eq_mul_mul`:
  `τ g⁻¹ ∈ 𝒢(O) g 𝒢(O)` for every `g ∈ 𝒢(K)`.

## References

* J. Tits, *Reductive groups over local fields*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), §3.3.3.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
  {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

/-- The homomorphism `𝒢(O) → 𝒢(K)`. -/
local notation "φ" => GeneralLinear.IntegralPointsPresentation.map (pointsPresentation D O)
  (pointsPresentation D K) (algebraMap O K)

/-- **Gelfand's double coset condition for a split Chevalley group.** Let `O` be a discrete
valuation ring with fraction field `K`, and `τ` the Chevalley involution. Then `τ g⁻¹` lies in
`𝒢(O) g 𝒢(O)` for every `g ∈ 𝒢(K)`. -/
theorem exists_chevalleyInvolution_inv_eq_mul_mul (g : D.points K) :
    ∃ a ∈ (φ).range, ∃ b ∈ (φ).range, D.chevalleyInvolution K g⁻¹ = a * g * b := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hp0 : algebraMap O K p ≠ 0 := by simpa using hp.ne_zero
  obtain ⟨l, -, k, k', rfl⟩ :=
    D.exists_eq_map_mul_torusPoints_zpow_mul_map hp (Units.val_mk0 hp0) g
  refine Subgroup.exists_map_inv_eq_mul_mul_of_mem_doubleCoset (K := (φ).range)
    (τ := (D.chevalleyInvolution K : D.points K →* D.points K)) ?_
    (D.chevalleyInvolution_torusPoints _ _)
    (DoubleCoset.mem_doubleCoset.mpr ⟨_, ⟨k, rfl⟩, _, ⟨k', rfl⟩, rfl⟩)
  rintro _ ⟨x, rfl⟩
  exact ⟨D.chevalleyInvolution O x, (D.chevalleyInvolution_map _ x).symm⟩

end TauCeti.DynkinType.ChevalleyDatum
