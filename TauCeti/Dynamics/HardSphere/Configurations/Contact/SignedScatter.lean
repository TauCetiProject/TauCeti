/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Scatter
public import TauCeti.Dynamics.HardSphere.Configurations.SignedContact

/-!
# Contact scattering and reversal on the boundary pieces

At a contact pair `{i, j}` of a contact matching, the contact scattering `σ_M` replaces
`(v_i, v_j)` by `σ_ν(v_i, v_j)`, which reverses the normal relative velocity
`⟨v_i − v_j, ν_ij⟩` (`TauCeti.HardSphere.normalVelocity_contactScatter`), the normal `ν_ij` being
a unit vector or `0`. Hence `σ_M` exchanges the boundary pieces `∂^+(i, j)` and `∂^−(i, j)`
(`TauCeti.HardSphere.image_contactScatter_signedContact`), and the reversal
`ℛ(X, V) = (X, −σ_M V)`, which negates the scattered velocities once more, maps each piece
`∂^±(i, j)` onto itself (`TauCeti.HardSphere.image_reversal_signedContact`).

## References

* I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: Hard Spheres and
  Short-range Potentials*, §2.1.3.
-/

public section

open Function Set _root_.HardSphere
open scoped InnerProductSpace

namespace TauCeti.HardSphere

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureTheory.MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

/-- **Contact scattering reverses the normal relative velocity** of a contact pair of a contact
matching. -/
theorem normalVelocity_contactScatter {ε : ℝ} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hM : IsContactMatching ε Z) {i j : Fin N} (h : s(i, j) ∈ contactPairs ε Z) :
    normalVelocity d ε (contactScatter d ε Z) i j = -normalVelocity d ε Z i j := by
  have hij : contactPartner ε Z i ≠ i := by
    rw [contactPartner_eq_of_mem hM h]
    exact (mk_mem_contactPairs.1 h).1.symm
  have hν := partnerNormal_eq_zero_or_norm_eq_one (d := d) hij
  rw [partnerNormal_def, contactPartner_eq_of_mem hM h] at hν
  have hp := contactScatter_pair (d := d) hM h
  rw [scatter_apply, Prod.mk.injEq] at hp
  rw [normalVelocity_def, normalVelocity_def, contactScatter_fst, contactScatter_fst, hp.1, hp.2]
  set ν := contactNormal d ε (Z i).1 (Z j).1
  rcases hν with h0 | h1
  · simp [h0]
  · have hνν : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
    rw [show (Z i).2 - ⟪(Z i).2 - (Z j).2, ν⟫_ℝ • ν - ((Z j).2 + ⟪(Z i).2 - (Z j).2, ν⟫_ℝ • ν) =
      ((Z i).2 - (Z j).2) - (2 * ⟪(Z i).2 - (Z j).2, ν⟫_ℝ) • ν by module,
      inner_sub_left, real_inner_smul_left, hνν]
    ring

/-- A phase point whose only contact pair is `{i, j}` has a contact matching. -/
theorem isContactMatching_of_contactPairs_eq_singleton {Y V : Type*} [PseudoMetricSpace Y]
    {ε : ℝ} {Z : Fin N → Y × V} {i j : Fin N}
    (h : contactPairs ε Z = {s(i, j)}) : IsContactMatching ε Z := by
  rw [isContactMatching_iff, h]
  exact pairwise_singleton _ _

/-- **Contact scattering maps `∂^±(i, j)` into `∂^∓(i, j)`.** -/
theorem mapsTo_contactScatter_signedContact (ε sign : ℝ) (i j : Fin N) :
    MapsTo (contactScatter d ε) (signedContact (X := X) d ε sign i j)
      (signedContact (X := X) d ε (-sign) i j) := by
  intro Z hZ
  obtain ⟨hcore, hpairs, hsign⟩ := mem_signedContact_iff.1 hZ
  have hfst : ∀ k, (Z k).1 = (contactScatter d ε Z k).1 := fun k ↦ (contactScatter_fst ε Z k).symm
  refine mem_signedContact_iff.2 ⟨?_, ?_, ?_⟩
  · simpa [mem_hardCoreSet_iff, contactScatter_fst] using hcore
  · rw [← contactPairs_congr hfst, hpairs]
  · rw [normalVelocity_contactScatter (isContactMatching_of_contactPairs_eq_singleton hpairs)
      (hpairs ▸ mem_singleton _)]
    linarith

/-- **Contact scattering exchanges `∂^+(i, j)` and `∂^−(i, j)`**: the image of `∂^±(i, j)` is
`∂^∓(i, j)`. -/
theorem image_contactScatter_signedContact (ε sign : ℝ) (i j : Fin N) :
    contactScatter d ε '' signedContact (X := X) d ε sign i j =
      signedContact (X := X) d ε (-sign) i j := by
  refine (mapsTo_contactScatter_signedContact ε sign i j).image_subset.antisymm fun Z hZ ↦ ?_
  refine ⟨contactScatter d ε Z, ?_, contactScatter_contactScatter ε Z⟩
  simpa using mapsTo_contactScatter_signedContact ε (-sign) i j hZ

/-- **The reversal maps `∂^±(i, j)` into itself.** -/
theorem mapsTo_reversal_signedContact (ε sign : ℝ) (i j : Fin N) :
    MapsTo (reversal d ε) (signedContact (X := X) d ε sign i j)
      (signedContact (X := X) d ε sign i j) := by
  intro Z hZ
  have hS := mapsTo_contactScatter_signedContact ε sign i j hZ
  obtain ⟨hcore, hpairs, hsign⟩ := mem_signedContact_iff.1 hS
  have hfst : ∀ k, (contactScatter d ε Z k).1 = (reversal d ε Z k).1 := fun k ↦ by
    rw [reversal_fst, contactScatter_fst]
  refine mem_signedContact_iff.2 ⟨?_, ?_, ?_⟩
  · simpa [mem_hardCoreSet_iff, contactScatter_fst] using hcore
  · rw [← contactPairs_congr hfst, hpairs]
  · have hv : normalVelocity d ε (reversal d ε Z) i j =
        -normalVelocity d ε (contactScatter d ε Z) i j := by
      rw [normalVelocity_def, normalVelocity_def, reversal_fst, reversal_fst, reversal_snd,
        reversal_snd, contactScatter_fst, contactScatter_fst, neg_sub_neg, ← inner_neg_left,
        neg_sub]
    rw [hv]
    linarith

/-- **The reversal maps each boundary piece `∂^±(i, j)` onto itself.** -/
theorem image_reversal_signedContact (ε sign : ℝ) (i j : Fin N) :
    reversal d ε '' signedContact (X := X) d ε sign i j =
      signedContact (X := X) d ε sign i j := by
  refine (mapsTo_reversal_signedContact ε sign i j).image_subset.antisymm fun Z hZ ↦ ?_
  exact ⟨reversal d ε Z, mapsTo_reversal_signedContact ε sign i j hZ, reversal_reversal ε Z⟩

end TauCeti.HardSphere
