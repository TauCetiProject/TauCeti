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
  simp only [Prod.ext_iff] at hp
  rw [normalVelocity_def, normalVelocity_def, contactScatter_fst, contactScatter_fst, hp.1, hp.2]
  rcases hν with h0 | h1
  · simp [h0]
  · exact scatter_inner_sub _ h1 _

/-- **The reversal negates the normal relative velocity after contact scattering.** -/
theorem normalVelocity_reversal (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    normalVelocity d ε (reversal d ε Z) i j = -normalVelocity d ε (contactScatter d ε Z) i j := by
  rw [← normalVelocity_neg_snd]
  exact congrArg (normalVelocity d ε · i j)
    (funext fun k ↦ by rw [reversal_apply, contactScatter_fst])

/-- **Contact scattering maps `∂^±(i, j)` into `∂^∓(i, j)`.** -/
theorem mapsTo_contactScatter_signedContact (ε sign : ℝ) (i j : Fin N) :
    MapsTo (contactScatter d ε) (signedContact (X := X) d ε sign i j)
      (signedContact (X := X) d ε (-sign) i j) := by
  intro Z hZ
  obtain ⟨-, hpairs, hsign⟩ := mem_signedContact_iff.1 hZ
  refine mem_signedContact_of_fst_eq (fun k ↦ (contactScatter_fst ε Z k).symm) hZ ?_
  rw [normalVelocity_contactScatter
    (isContactMatching_of_subsingleton (hpairs ▸ subsingleton_singleton))
    (hpairs ▸ mem_singleton _)]
  linarith

/-- **Contact scattering exchanges `∂^+(i, j)` and `∂^−(i, j)`**: the image of `∂^±(i, j)` is
`∂^∓(i, j)`. -/
@[simp]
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
  refine mem_signedContact_of_fst_eq (fun k ↦ by rw [reversal_fst, contactScatter_fst]) hS ?_
  rw [normalVelocity_reversal]
  linarith [(mem_signedContact_iff.1 hS).2.2]

/-- **The reversal maps each boundary piece `∂^±(i, j)` onto itself.** -/
@[simp]
theorem image_reversal_signedContact (ε sign : ℝ) (i j : Fin N) :
    reversal d ε '' signedContact (X := X) d ε sign i j =
      signedContact (X := X) d ε sign i j := by
  refine (mapsTo_reversal_signedContact ε sign i j).image_subset.antisymm fun Z hZ ↦ ?_
  exact ⟨reversal d ε Z, mapsTo_reversal_signedContact ε sign i j hZ, reversal_reversal ε Z⟩

end TauCeti.HardSphere
