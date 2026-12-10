/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Invariants
public import TauCeti.Examples.Dynamics.HardSphere.Contact.Scatter

/-!
# Examples: momentum and energy under contact scattering and reversal

At the outgoing contact state of `TauCeti.Examples.HardSphere.outgoing` (`ε = 1`, `x₀ = (1, 0)`,
`x₁ = 0`, `v₀ = (1, 0)`, `v₁ = 0`) the total momentum is `P = (1, 0)` and the kinetic energy is
`H = 1/2` (`TauCeti.Examples.HardSphere.totalMomentum_outgoing`,
`TauCeti.Examples.HardSphere.kineticEnergy_outgoing`, obtained from the reversed state through the
general reversal laws).

* The reversed velocities `(0, (−1, 0))` have `P = (−1, 0)` and `H = 1/2`
  (`TauCeti.Examples.HardSphere.totalMomentum_reversal_outgoing`,
  `TauCeti.Examples.HardSphere.kineticEnergy_reversal_outgoing`).
* The contact scattering without the sign, `σ_M V = (0, (1, 0))`, keeps `P = (1, 0)`
  (`TauCeti.Examples.HardSphere.totalMomentum_contactScatter_outgoing`): the sign in `ℛ` is what
  reverses the momentum.
-/

public section

noncomputable section

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere

/-- **Check: the reversal reverses the momentum**: the reversed velocities `(0, (−1, 0))` have
`P = (−1, 0)`. -/
theorem totalMomentum_reversal_outgoing :
    totalMomentum (fun i ↦ (reversal 2 1 outgoing i).2) = -e₀ := by
  obtain ⟨h₀, h₁⟩ := reversal_outgoing
  rw [totalMomentum_def, Fin.sum_univ_two, h₀, h₁]
  simp

/-- **Check: the reversal keeps the energy**: the reversed velocities have `H = 1/2`. -/
theorem kineticEnergy_reversal_outgoing :
    kineticEnergy (fun i ↦ (reversal 2 1 outgoing i).2) = 1 / 2 := by
  obtain ⟨h₀, h₁⟩ := reversal_outgoing
  rw [kineticEnergy_def, Fin.sum_univ_two, h₀, h₁]
  simp

/-- The total momentum of the outgoing contact state is `(1, 0)`, read off from that of its
reversal by `TauCeti.HardSphere.totalMomentum_reversal`. -/
theorem totalMomentum_outgoing : totalMomentum (fun i ↦ (outgoing i).2) = e₀ := by
  have h := totalMomentum_reversal (d := 2) 1 outgoing
  rwa [totalMomentum_reversal_outgoing, neg_inj, eq_comm] at h

/-- The kinetic energy of the outgoing contact state is `1/2`, read off from that of its
reversal by `TauCeti.HardSphere.kineticEnergy_reversal`. -/
theorem kineticEnergy_outgoing : kineticEnergy (fun i ↦ (outgoing i).2) = 1 / 2 := by
  rw [← kineticEnergy_reversal (d := 2) 1, kineticEnergy_reversal_outgoing]

/-- **Check: the sign is needed.** The contact scattering alone, `σ_M V = (0, (1, 0))`, keeps
`P = (1, 0)`. -/
theorem totalMomentum_contactScatter_outgoing :
    totalMomentum (fun i ↦ (contactScatter 2 1 outgoing i).2) = e₀ := by
  obtain ⟨h₀, h₁⟩ := contactScatter_outgoing
  simp [totalMomentum_def, Fin.sum_univ_two, h₀, h₁]

end TauCeti.Examples.HardSphere
