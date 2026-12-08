/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum

/-!
# Integrality of weighted class sums

The class sum `S_{Γ,K}(f) = ∑_{Γ g K} f(g) / #Γ_g` (`TauCeti.doubleCosetClassSum`) has the
stabiliser orders `#Γ_g = #(Γ ∩ g K g⁻¹)` as denominators. If `A` is a common multiple of all of
them, then `A • S_{Γ,K}(f)` is a sum of natural multiples of values of `f`, so it lies in every
additive submonoid containing those values (`AddSubmonoid.nsmul_doubleCosetClassSum_mem`).
Classes with infinite stabiliser have weight `0`, so no finiteness assumption is needed.

## Provenance

This is `New.smul_classSum_mem` in `src/Lib/Adelic/Hecke/ClassSums.lean` of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; it descends from
https://github.com/lsernau/grh-lean), used there for `New.Rows.weylGauge_classSum_le_one` in
`src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean`.
-/

public section

open TauCeti

namespace AddSubmonoid

variable {G W : Type*} [Group G] [AddCommGroup W] [Module ℚ W] {Γ K : Subgroup G}

/-- If `A` is a common multiple of the orders of all stabilisers `Γ ∩ g K g⁻¹` and every value of
`f` lies in an additive submonoid `S`, then `A` times the class sum of `f` lies in `S`. -/
theorem nsmul_doubleCosetClassSum_mem (S : AddSubmonoid W) {f : G → W} {A : ℕ}
    (hA : ∀ g, Nat.card (mackeySubgroup g K Γ) ∣ A) (hf : ∀ g, f g ∈ S) :
    A • doubleCosetClassSum Γ K f ∈ S := by
  rw [doubleCosetClassSum_def]
  -- `x ↦ A • x` is additive, so it suffices that `A` times each weighted term lies in `S`.
  refine finsum_induction (fun x ↦ A • x ∈ S) (by simp)
    (fun x y hx hy ↦ by simpa [smul_add] using S.add_mem hx hy) fun q ↦ ?_
  obtain ⟨m, hm⟩ := hA q.out
  rcases eq_or_ne (Nat.card (mackeySubgroup q.out K Γ)) 0 with h0 | h0
  · rw [h0, Nat.cast_zero, inv_zero, zero_smul, smul_zero]
    exact S.zero_mem
  · -- `A / #Γ_g = m` is a natural number.
    have hq : ((A : ℚ) * (Nat.card (mackeySubgroup q.out K Γ) : ℚ)⁻¹) = m := by
      rw [hm, Nat.cast_mul, mul_comm, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 h0)]
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hq, Nat.cast_smul_eq_nsmul]
    exact S.nsmul_mem (hf _) m

end AddSubmonoid
