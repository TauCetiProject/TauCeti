/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected

/-!
# The principal units of `O_p` are pro-`p`

Let `O_p = ℤ_p ⊗[ℤ] 𝓞 K` be the integral `p`-adic algebra of a number field `K`. Its principal
unit groups `H_r = 1 + pʳ O_p` are open and compact and form a basis of neighbourhoods of `1` in
`O_pˣ`, so `O_pˣ` is a nonarchimedean topological group and each `H_r` is a profinite group.

For `r ≥ 1` the group `H_r` is moreover **pro-`p`**: every continuous finite quotient of `H_r` is a
`p`-group. Indeed every `u ∈ H_1` satisfies `u ^ p ^ n → 1`, so its image in a finite quotient by
an open subgroup is killed by a power of `p`. This holds for every prime `p`, including `p = 2`
and primes ramified in `K`.

A pro-`p` group carries `p`-adic powers `u ^ z`, `z ∈ ℤ_p` (`TauCeti.IsProP.padicPow`), and an
abelian one is a `ℤ_p`-module (`TauCeti.IsProP.module`). These are the coordinates in which a
weight `κ : O_pˣ → Rˣ` is restricted to the one-parameter subgroups `z ↦ u ^ z` of the principal
units, as in the analytic theory of weights.

## Main results

* `TauCeti.NumberField.PadicIntegralAlgebra.isProP_principalUnits`: `H_r` is pro-`p` for `r ≠ 0`.

The instances record that `O_pˣ` is a nonarchimedean group and that each `H_r` is compact and
totally disconnected, as `TauCeti.IsProP.padicPow` requires.

## References

* F. Andreatta, A. Iovita, V. Pilloni, *The adic, cuspidal, Hilbert eigenvarieties*, Res. Math.
  Sci. 3 (2016), §2.
-/

public section

open Filter Topology

namespace TauCeti.NumberField.PadicIntegralAlgebra

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

/-- The unit group `O_pˣ` is a nonarchimedean group: the open subgroups `H_r` form a basis of
neighbourhoods of `1`. -/
instance : NonarchimedeanGroup (PadicIntegralAlgebra K p)ˣ where
  is_nonarchimedean U hU := by
    obtain ⟨r, -, hr⟩ := (hasBasis_nhds_one_principalUnits K p).mem_iff.mp hU
    exact ⟨⟨principalUnits K p r, isOpen_principalUnits K p r⟩, hr⟩

/-- Each principal unit group `H_r` is a compact group. -/
instance (r : ℕ) : CompactSpace (principalUnits K p r) :=
  isCompact_iff_compactSpace.mp (isCompact_principalUnits K p r)

/-- Each principal unit group `H_r` is totally disconnected, being a Hausdorff nonarchimedean
group. -/
instance (r : ℕ) : TotallyDisconnectedSpace (principalUnits K p r) :=
  inferInstance

/-- **The principal units of `O_p` are pro-`p`.** For `r ≠ 0` every continuous finite quotient of
`H_r = 1 + pʳ O_p` is a `p`-group, since `u ^ p ^ n → 1` for every `u ∈ H_r`. -/
theorem isProP_principalUnits {r : ℕ} (hr : r ≠ 0) : IsProP p (principalUnits K p r) := by
  rw [isProP_iff]
  intro U g
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
  -- The powers `u ^ p ^ n` tend to `1` in `O_pˣ`, hence in the subgroup `H_r`, and so eventually
  -- lie in the open subgroup `U`.
  have hu : (u : (PadicIntegralAlgebra K p)ˣ) ∈ principalUnits K p 1 :=
    principalUnits_antitone K p (Nat.one_le_iff_ne_zero.mpr hr) u.property
  have hlim : Tendsto (fun n ↦ u ^ p ^ n) atTop (𝓝 1) :=
    tendsto_subtype_rng.mpr (by
      simpa using tendsto_pow_prime_pow_of_mem_principalUnits hu)
  obtain ⟨n, hn⟩ := (hlim.eventually
    (U.toOpenSubgroup.isOpen.mem_nhds U.toSubgroup.one_mem)).exists
  exact ⟨n, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hn⟩

end TauCeti.NumberField.PadicIntegralAlgebra
