/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Coinduced
public import TauCeti.RepresentationTheory.Induction.Charpoly

/-!
# Characteristic polynomials of continuous induction

For an open subgroup of finite index, forgetting continuity intertwines induction
with algebraic coinduction. This gives the product over coset orbits for a continuous
action, both with specified cycles (for indexing by places above an unramified place)
and with the canonical orbit quotient. The instances on the induced module can
be supplied by `TauCeti.ContinuousRep.free_indV` and `TauCeti.ContinuousRep.moduleFinite_indV`.
-/

public section

open Polynomial MulAction Subgroup QuotientGroup

namespace TauCeti.ContinuousRep

variable {Γ R V : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [CommRing R] [TopologicalSpace R] [AddCommGroup V] [Module R V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul R V]
  [Module.Free R V] [Module.Finite R V] {H : Subgroup Γ}
  (ρ : ContinuousRep H R V) (g : Γ)
  [Module.Free R (indV H ρ)] [Module.Finite R (indV H ρ)]

/-- Given an enumeration of the cycles of `g` on the cosets and their return elements
`r i`, the characteristic polynomial of the induced action has one factor per cycle,
with the variable raised to the cycle length. -/
theorem charpoly_ind_apply_of_equiv (hH : IsOpen (H : Set Γ)) {ι : Type*} [Fintype ι]
    {d : ι → ℕ} [∀ i, NeZero (d i)] (e : (Σ i, ZMod (d i)) ≃ Γ ⧸ H) (x : ι → Γ)
    (he : ∀ i (j : ℤ), e ⟨i, j⟩ = g ^ j • (x i : Γ ⧸ H))
    (r : ι → H) (hr : ∀ i, g ^ d i * x i = x i * r i) :
    (ind H ρ g).charpoly = ∏ i, expand R (d i) (ρ (r i)).charpoly := by
  have := Module.Free.of_equiv (indVLinearEquivCoindV ρ hH)
  have := Module.Finite.equiv (indVLinearEquivCoindV ρ hH)
  rw [← (indVLinearEquivCoindV ρ hH).charpoly_conj, indVLinearEquivCoindV_conj_ind]
  exact Representation.charpoly_coind_apply_of_equiv ρ.toRepresentation g e x he r hr

/-- The characteristic polynomial of continuous induction from an open subgroup, as a product
over the orbits of the acting element on the cosets. Finite index is not assumed: unless `V = 0`,
it follows from finiteness of the induced module. -/
theorem charpoly_ind_apply (hH : IsOpen (H : Set Γ))
    [Fintype (orbitRel.Quotient (zpowers g) (Γ ⧸ H))] :
    (ind H ρ g).charpoly =
      ∏ q : orbitRel.Quotient (zpowers g) (Γ ⧸ H),
        expand R (Function.minimalPeriod (g • ·) q.out)
          (ρ ⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
            out_conj_pow_minimalPeriod_mem H g q.out⟩).charpoly := by
  have := Module.Free.of_equiv (indVLinearEquivCoindV ρ hH)
  have := Module.Finite.equiv (indVLinearEquivCoindV ρ hH)
  rw [← (indVLinearEquivCoindV ρ hH).charpoly_conj, indVLinearEquivCoindV_conj_ind]
  exact Representation.charpoly_coind_apply ρ.toRepresentation g

end TauCeti.ContinuousRep
