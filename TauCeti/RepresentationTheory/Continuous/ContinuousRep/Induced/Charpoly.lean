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

For an open subgroup, forgetting continuity intertwines induction
with algebraic coinduction. This gives the product over coset orbits for a continuous
action, both with specified cycles (for indexing by places above an unramified place)
and with the canonical orbit quotient. The instances on the induced module can
be supplied by `TauCeti.ContinuousRep.free_indV` and `TauCeti.ContinuousRep.moduleFinite_indV`
when the subgroup has finite index; they force finite index unless the inducing module is zero.

For the absolute Galois group `Γ = G_K` of a number field, `H = G_L` for a finite extension `L/K`,
and `g` a Frobenius element at a place `v` of `K` unramified in `L`, the orbits are the places `u`
of `L` above `v`, their lengths are the residue degrees `f(u/v)`, and the return elements are
Frobenius elements at `u`: this is the group-theoretic content of the formula
`P_v(Ind τ; X) = ∏_u P_u(τ; X ^ f(u/v))` for the local polynomials of an induced representation.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), (1.2.5)(i).
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, Invent. Math.
  221 (2020), §2.5, proof of Lemma 2.10.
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
over the orbits of the acting element on the cosets. Finite index is not assumed: it gives the
instances on the induced module (`TauCeti.ContinuousRep.free_indV`,
`TauCeti.ContinuousRep.moduleFinite_indV`) and follows from them unless `V = 0`. -/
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
