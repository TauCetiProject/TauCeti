/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Center
public import TauCeti.Algebra.Lie.Current.Vacuum.Symbol
import TauCeti.Algebra.Lie.Killing.ArcCasimir
import TauCeti.Algebra.Lie.SpecialLinear.ArcInvariants

/-!
# The center of the affine vertex algebra at the critical level

Let `L` be a Lie algebra with nondegenerate Killing form `κ_L` over a field `K` of characteristic
zero, and let `V` be the affine vertex algebra of an invariant symmetric form `Φ` at the central
value `a` (`TauCeti.CurrentAlgebra.vacuumFormalVertexAxioms`). Its center `𝔷` is a commutative
algebra for the product `u₍₋₁₎ v`, with the translation as a derivation. The theorem of Feigin and
Frenkel says that for simple `L` at the critical level `2 a Φ = κ_L` the differential algebra `𝔷` is
free on `ℓ` generators, for the rank `ℓ` of `L`. This file treats the quadratic generator, which
suffices for `sl₂`. The reduction of the general case to the construction of central states with
given symbols is in `TauCeti.Algebra.Lie.Current.Vacuum.FeiginFrenkel`.

The state `S₋₂|0⟩` has as symbol the quadratic Casimir element of `S(L)`, at every level
(`TauCeti.CurrentAlgebra.hasVacuumSymbol_sugawaraVacuum`). At the critical level it is central. For
nontrivial `L`, it and its translates `Tᵏ S₋₂|0⟩` satisfy no polynomial relation
(`TauCeti.CurrentAlgebra.lift_sugawaraVacuum_injective`). For `L` isomorphic to `sl₂` they generate
the center, so that `𝔷` is the free commutative differential algebra on `S₋₂|0⟩`
(`TauCeti.CurrentAlgebra.lift_sugawaraVacuum_bijective_of_lieEquiv_slTwo`).

The counterpart for the center of the completed enveloping algebra is in
`TauCeti.Algebra.Lie.Current.Sugawara.FeiginFrenkel`.

## Main results

* `TauCeti.CurrentAlgebra.hasVacuumSymbol_sugawaraVacuum`: the symbol of `S₋₂|0⟩`.
* `TauCeti.CurrentAlgebra.lift_sugawaraVacuum_injective`: at the critical level `S₋₂|0⟩` generates
  a free commutative differential algebra.
* `TauCeti.CurrentAlgebra.lift_sugawaraVacuum_bijective_of_lieEquiv_slTwo`: for `sl₂` this is the
  whole center.

## References

* B. Feigin and E. Frenkel, *Affine Kac--Moody algebras at the critical level and Gelfand--Dikii
  algebras*, Infinite Analysis, Adv. Ser. Math. Phys. 16 (1992), 197--215.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §3.3 and
  §3.4 for the center of the affine vertex algebra, its symbols, and the case of `sl₂`.
-/

public section

noncomputable section

open LieAlgebra

namespace TauCeti.CurrentAlgebra

-- Nondegeneracy already supplies finiteness; keep this instance local to this file.
attribute [local instance] TauCeti.finite_of_isKilling

open HasseSchmidtAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

variable (Φ hΦ hΦs a) in
/-- **The symbol of the quadratic Segal--Sugawara state** `S₋₂|0⟩` in degree two is the quadratic
Casimir element of `S(L)`, evaluated at the origin of the arcs of `L*`, at every level and central
value. -/
theorem hasVacuumSymbol_sugawaraVacuum :
    HasVacuumSymbol Φ hΦ hΦs a 2 (sugawaraVacuum Φ hΦ hΦs a)
      (jetCoord K ⊤ (symmetricCasimir K L) 0) := by
  classical
  rw [sugawaraVacuum_eq_sum (Module.finBasis K L), symmetricCasimir_eq_sum (Module.finBasis K L),
    ← universalDerivation_apply, map_sum]
  refine .sum _ fun i _ ↦ ?_
  have h := ((HasVacuumSymbol.vacuum Φ hΦ hΦs a).envelopingι_smul
    (killingDualBasis (Module.finBasis K L) i) neg_one_lt_zero).envelopingι_smul
      (Module.finBasis K L i) neg_one_lt_zero
  have hdeg : 1 + (1 + 0) = 2 := by norm_num
  rw [hdeg, sub_self, Int.toNat_zero, mul_one] at h
  rwa [mul_smul, universalDerivation_apply, jetCoord_mul le_top, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

variable [CharZero K] (h : (2 * a) • Φ = killingForm K L)

/-- **The quadratic Segal--Sugawara state is differentially free.** At the critical level
`2 a Φ = κ_L`, for nontrivial `L`, the states `Tᵏ S₋₂|0⟩`, `k ≥ 0`, are algebraically independent in
the center of the affine vertex algebra. -/
theorem lift_sugawaraVacuum_injective [Nontrivial L] :
    Function.Injective (DifferentialPolynomial.lift
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation
        fun _ : Unit ↦ ⟨sugawaraVacuum Φ hΦ hΦs a, sugawaraVacuum_mem_center Φ hΦ hΦs a h⟩) :=
  lift_centerDerivation_injective_of_jetCoord (d := fun _ ↦ 2) (P := fun _ ↦ symmetricCasimir K L)
    (fun _ ↦ hasVacuumSymbol_sugawaraVacuum Φ hΦ hΦs a)
    ((algebraicIndependent_jetCoord_symmetricCasimir K L).comp (fun p : Unit × ℕ ↦ p.2)
      fun _ _ hpq ↦ Prod.ext rfl hpq)

/-- **Generation of the critical center by the quadratic state.** At the critical level, if every
function on the arcs of `L*` invariant under the formal currents is a polynomial in the jet
coordinates of the quadratic Casimir element, then the states `Tᵏ S₋₂|0⟩` generate the center. -/
theorem lift_sugawaraVacuum_surjective_of_currentInvariants_le
    (hL : ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) ≤
      Algebra.adjoin K (Set.range (jetCoord K ⊤ (symmetricCasimir K L)))) :
    Function.Surjective (DifferentialPolynomial.lift
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation
        fun _ : Unit ↦ ⟨sugawaraVacuum Φ hΦ hΦs a, sugawaraVacuum_mem_center Φ hΦ hΦs a h⟩) :=
  lift_centerDerivation_surjective_of_jetCoord (d := fun _ ↦ 2) (P := fun _ ↦ symmetricCasimir K L)
    (fun _ ↦ hasVacuumSymbol_sugawaraVacuum Φ hΦ hΦs a)
    (hL.trans (Algebra.adjoin_mono (Set.range_subset_iff.2 fun k ↦ ⟨((), k), rfl⟩)))

/-- **The center of the affine vertex algebra of `sl₂` at the critical level** is the free
commutative differential algebra on the quadratic Segal--Sugawara state: the homomorphism from the
polynomial ring `K[y⁽⁰⁾, y⁽¹⁾, …]` with `y⁽ᵏ⁾ ↦ Tᵏ S₋₂|0⟩` is bijective. -/
theorem lift_sugawaraVacuum_bijective_of_lieEquiv_slTwo
    (e : L ≃ₗ⁅K⁆ LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    Function.Bijective (DifferentialPolynomial.lift
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation
        fun _ : Unit ↦ ⟨sugawaraVacuum Φ hΦ hΦs a, sugawaraVacuum_mem_center Φ hΦ hΦs a h⟩) :=
  have := e.toLinearEquiv.toEquiv.nontrivial
  ⟨lift_sugawaraVacuum_injective h, lift_sugawaraVacuum_surjective_of_currentInvariants_le h <|
    e.currentInvariants_le_adjoin_jetCoord_symmetricCasimir
      (currentInvariants_sl_two_eq_adjoin K).le⟩

end TauCeti.CurrentAlgebra
