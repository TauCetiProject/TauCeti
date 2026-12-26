/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.GroupLike
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Hopf
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Antipode.Conjugation

/-!
# The pivotal element of the specialized integral form

Let `U_R = R ⊗_A U_A` be the specialized integral form of a Cartan datum, `A = ℤ[v, v⁻¹]`, with its
Hopf algebra structure over `R` (`IsIntegralFormTensorSeparated D R`). Let `y` be a coweight with
`⟨αᵢ, y⟩ = 2dᵢ` for every simple root `αᵢ`. Then `g = K_(-y)` is a pivotal element of `U_R`: it is
group-like, and `S²(x) = g x g⁻¹` for every `x`.

If `y` represents `2ρ` (`TauCeti.CartanDatum.IsTwoRho`), the hypothesis is
`TauCeti.CartanDatum.IsTwoRho.pairing_root`, and `g` is the standard pivotal element `K_(-2ρ)`. The
hypothesis on the pairings alone fixes `y` up to coweights orthogonal to every root.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isGroupLikeElem_specializedK`: `K_y` is group-like in `U_R`,
  for every `y`.
* `TauCeti.QuantizedEnvelopingAlgebra.antipode_antipode_integralFormBaseChange`:
  `S²(x) = K_(-y) x K_y` in `U_R` if `⟨αᵢ, y⟩ = 2dᵢ` for all `i`.
* `TauCeti.QuantizedEnvelopingAlgebra.antipode_antipode_eq_specializedKUnitsHom_conj`: the same with
  the unit `g = K_(-y)`, in the form `S²(x) = g x g⁻¹`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R] [IsIntegralFormTensorSeparated D R]

/-- `K_y` is group-like in `U_R`. -/
theorem isGroupLikeElem_specializedK (y : Y) : IsGroupLikeElem R (specializedK D R y) :=
  ⟨counit_specializedK D R y, comul_specializedK D R y⟩

/-- If `⟨αᵢ, y⟩ = 2dᵢ` for all `i`, the square of the antipode of `U_R` is conjugation by
`K_(-y)`. -/
theorem antipode_antipode_integralFormBaseChange {y : Y}
    (hy : ∀ i, D.pairing (D.root i) y = 2 * D.symmetrizer i) (x : IntegralFormBaseChange D R) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R x) =
      specializedK D R (-y) * x * specializedK D R y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', mul_add, add_mul]
  | tmul r x =>
    have h : isStableUnderHopfOps_integralForm.antipode
          (isStableUnderHopfOps_integralForm.antipode x) =
        ⟨_, k_mem_integralForm (-y)⟩ * x * ⟨_, k_mem_integralForm y⟩ := by
      refine Subtype.ext ?_
      rw [isStableUnderHopfOps_integralForm.coe_antipode,
        isStableUnderHopfOps_integralForm.coe_antipode, hopfAlgebra_antipode,
        LinearEquiv.coe_toLinearMap, antipodeLinearEquiv_antipodeLinearEquiv,
        antipodeSqEquiv_eq_conjK_of_pairing_root D _ hy, conjK_apply, neg_neg]
      simp only [Subalgebra.coe_mul]
    simp only [antipode_integralFormBaseChange_tmul, h, specializedK_def,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- If `⟨αᵢ, y⟩ = 2dᵢ` for all `i`, the unit `g = K_(-y)` of `U_R` satisfies `S²(x) = g x g⁻¹`. This
is the form taken by `HopfAlgebra.antipode_bijective_of_antipode_antipode` and by the pivotal
structure `FiniteHopfModuleCat.pivotalCategory`. -/
theorem antipode_antipode_eq_specializedKUnitsHom_conj {y : Y}
    (hy : ∀ i, D.pairing (D.root i) y = 2 * D.symmetrizer i) (x : IntegralFormBaseChange D R) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R x) =
      specializedKUnitsHom D R (.ofAdd (-y)) * x * ↑(specializedKUnitsHom D R (.ofAdd (-y)))⁻¹ := by
  rw [antipode_antipode_integralFormBaseChange D R hy, val_specializedKUnitsHom,
    val_inv_specializedKUnitsHom, neg_neg]

end TauCeti.QuantizedEnvelopingAlgebra
