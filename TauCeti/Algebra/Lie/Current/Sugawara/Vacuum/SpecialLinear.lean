/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Basic
public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Trace
public import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Killing
import TauCeti.Algebra.Lie.SpecialLinear.Killing

/-!
# Higher Segal--Sugawara states of `gl n` and `sl n`

The trace states `Sₘ = tr ((T + E₋₁) ^ m) |0⟩` of the vacuum module
(`TauCeti.CurrentAlgebra.traceSugawaraVacuum`) are defined for a morphism of Lie algebras from
`gl n`. This file specialises them to the identity of `gl n` and to the projection
`TauCeti.slProjection` of `gl n` onto `sl n` along the scalar matrices, over a ring in which `n` is
invertible. In both cases the critical level is `2 a Φ = κ`, for the Killing form `κ`. Over a
torsion-free ring, for instance a field of characteristic zero, the states `Sₘ` lie in the center of
the affine vertex algebra at this level
(`TauCeti.CurrentAlgebra.traceSugawaraVacuum_id_mem_center`,
`TauCeti.CurrentAlgebra.traceSugawaraVacuum_slProjection_mem_center`).

For `sl n` the state `S₁` vanishes, and `S₂` is `2 n` times the quadratic Segal--Sugawara state
(`TauCeti.CurrentAlgebra.traceSugawaraVacuum_slProjection_two`). The states `S₂, …, Sₙ` have the
weights `dᵢ + 1`, where `dᵢ = 1, …, n - 1` are the exponents of `sl n`.

## Main results

* `TauCeti.CurrentAlgebra.traceSugawaraVacuum_id_mem_center`: the states `Sₘ` of `gl n` are central
  at the critical level.
* `TauCeti.CurrentAlgebra.traceSugawaraVacuum_slProjection_mem_center`: the states `Sₘ` of `sl n`
  are central at the critical level.
* `TauCeti.CurrentAlgebra.traceSugawaraVacuum_slProjection_two`: for `sl n`, the state `S₂` is `2 n`
  times the quadratic Segal--Sugawara state, at every level.

## References

* A. Chervov, A. Molev, *On higher-order Sugawara operators*, Int. Math. Res. Not. IMRN 2009,
  1612–1635.
* A. Molev, *Sugawara Operators for Classical Lie Algebras*, Mathematical Surveys and Monographs
  229, American Mathematical Society, 2018.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.3 and §4.3, for the center of the
  affine vertex algebra at the critical level and the weights of its generators.
-/

public section

noncomputable section

open scoped LaurentSeries VertexOperator
open Matrix LieAlgebra LieAlgebra.SpecialLinear

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

/-- Twice an element determines it in a torsion-free ring. -/
private theorem eq_of_two_mul_eq {R : Type*} [CommRing R] [HasUniqueDiv R] {x y : R}
    (h : 2 * x = 2 * y) : x = y :=
  nsmul_right_injective two_ne_zero (by simpa [two_mul, two_nsmul] using h)

section GeneralLinear

variable {R n : Type*} [CommRing R] [HasUniqueDiv R] [Fintype n] [DecidableEq n]
  {Φ : LinearMap.BilinForm R (Matrix n n R)} {hΦ : Φ.lieInvariant (Matrix n n R)} {hΦs : Φ.IsSymm}
  {a : R}

/-- **Higher Segal--Sugawara states of `gl n`**: at the critical level `2 a Φ = κ`, the states
`Sₘ = tr ((T + E₋₁) ^ m) |0⟩` lie in the center of the affine vertex algebra of `gl n`. -/
theorem traceSugawaraVacuum_id_mem_center [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]
    (h : (2 * a) • Φ = killingForm R (Matrix n n R)) (m : ℕ) :
    traceSugawaraVacuum Φ hΦ hΦs a LieHom.id m ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center := by
  refine traceSugawaraVacuum_mem_center Function.surjective_id (fun X Y ↦ ?_) m
  have hXY := LinearMap.congr_fun₂ h X Y
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, Matrix.killingForm_apply] at hXY
  refine eq_of_two_mul_eq ?_
  rw [LieHom.id_apply, LieHom.id_apply]
  linear_combination hXY

end GeneralLinear

section SpecialLinear

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Invertible (Fintype.card n : R)]
  {Φ : LinearMap.BilinForm R (sl n R)} {hΦ : Φ.lieInvariant (sl n R)} {hΦs : Φ.IsSymm} {a : R}

/-- **Higher Segal--Sugawara states of `sl n`**: at the critical level `2 a Φ = κ`, the states
`Sₘ = tr ((T + E₋₁) ^ m) |0⟩` lie in the center of the affine vertex algebra of `sl n`. Here `E` is
the matrix of the projections of the matrix units to `sl n`. -/
theorem traceSugawaraVacuum_slProjection_mem_center [HasUniqueDiv R]
    [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]
    (h : (2 * a) • Φ = killingForm R (sl n R)) (m : ℕ) :
    traceSugawaraVacuum Φ hΦ hΦs a (slProjection R n) m ∈
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).center := by
  have hsurj : Function.Surjective (slProjection R n) := fun X ↦ ⟨X, slProjection_coe X⟩
  refine traceSugawaraVacuum_mem_center hsurj (fun X Y ↦ ?_) m
  have hXY := LinearMap.congr_fun₂ h (slProjection R n X) (slProjection R n Y)
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    LieAlgebra.SpecialLinear.killingForm_apply] at hXY
  refine eq_of_two_mul_eq ?_
  rw [← mul_assoc, hXY, coe_slProjection, coe_slProjection]
  simp only [sub_mul, mul_sub, trace_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    trace_smul, trace_one, smul_eq_mul]
  linear_combination (2 * X.trace * Y.trace * (Fintype.card n * ⅟(Fintype.card n : R) - 1)) *
    mul_invOf_self (Fintype.card n : R)

/-- For `sl n` the state `S₁` vanishes. -/
@[simp]
theorem traceSugawaraVacuum_slProjection_one :
    traceSugawaraVacuum Φ hΦ hΦs a (slProjection R n) 1 = 0 := by
  rw [traceSugawaraVacuum_one, slProjection_one]
  simp

end SpecialLinear

section Quadratic

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] [Invertible (Fintype.card n : K)]
  [IsKilling K (sl n K)]
  {Φ : LinearMap.BilinForm K (sl n K)} {hΦ : Φ.lieInvariant (sl n K)} {hΦs : Φ.IsSymm} {a : K}

/-- For `sl n` the state `S₂` is `2 n` times the quadratic Segal--Sugawara state, at every
level. -/
theorem traceSugawaraVacuum_slProjection_two :
    traceSugawaraVacuum Φ hΦ hΦs a (slProjection K n) 2 =
      (2 * Fintype.card n : K) • sugawaraVacuum Φ hΦ hΦs a := by
  let E : sl n K →ₗ[K] Module.End K (VacuumModule Φ hΦ hΦs a) :=
    envelopingAction Φ hΦ hΦs a ∘ₗ TensorProduct.mk K K⸨X⸩ (sl n K) (HahnSeries.single (-1) 1)
  have h := sum_apply_slProjection_single
    (E.compl₂ (LinearMap.applyₗ (vacuum Φ hΦ hΦs a) ∘ₗ E)) (Module.finBasis K (sl n K))
  rw [traceSugawaraVacuum_two, slProjection_one, sugawaraVacuum_eq_sum (Module.finBasis K (sl n K))]
  simpa [E, mul_smul, envelopingAction_apply] using h

end Quadratic

end TauCeti.CurrentAlgebra
