/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Basic
public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Trace
public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.Algebra.Lie.SpecialLinear.GenericMatrix
import TauCeti.Algebra.Lie.GeneralLinear.Killing
import TauCeti.Algebra.Lie.SpecialLinear.Killing

/-!
# Higher Segal--Sugawara states of `gl n` and `sl n`

The trace states `Sₘ = tr ((T + E₋₁) ^ m) |0⟩` of the vacuum module
(`TauCeti.CurrentAlgebra.traceSugawaraVacuum`) are defined for a morphism of Lie algebras from
`gl n`. This file specialises them to the identity of `gl n` and to the projection
`TauCeti.slProjection` of `gl n` onto `sl n` along the scalar matrices, over a ring in which `n` is
invertible. In both cases the critical level is `2 a Φ = κ`, for the Killing form `κ`. If the ring
and the vacuum module are torsion-free, which holds over every `ℚ`-algebra and in particular over a
field of characteristic zero, then the states `Sₘ` lie in the center of the affine vertex algebra at
this level
(`TauCeti.CurrentAlgebra.traceSugawaraVacuum_id_mem_center`,
`TauCeti.CurrentAlgebra.traceSugawaraVacuum_slProjection_mem_center`).

For `sl n` the state `S₁` vanishes, and `S₂` is `2 n` times the quadratic Segal--Sugawara state
(`TauCeti.CurrentAlgebra.traceSugawaraVacuum_slProjection_two`). The states `S₂, …, Sₙ` have the
weights `dᵢ + 1`, where `dᵢ = 1, …, n - 1` are the exponents of `sl n`. Over a field, the symbol of
`Sₖ` is the trace of the `k`-th power of the generic trace-zero matrix
(`TauCeti.CurrentAlgebra.hasVacuumSymbol_traceSugawaraVacuum_slProjection`).

## Main definitions

* `TauCeti.CurrentAlgebra.slCriticalState`: the state `Sₘ` of `sl n` at the critical level, as an
  element of the center of the affine vertex algebra.

## Main results

* `TauCeti.CurrentAlgebra.traceSugawaraVacuum_id_mem_center`: the states `Sₘ` of `gl n` are central
  at the critical level, if the ring and the vacuum module are torsion-free.
* `TauCeti.CurrentAlgebra.traceSugawaraVacuum_slProjection_mem_center`: the states `Sₘ` of `sl n`
  are central at the critical level, if the ring and the vacuum module are torsion-free.
* `TauCeti.CurrentAlgebra.traceSugawaraVacuum_slProjection_two`: for `sl n`, the state `S₂` is `2 n`
  times the quadratic Segal--Sugawara state, at every level.
* `TauCeti.CurrentAlgebra.hasVacuumSymbol_traceSugawaraVacuum_slProjection`: over a field, the
  symbol of the state `Sₖ` of `sl n` in degree `k` is the trace of the `k`-th power of the generic
  trace-zero matrix, at every level.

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

open scoped TensorProduct LaurentSeries VertexOperator
open Matrix LieAlgebra LieAlgebra.SpecialLinear

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

section GeneralLinear

variable {R n : Type*} [CommRing R] [HasUniqueDiv R] [Fintype n] [DecidableEq n]
  {Φ : LinearMap.BilinForm R (Matrix n n R)} {hΦ : Φ.lieInvariant (Matrix n n R)} {hΦs : Φ.IsSymm}
  {a : R}

/-- **Higher Segal--Sugawara states of `gl n`**: if the ring and the vacuum module are torsion-free
(for instance over a `ℚ`-algebra), then at the critical level `2 a Φ = κ` the states
`Sₘ = tr ((T + E₋₁) ^ m) |0⟩` lie in the center of the affine vertex algebra of `gl n`. -/
theorem traceSugawaraVacuum_id_mem_center [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]
    (h : (2 * a) • Φ = killingForm R (Matrix n n R)) (m : ℕ) :
    traceSugawaraVacuum Φ hΦ hΦs a LieHom.id m ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center := by
  refine traceSugawaraVacuum_mem_center Function.surjective_id (fun X Y ↦ ?_) m
  have hXY := LinearMap.congr_fun₂ h X Y
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, Matrix.killingForm_apply] at hXY
  refine nsmul_right_injective two_ne_zero ?_
  simp only [LieHom.id_apply, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination hXY

end GeneralLinear

section SpecialLinear

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Invertible (Fintype.card n : R)]
  {Φ : LinearMap.BilinForm R (sl n R)} {hΦ : Φ.lieInvariant (sl n R)} {hΦs : Φ.IsSymm} {a : R}

/-- **Higher Segal--Sugawara states of `sl n`**: if the ring and the vacuum module are torsion-free
(for instance over a `ℚ`-algebra), then at the critical level `2 a Φ = κ` the states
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
  refine nsmul_right_injective two_ne_zero ?_
  simp only [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, hXY, coe_slProjection]
  simp only [sub_mul, mul_sub, trace_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    trace_smul, trace_one, smul_eq_mul]
  linear_combination (2 * X.trace * Y.trace * (Fintype.card n * ⅟(Fintype.card n : R) - 1)) *
    mul_invOf_self (Fintype.card n : R)

variable (hΦ hΦs) in
/-- **The higher Segal--Sugawara state `Sₘ = tr ((T + E₋₁) ^ m) |0⟩` of `sl n`**, as an element of
the center of the affine vertex algebra at the critical level `2 a Φ = κ`. -/
def slCriticalState [HasUniqueDiv R] [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]
    (h : (2 * a) • Φ = killingForm R (sl n R)) (m : ℕ) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).center :=
  ⟨traceSugawaraVacuum Φ hΦ hΦs a (slProjection R n) m,
    traceSugawaraVacuum_slProjection_mem_center h m⟩

@[simp]
theorem coe_slCriticalState [HasUniqueDiv R] [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]
    (h : (2 * a) • Φ = killingForm R (sl n R)) (m : ℕ) :
    (slCriticalState hΦ hΦs h m : VacuumModule Φ hΦ hΦs a) =
      traceSugawaraVacuum Φ hΦ hΦs a (slProjection R n) m :=
  (rfl)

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
  have hE (y : sl n K) : E y = envelopingAction Φ hΦ hΦs a (HahnSeries.single (-1) 1 ⊗ₜ y) := by
    simp only [E, LinearMap.comp_apply, TensorProduct.mk_apply]
  let b := Module.finBasis K (sl n K)
  -- Both states are contractions of the bilinear map `(y, z) ↦ y₋₁ z₋₁ |0⟩`.
  have htrace : traceSugawaraVacuum Φ hΦ hΦs a (slProjection K n) 2 =
      ∑ i, ∑ j, E (slProjection K n (single i j 1))
        (E (slProjection K n (single j i 1)) (vacuum Φ hΦ hΦs a)) := by
    simp only [traceSugawaraVacuum_two, slProjection_one, map_zero, Pi.zero_apply,
      LinearMap.zero_apply, zero_add, ncoeff_currentField, hE]
  have hquad : sugawaraVacuum Φ hΦ hΦs a =
      ∑ k, E (b k) (E (killingDualBasis b k) (vacuum Φ hΦ hΦs a)) := by
    simp only [sugawaraVacuum_eq_sum b, mul_smul, hE, envelopingAction_apply]
  rw [htrace, hquad]
  exact sum_apply_slProjection_single (E.compl₂ (LinearMap.applyₗ (vacuum Φ hΦ hΦs a) ∘ₗ E)) b

end Quadratic

section Symbol

open HasseSchmidtAlgebra

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] [Invertible (Fintype.card n : K)]
  {Φ : LinearMap.BilinForm K (sl n K)} {hΦ : Φ.lieInvariant (sl n K)} {hΦs : Φ.IsSymm} {a : K}

/-- **The symbols of the higher Segal--Sugawara states of `sl n`**: the state `Sₖ` has as symbol in
degree `k` the trace of the `k`-th power of the generic trace-zero matrix, evaluated at the origin
of the arcs of the dual of `sl n`, at every level. -/
theorem hasVacuumSymbol_traceSugawaraVacuum_slProjection (k : ℕ) :
    HasVacuumSymbol Φ hΦ hΦs a k (traceSugawaraVacuum Φ hΦ hΦs a (slProjection K n) k)
      (jetCoord K ⊤ (genericSlMatrix K n ^ k).trace 0) := by
  convert hasVacuumSymbol_traceSugawaraVacuum (slProjection K n) k using 2
  -- The two matrices are transposes of each other.
  rw [← trace_transpose, transpose_pow]
  congr 2
  ext i j : 1
  rw [transpose_apply, genericSlMatrix_apply, of_apply]

end Symbol

end TauCeti.CurrentAlgebra
