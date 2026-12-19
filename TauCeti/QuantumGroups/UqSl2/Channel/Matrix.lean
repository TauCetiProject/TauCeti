/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Channel.Algebra
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The unnormalised fundamental tensor channel in tensor-basis coordinates

The antisymmetric vector has coordinates `(0, 1, -q, 0)`. Its column times its
transpose is the unnormalised channel operator. The two spectral values are zero
and `q² + 1`, including the nonzero square-zero channel at `q = ±i`.

The native comparison module identifies this matrix with the raw cap-cup operator
in the original tensor basis and verifies its quantum-group intertwining property.
-/

public section

namespace TauCeti.UqSl2

section
variable {R : Type*} [CommRing R]

/-- Tensor-basis coordinates of the raw fundamental antisymmetric vector. -/
@[expose] def channelCupCoordinates (q : R) (i : Fin 2 × Fin 2) : R :=
  if i = (0, 1) then 1 else if i = (1, 0) then -q else 0

/-- The unnormalised rank-one channel in fundamental tensor-basis coordinates. -/
@[expose] def channelMatrix (q : R) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  fun i j => channelCupCoordinates q i * channelCupCoordinates q j

/-- The same channel law holds at both the distinct-root and repeated-root parameters. -/
theorem channelMatrix_mul_self (q : R) :
    channelMatrix q * channelMatrix q = (q ^ 2 + 1) • channelMatrix q := by
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [channelMatrix, channelCupCoordinates, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- The raw channel remains nonzero even when its eigenvalue vanishes. -/
theorem channelMatrix_ne_zero [Nontrivial R] (q : R) : channelMatrix q ≠ 0 := by
  intro h
  have h₀ := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R => M (0, 1) (0, 1)) h
  simp [channelMatrix, channelCupCoordinates] at h₀

/-- The fundamental channel at the root boundary is nonzero and square-zero. -/
theorem channelMatrix_square_zero (q : R) (hq : q ^ 2 + 1 = 0) :
    channelMatrix q * channelMatrix q = 0 := by
  rw [channelMatrix_mul_self, hq, zero_smul]

/-- The quadratic model of the channel, with the parameter in its native normalization. -/
noncomputable def fundamentalChannelModel (q : R) :
    QuadraticAlgebra R 0 (q ^ 2 + 1) →ₐ[R]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  QuadraticAlgebra.lift ⟨channelMatrix q, by simpa using channelMatrix_mul_self q⟩

/-- Every quadratic coordinate is detected by two entries of the tensor channel. -/
theorem fundamentalChannelModel_injective (q : R) :
    Function.Injective (fundamentalChannelModel q) := by
  intro z w h
  have h₀ := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R => M (0, 0) (0, 0)) h
  have h₁ := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R => M (0, 1) (0, 1)) h
  have h_re : z.re = w.re := by
    simpa [fundamentalChannelModel, QuadraticAlgebra.lift_apply_apply,
      channelMatrix, channelCupCoordinates] using h₀
  have h_sum : z.re + z.im = w.re + w.im := by
    simpa [fundamentalChannelModel, QuadraticAlgebra.lift_apply_apply,
      channelMatrix, channelCupCoordinates] using h₁
  rw [h_re] at h_sum
  exact QuadraticAlgebra.ext h_re (add_left_cancel h_sum)

/-- The faithful quadratic presentation identifies the entire generated channel algebra. -/
noncomputable def fundamentalChannelAdjoinEquiv (q : R) :
    QuadraticAlgebra R 0 (q ^ 2 + 1) ≃ₐ[R]
      Algebra.adjoin R {channelMatrix q} :=
  (AlgEquiv.ofInjective (fundamentalChannelModel q)
    (fundamentalChannelModel_injective q)).trans
    (Subalgebra.equivOfEq _ _
      (QuadraticAlgebra.range_lift (by simpa using channelMatrix_mul_self q)))

/-- Public coordinates of the quadratic presentation in the generated matrix algebra. -/
@[simp] theorem fundamentalChannelAdjoinEquiv_coe (q : R)
    (z : QuadraticAlgebra R 0 (q ^ 2 + 1)) :
    (fundamentalChannelAdjoinEquiv q z :
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) =
      z.re • 1 + z.im • channelMatrix q := by
  change fundamentalChannelModel q z = z.re • 1 + z.im • channelMatrix q
  simp [fundamentalChannelModel, QuadraticAlgebra.lift_apply_apply]

/-- The quadratic generator represents the unnormalised native channel matrix. -/
theorem fundamentalChannelAdjoinEquiv_omega (q : R) :
    (fundamentalChannelAdjoinEquiv q QuadraticAlgebra.omega :
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) = channelMatrix q := by
  simp

/-- A unit eigenvalue splits the generated matrix channel algebra over a commutative ring. -/
noncomputable def fundamentalChannelUnitProductEquiv (q : R) (hq : IsUnit (q ^ 2 + 1)) :
    Algebra.adjoin R {channelMatrix q} ≃ₐ[R] R × R :=
  (fundamentalChannelAdjoinEquiv q).symm.trans
    (channelCoordinatesUnitEquiv (q ^ 2 + 1) hq)

/-- Unit product coordinates evaluate every element of the generated matrix algebra. -/
@[simp] theorem fundamentalChannelUnitProductEquiv_apply (q : R)
    (hq : IsUnit (q ^ 2 + 1)) (z : QuadraticAlgebra R 0 (q ^ 2 + 1)) :
    fundamentalChannelUnitProductEquiv q hq (fundamentalChannelAdjoinEquiv q z) =
      (z.re, z.re + (q ^ 2 + 1) * z.im) := by
  simp [fundamentalChannelUnitProductEquiv]

/-- At the repeated root, the fundamental channel algebra is the dual-number algebra. -/
noncomputable def fundamentalChannelDualNumberEquiv (q : R) (hq : q ^ 2 + 1 = 0) :
    Algebra.adjoin R {channelMatrix q} ≃ₐ[R] DualNumber R := by
  have e := (fundamentalChannelAdjoinEquiv q).symm
  rw [hq] at e
  exact e.trans (QuadraticAlgebra.algEquivDualNumber R)

end

section
variable {K : Type*} [Field K]

/-- Away from the repeated root, the fundamental channel algebra is a product algebra. -/
noncomputable def fundamentalChannelProductEquiv (q : K) (hq : q ^ 2 + 1 ≠ 0) :
    Algebra.adjoin K {channelMatrix q} ≃ₐ[K] K × K :=
  (fundamentalChannelAdjoinEquiv q).symm.trans
    (channelCoordinatesEquiv (q ^ 2 + 1) hq)

/-- Product coordinates of every quadratic channel element, available without unfolding
an inverse equivalence or its range proof. -/
@[simp] theorem fundamentalChannelProductEquiv_apply (q : K) (hq : q ^ 2 + 1 ≠ 0)
    (z : QuadraticAlgebra K 0 (q ^ 2 + 1)) :
    fundamentalChannelProductEquiv q hq (fundamentalChannelAdjoinEquiv q z) =
      (z.re, z.re + (q ^ 2 + 1) * z.im) := by
  simp [fundamentalChannelProductEquiv]


end

end TauCeti.UqSl2
