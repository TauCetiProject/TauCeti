/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Geometry.Manifold.Morse.ComplexProjectiveSpace
public import TauCeti.Geometry.Symplectic.Floer.Cap.ConstantOrbit
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The graded generators of a small Morse Hamiltonian on complex projective space

Let `CPⁿ` (`TauCeti.ComplexProjectiveSpace n`) carry its Fubini–Study form `ω_FS`
(`TauCeti.ComplexProjectiveSpace.fubiniStudyForm`), and let `f` be its moment function with
pairwise distinct weights `w` (`TauCeti.ComplexProjectiveSpace.momentFunction`), which sends the
class of a unit vector `z` to `∑ⱼ wⱼ ‖zⱼ‖²`. It is a Morse function with one critical point of each
even index `0, 2, …, 2n` and none of odd index
(`TauCeti.ComplexProjectiveSpace.criticalCount_momentFunction_eq_ite`). For small `ε > 0` the
contractible `1`-periodic orbits of the autonomous Hamiltonian `ε f` are the constant orbits at
these `n + 1` critical points
(`TauCeti.Floer.exists_pos_forall_encard_contractiblePeriodicSolutions_momentFunction`), and the
orbit at a critical point of index `j`, capped by the constant disc, has grading `j - n`
(`TauCeti.Floer.CappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex_sub`). Counting
these orbits by grading
(`TauCeti.Floer.CappedOrbit.exists_pos_forall_encard_grading_const_eq_criticalCount`), `ε f` has
exactly one constant capped orbit in each of the gradings `-n, -n + 2, …, n`, and none in the
other gradings `≥ -n` (`TauCeti.Floer.exists_pos_forall_encard_grading_const_momentFunction`).

Recapping the constant orbit at a critical point by a class `B` of the period group raises its
grading by the even degree `2 c₁(B)` (`TauCeti.Floer.CappedOrbit.grading_vadd`), so these gradings
determine those of all the capped orbits of `ε f`. For `n = 1`, on the two-sphere, the two
constant orbits capped by the constant disc have gradings `-1` and `1`
(`TauCeti.Floer.exists_pos_forall_encard_grading_const_momentFunction_one`).

## Main results

* `TauCeti.Floer.exists_pos_forall_encard_grading_const_momentFunction`: for small `ε > 0`, `ε f`
  has one constant capped orbit of grading `j - n` for every even `j ≤ 2 n`, and none of grading
  `j - n` for any other `j : ℕ`.
* `TauCeti.Floer.exists_pos_forall_encard_grading_const_momentFunction_one`: on `CP¹`, one
  constant capped orbit of grading `-1`, one of grading `1`, and none of grading `0`.
* `TauCeti.Floer.exists_pos_forall_encard_contractiblePeriodicSolutions_momentFunction`: for small
  `ε > 0`, `ε f` has `n + 1` contractible `1`-periodic orbits.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the grading of the constant orbits of a small Morse
  Hamiltonian).
* J. Milnor, *Morse Theory*, Princeton University Press, 1963, §4 (the Morse function on `ℂℙⁿ`).
-/

public section

open Function Set Module AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.Floer

open ComplexProjectiveSpace

variable {n : ℕ} {w : Fin (n + 1) → ℝ}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (ComplexProjectiveSpace n)) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (ComplexProjectiveSpace n)) →+ ℤ}
  (hc : ∀ y a, c (hurewiczIntHom (ComplexProjectiveSpace n) y 1 a) =
    isSymplectic_fubiniStudyForm.isNondegenerate.firstChernHom y a)

/-- **The graded generators of a small Morse Hamiltonian on `CPⁿ`.** On complex projective space
with its Fubini–Study form, for pairwise distinct weights `w`, there is `ε₀ > 0` such that for
`0 < ε ≤ ε₀` and Hamiltonian vector fields `X t` of the autonomous Hamiltonian
`Ham t = ε • momentFunction w`, the contractible `1`-periodic orbits of `X` capped by the constant
disc with grading `j - n` are one in number when `j` is even and at most `2 n`, and there are none
otherwise. -/
theorem exists_pos_forall_encard_grading_const_momentFunction (hw : Injective w) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {X : ℝ → (x : ComplexProjectiveSpace n) → TangentSpace 𝓘(ℝ, Fin n → ℂ) x}
        (hX : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ).tangent
          ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun q : ℝ × ComplexProjectiveSpace n ↦
            (⟨q.2, X q.1 q.2⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace n))))
        {Ham : ℝ → ComplexProjectiveSpace n → ℝ}
        (hXH : ∀ t, (fubiniStudyForm n).IsHamiltonianVectorField (Ham t) (X t))
        (hHam : ∀ t, ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) 2 (Ham t)),
        (∀ t, Ham t = ε • momentFunction w) → ∀ j : ℕ,
        {x : contractiblePeriodicSolutions X 1 | ∃ hx : ∀ t, x.val t = x.val 0,
          CappedOrbit.grading hX isSymplectic_fubiniStudyForm hXH hHam hc
            ⟨x, OrbitCapClass.const ω c hx⟩ = (j : ℤ) - n}.encard =
          if Even j ∧ j ≤ 2 * n then 1 else 0 := by
  obtain ⟨ε₀, hε₀, h⟩ := CappedOrbit.exists_pos_forall_encard_grading_const_eq_criticalCount
    isSymplectic_fubiniStudyForm hc (isMorse_momentFunction hw)
  refine ⟨ε₀, hε₀, fun ε hε hεle X hX Ham hXH hHam hHamε j ↦ ?_⟩
  have hn : finrank ℝ (Fin n → ℂ) / 2 = n := by
    simp [finrank_pi_fintype, Complex.finrank_real_complex]
  have hj := h ε hε hεle hX hXH hHam hHamε j
  rw [hn, criticalCount_momentFunction_eq_ite hw] at hj
  exact hj

/-- **The graded generators of a small Morse Hamiltonian on the two-sphere `CP¹`.** For distinct
weights `w`, there is `ε₀ > 0` such that for `0 < ε ≤ ε₀` the Hamiltonian `ε • momentFunction w`
has, capped by the constant disc, one contractible `1`-periodic orbit of grading `-1`, at the
minimum, one of grading `1`, at the maximum, and none of grading `0`. -/
theorem exists_pos_forall_encard_grading_const_momentFunction_one {w : Fin 2 → ℝ}
    (hw : Injective w)
    {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (ComplexProjectiveSpace 1)) →+ ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (ComplexProjectiveSpace 1)) →+ ℤ}
    (hc : ∀ y a, c (hurewiczIntHom (ComplexProjectiveSpace 1) y 1 a) =
      isSymplectic_fubiniStudyForm.isNondegenerate.firstChernHom y a) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {X : ℝ → (x : ComplexProjectiveSpace 1) → TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
        (hX : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin 1 → ℂ).tangent
          ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun q : ℝ × ComplexProjectiveSpace 1 ↦
            (⟨q.2, X q.1 q.2⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (ComplexProjectiveSpace 1))))
        {Ham : ℝ → ComplexProjectiveSpace 1 → ℝ}
        (hXH : ∀ t, (fubiniStudyForm 1).IsHamiltonianVectorField (Ham t) (X t))
        (hHam : ∀ t, ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ) 2 (Ham t)),
        (∀ t, Ham t = ε • momentFunction w) →
        {x : contractiblePeriodicSolutions X 1 | ∃ hx : ∀ t, x.val t = x.val 0,
          CappedOrbit.grading hX isSymplectic_fubiniStudyForm hXH hHam hc
            ⟨x, OrbitCapClass.const ω c hx⟩ = -1}.encard = 1 ∧
        {x : contractiblePeriodicSolutions X 1 | ∃ hx : ∀ t, x.val t = x.val 0,
          CappedOrbit.grading hX isSymplectic_fubiniStudyForm hXH hHam hc
            ⟨x, OrbitCapClass.const ω c hx⟩ = 0}.encard = 0 ∧
        {x : contractiblePeriodicSolutions X 1 | ∃ hx : ∀ t, x.val t = x.val 0,
          CappedOrbit.grading hX isSymplectic_fubiniStudyForm hXH hHam hc
            ⟨x, OrbitCapClass.const ω c hx⟩ = 1}.encard = 1 := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_encard_grading_const_momentFunction hc hw
  refine ⟨ε₀, hε₀, fun ε hε hεle X hX Ham hXH hHam hHamε ↦ ?_⟩
  have hj := h ε hε hεle hX hXH hHam hHamε
  refine ⟨?_, ?_, ?_⟩
  · simpa using hj 0
  · simpa using hj 1
  · simpa using hj 2

/-- **The number of orbits of a small Morse Hamiltonian on `CPⁿ`.** For pairwise distinct
weights `w`, there is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and Hamiltonian vector fields `X t` of
the autonomous Hamiltonian `Ham t = ε • momentFunction w`, there are exactly `n + 1` contractible
`1`-periodic orbits of `X`, the constant loops at the critical points of the moment function. -/
theorem exists_pos_forall_encard_contractiblePeriodicSolutions_momentFunction (hw : Injective w) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {X : ℝ → (x : ComplexProjectiveSpace n) → TangentSpace 𝓘(ℝ, Fin n → ℂ) x}
        {Ham : ℝ → ComplexProjectiveSpace n → ℝ},
        (∀ t, (fubiniStudyForm n).IsHamiltonianVectorField (Ham t) (X t)) →
        (∀ t, Ham t = ε • momentFunction w) →
        (contractiblePeriodicSolutions X 1).encard = n + 1 := by
  have h := (isSymplectic_fubiniStudyForm (n := n)).isNondegenerate
  obtain ⟨ε₀, hε₀, hset⟩ :=
    h.exists_pos_forall_contractiblePeriodicSolutions_hamiltonianVectorField_smul_eq_image
      ((isMorse_momentFunction hw).contMDiff.of_le (by norm_num))
  refine ⟨ε₀, hε₀, fun ε hε hεle X Ham hXH hHamε ↦ ?_⟩
  -- The vector fields are those of the Hamiltonian `ε f`.
  obtain rfl : Ham = fun _ ↦ ε • momentFunction w := funext hHamε
  obtain rfl := h.forall_isHamiltonianVectorField_iff_eq.1 hXH
  refine ((congrArg encard (hset ε hε hεle)).trans
    ((const_injective (α := ℝ)).encard_image _)).trans ?_
  rw [← totalCriticalCount_def, totalCriticalCount_momentFunction hw]

end TauCeti.Floer
