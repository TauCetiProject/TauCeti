/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Jordan.FunctionalCalculus
public import TauCeti.Algebra.Jordan.SquareCone

/-!
# The positive cone of a Jordan algebra

In a unital commutative Jordan algebra `J` over an ordered field `K`, the positive cone
`posCone K J` consists of the elements whose spectral eigenvalues are all strictly positive.
In a finite-dimensional formally real algebra over an ordered real closed field, `posCone K J`
consists precisely of the invertible elements of `squareCone J`
(`mem_posCone_iff_mem_squareCone_and_zero_notMem`).

## Main definitions

* `TauCeti.Jordan.posCone K J`: the elements whose spectral eigenvalues are all positive.

## Main results

* `TauCeti.Jordan.mem_posCone` and `TauCeti.Jordan.mem_posCone_iff_pos_of_spectral`: membership in
  `posCone K J` by spectral eigenvalues and by complete-system coefficients.
* `TauCeti.Jordan.one_mem_posCone`: the unit belongs to `posCone K J`.
* `TauCeti.Jordan.mem_posCone_iff_mem_squareCone_and_zero_notMem`: `x` lies in `posCone K J` iff
  it is a square with `0` not an eigenvalue.
* `TauCeti.Jordan.mul_self_mem_posCone_iff` and `TauCeti.Jordan.add_smul_one_mem_posCone`:
  `y * y ∈ posCone K J` iff `0` is not an eigenvalue of `y`, and adding a positive multiple of `1`
  to a square lands in `posCone K J`.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Section III.2.
-/

public section

noncomputable section

namespace TauCeti.Jordan

attribute [local instance] IsScalarTower.of_commMagma

section PosCone

variable {K J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [NonAssocCommRing J]
  [Module K J] [SMulCommClass K J J] [IsCommJordan J]

variable (K J) in
/-- The positive cone: the elements whose spectral eigenvalues are all positive. -/
def posCone : Set J :=
  {x | ∀ μ ∈ spectralEigenvalues K x, 0 < μ}

/-- Membership in the positive cone means every spectral eigenvalue is positive. -/
@[simp]
theorem mem_posCone {x : J} : x ∈ posCone K J ↔ ∀ μ ∈ spectralEigenvalues K x, 0 < μ :=
  Iff.rfl

/-- A combination of a complete system is in the positive cone iff its coefficients are positive. -/
theorem mem_posCone_iff_pos_of_spectral {ι : Type*} [Fintype ι] {p : ι → J} {a : ι → K}
    (hp : IsCompleteSystem p) {x : J} (hx : x = ∑ i, a i • p i) :
    x ∈ posCone K J ↔ ∀ i, 0 < a i := by
  simp [mem_posCone, mem_spectralEigenvalues_iff_of_isCompleteSystem hp hx]

variable (K J) in
/-- The unit lies in the positive cone. -/
theorem one_mem_posCone : (1 : J) ∈ posCone K J := by
  rcases subsingleton_or_nontrivial J with h | h
  · have hp : IsCompleteSystem (Fin.elim0 : Fin 0 → J) :=
      ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, Subsingleton.elim _ _⟩
    exact (mem_posCone_iff_pos_of_spectral (a := Fin.elim0) hp (Subsingleton.elim _ _)).mpr
      fun i ↦ i.elim0
  · simp [mem_posCone]

variable [IsRealClosed K] [Module.Finite K J] [IsFormallyReal J]

/-- An element lies in the positive cone iff it is a square and `0` is not an eigenvalue. -/
theorem mem_posCone_iff_mem_squareCone_and_zero_notMem {x : J} :
    x ∈ posCone K J ↔ x ∈ squareCone J ∧ (0 : K) ∉ spectralEigenvalues K x := by
  rw [mem_posCone, mem_squareCone, isSquare_iff_forall_mem_spectralEigenvalues_nonneg (K := K)]
  exact ⟨fun h ↦ ⟨fun μ hμ ↦ (h μ hμ).le, fun h0 ↦ (h 0 h0).false⟩,
    fun ⟨hsq, h0⟩ μ hμ ↦ (hsq μ hμ).lt_of_ne' fun h ↦ h0 (h ▸ hμ)⟩

/-- Elements of the positive cone are squares. -/
theorem mem_squareCone_of_mem_posCone {x : J} (hx : x ∈ posCone K J) : x ∈ squareCone J :=
  (mem_posCone_iff_mem_squareCone_and_zero_notMem.mp hx).1

/-- A square `y * y` is in the positive cone iff `y` is invertible. -/
theorem mul_self_mem_posCone_iff {y : J} :
    y * y ∈ posCone K J ↔ (0 : K) ∉ spectralEigenvalues K y := by
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution K y
  have hsq : y * y = ∑ i, (a i * a i) • p i := by
    rw [hrep, hp.sum_smul_mul_sum_smul]
  simp [mem_posCone_iff_pos_of_spectral hp hsq,
    mem_spectralEigenvalues_iff_of_isCompleteSystem hp hrep]

/-- Adding a positive scalar multiple of `1` to a square lands in the positive cone. -/
theorem add_smul_one_mem_posCone {x : J} (hx : x ∈ squareCone J) {t : K} (ht : 0 < t) :
    x + t • (1 : J) ∈ posCone K J := by
  obtain ⟨n, p, a, hp, ha, hrep⟩ := (mem_squareCone_iff_exists_nonneg_spectral K).mp hx
  refine (mem_posCone_iff_pos_of_spectral hp
    (hrep ▸ hp.sum_smul_add_smul_one a t)).mpr fun i ↦ ?_
  linarith [ha i]

end PosCone

end TauCeti.Jordan
