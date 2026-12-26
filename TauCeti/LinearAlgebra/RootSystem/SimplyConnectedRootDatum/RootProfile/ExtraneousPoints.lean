/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Bounds
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.E7
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.E8
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.F4
-- The finite checks evaluate the root tables, whose bodies are not exposed.
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Basic
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.Basic
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Basic

/-!
# Adjoint root profiles of the exceptional extraneous points

Ciubotaru and Harris attach to seven nilpotent orbits of the exceptional types F₄, E₇ and E₈ a
real point `x` of the Cartan subalgebra other than half the neutral element `h` of the orbit. The
two are told apart by the adjoint representation: there is a largest degree at which the eigenvalue
multiplicities of `2x` and `h` differ, and there the multiplicity of `2x` is the larger one.

This file does the root count behind that comparison. A Cartan element enters through the integers
that the simple roots take at it, and its multiplicities are the adjoint root profile of these
labels. The simple roots are numbered as in Bourbaki. The labels of `h` are those of the neutral
element lying in the span of the coroots of a standard Levi subalgebra, so they are not dominant;
for example the labels `(2, 2, 2, -6)` in type F₄ are `2` on the simple roots of the Levi
subalgebra of type B₃. The labels of `2x` are twice the coordinates of `x` in the fundamental
coweights given in the source, except that for the orbit B₃ the term `ω₂` printed there is dropped.

| type | orbit | labels of `2x` | largest difference | multiplicities of `2x` and `h` |
|---|---|---|---|---|
| F₄ | B₃ | `2 0 1 1` | 8 | 2, 1 |
| F₄ | Ã₁ + A₁ | `1 0 0 1` | 4 | 1, 0 |
| E₇ | D₅(a₁) + A₁ | `1 1 1 0 0 1 1` | 9 | 1, 0 |
| E₈ | D₆ | `2 0 0 1 0 1 0 2` | 16 | 2, 1 |
| E₈ | A₆ | `1 0 0 1 0 0 1 1` | 13 | 1, 0 |
| E₈ | A₄ + A₂ | `1 0 0 0 1 0 0 1` | 9 | 1, 0 |
| E₈ | A₂ + 2A₁ | `0 1 0 0 0 0 0 1` | 5 | 1, 0 |

Each statement includes the agreement of the two profiles in every larger degree. Beyond the
support bound given by the highest root both profiles vanish, which leaves finitely many degrees,
and those are checked on the explicit root tables by the kernel. That the labels of `h` belong to
the orbit in question is a statement about Lie algebras, proved in
`TauCeti/Algebra/Lie/Sl2/ExtraneousPoints.lean`.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, Theorem 8.5 and Remark 8.6, §10.2, proof of Theorem 10.3, cases (4)
  and (5), and Appendix, Tables 2 and 3.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plates VI--VIII.
-/

public section

namespace TauCeti.DynkinType

/-- The highest-root coefficients `(2, 3, 4, 2)` of F₄ bound the support of a profile. -/
private theorem adjointRootProfile_F4_eq_zero_of_bound_lt_abs (ht : F4.Valid)
    (a : Fin 4 → ℤ) {m : ℤ} (hm : (∑ i, |a i| * ![2, 3, 4, 2] i) < |m|) :
    F4.adjointRootProfile ht a m = 0 := by
  have hb (k : Fin 48) (i : Fin 4) : F4.simpleRootCoefficients ht k i ≤ ![2, 3, 4, 2] i := by
    rw [simpleRootCoefficients_F4]
    decide +revert
  exact F4.adjointRootProfile_eq_zero_of_bound_lt_abs ht hb a hm

/-- **F₄, orbit B₃.** The profile of the labels `[2, 0, 1, 1]` of `2x` and that of the labels `[2,
2, 2, -6]` of `h` agree above degree `8`, where they are `2` and `1`. -/
theorem adjointRootProfile_F4_B3 (ht : F4.Valid) :
    (∀ m : ℤ, 8 < m → F4.adjointRootProfile ht ![2, 0, 1, 1] m =
      F4.adjointRootProfile ht ![2, 2, 2, -6] m) ∧
    F4.adjointRootProfile ht ![2, 0, 1, 1] 8 = 2 ∧
    F4.adjointRootProfile ht ![2, 2, 2, -6] 8 = 1 := by
  rw [F4.forall_lt_adjointRootProfile_eq_iff ht _ _ _ (B := 30)
    (fun m hm ↦ adjointRootProfile_F4_eq_zero_of_bound_lt_abs ht _ (hm.trans_le' (by decide)))
    (fun m hm ↦ adjointRootProfile_F4_eq_zero_of_bound_lt_abs ht _ (hm.trans_le' (by decide)))]
  simp +instances only [adjointRootProfile_F4_apply]
  decide +kernel

/-- **F₄, orbit Ã₁ + A₁.** The profile of the labels `[1, 0, 0, 1]` of `2x` and that of the labels
`[2, -1, -1, 2]` of `h` agree above degree `4`, where they are `1` and `0`. -/
theorem adjointRootProfile_F4_A1_A1 (ht : F4.Valid) :
    (∀ m : ℤ, 4 < m → F4.adjointRootProfile ht ![1, 0, 0, 1] m =
      F4.adjointRootProfile ht ![2, -1, -1, 2] m) ∧
    F4.adjointRootProfile ht ![1, 0, 0, 1] 4 = 1 ∧
    F4.adjointRootProfile ht ![2, -1, -1, 2] 4 = 0 := by
  rw [F4.forall_lt_adjointRootProfile_eq_iff ht _ _ _ (B := 15)
    (fun m hm ↦ adjointRootProfile_F4_eq_zero_of_bound_lt_abs ht _ (hm.trans_le' (by decide)))
    (fun m hm ↦ adjointRootProfile_F4_eq_zero_of_bound_lt_abs ht _ (hm.trans_le' (by decide)))]
  simp +instances only [adjointRootProfile_F4_apply]
  decide +kernel

/-- **E₇, orbit D₅(a₁) + A₁.** The profile of the labels `[1, 1, 1, 0, 0, 1, 1]` of `2x` and that
of the labels `[2, 2, 2, 0, 2, -8, 2]` of `h` agree above degree `9`, where they are `1` and `0`. -/
theorem adjointRootProfile_E7_D5a1_A1 (ht : E7.Valid) :
    (∀ m : ℤ, 9 < m → E7.adjointRootProfile ht ![1, 1, 1, 0, 0, 1, 1] m =
      E7.adjointRootProfile ht ![2, 2, 2, 0, 2, -8, 2] m) ∧
    E7.adjointRootProfile ht ![1, 1, 1, 0, 0, 1, 1] 9 = 1 ∧
    E7.adjointRootProfile ht ![2, 2, 2, 0, 2, -8, 2] 9 = 0 := by
  rw [E7.forall_lt_adjointRootProfile_eq_iff ht _ _ _ (B := 38)
    (fun m hm ↦ adjointRootProfile_E7_eq_zero_of_bound_lt_abs ht _ (hm.trans_le' (by decide)))
    (fun m hm ↦ adjointRootProfile_E7_eq_zero_of_bound_lt_abs ht _ (hm.trans_le' (by decide)))]
  simp +instances only [adjointRootProfile_E7_apply]
  decide +kernel

/-- **E₈, orbit D₆.** The profile of the labels `[2, 0, 0, 1, 0, 1, 0, 2]` of `2x` and that of the
labels `[-15, 2, 2, 2, 2, 2, 2, -10]` of `h` agree above degree `16`, where they are `2` and `1`. -/
theorem adjointRootProfile_E8_D6 (ht : E8.Valid) :
    (∀ m : ℤ, 16 < m → E8.adjointRootProfile ht ![2, 0, 0, 1, 0, 1, 0, 2] m =
      E8.adjointRootProfile ht ![-15, 2, 2, 2, 2, 2, 2, -10] m) ∧
    E8.adjointRootProfile ht ![2, 0, 0, 1, 0, 1, 0, 2] 16 = 2 ∧
    E8.adjointRootProfile ht ![-15, 2, 2, 2, 2, 2, 2, -10] 16 = 1 := by
  rw [E8.forall_lt_adjointRootProfile_eq_iff ht _ _ _ (B := 100)
    (fun m hm ↦ adjointRootProfile_E8_eq_zero_of_bound_lt_abs ht _ (hm.trans_le' (by decide)))
    (fun m hm ↦ adjointRootProfile_E8_eq_zero_of_bound_lt_abs ht _ (hm.trans_le' (by decide)))]
  simp +instances only [adjointRootProfile_E8_apply]
  decide +kernel

/-- **E₈, orbit A₆.** The profile of the labels `[1, 0, 0, 1, 0, 0, 1, 1]` of `2x` and that of the
labels `[2, -12, 2, 2, 2, 2, 2, -6]` of `h` agree above degree `13`, where they are `1` and `0`. -/
theorem adjointRootProfile_E8_A6 (ht : E8.Valid) :
    (∀ m : ℤ, 13 < m → E8.adjointRootProfile ht ![1, 0, 0, 1, 0, 0, 1, 1] m =
      E8.adjointRootProfile ht ![2, -12, 2, 2, 2, 2, 2, -6] m) ∧
    E8.adjointRootProfile ht ![1, 0, 0, 1, 0, 0, 1, 1] 13 = 1 ∧
    E8.adjointRootProfile ht ![2, -12, 2, 2, 2, 2, 2, -6] 13 = 0 := by
  rw [E8.forall_lt_adjointRootProfile_eq_iff ht _ _ _ (B := 96)
    (fun m hm ↦ adjointRootProfile_E8_eq_zero_of_bound_lt_abs ht _ (hm.trans_le' (by decide)))
    (fun m hm ↦ adjointRootProfile_E8_eq_zero_of_bound_lt_abs ht _ (hm.trans_le' (by decide)))]
  simp +instances only [adjointRootProfile_E8_apply]
  decide +kernel

/-- **E₈, orbit A₄ + A₂.** The profile of the labels `[1, 0, 0, 0, 1, 0, 0, 1]` of `2x` and that
of the labels `[2, 2, 2, 2, -8, 2, 2, -2]` of `h` agree above degree `9`, where they are `1` and
`0`. -/
theorem adjointRootProfile_E8_A4_A2 (ht : E8.Valid) :
    (∀ m : ℤ, 9 < m → E8.adjointRootProfile ht ![1, 0, 0, 0, 1, 0, 0, 1] m =
      E8.adjointRootProfile ht ![2, 2, 2, 2, -8, 2, 2, -2] m) ∧
    E8.adjointRootProfile ht ![1, 0, 0, 0, 1, 0, 0, 1] 9 = 1 ∧
    E8.adjointRootProfile ht ![2, 2, 2, 2, -8, 2, 2, -2] 9 = 0 := by
  rw [E8.forall_lt_adjointRootProfile_eq_iff ht _ _ _ (B := 88)
    (fun m hm ↦ adjointRootProfile_E8_eq_zero_of_bound_lt_abs ht _ (hm.trans_le' (by decide)))
    (fun m hm ↦ adjointRootProfile_E8_eq_zero_of_bound_lt_abs ht _ (hm.trans_le' (by decide)))]
  simp +instances only [adjointRootProfile_E8_apply]
  decide +kernel

/-- **E₈, orbit A₂ + 2A₁.** The profile of the labels `[0, 1, 0, 0, 0, 0, 0, 1]` of `2x` and that
of the labels `[2, 0, 2, -3, 2, -2, 2, -1]` of `h` agree above degree `5`, where they are `1` and
`0`. -/
theorem adjointRootProfile_E8_A2_A1_A1 (ht : E8.Valid) :
    (∀ m : ℤ, 5 < m → E8.adjointRootProfile ht ![0, 1, 0, 0, 0, 0, 0, 1] m =
      E8.adjointRootProfile ht ![2, 0, 2, -3, 2, -2, 2, -1] m) ∧
    E8.adjointRootProfile ht ![0, 1, 0, 0, 0, 0, 0, 1] 5 = 1 ∧
    E8.adjointRootProfile ht ![2, 0, 2, -3, 2, -2, 2, -1] 5 = 0 := by
  rw [E8.forall_lt_adjointRootProfile_eq_iff ht _ _ _ (B := 56)
    (fun m hm ↦ adjointRootProfile_E8_eq_zero_of_bound_lt_abs ht _ (hm.trans_le' (by decide)))
    (fun m hm ↦ adjointRootProfile_E8_eq_zero_of_bound_lt_abs ht _ (hm.trans_le' (by decide)))]
  simp +instances only [adjointRootProfile_E8_apply]
  decide +kernel

end TauCeti.DynkinType
