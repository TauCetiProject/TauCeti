/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Candidate
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.Coefficient
-- The finite certificate evaluates the existing coroot table.
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.Basic

/-!
# Adjoint root profiles in type E₆

The adjoint root profile separates the E₆ diagrams labelled by `0`, `1`, `2` that are fixed
by opposition: in Bourbaki numbering these satisfy `a₁ = a₆` and `a₃ = a₅`. This includes all
candidate characteristics, without requiring the inequalities on graded multiplicities.
The opposition restriction matters: the end-node diagrams exchanged by the graph automorphism
have equal profiles. Since the opposition involution of E₆ is that graph automorphism, the profile
is injective on the candidate characteristics (`TauCeti.DynkinType.candidateCharacteristics`),
among which is the principal labelling.

The coefficient formula uses the existing simple-coroot table, since E₆ is simply laced.
The finite separation argument follows the G₂ and F₄ profile formalizations.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1, Appendix, Lemma 10.9.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate V.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- The E₆ profile counts the values on its simple-coroot table, with the rank added at zero. -/
theorem adjointRootProfile_E6_apply (ht : E6.Valid) (a : Fin 6 → ℤ) (m : ℤ) :
    E6.adjointRootProfile ht a m = (if m = 0 then 6 else 0) +
      (Finset.univ.filter fun k : Fin 72 ↦ ∑ i, e6Coroot k i * a i = m).card := by
  simpa +instances only [rank, numRoots, simpleRootCoefficients_E6] using
    E6.adjointRootProfile_apply ht a m

/-- On E₆ diagrams with labels `0`, `1`, `2` fixed by opposition, the adjoint profile is
injective. The inequalities satisfied by characteristics of triples are not needed. -/
theorem adjointRootProfile_E6_injOn (ht : E6.Valid) :
    Set.InjOn (fun a : Fin 6 → Fin 3 ↦ E6.adjointRootProfile ht (fun i ↦ (a i : ℤ)))
      {a | a 0 = a 5 ∧ a 2 = a 4} := by
  have hi : Function.Injective fun b : Fin 4 → Fin 3 ↦
      (fun m : Fin 5 ↦ E6.adjointRootProfile ht
        (fun i ↦ ((![b 0, b 1, b 2, b 3, b 2, b 0] i : Fin 3) : ℤ)) (m : ℤ)) := by
    simp +instances only [adjointRootProfile_E6_apply, rank]
    decide +kernel
  intro a ha b hb hab
  have ha' : a = ![a 0, a 1, a 2, a 3, a 2, a 0] := by
    ext i
    fin_cases i <;> simp [ha.1, ha.2]
  have hb' : b = ![b 0, b 1, b 2, b 3, b 2, b 0] := by
    ext i
    fin_cases i <;> simp [hb.1, hb.2]
  have h := hi (a₁ := ![a 0, a 1, a 2, a 3]) (a₂ := ![b 0, b 1, b 2, b 3])
    (by simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, Matrix.head_fin_const, ← ha', ← hb'] using
        congrArg (fun p : ℤ →₀ ℕ ↦ fun m : Fin 5 ↦ p (m : ℤ)) hab)
  exact ha'.trans ((congrArg (fun c : Fin 4 → Fin 3 ↦
    ![c 0, c 1, c 2, c 3, c 2, c 0]) h).trans hb'.symm)

/-- **In E₆ the adjoint root profile is injective on the candidate characteristics**: these are
fixed by the opposition involution, which exchanges the nodes `1 ↔ 6` and `3 ↔ 5`. -/
theorem adjointRootProfile_E6_injOn_candidateCharacteristics (ht : E6.Valid) :
    Set.InjOn (fun a : Fin 6 → Fin 3 ↦ E6.adjointRootProfile ht (fun i ↦ (a i : ℤ)))
      (E6.candidateCharacteristics ht) := by
  refine (adjointRootProfile_E6_injOn ht).mono fun a ha ↦ ?_
  have h := ((mem_candidateCharacteristics_iff (t := E6) (ht := ht) (a := a)).1 ha).1
  rw [opposition_E6] at h
  exact ⟨(h (0 : Fin 6)).symm.trans (congrArg a graphPermE6_apply_zero),
    (h (2 : Fin 6)).symm.trans (congrArg a graphPermE6_apply_two)⟩

/-- The principal labelling `(2, 2, 2, 2, 2, 2)` is a candidate characteristic of E₆. -/
theorem two_mem_candidateCharacteristics_E6 (ht : E6.Valid) :
    2 ∈ E6.candidateCharacteristics ht := by
  refine (mem_candidateCharacteristics_iff_of_le E6 ht (simpleRootCoefficients_E6_le ht)
    (B := 22) (by decide)).2 ⟨fun _ ↦ rfl, ?_⟩
  simp +instances only [adjointRootProfile_E6_apply, rank]
  decide +kernel

end TauCeti.DynkinType
