/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Combinatorial

/-!
# Cones of combinatorial balls and spheres

The cone on a combinatorial sphere or ball is a combinatorial ball of dimension one higher.
These statements are short because `PreAbstractSimplicialComplex.cone K` is definitionally
`PreAbstractSimplicialComplex.join K ⊤`, and the full precomplex on `PUnit` is the combinatorial
zero-ball consisting of its unique vertex.

The degenerate case has the same outcome: the cone on the void precomplex is the zero-ball at the
apex. This follows because joining a void precomplex with the one-point complex retains the right
factor.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapters 2 and 3 (joins and combinatorial balls and spheres).
-/

public section

namespace PreAbstractSimplicialComplex

variable {α : Type*} [DecidableEq α]
  {K : PreAbstractSimplicialComplex α} {n : ℕ} {σ : Finset α}

/-- The full precomplex on the one-point type is its unique zero-simplex. -/
@[simp]
theorem top_pUnit_eq_simplex :
    (⊤ : PreAbstractSimplicialComplex PUnit) = simplex {PUnit.unit} := by
  rw [← simplex_univ]
  congr

/-- The full precomplex on the one-point type is a combinatorial zero-ball. -/
theorem isCombinatorialBall_top_pUnit :
    IsCombinatorialBall (⊤ : PreAbstractSimplicialComplex PUnit) 0 := by
  rw [isCombinatorialBall_zero_iff]
  exact ⟨PUnit.unit, top_pUnit_eq_simplex⟩

/-- The cone on a combinatorial `n`-sphere is a combinatorial `(n + 1)`-ball. -/
theorem IsCombinatorialSphere.cone (hK : IsCombinatorialSphere K n) :
    IsCombinatorialBall (PreAbstractSimplicialComplex.cone K) (n + 1) := by
  simp only [PreAbstractSimplicialComplex.cone]
  simpa only [Nat.add_zero] using hK.join_ball isCombinatorialBall_top_pUnit

/-- The cone on a combinatorial `n`-ball is a combinatorial `(n + 1)`-ball. -/
theorem IsCombinatorialBall.cone (hK : IsCombinatorialBall K n) :
    IsCombinatorialBall (PreAbstractSimplicialComplex.cone K) (n + 1) := by
  simp only [PreAbstractSimplicialComplex.cone]
  simpa only [Nat.add_zero] using hK.join isCombinatorialBall_top_pUnit

/-- The cone on the void precomplex is the combinatorial zero-ball at the apex. -/
theorem isCombinatorialBall_cone_bot :
    IsCombinatorialBall
      (PreAbstractSimplicialComplex.cone (⊥ : PreAbstractSimplicialComplex α)) 0 := by
  rw [isCombinatorialBall_zero_iff]
  refine ⟨Sum.inr PUnit.unit, ?_⟩
  simp only [PreAbstractSimplicialComplex.cone]
  rw [bot_join, top_pUnit_eq_simplex, map_simplex]
  simp

/-- Coning a spherical face link produces the ball-shaped complex used by boundary criteria. -/
theorem IsCombinatorialSphere.cone_link
    (hlink : IsCombinatorialSphere (link K σ) n) :
    IsCombinatorialBall (PreAbstractSimplicialComplex.cone (link K σ)) (n + 1) :=
  hlink.cone

end PreAbstractSimplicialComplex
