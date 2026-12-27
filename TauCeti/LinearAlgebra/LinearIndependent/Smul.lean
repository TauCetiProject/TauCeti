/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Linear independence and scalar multiples

If the rescaled family `w • v` is linearly independent over a semiring `R`, then so is `v`
(`LinearIndependent.of_smul`). The rescaling may use any scalars whose action on the module
commutes with that of `R` and agrees with their action on coefficients. This includes
rescaling by elements of a commutative semiring itself and by integers over any ring.

Mathlib has the converse directions, `LinearIndependent.smul_of_isRightRegular` and
`LinearIndependent.units_smul`, and the equivalence `LinearIndependent.units_smul_iff` for unit
scalars.

If a member of a linearly independent family is a multiple `c • w` of a vector `w` in the span of
the family, then `c` is a unit (`LinearIndependent.isUnit_of_eq_smul_of_mem_span`): the members of
a basis of a lattice are primitive vectors.
-/

public section

/-- A family is linearly independent if a rescaling by commuting scalars is linearly
independent. No regularity assumption on the scalars is needed. -/
theorem LinearIndependent.of_smul {ι R S M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [SMul S R] [SMul S M] [IsScalarTower S R M] [SMulCommClass S R M]
    {v : ι → M} {w : ι → S} (h : LinearIndependent R (w • v)) :
    LinearIndependent R v := by
  classical
  -- Cancelling a scalar on coefficients follows from independence at its own index.
  have hw (j : ι) : Function.Injective (fun a : R ↦ w j • a) := by
    intro a b hab
    apply linearIndependent_iff'ₛ.mp h {j} (fun _ ↦ a) (fun _ ↦ b) _ j (Finset.mem_singleton_self j)
    simp only [Finset.sum_singleton, Pi.smul_apply', ← smul_comm (w j), ← smul_assoc, hab]
  -- Undo the rescaling one index at a time on the support of a finite relation.
  let u (s : Finset ι) (j : ι) := if j ∈ s then v j else w j • v j
  have hu (s : Finset ι) : LinearIndependent R (u s) := by
    induction s using Finset.induction_on with
    | empty => simpa [u, Pi.smul_def'] using h
    | @insert i s hi ih =>
      rw [linearIndependent_iff'ₛ] at ih ⊢
      intro t a b hab j hj
      let lift (c : ι → R) (k : ι) := if k = i then c k else w i • c k
      have hsum (c : ι → R) : ∑ k ∈ t, lift c k • u s k =
          (w i • (1 : R)) • ∑ k ∈ t, c k • u (insert i s) k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [smul_assoc, one_smul]
        by_cases hki : k = i
        · subst k
          simp [lift, u, hi, smul_comm (w i)]
        · simp [lift, u, hki, smul_assoc]
      have he := ih t (lift a) (lift b) (by rw [hsum, hsum, hab]) j hj
      by_cases hji : j = i
      · simpa [lift, hji] using he
      · exact hw i (by simpa [lift, hji] using he)
  rw [linearIndependent_iff'ₛ]
  intro s a b hab
  apply linearIndependent_iff'ₛ.mp (hu s) s a b
  simpa +contextual [u] using hab

/-- If a member `v i` of a linearly independent family is a multiple `c • w` of a vector `w` in the
span of the family, then `c` is a unit. -/
theorem LinearIndependent.isUnit_of_eq_smul_of_mem_span {ι R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {v : ι → M} (hv : LinearIndependent R v) {i : ι} {c : R}
    {w : M} (hw : w ∈ Submodule.span R (Set.range v)) (h : v i = c • w) : IsUnit c := by
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hw
  have hca : Finsupp.single i 1 = c • a := hv (by
    simpa [Finsupp.linearCombination_apply] using h)
  exact .of_mul_eq_one (a i) (by simpa using (DFunLike.congr_fun hca i).symm)
