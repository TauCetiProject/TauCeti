/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.UnipotentFlow
public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet
import Mathlib.Algebra.Polynomial.Roots

/-!
# Algebraic sets along polynomial paths

If a polynomial path meets an algebraic set at infinitely many times,
each defining equation vanishes on the entire path. In particular,
this applies to continuous real unipotent flows in matrix coordinates.
-/

public section

open Set Polynomial

namespace TauCeti.IsAlgebraicSet

/-- The times at which a polynomial path belongs to an algebraic set are
either finite or all times. No uniform bound on the degrees is necessary. -/
theorem mem_of_polynomial_path {K G ι : Type*} [CommRing K] [IsDomain K]
    {c : G → ι → K} {S : Set G} (hS : IsAlgebraicSet c S) {f : K → G}
    (hp : ∀ i, ∃ q : K[X], ∀ t, q.eval t = c (f t) i)
    (hs : (f ⁻¹' S).Infinite) (t : K) : f t ∈ S := by
  choose q hq using hp
  apply isAlgebraicSet_iff.mp hS
  intro p h
  have he (s : K) : (MvPolynomial.aeval q p).eval s = MvPolynomial.eval (c (f s)) p := by
    simpa only [Polynomial.coe_aeval_eq_eval, hq, MvPolynomial.aeval_eq_eval] using
      MvPolynomial.comp_aeval_apply (f := q) (Polynomial.aeval s) p
  have hz : MvPolynomial.aeval q p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine hs.mono ?_
    intro s hmem
    change (MvPolynomial.aeval q p).eval s = Polynomial.eval s 0
    rw [he, h _ (Set.mem_preimage.mp hmem), Polynomial.eval_zero]
  rw [← he, hz, Polynomial.eval_zero]

/-- A continuous real unipotent flow lies in an algebraic set if it
meets that set at infinitely many times in the given representation. -/
theorem mem_of_unipotent_flow {G ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : G → Matrix ι ι ℝ} {S : Set G}
    (hS : IsAlgebraicSet (fun g ↦ Function.uncurry (ρ g)) S) {u : ℝ → G}
    (hc : Continuous (ρ ∘ u)) (hm : ∀ s t, ρ (u (s + t)) = ρ (u s) * ρ (u t))
    (hn : ∀ t, IsNilpotent (ρ (u t) - 1)) (hs : (u ⁻¹' S).Infinite) (t : ℝ) : u t ∈ S := by
  refine hS.mem_of_polynomial_path ?_ hs t
  rintro ⟨i, j⟩
  obtain ⟨p, -, hp⟩ := hc.exists_polynomial_entry_of_unipotent_flow hm hn i j
  exact ⟨p, hp⟩

end TauCeti.IsAlgebraicSet
