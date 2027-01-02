/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Pi

/-!
# Integral dominance in an orthogonal sum of root pairings

Let `P k` be a finite family of root pairings with bases `b k`. The simple roots of the orthogonal
sum `RootPairing.pi P` with the base `RootPairing.Base.pi b` are those of the factors, each in its
own factor. So a difference of two weights is a natural sum of simple roots exactly when each of its
components is, and integral root dominance `RootPairing.rootLE` is tested factor by factor. The same
holds for coweights, that is, for the dual root pairings and dual bases.

## Main results

* `RootPairing.rootLE_pi_iff`: integral dominance of weights is tested factor by factor.
* `RootPairing.rootLE_flip_pi_iff`: so is integral dominance of coweights.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2 (orthogonal sums).
-/

public section

namespace RootPairing

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R] [NeZero (2 : R)]
  {ι M N : κ → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
  [∀ k, AddCommGroup (N k)] [∀ k, Module R (N k)] {P : ∀ k, RootPairing (ι k) R (M k) (N k)}
  {b : ∀ k, (P k).Base}

/-- **Integral dominance in an orthogonal sum** is tested factor by factor. -/
@[simp]
theorem rootLE_pi_iff {x y : ∀ k, M k} :
    (pi P).rootLE (Base.pi b) x y ↔ ∀ k, (P k).rootLE (b k) (x k) (y k) := by
  have hsum (n : (Σ k, ι k) → ℕ) (k : κ) :
      (∑ i ∈ (Base.pi b).support, n i • (pi P).root i) k =
        ∑ i ∈ (b k).support, n ⟨k, i⟩ • (P k).root i := by
    rw [Base.support_pi, Finset.sum_sigma, Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl.symm]
    · simp
  simp only [rootLE_iff_exists_nat]
  refine ⟨fun ⟨n, hn⟩ k ↦ ⟨fun i ↦ n ⟨k, i⟩, by rw [← hsum, ← hn, Pi.sub_apply]⟩, fun h ↦ ?_⟩
  choose n hn using h
  exact ⟨fun i ↦ n i.1 i.2, funext fun k ↦ by rw [hsum, Pi.sub_apply, hn]⟩

/-- **Integral dominance of coweights in an orthogonal sum** is tested factor by factor. -/
@[simp]
theorem rootLE_flip_pi_iff {x y : ∀ k, N k} :
    (pi P).flip.rootLE (Base.pi b).flip x y ↔ ∀ k, (P k).flip.rootLE (b k).flip (x k) (y k) :=
  Base.flip_pi_induction b (p := fun Q c ↦ Q.rootLE c x y ↔ _) rootLE_pi_iff

end RootPairing
