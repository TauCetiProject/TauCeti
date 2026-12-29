/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.Algebra.Star.PartialIsometry
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Algebra.Star.Pi
import TauCeti.Algebra.Star.StarAlgHom
import TauCeti.Data.Matrix.Basis
import TauCeti.RingTheory.Idempotents.Matrix

/-!
# Unitary conjugacy of `⋆`-homomorphisms out of matrix algebras

Let `φ ψ : Mₙ(R) → B` be `⋆`-homomorphisms into a `⋆`-ring `B`, possibly without unit. If the images
of one diagonal matrix unit `Eᵢᵢ` are Murray–von Neumann equivalent projections, then `φ` and `ψ`
are intertwined by a partial isometry from `φ 1` to `ψ 1`. If `v` is a partial isometry implementing
the equivalence of `φ(Eᵢᵢ)` and `ψ(Eᵢᵢ)`, then `V = ∑ₖ ψ(Eₖᵢ) v φ(Eᵢₖ)` is such an intertwiner.

If `B` is unital and the complements `1 - φ 1` and `1 - ψ 1` are equivalent too, by a partial
isometry `w`, then `V + w` is a unitary of `B` conjugating `φ` to `ψ`
(`NonUnitalStarAlgHom.exists_mem_unitary_mul_map_mul_star_eq_of_intertwining`). The same holds for
`⋆`-homomorphisms out of a finite direct sum of matrix algebras, with one diagonal matrix unit for
each summand. Over `ℂ` this reduces the unitary classification of `⋆`-homomorphisms
`Mₙ(ℂ) → Mₘ(ℂ)` to their multiplicity (`TauCeti/Analysis/Matrix/HomMultiplicity.lean`).

## Main statements

* `NonUnitalStarAlgHom.exists_isStarPartialIsometry_mul_map_eq`: a partial isometry from `φ 1` to
  `ψ 1` intertwining two `⋆`-homomorphisms `φ ψ : Mₙ(R) → B`.
* `NonUnitalStarAlgHom.exists_isStarPartialIsometry_mul_map_pi_eq`: the same for two
  `⋆`-homomorphisms `(∀ i, Matrix (n i) (n i) R) → B`.
* `NonUnitalStarAlgHom.exists_mem_unitary_mul_map_mul_star_eq`: unitary conjugacy of two
  `⋆`-homomorphisms `Mₙ(R) → B` from elements implementing the equivalences of the relevant
  projections.
* `NonUnitalStarAlgHom.exists_mem_unitary_mul_map_pi_mul_star_eq`: the same for two
  `⋆`-homomorphisms `(∀ i, Matrix (n i) (n i) R) → B`.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Chapter 7.
* K. R. Davidson, *C⋆-Algebras by Example*, Fields Institute Monographs 6 (1996), Chapter III.
-/

public section

open scoped Function StarRing

namespace Matrix

variable {n R B : Type*} [Fintype n] [DecidableEq n] [Semiring R] [StarRing R]
  [NonUnitalSemiring B] [StarRing B] [DistribMulAction R B]

/-- Products of images of matrix units, associated to the right. -/
private theorem map_single_mul_map_single_mul (φ : Matrix n n R →⋆ₙₐ[R] B) (i j k l : n)
    (x : B) : φ (single i j 1) * (φ (single k l 1) * x) =
      if j = k then φ (single i l 1) * x else 0 := by
  rw [← mul_assoc, map_single_mul_map_single, mul_one, ite_mul, zero_mul]

variable (φ ψ : Matrix n n R →⋆ₙₐ[R] B) (i : n) {v : B}

/-- The element `V = ∑ₖ ψ(Eₖᵢ) v φ(Eᵢₖ)` intertwines `φ` and `ψ` on matrix units. -/
private theorem sum_mul_map_single (k l : n) :
    (∑ j, ψ (single j i 1) * v * φ (single i j 1)) * φ (single k l 1) =
      ψ (single k l 1) * ∑ j, ψ (single j i 1) * v * φ (single i j 1) := by
  simp [Finset.sum_mul, Finset.mul_sum, mul_assoc, map_single_mul_map_single_mul,
    map_single_mul_map_single]

/-- The element `V = ∑ₖ ψ(Eₖᵢ) v φ(Eᵢₖ)` intertwines `φ` and `ψ`. -/
private theorem sum_mul_map [IsScalarTower R B B] [SMulCommClass R B B] (x : Matrix n n R) :
    (∑ j, ψ (single j i 1) * v * φ (single i j 1)) * φ x =
      ψ x * ∑ j, ψ (single j i 1) * v * φ (single i j 1) := by
  induction x using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => rw [map_add, map_add, mul_add, add_mul, hp, hq]
  | h_std_basis k l c =>
    rw [single_eq_smul_single_one k l c, map_smul, map_smul, mul_smul_comm, smul_mul_assoc,
      sum_mul_map_single]

variable {φ ψ i}

/-- The summands of `V = ∑ₖ ψ(Eₖᵢ) v φ(Eᵢₖ)` are pairwise star-orthogonal. -/
private theorem pairwise_isStarOrtho :
    Pairwise ((· ⋆⟂ ·) on fun j ↦ ψ (single j i 1) * v * φ (single i j 1)) := fun j k hjk ↦
  .mul' (by simp [star_map_single, mul_assoc, map_single_mul_map_single_mul, hjk.symm])
    (by simp [star_map_single, map_single_mul_map_single, hjk])

/-- If `v` is a partial isometry from `φ(Eᵢᵢ)` to `ψ(Eᵢᵢ)`, then `ψ(Eⱼᵢ) v φ(Eᵢⱼ)` has initial
projection `φ(Eⱼⱼ)`. -/
private theorem star_mul_mul_mul_self (hv : IsStarPartialIsometry v)
    (hvφ : star v * v = φ (single i i 1)) (hvψ : v * star v = ψ (single i i 1)) (j : n) :
    star (ψ (single j i 1) * v * φ (single i j 1)) * (ψ (single j i 1) * v * φ (single i j 1)) =
      φ (single j j 1) := by
  have hψv : ψ (single i i 1) * v = v := by rw [← hvψ, hv.mul_star_mul_self]
  calc _ = φ (single j i 1) * (star v * (ψ (single i j 1) * ψ (single j i 1) * v)) *
        φ (single i j 1) := by simp [star_map_single, mul_assoc]
    _ = φ (single j j 1) := by
      simp [map_single_mul_map_single, hψv, hvφ]

/-- If `v` is a partial isometry from `φ(Eᵢᵢ)` to `ψ(Eᵢᵢ)`, then `V = ∑ₖ ψ(Eₖᵢ) v φ(Eᵢₖ)` has
initial projection `φ 1`. -/
private theorem star_sum_mul_sum (hv : IsStarPartialIsometry v)
    (hvφ : star v * v = φ (single i i 1)) (hvψ : v * star v = ψ (single i i 1)) :
    star (∑ j, ψ (single j i 1) * v * φ (single i j 1)) *
      ∑ j, ψ (single j i 1) * v * φ (single i j 1) = φ 1 := by
  rw [pairwise_isStarOrtho.star_sum_mul_sum_of_isStarOrtho,
    Finset.sum_congr rfl fun j _ ↦ star_mul_mul_mul_self hv hvφ hvψ j, ← map_sum, sum_single_one]

end Matrix

namespace NonUnitalStarAlgHom

section Intertwining

open Matrix

variable {R B : Type*} [Semiring R] [StarRing R] [NonUnitalSemiring B] [StarRing B]
  [DistribMulAction R B]
  [IsScalarTower R B B] [SMulCommClass R B B]

/-- **Intertwining `⋆`-homomorphisms out of a matrix algebra.** Let `φ ψ : Mₙ(R) → B` be
`⋆`-homomorphisms into a `⋆`-ring `B`, possibly without unit. If some `v` implements an equivalence
of the projections `φ(Eᵢᵢ)` and `ψ(Eᵢᵢ)`, then there is a partial isometry with initial projection
`φ 1` and final projection `ψ 1` that intertwines `φ` and `ψ`. -/
theorem exists_isStarPartialIsometry_mul_map_eq {n : Type*} [Fintype n] [DecidableEq n]
    (φ ψ : Matrix n n R →⋆ₙₐ[R] B) (i : n) {v : B} (hvφ : star v * v = φ (single i i 1))
    (hvψ : v * star v = ψ (single i i 1)) :
    ∃ V : B, IsStarPartialIsometry V ∧ star V * V = φ 1 ∧ V * star V = ψ 1 ∧
      ∀ x, V * φ x = ψ x * V := by
  have h (φ : Matrix n n R →⋆ₙₐ[R] B) : IsIdempotentElem (φ (Matrix.single i i 1)) :=
    (Matrix.isIdempotentElem_single_one i).map φ
  -- Replace `v` by a partial isometry.
  have hv := IsStarPartialIsometry.mul_star_self_mul_self (hvψ ▸ h ψ)
  have hφ := (hvφ ▸ h φ : IsIdempotentElem (star v * v)).star_mul_star_self_mul_self.trans hvφ
  have hψ := (hvψ ▸ h ψ : IsIdempotentElem (v * star v)).mul_star_self_mul_self_star.trans hvψ
  generalize v * star v * v = u at hv hφ hψ
  have hV := star_sum_mul_sum hv hφ hψ
  -- `star V` is the element built from `ψ`, `φ` and the partial isometry `star u`.
  have hV' := star_sum_mul_sum hv.star (by rwa [star_star]) (by rwa [star_star])
  have hs : ∑ j, φ (Matrix.single j i 1) * star u * ψ (Matrix.single i j 1) =
      star (∑ j, ψ (Matrix.single j i 1) * u * φ (Matrix.single i j 1)) := by
    simp [star_sum, star_map_single, mul_assoc]
  rw [hs, star_star] at hV'
  refine ⟨_, ?_, hV, hV', sum_mul_map φ ψ i⟩
  rw [isStarPartialIsometry_iff, hV', Finset.mul_sum]
  simp only [← mul_assoc, ← map_mul, one_mul]

/-- **Intertwining `⋆`-homomorphisms out of a direct sum of matrix algebras.** Let
`φ ψ : ⨁ᵢ M_{nᵢ}(R) → B` be `⋆`-homomorphisms into a `⋆`-ring `B`, possibly without unit. If for one
diagonal matrix unit `e` in each nonzero summand the projections `φ e` and `ψ e` are equivalent,
then there is a partial isometry with initial projection `φ 1` and final projection `ψ 1` that
intertwines `φ` and `ψ`. Here `p` and `q` are equivalent if `p = star v * v` and `q = v * star v`
for some `v`. -/
theorem exists_isStarPartialIsometry_mul_map_pi_eq {ι : Type*} [Finite ι] [DecidableEq ι]
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (φ ψ : (∀ i, Matrix (n i) (n i) R) →⋆ₙₐ[R] B)
    (hv : ∀ i, Nonempty (n i) → ∃ (a : n i) (v : B),
      star v * v = φ (Pi.single i (single a a 1)) ∧ v * star v = ψ (Pi.single i (single a a 1))) :
    ∃ V : B, IsStarPartialIsometry V ∧ star V * V = φ 1 ∧ V * star V = ψ 1 ∧
      ∀ x, V * φ x = ψ x * V := by
  cases nonempty_fintype ι
  -- Partial isometries `V i` intertwining the restrictions of `φ` and `ψ` to the summands.
  have hV (i : ι) : ∃ V : B, IsStarPartialIsometry V ∧ star V * V = φ (Pi.single i 1) ∧
      V * star V = ψ (Pi.single i 1) ∧ ∀ x, V * φ (Pi.single i x) = ψ (Pi.single i x) * V := by
    rcases isEmpty_or_nonempty (n i) with _ | hn
    · have h0 (x : Matrix (n i) (n i) R) : x = 0 := Subsingleton.elim _ _
      exact ⟨0, .zero _, by simp [h0]⟩
    · obtain ⟨a, v, hvφ, hvψ⟩ := hv i hn
      simpa using exists_isStarPartialIsometry_mul_map_eq
        (φ.comp (.single R (fun i ↦ Matrix (n i) (n i) R) i))
        (ψ.comp (.single R (fun i ↦ Matrix (n i) (n i) R) i)) a (by simpa using hvφ)
        (by simpa using hvψ)
  choose V hVi h₁ h₂ h₄ using hV
  have hVφ (i : ι) : V i * φ (Pi.single i 1) = V i := by rw [← h₁, (hVi i).mul_star_mul_self_assoc]
  have hψV (i : ι) : ψ (Pi.single i 1) * V i = V i := by rw [← h₂, (hVi i).mul_star_mul_self]
  -- The unit of the `i`-th summand cuts an element down to its `i`-th component, so `V i`
  -- intertwines `φ` and `ψ`.
  have hx (i : ι) (x : ∀ i, Matrix (n i) (n i) R) : V i * φ x = ψ x * V i := by
    have h₁x : Pi.single i 1 * x = Pi.single i (x i) := by rw [← Pi.single_mul_left, one_mul]
    have hx₁ : x * Pi.single i 1 = Pi.single i (x i) := by rw [← Pi.single_mul_right, mul_one]
    calc V i * φ x = V i * φ (Pi.single i 1) * φ x := by rw [hVφ]
      _ = V i * φ (Pi.single i (x i)) := by rw [mul_assoc, ← map_mul, h₁x]
      _ = ψ x * (ψ (Pi.single i 1) * V i) := by rw [h₄, ← mul_assoc, ← map_mul, hx₁]
      _ = ψ x * V i := by rw [hψV]
  -- Different summands are orthogonal, so the `V i` are star-orthogonal and can be added.
  have hort : Pairwise ((· ⋆⟂ ·) on V) := fun i j hij ↦ ((hVi i).isStarOrtho_iff (hVi j)).2 <| by
    rw [h₁, h₁, h₂, h₂, ← map_mul, ← map_mul, Pi.single_mul_single_of_ne hij, map_zero, map_zero]
    exact ⟨rfl, rfl⟩
  have hsum (φ : (∀ i, Matrix (n i) (n i) R) →⋆ₙₐ[R] B) : ∑ i, φ (Pi.single i 1) = φ 1 := by
    rw [← map_sum]
    exact congrArg φ (Finset.univ_sum_single 1)
  have h₂V : (∑ i, V i) * star (∑ i, V i) = ψ 1 := by
    rw [hort.sum_mul_star_sum_of_isStarOrtho, Finset.sum_congr rfl fun i _ ↦ h₂ i, hsum]
  refine ⟨∑ i, V i, isStarPartialIsometry_iff.2 ?_, ?_, h₂V, fun x ↦ ?_⟩
  · rw [h₂V, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hψV i, ← mul_assoc, ← map_mul, one_mul]
  · rw [hort.star_sum_mul_sum_of_isStarOrtho, Finset.sum_congr rfl fun i _ ↦ h₁ i, hsum]
  · simp only [Finset.sum_mul, Finset.mul_sum, hx]

end Intertwining

variable {R B : Type*} [Semiring R] [StarRing R] [Ring B] [StarRing B] [DistribMulAction R B]
  [IsScalarTower R B B] [SMulCommClass R B B]

/-- **Unitary conjugacy of `⋆`-homomorphisms out of a matrix algebra.** Let `φ ψ : Mₙ(R) → B` be
`⋆`-homomorphisms into a unital `⋆`-ring `B`. If some `v` implements an equivalence of the
projections `φ(Eᵢᵢ)` and `ψ(Eᵢᵢ)`, and some `w` an equivalence of `1 - φ 1` and `1 - ψ 1`, then `ψ`
is the conjugate of `φ` by a unitary of `B`. -/
theorem exists_mem_unitary_mul_map_mul_star_eq {n : Type*} [Fintype n] [DecidableEq n]
    (φ ψ : Matrix n n R →⋆ₙₐ[R] B) (i : n) {v w : B}
    (hvφ : star v * v = φ (.single i i 1)) (hvψ : v * star v = ψ (.single i i 1))
    (hwφ : star w * w = 1 - φ 1) (hwψ : w * star w = 1 - ψ 1) :
    ∃ u ∈ unitary B, ∀ x, u * φ x * star u = ψ x := by
  obtain ⟨V, -, h₁, h₂, h₄⟩ := exists_isStarPartialIsometry_mul_map_eq φ ψ i hvφ hvψ
  exact φ.exists_mem_unitary_mul_map_mul_star_eq_of_intertwining ψ h₁ h₂ h₄ hwφ hwψ

/-- **Unitary conjugacy of `⋆`-homomorphisms out of a direct sum of matrix algebras.** Let `φ ψ : ⨁ᵢ
M_{nᵢ}(R) → B` be `⋆`-homomorphisms into a unital `⋆`-ring `B`. If for one diagonal matrix unit `e`
in each nonzero summand the projections `φ e` and `ψ e` are equivalent, and `1 - φ 1` and `1 - ψ 1`
are equivalent, then `ψ` is the conjugate of `φ` by a unitary of `B`. Here `p` and `q` are
equivalent if `p = star v * v` and `q = v * star v` for some `v`. -/
theorem exists_mem_unitary_mul_map_pi_mul_star_eq {ι : Type*} [Finite ι] [DecidableEq ι]
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (φ ψ : (∀ i, Matrix (n i) (n i) R) →⋆ₙₐ[R] B) {w : B}
    (hv : ∀ i, Nonempty (n i) → ∃ (a : n i) (v : B),
      star v * v = φ (Pi.single i (.single a a 1)) ∧ v * star v = ψ (Pi.single i (.single a a 1)))
    (hwφ : star w * w = 1 - φ 1) (hwψ : w * star w = 1 - ψ 1) :
    ∃ u ∈ unitary B, ∀ x, u * φ x * star u = ψ x := by
  obtain ⟨V, -, h₁, h₂, h₃⟩ := exists_isStarPartialIsometry_mul_map_pi_eq φ ψ hv
  exact φ.exists_mem_unitary_mul_map_mul_star_eq_of_intertwining ψ h₁ h₂ h₃ hwφ hwψ

end NonUnitalStarAlgHom
