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
import TauCeti.Data.Matrix.Basis

/-!
# Unitary conjugacy of `⋆`-homomorphisms out of matrix algebras

Let `φ ψ : Mₙ(R) → B` be `⋆`-homomorphisms into a unital `⋆`-ring `B`. They are conjugate by a
unitary of `B` as soon as the images of one diagonal matrix unit, and the complements of the images
of the identity, are Murray–von Neumann equivalent projections. The conjugating unitary is built
from the images of the matrix units. The same holds for `⋆`-homomorphisms out of a finite direct sum
of matrix algebras, with one diagonal matrix unit for each summand. Over `ℂ` this reduces the
unitary classification of `⋆`-homomorphisms `Mₙ(ℂ) → Mₘ(ℂ)` to their multiplicity
(`TauCeti/Analysis/Matrix/HomMultiplicity.lean`).

## Main statements

* `NonUnitalStarAlgHom.exists_mem_unitary_mul_map_mul_star_eq`: unitary conjugacy of two
  `⋆`-homomorphisms `Mₙ(R) → B` from elements implementing the equivalences of the relevant
  projections.
* `NonUnitalStarAlgHom.exists_mem_unitary_mul_map_pi_mul_star_eq`: the same for two
  `⋆`-homomorphisms `(∀ i, Matrix (n i) (n i) R) → B`.
* `NonUnitalStarAlgHom.exists_mem_unitary_mul_map_mul_star_eq_of_intertwining`: unitary conjugacy
  of two `⋆`-homomorphisms out of any unital `⋆`-algebra from an intertwining element.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Chapter 7.
* K. R. Davidson, *C⋆-Algebras by Example*, Fields Institute Monographs 6 (1996), Chapter III.
-/

public section

/-- If `star v * v` and `v * star v` are idempotent, then they are also the initial and final
projections of a partial isometry, namely `v * star v * v`. -/
private theorem exists_isStarPartialIsometry_eq {B : Type*} [Semigroup B] [StarMul B] {v p q : B}
    (hp : star v * v = p) (hq : v * star v = q) (hpp : p * p = p) (hqq : q * q = q) :
    ∃ w, IsStarPartialIsometry w ∧ star w * w = p ∧ w * star w = q := by
  have hqs : star q = q := by rw [← hq, star_mul, star_star]
  have h₁ : star (q * v) * (q * v) = p := by
    rw [star_mul, hqs, mul_assoc, ← mul_assoc q, hqq, ← hq, mul_assoc v, hp, ← mul_assoc, hp, hpp]
  have h₂ : q * v * star (q * v) = q := by
    rw [star_mul, hqs, mul_assoc, ← mul_assoc v, hq, hqq, hqq]
  exact ⟨q * v, isStarPartialIsometry_iff.2 (by rw [h₂, ← mul_assoc, hqq]), h₁, h₂⟩

namespace Matrix

variable {n R B : Type*} [Fintype n] [DecidableEq n] [CommSemiring R] [StarRing R] [Ring B]
  [StarRing B] [Algebra R B]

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
private theorem sum_mul_map (x : Matrix n n R) :
    (∑ j, ψ (single j i 1) * v * φ (single i j 1)) * φ x =
      ψ x * ∑ j, ψ (single j i 1) * v * φ (single i j 1) := by
  induction x using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => rw [map_add, map_add, mul_add, add_mul, hp, hq]
  | h_std_basis k l c =>
    rw [single_eq_smul_single_one k l c, map_smul, map_smul, mul_smul_comm, smul_mul_assoc,
      sum_mul_map_single]

private theorem map_one_mul_sum :
    ψ 1 * ∑ j, ψ (single j i 1) * v * φ (single i j 1) =
      ∑ j, ψ (single j i 1) * v * φ (single i j 1) := by
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul, one_mul]

variable {φ ψ i}

/-- If `v` is a partial isometry from `φ(Eᵢᵢ)` to `ψ(Eᵢᵢ)`, then `V = ∑ₖ ψ(Eₖᵢ) v φ(Eᵢₖ)` is a
partial isometry from `φ 1` to `ψ 1`: its initial projection is `φ 1`. -/
private theorem star_sum_mul_sum (hv : IsStarPartialIsometry v)
    (hvφ : star v * v = φ (single i i 1)) (hvψ : v * star v = ψ (single i i 1)) :
    star (∑ j, ψ (single j i 1) * v * φ (single i j 1)) *
      ∑ j, ψ (single j i 1) * v * φ (single i j 1) = φ 1 := by
  have hψv (y : B) : ψ (single i i 1) * (v * y) = v * y := by
    rw [← mul_assoc, ← hvψ, hv.mul_star_mul_self]
  have hvv (y : B) : star v * (v * y) = φ (single i i 1) * y := by rw [← mul_assoc, hvφ]
  simp only [star_sum, star_mul, star_map_single, star_one, Finset.sum_mul, Finset.mul_sum,
    mul_assoc, map_single_mul_map_single_mul, map_single_mul_map_single, mul_one, hψv, hvv,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← map_sum, sum_single_one]

/-- The final projection of `V = ∑ₖ ψ(Eₖᵢ) v φ(Eᵢₖ)` is `ψ 1`: `star V` is the element built
from `ψ`, `φ` and the partial isometry `star v`, whose initial projection is `ψ 1`. -/
private theorem sum_mul_star_sum (hv : IsStarPartialIsometry v)
    (hvφ : star v * v = φ (single i i 1)) (hvψ : v * star v = ψ (single i i 1)) :
    (∑ j, ψ (single j i 1) * v * φ (single i j 1)) *
      star (∑ j, ψ (single j i 1) * v * φ (single i j 1)) = ψ 1 := by
  have hV : star (∑ j, ψ (single j i 1) * v * φ (single i j 1)) =
      ∑ j, φ (single j i 1) * star v * ψ (single i j 1) := by
    simp [star_sum, star_mul, star_map_single, mul_assoc]
  have h := star_sum_mul_sum (φ := ψ) (ψ := φ) hv.star (by rw [star_star, hvψ])
    (by rw [star_star, hvφ])
  rwa [← hV, star_star] at h

variable (φ ψ i) in
/-- If `v` implements an equivalence of the projections `φ(Eᵢᵢ)` and `ψ(Eᵢᵢ)`, then some element
`V` has initial projection `φ 1` and final projection `ψ 1` and intertwines `φ` and `ψ`. When `v` is
a partial isometry, `V = ∑ₖ ψ(Eₖᵢ) v φ(Eᵢₖ)`. -/
private theorem exists_intertwining (hvφ : star v * v = φ (single i i 1))
    (hvψ : v * star v = ψ (single i i 1)) :
    ∃ V : B, star V * V = φ 1 ∧ V * star V = ψ 1 ∧ ψ 1 * V = V ∧ ∀ x, V * φ x = ψ x * V := by
  have h (φ : Matrix n n R →⋆ₙₐ[R] B) : φ (single i i 1) * φ (single i i 1) = φ (single i i 1) := by
    rw [← map_mul, single_mul_single_same, one_mul]
  obtain ⟨v, hv, hvφ, hvψ⟩ := exists_isStarPartialIsometry_eq hvφ hvψ (h φ) (h ψ)
  exact ⟨_, star_sum_mul_sum hv hvφ hvψ, sum_mul_star_sum hv hvφ hvψ, map_one_mul_sum φ ψ i,
    sum_mul_map φ ψ i⟩

end Matrix

namespace NonUnitalStarAlgHom

variable {R B : Type*} [CommSemiring R] [Ring B] [StarRing B] [Algebra R B]

/-- **Unitary conjugacy from an intertwining element.** Let `φ ψ : A → B` be `⋆`-homomorphisms of
unital `⋆`-rings, not necessarily preserving the unit. If `V` intertwines `φ` and `ψ` and implements
an equivalence of the projections `φ 1` and `ψ 1`, and some `w` implements an equivalence of `1 - φ
1` and `1 - ψ 1`, then `ψ` is the conjugate of `φ` by a unitary of `B`. When `V` and `w` are partial
isometries, that unitary is `V + w`. -/
theorem exists_mem_unitary_mul_map_mul_star_eq_of_intertwining {A : Type*} [Semiring A] [Star A]
    [Module R A] (φ ψ : A →⋆ₙₐ[R] B) {V w : B} (hVV : star V * V = φ 1) (hVV' : V * star V = ψ 1)
    (hVx : ∀ x, V * φ x = ψ x * V) (hwφ : star w * w = 1 - φ 1) (hwψ : w * star w = 1 - ψ 1) :
    ∃ u ∈ unitary B, ∀ x, u * φ x * star u = ψ x := by
  have hφφ : φ 1 * φ 1 = φ 1 := by rw [← map_mul, one_mul]
  have hψψ : ψ 1 * ψ 1 = ψ 1 := by rw [← map_mul, one_mul]
  have hφ1 : star (φ 1) = φ 1 := by rw [← hVV, star_mul, star_star]
  have hψ1 : star (ψ 1) = ψ 1 := by rw [← hVV', star_mul, star_star]
  -- Replace `w` by a partial isometry, and `V` by `ψ 1 * V`.
  obtain ⟨w, hw, hwφ, hwψ⟩ := exists_isStarPartialIsometry_eq hwφ hwψ
    (by simp [sub_mul, mul_sub, hφφ]) (by simp [sub_mul, mul_sub, hψψ])
  obtain ⟨V, hVV, hVV', hψV, hVx⟩ : ∃ V, star V * V = φ 1 ∧ V * star V = ψ 1 ∧ ψ 1 * V = V ∧
      ∀ x, V * φ x = ψ x * V := by
    refine ⟨ψ 1 * V, ?_, ?_, by rw [← mul_assoc, hψψ], fun x ↦ ?_⟩
    · rw [← hVx, star_mul, hφ1, mul_assoc, ← mul_assoc _ V, hVV, hφφ, hφφ]
    · rw [star_mul, hψ1, mul_assoc, ← mul_assoc V, hVV', hψψ, hψψ]
    · rw [← hVx, mul_assoc, ← map_mul, one_mul, ← mul_assoc, ← hVx, mul_assoc, ← map_mul, mul_one]
  have hVφ : V * φ 1 = V := by rw [hVx, hψV]
  -- `w` vanishes on the range of `φ 1`, and its range is orthogonal to the range of `ψ 1`
  have hwφx (x : A) : w * φ x = 0 := by
    rw [← hw.mul_star_mul_self, mul_assoc w, hwφ]
    simp [mul_assoc, sub_mul, ← map_mul]
  have hψw : ψ 1 * w = 0 := by
    rw [← hw.mul_star_mul_self, hwψ]
    simp [← mul_assoc, mul_sub, ← map_mul]
  have hVw : star V * w = 0 := by
    rw [← hψV]
    simp [mul_assoc, hψ1, hψw]
  have hwV : star w * V = 0 := by rw [← star_star V, ← star_mul, hVw, star_zero]
  have hwV' : w * star V = 0 := by
    rw [← hVφ]
    simp [← mul_assoc, hφ1, hwφx]
  have hVw' : V * star w = 0 := by rw [← star_star V, ← star_mul, hwV', star_zero]
  refine ⟨V + w, Unitary.mem_iff.mpr ⟨?_, ?_⟩, fun x => ?_⟩
  · simp [add_mul, mul_add, hVV, hVw, hwV, hwφ]
  · simp [add_mul, mul_add, hVV', hVw', hwV', hwψ]
  · rw [add_mul, hwφx, add_zero, hVx]
    simp [mul_assoc, mul_add, hVV', hVw', ← map_mul]

variable [StarRing R]

/-- **Unitary conjugacy of `⋆`-homomorphisms out of a matrix algebra.** Let `φ ψ : Mₙ(R) → B` be
`⋆`-homomorphisms into a unital `⋆`-ring `B`. If some `v` implements an equivalence of the
projections `φ(Eᵢᵢ)` and `ψ(Eᵢᵢ)`, and some `w` an equivalence of `1 - φ 1` and `1 - ψ 1`, then `ψ`
is the conjugate of `φ` by a unitary of `B`. When `v` and `w` are partial isometries, that unitary
is `u = ∑ₖ ψ(Eₖᵢ) v φ(Eᵢₖ) + w`. -/
theorem exists_mem_unitary_mul_map_mul_star_eq {n : Type*} [Fintype n] [DecidableEq n]
    (φ ψ : Matrix n n R →⋆ₙₐ[R] B) (i : n) {v w : B}
    (hvφ : star v * v = φ (.single i i 1)) (hvψ : v * star v = ψ (.single i i 1))
    (hwφ : star w * w = 1 - φ 1) (hwψ : w * star w = 1 - ψ 1) :
    ∃ u ∈ unitary B, ∀ x, u * φ x * star u = ψ x := by
  obtain ⟨V, h₁, h₂, -, h₄⟩ := Matrix.exists_intertwining φ ψ i hvφ hvψ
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
  cases nonempty_fintype ι
  have hV (i : ι) : ∃ V : B, star V * V = φ (Pi.single i 1) ∧ V * star V = ψ (Pi.single i 1) ∧
      ψ (Pi.single i 1) * V = V ∧ ∀ x, V * φ (Pi.single i x) = ψ (Pi.single i x) * V := by
    rcases isEmpty_or_nonempty (n i) with _ | hn
    · have h0 (x : Matrix (n i) (n i) R) : x = 0 := Subsingleton.elim _ _
      exact ⟨0, by simp [h0]⟩
    · obtain ⟨a, v, hvφ, hvψ⟩ := hv i hn
      simpa using Matrix.exists_intertwining (φ.comp (single R (fun i ↦ Matrix (n i) (n i) R) i))
        (ψ.comp (single R (fun i ↦ Matrix (n i) (n i) R) i)) a (by simpa using hvφ)
        (by simpa using hvψ)
  choose V h₁ h₂ h₃ h₄ using hV
  -- The unit of the `i`-th summand cuts an element down to its `i`-th component.
  have hl (i : ι) (x : ∀ i, Matrix (n i) (n i) R) : Pi.single i 1 * x = Pi.single i (x i) := by
    rw [← Pi.single_mul_left, one_mul]
  have hr (i : ι) (x : ∀ i, Matrix (n i) (n i) R) : x * Pi.single i 1 = Pi.single i (x i) := by
    rw [← Pi.single_mul_right, mul_one]
  have hVφ (i : ι) : V i * φ (Pi.single i 1) = V i := by rw [h₄, h₃]
  have hx (i : ι) (x : ∀ i, Matrix (n i) (n i) R) : V i * φ x = ψ x * V i := by
    calc V i * φ x = V i * φ (Pi.single i (x i)) := by rw [← hl, map_mul, ← mul_assoc, hVφ]
      _ = ψ x * V i := by rw [h₄, ← hr, map_mul, mul_assoc, h₃]
  have hVs (i : ι) : star (V i) * ψ (Pi.single i 1) = star (V i) := by
    rw [← h₂, ← mul_assoc, h₁, ← hVφ, star_mul, ← map_star, ← Pi.single_star, star_one,
      ← mul_assoc, ← map_mul, ← Pi.single_mul, one_mul]
  have h0 {i j : ι} (h : i ≠ j) : star (V i) * V j = 0 := by
    rw [← hVs, mul_assoc, ← h₃ j, ← mul_assoc (ψ _), ← map_mul, Pi.single_mul_single_of_ne h,
      map_zero, zero_mul, mul_zero]
  have h0' {i j : ι} (h : i ≠ j) : V i * star (V j) = 0 := by
    rw [← hVφ i, ← hVφ j, star_mul, ← map_star, ← Pi.single_star, star_one, mul_assoc,
      ← mul_assoc (φ _), ← map_mul, Pi.single_mul_single_of_ne h, map_zero, zero_mul, mul_zero]
  refine φ.exists_mem_unitary_mul_map_mul_star_eq_of_intertwining ψ (V := ∑ i, V i) ?_ ?_ ?_
    hwφ hwψ
  · rw [star_sum, Finset.sum_mul_sum, ← Finset.univ_sum_single (1 : ∀ i, Matrix (n i) (n i) R),
      map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ h0 hj.symm) (by simp), h₁, Pi.one_apply]
  · rw [star_sum, Finset.sum_mul_sum, ← Finset.univ_sum_single (1 : ∀ i, Matrix (n i) (n i) R),
      map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ h0' hj.symm) (by simp), h₂, Pi.one_apply]
  · intro x
    simp only [Finset.sum_mul, Finset.mul_sum, hx]

end NonUnitalStarAlgHom
