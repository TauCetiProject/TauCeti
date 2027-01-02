/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Central.Matrix
public import Mathlib.Algebra.Central.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Unique

/-!
# Wedderburn-Artin for central simple algebras

Mathlib's `IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite` writes a finite-dimensional
simple `K`-algebra `A` as a matrix algebra `Matrix (Fin n) (Fin n) D` over a division algebra `D`,
but it says nothing about the centre of `D`: the theorem is about simplicity alone. For the theory
of central simple algebras one needs the refinement in which `D` is again **central** over `K`,
because that is the hypothesis every later structure theorem (the degree, Skolem-Noether, the Brauer
group) carries.

This file supplies the missing step. Feeding Mathlib's Wedderburn-Artin theorem the centrality
descent `Algebra.IsCentral.of_matrix` gives `A ≃ₐ[K] Matrix (Fin n) (Fin n) D` with `D` a
central division algebra, together with the dimension count `finrank K A = n ^ 2 * finrank K D`.

The same file settles the finite base field. A finite division ring is a field (little Wedderburn),
so `Algebra.IsCentral.baseField_essentially_unique` collapses a finite central division algebra to
its base field, and every central simple algebra over a finite field is a full matrix algebra
`Matrix (Fin n) (Fin n) K`. In particular its dimension is the square `n ^ 2`. Centrality is what
makes this work: `𝔽_{q^m}` is a finite division algebra over `𝔽_q` which is *not* the base field,
the failure being exactly that its structure map is not surjective.

## Main results

* `IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing`: **Wedderburn-Artin for central
  simple algebras**. A finite-dimensional central simple `K`-algebra `A` is
  `Matrix (Fin n) (Fin n) D` for a finite-dimensional **central** division `K`-algebra `D`, and
  `finrank K A = n ^ 2 * finrank K D`.
* `IsSimpleRing.isDomain_or_nonempty_algEquiv_matrix`: a simple `K`-algebra whose dimension is
  `p ^ 2` for a prime `p` is a division algebra or isomorphic to `Matrix (Fin p) (Fin p) K`.
* `IsSimpleRing.exists_algEquiv_matrix_of_forall_nonempty_algEquiv`: over a field whose
  finite-dimensional central division algebras are all the field itself, every
  finite-dimensional central simple algebra is a full matrix algebra over that field. It is the
  criterion behind `IsSimpleRing.exists_algEquiv_matrix_of_finite` below and
  `IsSimpleRing.exists_algEquiv_matrix_of_isSepClosed` in
  `TauCeti/Algebra/CentralSimple/SeparablyClosed.lean`.
* `TauCeti.baseFieldAlgEquivOfFinite`: a finite central division algebra over a field is the base
  field.
* `IsSimpleRing.exists_algEquiv_matrix_of_finite`: a central simple algebra over a
  **finite** field is a full matrix algebra over that field, so in particular its dimension is the
  perfect square `n ^ 2`. That dimension count holds over every base field, by
  `IsSimpleRing.isSquare_finrank` in `TauCeti/Algebra/CentralSimple/Degree.lean`, which is
  the statement to use; only the matrix presentation itself is special to a finite field.

## Implementation notes

`TauCeti.baseFieldAlgEquivOfFinite` assumes `Finite D`, the single hypothesis little Wedderburn
needs, rather than the pair `Finite K` and `FiniteDimensional K D`; the two are equivalent, because
`K` embeds in `D`. The central-simple corollary does take the pair `Finite K` and
`FiniteDimensional K A`, which is how a finite base field is met in practice.

Uniqueness of the pair `(n, D)` is *not* proved here; it needs the invariance of the Wedderburn
data, which is a separate development.

## References

See R. S. Pierce, *Associative Algebras*, GTM 88, Chapter 12, and P. Gille, T. Szamuely, *Central
Simple Algebras and Galois Cohomology*, Chapter 2.
-/

public section

universe u

/-! ### Wedderburn-Artin for central simple algebras -/

namespace IsSimpleRing

variable (K : Type*) [Field K] (A : Type u) [Ring A] [Algebra K A]

/-- **Wedderburn-Artin for central simple algebras.** A finite-dimensional central simple
`K`-algebra `A` is isomorphic to a matrix algebra over a finite-dimensional **central** division
`K`-algebra `D`, and then `finrank K A = n ^ 2 * finrank K D`.

Mathlib's `IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite` supplies everything except the
centrality of `D`, which comes from `Algebra.IsCentral.of_matrix`. -/
theorem exists_algEquiv_matrix_centralDivisionRing [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D) (_ : Algebra K D)
      (_ : Algebra.IsCentral K D) (_ : FiniteDimensional K D),
      Module.finrank K A = n ^ 2 * Module.finrank K D ∧
        Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) D) := by
  have := IsArtinianRing.of_finite K A
  obtain ⟨n, hn, D, hD, hDalg, hDfin, ⟨e⟩⟩ :=
    exists_algEquiv_matrix_divisionRing_finite K A
  have : Nonempty (Fin n) := ⟨0⟩
  have : Algebra.IsCentral K (Matrix (Fin n) (Fin n) D) :=
    Algebra.IsCentral.of_algEquiv K A _ e
  refine ⟨n, hn, D, hD, hDalg, Algebra.IsCentral.of_matrix K D (Fin n), hDfin, ?_, ⟨e⟩⟩
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin]
  ring

variable {K A} in
/-- **A simple algebra whose dimension is the square of a prime `p` is a division algebra or the
algebra of `p × p` matrices over the base field.** It need not be central. -/
theorem isDomain_or_nonempty_algEquiv_matrix [IsSimpleRing A] {p : ℕ} (hp : p.Prime)
    (h : Module.finrank K A = p ^ 2) :
    IsDomain A ∨ Nonempty (A ≃ₐ[K] Matrix (Fin p) (Fin p) K) := by
  have : FiniteDimensional K A := .of_finrank_pos (h ▸ pow_pos hp.pos 2)
  have := IsArtinianRing.of_finite K A
  obtain ⟨n, _, D, _, _, _, ⟨e⟩⟩ :=
    exists_algEquiv_matrix_divisionRing_finite K A
  have hr : n ^ 2 * Module.finrank K D = p ^ 2 := by
    rw [← h, e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin]
    ring
  rcases (Nat.dvd_prime hp).1 ((Nat.pow_dvd_pow_iff two_ne_zero).1 ⟨_, hr.symm⟩) with rfl | rfl
  · exact .inl ((e.toMulEquiv.trans
      (Matrix.uniqueRingEquiv (m := Fin 1) (A := D)).toMulEquiv).isDomain D)
  · have hD : Module.finrank K D = 1 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (hr.trans (mul_one _).symm)
    exact .inr ⟨e.trans (AlgEquiv.ofBijective (Algebra.ofId K D)
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hD)).symm.mapMatrix⟩

/-- **A field whose central division algebras are all itself splits every central simple
algebra.** Given the Wedderburn presentation `A ≃ₐ Mₙ(D)`, the hypothesis collapses `D` to `K`.

The hypothesis says that `K` admits no finite-dimensional central division algebra other than
itself, equivalently that its Brauer group is trivial. It holds over a finite field, by little
Wedderburn, and over a separably closed field, where Jacobson--Noether would otherwise produce a
separable element outside the base field. -/
theorem exists_algEquiv_matrix_of_forall_nonempty_algEquiv [Algebra.IsCentral K A]
    [IsSimpleRing A] [FiniteDimensional K A]
    (h : ∀ (D : Type u) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
      [FiniteDimensional K D], Nonempty (D ≃ₐ[K] K)) :
    ∃ (n : ℕ) (_ : NeZero n), Module.finrank K A = n ^ 2 ∧
      Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  obtain ⟨n, hn, D, _, _, _, _, hrank, ⟨e⟩⟩ := exists_algEquiv_matrix_centralDivisionRing K A
  obtain ⟨d⟩ := h D
  refine ⟨n, hn, ?_, ⟨e.trans (AlgEquiv.mapMatrix d)⟩⟩
  rw [hrank, d.toLinearEquiv.finrank_eq, Module.finrank_self, mul_one]

end IsSimpleRing

namespace TauCeti

/-! ### Finite central division algebras and finite base fields -/

section Finite

variable (K : Type*) [Field K] (D : Type*) [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [Finite D]

/-- A **finite central division algebra over a field is the base field**, as an isomorphism of
`K`-algebras.

A finite division ring is a field by little Wedderburn (the instance `littleWedderburn`), so `K → D`
is a central extension of fields and `Algebra.IsCentral.baseField_essentially_unique` applied to the
tower `D / D / K` makes it bijective. Centrality is essential: `𝔽_{q^m}` is a finite division
algebra over `𝔽_q` whose structure map is not surjective for `m > 1`. -/
noncomputable def baseFieldAlgEquivOfFinite : D ≃ₐ[K] K :=
  (AlgEquiv.ofBijective (Algebra.ofId K D)
    (Algebra.IsCentral.baseField_essentially_unique K D D)).symm

@[simp]
theorem baseFieldAlgEquivOfFinite_symm_apply (a : K) :
    (baseFieldAlgEquivOfFinite K D).symm a = algebraMap K D a := by
  rfl

@[simp]
theorem algebraMap_baseFieldAlgEquivOfFinite (x : D) :
    algebraMap K D (baseFieldAlgEquivOfFinite K D x) = x := by
  rw [← baseFieldAlgEquivOfFinite_symm_apply, AlgEquiv.symm_apply_apply]

/-- A finite central division algebra over a field is one-dimensional over it. -/
theorem finrank_eq_one_of_finite : Module.finrank K D = 1 := by
  rw [(baseFieldAlgEquivOfFinite K D).toLinearEquiv.finrank_eq, Module.finrank_self]

end Finite

end TauCeti

namespace IsSimpleRing

variable (K : Type*) [Field K] [Finite K] (A : Type u) [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- **A central simple algebra over a finite field is a full matrix algebra.** Over a finite field
the only finite-dimensional central division algebra is the field itself, so the division algebra in
the Wedderburn presentation collapses and `finrank K A = n ^ 2`.

This is the finite-field analogue of Mathlib's
`IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed`; note that `IsSimpleRing A` alone would not
suffice, since `A` could be a proper field extension of `K`. -/
theorem exists_algEquiv_matrix_of_finite :
    ∃ (n : ℕ) (_ : NeZero n), Module.finrank K A = n ^ 2 ∧
      Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) :=
  exists_algEquiv_matrix_of_forall_nonempty_algEquiv K A fun D ↦
    have : Finite D := Module.finite_of_finite K
    ⟨TauCeti.baseFieldAlgEquivOfFinite K D⟩

end IsSimpleRing
