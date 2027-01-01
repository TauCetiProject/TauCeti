/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlbertAlgebra.Compact.Determinant
public import TauCeti.Algebra.Algebra.AutomorphismGroup
public import TauCeti.Algebra.Jordan.Quadratic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.AlbertAlgebra.Compact.Jordan
import TauCeti.Algebra.Jordan.Basic

/-!
# The Cayley plane as the trace-one idempotents of the compact Albert algebra

The **Cayley plane** `𝕆P²` is the set of idempotents of trace one in the compact Albert algebra
`J = TauCeti.CompactAlbertAlgebra R` of Hermitian `3 × 3` octonion matrices,

`𝕆P² = {A ∈ J | A ∘ A = A, T(A) = 1}`.

Over `ℝ` these are the *rank-one projections* of `J`, the points of the octonionic projective
plane. The group `F₄` of automorphisms of `J` acts transitively on these points.
`TauCeti/Algebra/AlbertAlgebra/Compact/Transitivity.lean` proves transitivity over any real
closed field. The identification of the isotropy group at `diag(1, 0, 0)` with `Spin(9)` over
`ℝ` is not proved here.

A trace-one idempotent has spur `S(A) = (T(A)² - T(A ∘ A)) / 2 = 0` and, by the cubic equation
`A ∘ (A ∘ A) = T(A) • (A ∘ A) - S(A) • A + det A • 1`, determinant zero: its generic minimal
polynomial `t³ - T(A) t² + S(A) t - det A` is `t³ - t² = t² (t - 1)`, so it has the eigenvalues
`1, 0, 0` of a rank-one projection. When the algebra is formally real, as it is over every
linearly ordered ring, the converse holds as well
(`TauCeti.CompactAlbertAlgebra.mem_cayleyPlane_iff_trace_eq_one_and_spur_eq_zero_and_det_eq_zero`):
when `T(A) = 1` and `S(A) = det A = 0` the cubic equation reads `A³ = A²`, and in a formally real
Jordan algebra this forces `A² = A`
(`TauCeti.Jordan.isIdempotentElem_of_mul_mul_self_eq_mul_self`): by the Jordan identity the
square of `A² - A` vanishes. Without the positivity this fails: in the split Albert algebra,
`E₀ + F₀(a)` for a nonzero null octonion `a` in the slot opposite `E₀` has trace one and spur and
determinant zero, but its square is `E₀`.

An automorphism of `J` preserves products and, once `3` is invertible, the trace
(`TauCeti.CompactAlbertAlgebra.trace_map_of_map_mul`), so it maps the Cayley plane to itself. This
gives the action of the automorphism group `TauCeti.automorphismGroup R J` on `𝕆P²`. The three
diagonal idempotents `Eᵢ` lie in the Cayley plane.

The topology of `𝕆P²` over `ℝ` and its compactness are in
`TauCeti/Analysis/AlbertAlgebra/CayleyPlane.lean`, and the compactness of `F₄` is in
`TauCeti/Analysis/AlbertAlgebra/AutomorphismGroup.lean`.

## Main definitions

* `TauCeti.CompactAlbertAlgebra.cayleyPlane R`: the trace-one idempotents of
  `CompactAlbertAlgebra R`.
* The `MulAction` of `TauCeti.automorphismGroup R (CompactAlbertAlgebra R)` on `cayleyPlane R`.

## Main results

* `TauCeti.CompactAlbertAlgebra.diagIdempotent_mem_cayleyPlane`: the diagonal idempotents are
  points of the Cayley plane.
* `TauCeti.CompactAlbertAlgebra.spur_eq_zero_of_mem_cayleyPlane` and
  `TauCeti.CompactAlbertAlgebra.det_eq_zero_of_mem_cayleyPlane`: a point of the Cayley plane has
  spur and determinant zero.
* `TauCeti.CompactAlbertAlgebra.mem_cayleyPlane_iff_trace_eq_one_and_spur_eq_zero_and_det_eq_zero`:
  when the algebra is formally real, the points of the Cayley plane are exactly the elements with
  generic minimal polynomial `t³ - t²`.
* `TauCeti.CompactAlbertAlgebra.apply_mem_cayleyPlane`: automorphisms preserve the Cayley plane.

## References

* H. Freudenthal, *Oktaven, Ausnahmegruppen und Oktavengeometrie*, Geom. Dedicata **19** (1985),
  7–63: the Cayley plane as the rank-one idempotents of the exceptional Jordan algebra.
* J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. **39** (2002), 145–205, §3.4: `𝕆P²` as the
  trace-one projections in `h₃(𝕆)`, with `F₄` as its symmetry group.
* T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*,
  Springer (2000), Chapter 5.
-/

public section

namespace TauCeti

namespace CompactAlbertAlgebra

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

variable (R) in
/-- **The Cayley plane** `𝕆P²`: the idempotents of trace one, `A ∘ A = A` and `T(A) = 1`, of the
compact Albert algebra. Over `ℝ` these are the rank-one projections among the Hermitian octonion
matrices, the points of the octonionic projective plane. -/
def cayleyPlane : Set (CompactAlbertAlgebra R) :=
  {A | IsIdempotentElem A ∧ trace A = 1}

/-- A point of the Cayley plane is an idempotent of trace one. -/
@[simp]
theorem mem_cayleyPlane {A : CompactAlbertAlgebra R} :
    A ∈ cayleyPlane R ↔ IsIdempotentElem A ∧ trace A = 1 :=
  Iff.rfl

/-- A point of the Cayley plane is idempotent, `A ∘ A = A`. -/
theorem isIdempotentElem_of_mem_cayleyPlane {A : CompactAlbertAlgebra R} (hA : A ∈ cayleyPlane R) :
    IsIdempotentElem A :=
  hA.1

/-- A point of the Cayley plane has trace one. -/
theorem trace_eq_one_of_mem_cayleyPlane {A : CompactAlbertAlgebra R} (hA : A ∈ cayleyPlane R) :
    trace A = 1 :=
  hA.2

/-- **The diagonal idempotents are points of the Cayley plane**: `Eᵢ ∘ Eᵢ = Eᵢ` and `T(Eᵢ) = 1`.
The point `E₀ = diag(1, 0, 0)` is the base point of the classical description
`𝕆P² = F₄ / Spin(9)`. -/
theorem diagIdempotent_mem_cayleyPlane (i : Fin 3) : diagIdempotent R i ∈ cayleyPlane R :=
  ⟨by simp [IsIdempotentElem], trace_diagIdempotent i⟩

/-- The Cayley plane is nonempty: it contains the diagonal idempotents. -/
theorem cayleyPlane_nonempty : (cayleyPlane R).Nonempty :=
  ⟨_, diagIdempotent_mem_cayleyPlane 0⟩

/-! ### The generic minimal polynomial of a point -/

/-- **A point of the Cayley plane has spur zero**: `2 S(A) = T(A)² - T(A ∘ A) = 1 - 1`. -/
theorem spur_eq_zero_of_mem_cayleyPlane {A : CompactAlbertAlgebra R} (hA : A ∈ cayleyPlane R) :
    spur A = 0 := by
  have h := two_mul_spur A
  rw [hA.1.eq, hA.2, one_pow, sub_self] at h
  have := congrArg (⅟(2 : R) * ·) h
  simpa [← mul_assoc] using this

/-- The quadratic representation of a point of the Cayley plane is the rank-one projection
onto that point for the trace form. -/
@[simp]
theorem quadratic_apply_of_mem_cayleyPlane {A : CompactAlbertAlgebra R} (hA : A ∈ cayleyPlane R)
    (B : CompactAlbertAlgebra R) : Jordan.quadratic R A B = trace (A * B) • A := by
  have h := mul_mul_self_add_two_smul_mul_mul A B
  obtain ⟨hp, ht⟩ := mem_cayleyPlane.mp hA
  rw [hp.eq, ht, spur_eq_zero_of_mem_cayleyPlane hA, mul_comm B A] at h
  rw [Jordan.quadratic_apply, hp.eq]
  linear_combination (norm := module) h

/-- **A point of the Cayley plane has determinant zero**: the cubic equation
`A ∘ (A ∘ A) = T(A) • (A ∘ A) - S(A) • A + det A • 1` reads `A = A + det A • 1` for an idempotent
of trace one and spur zero. -/
theorem det_eq_zero_of_mem_cayleyPlane {A : CompactAlbertAlgebra R} (hA : A ∈ cayleyPlane R) :
    det A = 0 := by
  have h := mul_mul_self A
  rw [hA.1.eq, hA.1.eq, hA.2, spur_eq_zero_of_mem_cayleyPlane hA, one_smul, zero_smul, sub_zero,
    left_eq_add] at h
  simpa using congrArg (fun B : CompactAlbertAlgebra R => B.diag 0) h

/-- **The points of the Cayley plane are the elements with generic minimal polynomial
`t³ - t²`**: when the compact Albert algebra is formally real, as it is over every linearly ordered
ring, `A` is an idempotent of trace one exactly when `T(A) = 1`, `S(A) = 0` and `det A = 0`. The
forward direction holds over every ring in which `2` is invertible. -/
theorem mem_cayleyPlane_iff_trace_eq_one_and_spur_eq_zero_and_det_eq_zero
    [IsFormallyReal (CompactAlbertAlgebra R)] {A : CompactAlbertAlgebra R} :
    A ∈ cayleyPlane R ↔ trace A = 1 ∧ spur A = 0 ∧ det A = 0 := by
  refine ⟨fun hA => ⟨hA.2, spur_eq_zero_of_mem_cayleyPlane hA, det_eq_zero_of_mem_cayleyPlane hA⟩,
    fun ⟨hT, hS, hN⟩ => ⟨Jordan.isIdempotentElem_of_mul_mul_self_eq_mul_self ?_, hT⟩⟩
  rw [mul_mul_self, hT, hS, hN]
  simp

/-! ### The action of the automorphism group -/

section Automorphism

variable [Invertible (3 : R)]

/-- **Automorphisms preserve the Cayley plane**: an automorphism of the compact Albert algebra maps
idempotents to idempotents and preserves the trace once `3` is invertible
(`TauCeti.CompactAlbertAlgebra.trace_map_of_map_mul`). -/
theorem apply_mem_cayleyPlane {g : CompactAlbertAlgebra R ≃ₗ[R] CompactAlbertAlgebra R}
    (hg : g ∈ automorphismGroup R (CompactAlbertAlgebra R)) {A : CompactAlbertAlgebra R}
    (hA : A ∈ cayleyPlane R) : g A ∈ cayleyPlane R :=
  ⟨by rw [IsIdempotentElem, ← map_mul_of_mem_automorphismGroup hg, hA.1.eq],
    by rw [trace_map_of_map_mul g (map_mul_of_mem_automorphismGroup hg), hA.2]⟩

/-- **The automorphism group of the compact Albert algebra acts on the Cayley plane**, by
restricting its action on the algebra. Over `ℝ` this is the action of `F₄` on `𝕆P²`. -/
instance : MulAction (automorphismGroup R (CompactAlbertAlgebra R)) (cayleyPlane R) where
  smul g A := ⟨(g : CompactAlbertAlgebra R ≃ₗ[R] CompactAlbertAlgebra R) A,
    apply_mem_cayleyPlane g.property A.property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- An automorphism acts on a point of the Cayley plane by applying it to the Hermitian matrix. -/
@[simp]
theorem coe_smul_cayleyPlane (g : automorphismGroup R (CompactAlbertAlgebra R))
    (A : cayleyPlane R) :
    ((g • A : cayleyPlane R) : CompactAlbertAlgebra R) =
      (g : CompactAlbertAlgebra R ≃ₗ[R] CompactAlbertAlgebra R) A :=
  (rfl)

end Automorphism

end CompactAlbertAlgebra

end TauCeti
