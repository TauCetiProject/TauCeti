/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.DolbeaultComplex.Filtration
import TauCeti.Algebra.DirectSum.Internal

/-!
# Real Dolbeault algebras

A real Dolbeault algebra is a real Dolbeault complex `A` whose underlying complex vector space
carries an associative multiplication, not necessarily unital, which commutes with the
conjugation, satisfies the graded Leibniz rule for `∂` and is graded commutative, the degree of a
vector of type `(r, s)` being `r + s`. The complex-valued smooth forms on a complex manifold, with
the wedge product, are the motivating example; the logarithmic forms along a normal crossings
divisor are another. Burgos's product on the Deligne complexes `D(A, p)` of a real Dolbeault
algebra is built from this structure in
`TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Product`.

The multiplication is a `NonUnitalRing` structure on `A`. The structure does not require the
complex scalars to be central; the results that need it assume `IsScalarTower ℂ A A` or
`SMulCommClass ℂ A A`. That the product of types `(r, s)` and `(r', s')` has type
`(r + r', s + s')` is recorded, as in Mathlib's internally graded algebras, by the class
`SetLike.GradedMul 𝒜`, assumed by the results that need it.

## Main definitions

* `TauCeti.Hodge.DolbeaultAlgebra`: a real Dolbeault algebra.

## Main results

* `TauCeti.Hodge.DolbeaultAlgebra.delBar_mul` and `TauCeti.Hodge.DolbeaultAlgebra.d_mul`: the
  graded Leibniz rules for `∂bar` and for the total differential `d`, which follow from the one
  for `∂` and the conjugation.
* `TauCeti.Hodge.DolbeaultAlgebra.d_mul_of_mem_totalPiece` and
  `TauCeti.Hodge.DolbeaultAlgebra.mul_comm_of_mem_totalPiece`: the Leibniz rule and graded
  commutativity for sums of types of a given total degree.
* `TauCeti.Hodge.DolbeaultAlgebra.mem_zero_zero_of_mul_eq`: a left multiplicative identity has type
  `(0, 0)`.
* `TauCeti.Hodge.DolbeaultAlgebra.conj_eq_of_mul_eq`: a left multiplicative identity of type
  `(0, 0)` is fixed by the conjugation.
* `TauCeti.Hodge.DolbeaultComplex.mul_mem_totalPiece` and
  `TauCeti.Hodge.DolbeaultComplex.mul_mem_hodgeFiltrationPiece`: under `SetLike.GradedMul 𝒜`, the
  terms `Aⁿ` and the Hodge filtration are multiplicative.
* `TauCeti.Hodge.DolbeaultAlgebra.mul_mem_twist`: the product of vectors of the real twists
  `A_ℝ(p)` and `A_ℝ(q)` lies in `A_ℝ(p + q)`.
* `TauCeti.Hodge.DolbeaultAlgebra.twistProj_mul_of_mem_twist_left` and
  `TauCeti.Hodge.DolbeaultAlgebra.twistProj_mul_of_mem_twist_right`: multiplication by a vector of
  a real twist commutes with the projections to the real twists, up to the shift of the twist.

## References

* J. I. Burgos Gil, J. Kramer, U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math.
  Jussieu 6 (2007), §5.
-/

public section

namespace TauCeti.Hodge

universe u

namespace DolbeaultComplex

variable {A : Type u} [NonUnitalNonAssocRing A] [Module ℂ A] {𝒜 : ℤ × ℤ → Submodule ℂ A}
  [SetLike.GradedMul 𝒜]

/-- The product of sums of types of total degrees `n` and `m` is a sum of types of total degree
`n + m`. -/
theorem mul_mem_totalPiece {n m : ℤ} {x y : A} (hx : x ∈ totalPiece 𝒜 n)
    (hy : y ∈ totalPiece 𝒜 m) : x * y ∈ totalPiece 𝒜 (n + m) :=
  mem_totalPiece.2 <| TauCeti.DirectSum.mul_mem_iSup (fun i hi j hj ↦ by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hi hj ⊢; omega)
    (mem_totalPiece.1 hx) (mem_totalPiece.1 hy)

/-- The Hodge filtration is multiplicative: `FᵖA · F^qA ⊆ F^{p+q}A`, degree by degree. -/
theorem mul_mem_hodgeFiltrationPiece {p q n m : ℤ} {x y : A}
    (hx : x ∈ hodgeFiltrationPiece 𝒜 p n) (hy : y ∈ hodgeFiltrationPiece 𝒜 q m) :
    x * y ∈ hodgeFiltrationPiece 𝒜 (p + q) (n + m) :=
  mem_hodgeFiltrationPiece.2 <| TauCeti.DirectSum.mul_mem_iSup (fun i hi j hj ↦ by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hi hj ⊢; omega)
    (mem_hodgeFiltrationPiece.1 hx) (mem_hodgeFiltrationPiece.1 hy)

end DolbeaultComplex

variable {A : Type u} [NonUnitalRing A] [Module ℂ A]

/-- A real Dolbeault algebra: a real Dolbeault complex on `A` whose multiplication commutes with
the conjugation, satisfies the graded Leibniz rule `∂ (x y) = ∂ x y + (-1) ^ (r + s) x ∂ y` for
`x` of type `(r, s)`, and is graded commutative for the total degrees of the types. No unit is
required. -/
@[ext]
structure DolbeaultAlgebra (𝒜 : ℤ × ℤ → Submodule ℂ A) extends DolbeaultComplex 𝒜 where
  /-- The conjugation is multiplicative. -/
  conj_mul : ∀ x y, conj.toEquiv (x * y) = conj.toEquiv x * conj.toEquiv y
  /-- The graded Leibniz rule for `∂`. -/
  del_mul : ∀ {r s : ℤ} {x : A}, x ∈ 𝒜 (r, s) → ∀ y,
    del (x * y) = del x * y + (r + s).negOnePow • (x * del y)
  /-- The multiplication is graded commutative for the total degrees of the types. -/
  mul_comm_of_mem : ∀ {i j : ℤ × ℤ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j →
    y * x = ((i.1 + i.2) * (j.1 + j.2)).negOnePow • (x * y)

namespace DolbeaultAlgebra

variable {𝒜 : ℤ × ℤ → Submodule ℂ A} (X : DolbeaultAlgebra 𝒜)

/-- The graded Leibniz rule for `∂bar`, the conjugate of the one for `∂`. -/
theorem delBar_mul {r s : ℤ} {x : A} (hx : x ∈ 𝒜 (r, s)) (y : A) :
    X.delBar (x * y) = X.delBar x * y + (r + s).negOnePow • (x * X.delBar y) := by
  apply X.conj.toEquiv.injective
  simp only [map_add, map_zsmul_unit, X.conj_mul, X.conj_delBar, X.del_mul (X.conj_mem hx),
    add_comm s r]

/-- The graded Leibniz rule for the total differential `d = ∂ + ∂bar`. -/
theorem d_mul {r s : ℤ} {x : A} (hx : x ∈ 𝒜 (r, s)) (y : A) :
    X.d (x * y) = X.d x * y + (r + s).negOnePow • (x * X.d y) := by
  simp only [DolbeaultComplex.d_apply, X.del_mul hx, X.delBar_mul hx, add_mul, mul_add, smul_add]
  abel

/-- The graded Leibniz rule for the total differential, for a sum of types of total degree `n`. -/
theorem d_mul_of_mem_totalPiece {n : ℤ} {x : A} (hx : x ∈ DolbeaultComplex.totalPiece 𝒜 n)
    (y : A) : X.d (x * y) = X.d x * y + n.negOnePow • (x * X.d y) := by
  refine Submodule.iSup_induction _ (motive := fun x ↦ X.d (x * y) = X.d x * y +
    n.negOnePow • (x * X.d y)) (DolbeaultComplex.mem_totalPiece.1 hx) ?_ (by simp) ?_
  · rintro ⟨⟨r, s⟩, rfl : r + s = n⟩ x hx
    exact X.d_mul hx y
  · intro x z hx hz
    simp only [add_mul, map_add, hx, hz, smul_add]
    abel

include X in
/-- Graded commutativity for sums of types of total degrees `n` and `m`. -/
theorem mul_comm_of_mem_totalPiece {n m : ℤ} {x y : A}
    (hx : x ∈ DolbeaultComplex.totalPiece 𝒜 n) (hy : y ∈ DolbeaultComplex.totalPiece 𝒜 m) :
    y * x = (n * m).negOnePow • (x * y) := by
  refine Submodule.iSup_induction _ (motive := fun x ↦ y * x = (n * m).negOnePow • (x * y))
    (DolbeaultComplex.mem_totalPiece.1 hx) ?_ (by simp) ?_
  · rintro ⟨i, rfl : i.1 + i.2 = n⟩ x hx
    refine Submodule.iSup_induction _ (motive := fun y ↦ y * x =
      ((i.1 + i.2) * m).negOnePow • (x * y)) (DolbeaultComplex.mem_totalPiece.1 hy) ?_
      (by simp) ?_
    · rintro ⟨j, rfl : j.1 + j.2 = m⟩ y hy
      exact X.mul_comm_of_mem hx hy
    · intro y z hy hz
      simp only [add_mul, mul_add, hy, hz, smul_add]
  · intro x z hx hz
    simp only [add_mul, mul_add, hx, hz, smul_add]

include X in
/-- A left multiplicative identity of type `(0, 0)` is a right identity for the sums of types of
any given total degree. -/
theorem mul_eq_left_of_mul_eq {m : ℤ} {e y : A} (he : e ∈ 𝒜 (0, 0)) (hl : ∀ a, e * a = a)
    (hy : y ∈ DolbeaultComplex.totalPiece 𝒜 m) : y * e = y := by
  simp [X.mul_comm_of_mem_totalPiece (DolbeaultComplex.mem_totalPiece_of_mem he) hy, hl]

include X in
/-- A left multiplicative identity of a real Dolbeault algebra has type `(0, 0)`. -/
theorem mem_zero_zero_of_mul_eq [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] {e : A}
    (hl : ∀ a, e * a = a) : e ∈ 𝒜 (0, 0) := by
  -- Right multiplication by a homogeneous vector commutes with the projections to the types.
  have key {j : ℤ × ℤ} {a : A} (ha : a ∈ 𝒜 j) (i : ℤ × ℤ) (x : A) :
      (DirectSum.decompose 𝒜 (x * a) (i + j) : A) = DirectSum.decompose 𝒜 x i * a :=
    (DirectSum.map_decompose_shift 𝒜 𝒜 (AddMonoidHom.mulRight a) (· + j)
      (add_left_injective j) (fun _ _ hx ↦ SetLike.mul_mem_graded hx ha) i x).symm
  set e₀ : A := (DirectSum.decompose 𝒜 e (0, 0)).val
  have he₀' : e₀ ∈ 𝒜 (0, 0) := SetLike.coe_mem _
  -- Hence the component `e₀` of `e` of type `(0, 0)` is a left identity on homogeneous vectors.
  have hl₀ {j : ℤ × ℤ} {a : A} (ha : a ∈ 𝒜 j) : e₀ * a = a := by
    have h := key ha (0, 0) e
    rwa [hl, Prod.mk_zero_zero, zero_add, DirectSum.decompose_of_mem_same 𝒜 ha, eq_comm] at h
  -- The component `eᵢ` of any other type vanishes: it is `e₀ eᵢ = eᵢ e₀`, a component of `e₀`.
  have hne (i : ℤ × ℤ) (hi : i ≠ (0, 0)) : (DirectSum.decompose 𝒜 e i : A) = 0 := by
    have h := key he₀' i e
    rw [hl, Prod.mk_zero_zero, add_zero, DirectSum.decompose_of_mem_ne 𝒜 he₀' hi.symm] at h
    rw [← hl₀ (SetLike.coe_mem (DirectSum.decompose 𝒜 e i)),
      X.mul_comm_of_mem (SetLike.coe_mem _) he₀', ← h, smul_zero]
  have he : e = e₀ := (DirectSum.decompose 𝒜).injective <| DFinsupp.ext fun i ↦ Subtype.ext <| by
    by_cases hi : i = (0, 0)
    · rw [hi, DirectSum.decompose_of_mem_same 𝒜 he₀']
    · rw [hne i hi, DirectSum.decompose_of_mem_ne 𝒜 he₀' (Ne.symm hi)]
  exact he ▸ he₀'

/-- A left multiplicative identity of type `(0, 0)` is fixed by the conjugation. -/
theorem conj_eq_of_mul_eq {e : A} (he : e ∈ 𝒜 (0, 0)) (hl : ∀ a, e * a = a) :
    X.conj.toEquiv e = e := by
  have hl' : ∀ a, X.conj.toEquiv e * a = a := fun a ↦ by
    obtain ⟨b, rfl⟩ := X.conj.toEquiv.surjective a
    rw [← X.conj_mul, hl]
  have h := X.mul_comm_of_mem he (X.conj_mem he)
  rwa [hl', hl, add_zero, mul_zero, Int.negOnePow_zero, one_smul, eq_comm] at h

/-- The product of vectors of the real twists `A_ℝ(p)` and `A_ℝ(q)` lies in `A_ℝ(p + q)`. -/
theorem mul_mem_twist {p q : ℤ} {x y : A} (hx : x ∈ X.conj.twist p) (hy : y ∈ X.conj.twist q) :
    x * y ∈ X.conj.twist (p + q) := by
  rw [Conjugation.mem_twist] at hx hy ⊢
  rcases Int.units_eq_one_or p.negOnePow with h | h <;>
    rcases Int.units_eq_one_or q.negOnePow with h' | h' <;>
    simp [X.conj_mul, hx, hy, Int.negOnePow_add, h, h']

/-- Multiplication on the left by a vector of `A_ℝ(p)` carries the projection to `A_ℝ(q)` to the
projection to `A_ℝ(p + q)`. -/
theorem twistProj_mul_of_mem_twist_left [SMulCommClass ℂ A A] {p : ℤ} {x : A}
    (hx : x ∈ X.conj.twist p) (q : ℤ) (y : A) :
    X.conj.twistProj (p + q) (x * y) = x * X.conj.twistProj q y := by
  rw [Conjugation.mem_twist] at hx
  rcases Int.units_eq_one_or p.negOnePow with h | h <;>
    simp [Conjugation.twistProj_apply, Int.negOnePow_add, X.conj_mul, hx, h, mul_add,
      mul_smul_comm]

/-- Multiplication on the right by a vector of `A_ℝ(q)` carries the projection to `A_ℝ(p)` to the
projection to `A_ℝ(p + q)`. -/
theorem twistProj_mul_of_mem_twist_right [IsScalarTower ℂ A A] {q : ℤ} {y : A}
    (hy : y ∈ X.conj.twist q) (p : ℤ) (x : A) :
    X.conj.twistProj (p + q) (x * y) = X.conj.twistProj p x * y := by
  rw [Conjugation.mem_twist] at hy
  rcases Int.units_eq_one_or q.negOnePow with h | h <;>
    simp [Conjugation.twistProj_apply, Int.negOnePow_add, X.conj_mul, hy, h, add_mul,
      smul_mul_assoc]

section GradedMul

variable [SetLike.GradedMul 𝒜]

variable {X}

/-- The product of vectors of `Aⁿ ∩ A_ℝ(p)` and `Aᵐ ∩ A_ℝ(q)` lies in
`Aⁿ⁺ᵐ ∩ A_ℝ(p + q)`. -/
theorem mul_mem_twistPiece {p q n m : ℤ} {x y : A} (hx : x ∈ X.twistPiece p n)
    (hy : y ∈ X.twistPiece q m) : x * y ∈ X.twistPiece (p + q) (n + m) :=
  DolbeaultComplex.mem_twistPiece.2
    ⟨DolbeaultComplex.mul_mem_totalPiece (DolbeaultComplex.mem_twistPiece.1 hx).1
      (DolbeaultComplex.mem_twistPiece.1 hy).1,
    X.mul_mem_twist (DolbeaultComplex.mem_twistPiece.1 hx).2
      (DolbeaultComplex.mem_twistPiece.1 hy).2⟩

end GradedMul

end DolbeaultAlgebra

end TauCeti.Hodge
