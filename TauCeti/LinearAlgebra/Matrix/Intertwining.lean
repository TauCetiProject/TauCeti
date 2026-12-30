/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Matrix intertwining relations

A rectangular matrix intertwining two square matrices also intertwines their powers.
`map_mul_eq_mul_of_mul_eq_one` shows that taking a two-sided inverse reverses the direction
of a twisted intertwining relation. `mul_eq_mul_iff_of_inv_mul_mul_eq` shows that a rectangular
matrix `P` intertwines `B` with `B'` exactly when `E'⁻¹ P E` intertwines their conjugates
`E⁻¹ B E` and `E'⁻¹ B' E'`, for any invertible `E` and `E'`.
`MonoidHom.forall_mul_eq_mul_iff_of_closure_eq_top` tests an intertwiner between two matrix
representations of a monoid on a set generating it as a monoid.
`RectIntertwines P A B` is the relation `P * A = B * P`; it is closed under sums,
composition, scalar multiples, and adding a common scalar matrix to both sides.
`mul_eq_mul_smul_add_one_sub_smul` patches an intertwining relation along a scalar `e`: if `X`
agrees with `g` on `e • K`, fixes `(1 - e) • K`, and `g * K = K * γ`, then
`X * K = K * (e • γ + (1 - e) • 1)`.

## References

* L. Alpöge and L. Sernau, Lean formalization of the generalized Riemann hypothesis for Dirichlet
  `L`-functions (`Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean`,
  `New.Exchange.AgreesOnClosure.actsOnFrame`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`),
  <https://github.com/lsernau/grh-lean> (Apache 2.0, Copyright 2026 Anthropic, PBC), for
  `mul_eq_mul_smul_add_one_sub_smul`.
-/

public section

namespace Matrix

/-- A rectangular intertwiner between two matrices intertwines their natural powers. -/
theorem pow_mul_eq_mul_pow_of_mul_eq_mul {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Semiring R]
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} (h : A * X = X * B) (k : ℕ) :
    A ^ k * X = X * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

variable {R : Type*} [Semiring R]

/-- A two-sided inverse of a horizontal matrix is horizontal in the opposite direction: if
`σ(H) A = B H`, `G H = 1` and `H G = 1`, then `σ(G) B = A G`. -/
theorem map_mul_eq_mul_of_mul_eq_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (σ : R →+* R) {A : Matrix m m R} {B : Matrix n n R} {H : Matrix n m R}
    {G : Matrix m n R} (hGH : G * H = 1) (hHG : H * G = 1) (h : H.map σ * A = B * H) :
    G.map σ * B = A * G := by
  have hσ : G.map σ * H.map σ = 1 := by
    rw [← Matrix.map_mul, hGH, Matrix.map_one _ (map_zero σ) (map_one σ)]
  calc G.map σ * B = G.map σ * (B * H) * G := by simp [Matrix.mul_assoc, hHG]
    _ = A * G := by rw [← h, ← Matrix.mul_assoc, hσ, Matrix.one_mul]

/-- **Intertwiners in conjugated coordinates.** Let `E⁻¹ B E = D` and `E'⁻¹ B' E' = D'` for
invertible matrices `E` and `E'`. A matrix `P`, which may be rectangular, satisfies `P B = B' P`
exactly when `E'⁻¹ P E` satisfies `(E'⁻¹ P E) D = D' (E'⁻¹ P E)`. -/
theorem mul_eq_mul_iff_of_inv_mul_mul_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {B : Matrix m m R} {B' : Matrix n n R} {E : GL m R} {E' : GL n R}
    {D : Matrix m m R} {D' : Matrix n n R} (hE : (↑E⁻¹ : Matrix m m R) * B * E = D)
    (hE' : (↑E'⁻¹ : Matrix n n R) * B' * E' = D') (P : Matrix n m R) :
    P * B = B' * P ↔
      (↑E'⁻¹ : Matrix n n R) * P * (E : Matrix m m R) * D =
        D' * ((↑E'⁻¹ : Matrix n n R) * P * (E : Matrix m m R)) := by
  subst hE hE'
  have he (X : Matrix m m R) : (E : Matrix m m R) * ((↑E⁻¹ : Matrix m m R) * X) = X := by
    rw [← Matrix.mul_assoc, E.mul_inv, Matrix.one_mul]
  have hf (X : Matrix n m R) : (E' : Matrix n n R) * ((↑E'⁻¹ : Matrix n n R) * X) = X := by
    rw [← Matrix.mul_assoc, E'.mul_inv, Matrix.one_mul]
  -- The conjugated equation is `E'⁻¹ (P B) E = E'⁻¹ (B' P) E`, and conjugation is injective.
  simp only [Matrix.mul_assoc, he, hf]
  refine ⟨fun h ↦ by simp only [← Matrix.mul_assoc, h], fun h ↦ ?_⟩
  have h' := congr_arg (fun X : Matrix n m R ↦ (E' : Matrix n n R) * X * (↑E⁻¹ : Matrix m m R)) h
  simpa only [Matrix.mul_assoc, hf, E.mul_inv, Matrix.mul_one] using h'

/-- If `X` agrees with `g` on `e • K`, fixes `(1 - e) • K`, and `g * K = K * γ`, then `X` acts on
`K` by `e • γ + (1 - e) • 1`. For an idempotent `e`, the first hypothesis holds when `X` and `g`
have the same cut along `e` (`IsIdempotentElem.val_cutGL_mul_smul`). -/
theorem mul_eq_mul_smul_add_one_sub_smul {A n p : Type*} [CommRing A] [Fintype n] [Fintype p]
    [DecidableEq p] {e : A} {X g : Matrix n n A} {K : Matrix n p A} {γ : Matrix p p A}
    (h_e : X * (e • K) = g * (e • K)) (hstab : X * ((1 - e) • K) = (1 - e) • K)
    (hg : g * K = K * γ) :
    X * K = K * (e • γ + (1 - e) • 1) := by
  calc X * K = X * (e • K) + X * ((1 - e) • K) := by rw [← Matrix.mul_add, smul_add_one_sub_smul]
    _ = K * (e • γ + (1 - e) • 1) := by
      rw [h_e, hstab]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hg]

section Rectangular
variable {ι κ μ R : Type*} [Semiring R]

/-- A rectangular matrix `P` intertwines the square matrices `A` and `B` when `P A = B P`. -/
def RectIntertwines [Fintype ι] [Fintype κ] (P : Matrix κ ι R)
    (A : Matrix ι ι R) (B : Matrix κ κ R) : Prop :=
  P * A = B * P

/-- Unfold rectangular intertwining to its defining matrix equation. -/
@[simp]
theorem rectIntertwines_iff [Fintype ι] [Fintype κ]
    (P : Matrix κ ι R) (A : Matrix ι ι R) (B : Matrix κ κ R) :
    RectIntertwines P A B ↔ P * A = B * P := Iff.rfl

namespace RectIntertwines
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
variable {P Q : Matrix κ ι R} {S : Matrix μ κ R}
variable {A A' : Matrix ι ι R} {B B' : Matrix κ κ R} {C : Matrix μ μ R}

omit [DecidableEq ι] [DecidableEq κ] in
/-- Rectangular intertwining is closed under addition. -/
theorem add (hP : RectIntertwines P A B) (hQ : RectIntertwines Q A B) :
    RectIntertwines (P + Q) A B := by
  unfold RectIntertwines at hP hQ ⊢
  rw [Matrix.add_mul, Matrix.mul_add, hP, hQ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- A finite sum of rectangular intertwiners is again a rectangular intertwiner. -/
theorem finsetSum {α : Type*} (s : Finset α) (F : α → Matrix κ ι R)
    (hF : ∀ x ∈ s, RectIntertwines (F x) A B) :
    RectIntertwines (∑ x ∈ s, F x) A B :=
  Finset.sum_induction F (RectIntertwines · A B) (fun _ _ ↦ add) (by simp) hF

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
/-- Rectangular intertwiners compose without an invertibility assumption. -/
theorem mul (hP : RectIntertwines P A B) (hR : RectIntertwines S B C) :
    RectIntertwines (S * P) A C := by
  unfold RectIntertwines at hP hR ⊢
  calc
    (S * P) * A = S * (P * A) := Matrix.mul_assoc _ _ _
    _ = S * (B * P) := by rw [hP]
    _ = (S * B) * P := (Matrix.mul_assoc _ _ _).symm
    _ = (C * S) * P := by rw [hR]
    _ = C * (S * P) := Matrix.mul_assoc _ _ _

end RectIntertwines


end Rectangular

section CommSemiring
variable {ι κ : Type*} {R : Type*} [CommSemiring R]
namespace RectIntertwines
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Matrix κ ι R} {A : Matrix ι ι R} {B : Matrix κ κ R}

omit [DecidableEq ι] [DecidableEq κ] in
/-- Rectangular intertwining is closed under central scalar multiplication. -/
theorem smul (c : R) (hP : RectIntertwines P A B) : RectIntertwines (c • P) A B := by
  unfold RectIntertwines at hP ⊢
  rw [Matrix.smul_mul, Matrix.mul_smul, hP]
/-- Intertwining is preserved by adding scalar matrices to both square matrices. -/
theorem add_scalar (c : R) (hP : RectIntertwines P A B) :
    RectIntertwines P (A + c • 1) (B + c • 1) := by
  unfold RectIntertwines at hP ⊢
  rw [Matrix.mul_add, Matrix.add_mul, hP, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]
omit [DecidableEq ι] [DecidableEq κ] in
/-- Intertwining is preserved when both square matrices are multiplied by the same scalar. -/
theorem smul_both (c : R) (hP : RectIntertwines P A B) :
    RectIntertwines P (c • A) (c • B) := by
  unfold RectIntertwines at hP ⊢
  rw [Matrix.mul_smul, Matrix.smul_mul, hP]

end RectIntertwines
end CommSemiring

end Matrix

namespace MonoidHom

/-- **Matrix intertwiners may be tested on generators.** If `s` generates the monoid `G`, a matrix
`P`, which may be rectangular, satisfies `P ρ(g) = σ(g) P` for every `g` exactly when it does so for
every `g ∈ s`. -/
theorem forall_mul_eq_mul_iff_of_closure_eq_top {G R m n : Type*} [Monoid G] [Semiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {s : Set G}
    (hs : Submonoid.closure s = ⊤) (ρ : G →* Matrix n n R) (σ : G →* Matrix m m R)
    (P : Matrix m n R) : (∀ g, P * ρ g = σ g * P) ↔ ∀ g ∈ s, P * ρ g = σ g * P := by
  refine ⟨fun h g _ ↦ h g, fun h g ↦ ?_⟩
  induction hs.ge (Submonoid.mem_top g) using Submonoid.closure_induction with
  | mem g hg => exact h g hg
  | one => simp
  | mul g g' _ _ hg hg' =>
    rw [map_mul, map_mul, ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hg', Matrix.mul_assoc]

end MonoidHom
