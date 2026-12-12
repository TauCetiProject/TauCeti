/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Basic
public import TauCeti.Algebra.Lie.Subalgebra.LieSpan

/-!
# Structure constants of a Lie algebra in a basis

For a basis `e` of a Lie algebra `L` over a commutative ring `R`, the structure constants
`Module.Basis.lieStructureConst e i j l = e.repr ⁅e i, e j⁆ l` are the coordinates of the brackets
of basis vectors, so that `⁅e i, e j⁆ = ∑ l, c i j l • e l`. They determine the bracket of
arbitrary elements (`Module.Basis.repr_lie`), and they satisfy the two identities that encode the
axioms of a Lie algebra: antisymmetry (`Module.Basis.lieStructureConst_skew`, together with
`Module.Basis.lieStructureConst_self`) and the Jacobi identity in coordinates
(`Module.Basis.lieStructureConst_jacobi`).

## Arithmetic of brackets in coordinates

Quantitative theories of nilpotent Lie algebras, such as Green and Tao's theory of rational
Mal'cev bases, measure elements by the denominators and sizes of their coordinates. A family of
coordinates *lies in `D⁻¹ℤ` with numerators at most `N`* when each coordinate multiplied by `D`
is an integer of absolute value at most `N`; this is spelled out as
`∃ z : ℤ, (D : R) * a = z ∧ |z| ≤ N`, which makes sense over every commutative ring. If the
structure constants lie in `D⁻¹ℤ` with numerators at most `N`, then:

* `Module.Basis.exists_mul_repr_lie_eq_intCast`: when the coordinates of `x` lie in `Dₓ⁻¹ℤ` and
  those of `y` in `D_y⁻¹ℤ`, with numerators at most `Nₓ` and `N_y`, the coordinates of `⁅x, y⁆` lie
  in `(D Dₓ D_y)⁻¹ℤ` with numerators at most `d² Nₓ N_y N`, where `d` is the dimension;
* `Module.Basis.exists_mul_repr_rightNormedBracket_eq_intCast`: a right-normed bracket of `n`
  vectors, each with coordinates in `Dₓ⁻¹ℤ` with numerators at most `Nₓ`, has coordinates in
  `(Dⁿ⁻¹ Dₓⁿ)⁻¹ℤ` with numerators at most `(d² N)ⁿ⁻¹ Nₓⁿ`;
* `Module.Basis.exists_mul_repr_rightNormedBracket_self_eq_intCast`: a right-normed bracket of
  `n ≥ 2` basis vectors has coordinates in `(Dⁿ⁻¹)⁻¹ℤ` with numerators at most `dⁿ⁻² Nⁿ⁻¹`.

Over `ℚ`, dividing by the denominators turns these into the bounds `d² A B M`, `(d² M)ⁿ⁻¹ Aⁿ` and
`dⁿ⁻² Mⁿ⁻¹` on the absolute values of the coordinates, where `M = N / D` bounds the structure
constants and `A = Nₓ / Dₓ` and `B = N_y / D_y` bound the coordinates of the factors.

## References

* B. Green and T. Tao, *The quantitative behaviour of polynomial orbits on nilmanifolds*,
  Ann. of Math. **175** (2012), §2 and Appendix A.
-/

public section

open Finset

namespace Module.Basis

variable {ι R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The **structure constants** of a basis `e` of a Lie algebra: `e.lieStructureConst i j l` is
the `l`-th coordinate of `⁅e i, e j⁆`, so that `⁅e i, e j⁆ = ∑ l, c i j l • e l`. -/
noncomputable def lieStructureConst (e : Basis ι R L) (i j l : ι) : R :=
  e.repr ⁅e i, e j⁆ l

variable (e : Basis ι R L)

/-- The structure constant `c i j l` is the `l`-th coordinate of `⁅e i, e j⁆`. -/
theorem lieStructureConst_def (i j l : ι) : e.lieStructureConst i j l = e.repr ⁅e i, e j⁆ l :=
  (rfl)

/-- The bracket of two basis vectors expands in the basis with the structure constants as
coefficients. -/
@[simp]
theorem sum_lieStructureConst_smul [Fintype ι] (i j : ι) :
    ∑ l, e.lieStructureConst i j l • e l = ⁅e i, e j⁆ :=
  e.sum_repr _

/-- The structure constants vanish on the diagonal: `⁅e i, e i⁆ = 0`. -/
@[simp]
theorem lieStructureConst_self (i l : ι) : e.lieStructureConst i i l = 0 := by
  simp [lieStructureConst_def]

/-- **Antisymmetry** of the structure constants, the coordinate form of `lie_skew`. -/
theorem lieStructureConst_skew (i j l : ι) :
    -e.lieStructureConst j i l = e.lieStructureConst i j l := by
  simp only [lieStructureConst_def, ← Finsupp.neg_apply, ← map_neg, lie_skew]

/-- The coordinates of the bracket of a basis vector with an arbitrary element. -/
theorem repr_self_lie [Fintype ι] (i : ι) (y : L) (l : ι) :
    e.repr ⁅e i, y⁆ l = ∑ m, e.repr y m * e.lieStructureConst i m l := by
  conv_lhs => rw [← e.sum_repr y, lie_sum]
  simp only [lie_smul, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, lieStructureConst_def]

/-- **The bracket in coordinates**: the coordinates of `⁅x, y⁆` are the bilinear expressions
`∑ i, ∑ j, xᵢ yⱼ c i j l` in the coordinates of `x` and `y`. -/
theorem repr_lie [Fintype ι] (x y : L) (l : ι) :
    e.repr ⁅x, y⁆ l = ∑ i, ∑ j, e.repr x i * e.repr y j * e.lieStructureConst i j l := by
  rw [e.repr_lie_eq_sum]
  simp only [repr_self_lie, mul_sum, mul_assoc]

/-- **The Jacobi identity in coordinates**: the coordinate form of `lie_jacobi` for the basis
vectors `e i`, `e j`, `e k`. -/
theorem lieStructureConst_jacobi [Fintype ι] (i j k l : ι) :
    ∑ m, (e.lieStructureConst j k m * e.lieStructureConst i m l +
      e.lieStructureConst k i m * e.lieStructureConst j m l +
      e.lieStructureConst i j m * e.lieStructureConst k m l) = 0 := by
  have h := congr($(e.repr.congr_arg (lie_jacobi (e i) (e j) (e k))) l)
  rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, repr_self_lie e i ⁅e j, e k⁆,
    repr_self_lie e j ⁅e k, e i⁆, repr_self_lie e k ⁅e i, e j⁆] at h
  simpa only [← lieStructureConst_def, map_zero, Finsupp.zero_apply, sum_add_distrib] using h

/-! ### Denominators and sizes of brackets in coordinates -/

variable [Fintype ι] {D N : ℕ}

/-- If the structure constants of `e` lie in `D⁻¹ℤ` with numerators at most `N` and the
coordinates of `y` lie in `D_y⁻¹ℤ` with numerators at most `N_y`, then the coordinates of
`⁅e i, y⁆` lie in `(D D_y)⁻¹ℤ` with numerators at most `d N_y N`, where `d` is the dimension. -/
theorem exists_mul_repr_self_lie_eq_intCast
    (hc : ∀ i j l, ∃ z : ℤ, (D : R) * e.lieStructureConst i j l = z ∧ |z| ≤ N)
    {y : L} {Dy Ny : ℕ} (hy : ∀ j, ∃ z : ℤ, (Dy : R) * e.repr y j = z ∧ |z| ≤ Ny) (i l : ι) :
    ∃ z : ℤ, (D * Dy : R) * e.repr ⁅e i, y⁆ l = z ∧
      |z| ≤ Fintype.card ι * Ny * N := by
  choose zc hzc hzcN using hc
  choose zy hzy hzyN using hy
  refine ⟨∑ m, zy m * zc i m l, ?_, ?_⟩
  · rw [repr_self_lie, mul_sum]
    push_cast
    refine sum_congr rfl fun m _ => ?_
    rw [← hzy, ← hzc]
    ring
  · calc |∑ m, zy m * zc i m l| ≤ ∑ m, |zy m * zc i m l| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : ι, (Ny * N : ℤ) := sum_le_sum fun m _ => by
          rw [abs_mul]
          exact mul_le_mul (hzyN m) (hzcN i m l) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = Fintype.card ι * Ny * N := by simp [mul_assoc]

/-- **Brackets in coordinates, with denominators.** If the structure constants of `e` lie in
`D⁻¹ℤ` with numerators at most `N`, the coordinates of `x` lie in `Dₓ⁻¹ℤ` with numerators at most
`Nₓ`, and those of `y` lie in `D_y⁻¹ℤ` with numerators at most `N_y`, then the coordinates of
`⁅x, y⁆` lie in `(D Dₓ D_y)⁻¹ℤ` with numerators at most `d² Nₓ N_y N`, where `d` is the
dimension. -/
theorem exists_mul_repr_lie_eq_intCast
    (hc : ∀ i j l, ∃ z : ℤ, (D : R) * e.lieStructureConst i j l = z ∧ |z| ≤ N)
    {x y : L} {Dx Nx Dy Ny : ℕ}
    (hx : ∀ i, ∃ z : ℤ, (Dx : R) * e.repr x i = z ∧ |z| ≤ Nx)
    (hy : ∀ j, ∃ z : ℤ, (Dy : R) * e.repr y j = z ∧ |z| ≤ Ny) (l : ι) :
    ∃ z : ℤ, (D * Dx * Dy : R) * e.repr ⁅x, y⁆ l = z ∧
      |z| ≤ Fintype.card ι ^ 2 * Nx * Ny * N := by
  choose zx hzx hzxN using hx
  choose w hw hwN using fun i => e.exists_mul_repr_self_lie_eq_intCast hc hy i l
  refine ⟨∑ i, zx i * w i, ?_, ?_⟩
  · rw [repr_lie_eq_sum, mul_sum]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [← hzx, ← hw]
    ring
  · calc |∑ i, zx i * w i| ≤ ∑ i, |zx i * w i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (Nx * (Fintype.card ι * Ny * N) : ℤ) := sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hzxN i) (hwN i) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = Fintype.card ι ^ 2 * Nx * Ny * N := by simp; ring

/-- **Right-normed brackets in coordinates, with denominators.** If the structure constants of
`e` lie in `D⁻¹ℤ` with numerators at most `N`, and every `v k` has coordinates in `Dₓ⁻¹ℤ` with
numerators at most `Nₓ`, then the right-normed bracket of the `n = w.length + 1` vectors
`v w₀, …, v wₙ₋₂, v i` has coordinates in `(Dⁿ⁻¹ Dₓⁿ)⁻¹ℤ` with numerators at most
`(d² N)ⁿ⁻¹ Nₓⁿ`, where `d` is the dimension. -/
theorem exists_mul_repr_rightNormedBracket_eq_intCast
    (hc : ∀ i j l, ∃ z : ℤ, (D : R) * e.lieStructureConst i j l = z ∧ |z| ≤ N)
    {κ : Type*} {v : κ → L} {Dx Nx : ℕ}
    (hv : ∀ k m, ∃ z : ℤ, (Dx : R) * e.repr (v k) m = z ∧ |z| ≤ Nx) (i : κ) (w : List κ)
    (l : ι) :
    ∃ z : ℤ, ((D : R) ^ w.length * (Dx : R) ^ (w.length + 1)) *
        e.repr (TauCeti.rightNormedBracket v i w) l = z ∧
      |z| ≤ ((Fintype.card ι : ℤ) ^ 2 * N) ^ w.length * Nx ^ (w.length + 1) := by
  induction w generalizing l with
  | nil => simpa using hv i l
  | cons j w ih =>
    obtain ⟨z, hz, hzN⟩ := e.exists_mul_repr_lie_eq_intCast hc (hv j)
      (y := TauCeti.rightNormedBracket v i w) (Dy := D ^ w.length * Dx ^ (w.length + 1))
      (Ny := (Fintype.card ι ^ 2 * N) ^ w.length * Nx ^ (w.length + 1))
      (by exact_mod_cast ih) l
    refine ⟨z, ?_, ?_⟩
    · rw [TauCeti.rightNormedBracket_cons, ← hz]
      push_cast
      simp only [List.length_cons]
      ring
    · refine hzN.trans_eq ?_
      push_cast
      simp only [List.length_cons]
      ring

/-- **Right-normed brackets of basis vectors.** If the structure constants of `e` lie in `D⁻¹ℤ`
with numerators at most `N`, then the right-normed bracket of the `n = w.length + 1` basis vectors
`e w₀, …, e wₙ₋₂, e i` has coordinates in `(Dⁿ⁻¹)⁻¹ℤ` with numerators at most `dⁿ⁻² Nⁿ⁻¹`, where
`d` is the dimension. For `n = 1` the bound reads `1`, by truncated subtraction. -/
theorem exists_mul_repr_rightNormedBracket_self_eq_intCast
    (hc : ∀ i j l, ∃ z : ℤ, (D : R) * e.lieStructureConst i j l = z ∧ |z| ≤ N)
    (i : ι) (w : List ι) (l : ι) :
    ∃ z : ℤ, (D : R) ^ w.length * e.repr (TauCeti.rightNormedBracket e i w) l = z ∧
      |z| ≤ (Fintype.card ι : ℤ) ^ (w.length - 1) * N ^ w.length := by
  classical
  induction w generalizing l with
  | nil =>
    refine ⟨if i = l then 1 else 0, ?_, ?_⟩
    · simp [repr_self, Finsupp.single_apply, apply_ite (Int.cast : ℤ → R)]
    · split_ifs <;> simp
  | cons j w ih =>
    cases w with
    | nil => simpa [lieStructureConst_def] using hc j i l
    | cons k w =>
      obtain ⟨z, hz, hzN⟩ := e.exists_mul_repr_self_lie_eq_intCast hc
        (y := TauCeti.rightNormedBracket e i (k :: w)) (Dy := D ^ (w.length + 1))
        (Ny := Fintype.card ι ^ w.length * N ^ (w.length + 1))
        (by simpa using ih) j l
      refine ⟨z, ?_, ?_⟩
      · rw [TauCeti.rightNormedBracket_cons, ← hz]
        push_cast
        simp only [List.length_cons]
        ring
      · refine hzN.trans_eq ?_
        push_cast
        simp only [List.length_cons, Nat.add_sub_cancel]
        ring

end Module.Basis
