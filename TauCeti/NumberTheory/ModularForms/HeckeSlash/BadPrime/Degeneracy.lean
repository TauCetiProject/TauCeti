/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Degeneracy
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# `U_q` on the image of the two degeneracy maps

Let `q` be a prime and let `M`, `N` be levels with `q * M ∣ N`. The two degeneracy maps from
level `M` to level `N` combine into the map

`δ (f, g) = V₁ f + q ^ (k - 1) • V_q g`

(`TauCeti.CuspForm.degeneracyPair`); the factor `q ^ (k - 1)` makes the second component the slash
by `diag(q, 1)`. At level `N` the Hecke operator at `q` is `U_q`, and on the image of `δ` it is
given by a matrix of level-`M` operators:

`U_q (δ (f, g)) = δ (T_q f + q ^ (k - 1) • g, -⟨q⟩ f)`

(`HeckeRing.GL2.heckeTCuspNat_degeneracyPair`). For a form `f` with `T_q f = t • f` and
`⟨q⟩ f = e • f`, the operator `U_q` therefore preserves the image of the plane `{(x f, y f)}` and
acts on the coordinates `(x, y)` through the matrix

`TauCeti.degeneracyHeckeMatrix t (q ^ (k - 1)) e = !![t, q ^ (k - 1); -e, 0]`,

whose characteristic polynomial is the Hecke polynomial `X ^ 2 - t X + e q ^ (k - 1)`. The first
coordinate vector goes to `(t, -e)` and the second to `(q ^ (k - 1), 0)`. In weight two with
trivial character the matrix is Ribet's `!![T_q, q; -1, 0]`; on contravariant objects, such as
the torus character groups in Ribet's argument, one uses its transpose
(`TauCeti.transpose_degeneracyHeckeMatrix`).

The matrix identities hold over any commutative ring. Level raising at `q` uses the operator
`η = U_q ^ 2 - s` with `s = q ^ (k - 2) e`, so that `q s` is the determinant `e q ^ (k - 1)` of
the matrix. On the plane its determinant is `s ((q + 1) ^ 2 s - t ^ 2)`
(`TauCeti.det_degeneracyHeckeMatrix_sq_sub_smul_one_of_mul_eq`). In weight two with trivial
character `η = U ^ 2 - 1` factors as `!![-1, t; 0, -1] * !![q + 1, t; t, q + 1]`
(`TauCeti.degeneracyHeckeMatrix_sq_sub_one`); in Ribet's argument the second factor is the matrix
of the degeneracy maps of Jacobians followed by their adjoints, the norm maps.

The determinant of `η` detects Diamond's level-raising condition. A `2 × 2` matrix `A` over a
field, of determinant `q s` with `q ≠ 0`, has characteristic polynomial `(X - a) (X - q a)` for
some `a` exactly when `trace A ^ 2 = (q + 1) ^ 2 s` and `s` is a square
(`Matrix.exists_charpoly_eq_X_sub_C_mul_X_sub_C_mul_iff_fin_two`). For `s ≠ 0` the first condition
is the vanishing of the determinant of `η` built from the trace of `A`
(`TauCeti.exists_charpoly_eq_X_sub_C_mul_X_sub_C_mul_iff_det_eq_zero_and_isSquare`); the square
condition is automatic over an algebraically closed field and, unless `q = -1`, follows from the
first. For
`A` the residual Frobenius at `q` of an eigenform of weight `k` and character `ε`, the condition
reads `a_q ^ 2 = ε(q) q ^ (k - 2) (q + 1) ^ 2` in the residue field.

## Main definitions

* `TauCeti.degeneracyHeckeMatrix t c e`: the matrix `!![t, c; -e, 0]`.
* `TauCeti.CuspForm.degeneracyPair k h`: the map `δ (f, g) = V₁ f + q ^ (k - 1) • V_q g` from
  pairs of forms of level `M` to forms of level `N`, for `h : q * M ∣ N`.

## Main results

* `HeckeRing.GL2.heckeTCuspNat_degeneracyPair`: `U_q δ (f, g) = δ (T_q f + q ^ (k - 1) g, -⟨q⟩ f)`.
* `HeckeRing.GL2.heckeTCuspNat_degeneracyPair_smul`,
  `HeckeRing.GL2.heckeTCuspNat_pow_degeneracyPair_smul`: on the plane of a `T_q`- and
  `⟨q⟩`-eigenform, `U_q` and its powers act through `degeneracyHeckeMatrix` and its powers.
* `HeckeRing.GL2.heckeTCuspNat_sq_sub_smul_one_degeneracyPair_smul`: the operator
  `U_q ^ 2 - s` acts on that plane through `degeneracyHeckeMatrix t (q ^ (k - 1)) e ^ 2 - s • 1`.
* `TauCeti.det_degeneracyHeckeMatrix_sq_sub_smul_one`: the determinant of
  `degeneracyHeckeMatrix t c e ^ 2 - s • 1` is `(c e + s) ^ 2 - s t ^ 2`.
* `TauCeti.degeneracyHeckeMatrix_sq_sub_one`: Ribet's factorization of `η` in weight two.
* `TauCeti.exists_charpoly_eq_X_sub_C_mul_X_sub_C_mul_iff_det_eq_zero_and_isSquare`: a
  characteristic polynomial `(X - a) (X - q a)` detected by the determinant of `η`.

## References

* K. A. Ribet, *Report on mod ℓ representations of Gal(Q-bar/Q)*, in *Motives* (Seattle, 1991),
  Proc. Sympos. Pure Math. 55, Part 2, Amer. Math. Soc., 1994, §5 (Theorem 5.1 and its proof)
  and §6 (Theorem 6.1), <https://math.berkeley.edu/~ribet/Articles/motives.pdf>.
* F. Diamond, *Congruence primes for cusp forms of weight `k ≥ 2`*, Astérisque 196–197 (1991),
  205–213.
-/

public section

open Matrix Matrix.SpecialLinearGroup Polynomial UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

namespace TauCeti

section HeckeMatrix

variable {R : Type*}

/-- The matrix `!![t, c; -e, 0]` through which `U_q` acts on the image of the two degeneracy maps:
with `t` the eigenvalue of `T_q`, `c = q ^ (k - 1)` and `e` the eigenvalue of `⟨q⟩`, it sends the
first coordinate vector to `(t, -e)` and the second to `(c, 0)`. Its characteristic polynomial is
the Hecke polynomial `X ^ 2 - t X + c e`. -/
def degeneracyHeckeMatrix [Zero R] [Neg R] (t c e : R) : Matrix (Fin 2) (Fin 2) R :=
  !![t, c; -e, 0]

theorem degeneracyHeckeMatrix_def [Zero R] [Neg R] (t c e : R) :
    degeneracyHeckeMatrix t c e = !![t, c; -e, 0] :=
  (rfl)

section Entries

variable [Zero R] [Neg R] (t c e : R)

@[simp]
theorem degeneracyHeckeMatrix_apply_zero_zero : degeneracyHeckeMatrix t c e 0 0 = t :=
  (rfl)

@[simp]
theorem degeneracyHeckeMatrix_apply_zero_one : degeneracyHeckeMatrix t c e 0 1 = c :=
  (rfl)

@[simp]
theorem degeneracyHeckeMatrix_apply_one_zero : degeneracyHeckeMatrix t c e 1 0 = -e :=
  (rfl)

@[simp]
theorem degeneracyHeckeMatrix_apply_one_one : degeneracyHeckeMatrix t c e 1 1 = 0 :=
  (rfl)

end Entries

variable [CommRing R] (t c e : R)

/-- `U = !![t, c; -e, 0]` sends the first coordinate vector to `(t, -e)` and the second to
`(c, 0)`. -/
theorem degeneracyHeckeMatrix_mulVec (v : Fin 2 → R) :
    degeneracyHeckeMatrix t c e *ᵥ v = ![t * v 0 + c * v 1, -(e * v 0)] := by
  ext i
  fin_cases i <;> simp [degeneracyHeckeMatrix_def, mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem trace_degeneracyHeckeMatrix : (degeneracyHeckeMatrix t c e).trace = t := by
  simp [degeneracyHeckeMatrix_def, trace_fin_two]

@[simp]
theorem det_degeneracyHeckeMatrix : (degeneracyHeckeMatrix t c e).det = c * e := by
  simp [degeneracyHeckeMatrix_def, det_fin_two_of]

@[simp]
theorem charpoly_degeneracyHeckeMatrix [Nontrivial R] :
    (degeneracyHeckeMatrix t c e).charpoly = X ^ 2 - C t * X + C (c * e) := by
  rw [charpoly_fin_two, trace_degeneracyHeckeMatrix, det_degeneracyHeckeMatrix]

@[simp]
theorem transpose_degeneracyHeckeMatrix :
    (degeneracyHeckeMatrix t c e)ᵀ = !![t, -e; c, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [degeneracyHeckeMatrix_def]

@[simp]
theorem map_degeneracyHeckeMatrix {S : Type*} [CommRing S] (f : R →+* S) :
    (degeneracyHeckeMatrix t c e).map f = degeneracyHeckeMatrix (f t) (f c) (f e) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [degeneracyHeckeMatrix_def]

/-- The entries of `η = U ^ 2 - s` for the matrix `U = !![t, c; -e, 0]`. -/
theorem degeneracyHeckeMatrix_sq_sub_smul_one (s : R) :
    degeneracyHeckeMatrix t c e ^ 2 - s • 1 =
      !![t ^ 2 - c * e - s, c * t; -(e * t), -(c * e) - s] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [degeneracyHeckeMatrix_def, sq] <;> ring

/-- The determinant of `η = U ^ 2 - s` for the matrix `U = !![t, c; -e, 0]`. -/
theorem det_degeneracyHeckeMatrix_sq_sub_smul_one (s : R) :
    (degeneracyHeckeMatrix t c e ^ 2 - s • 1).det = (c * e + s) ^ 2 - s * t ^ 2 := by
  rw [det_sq_sub_smul_one_fin_two, det_degeneracyHeckeMatrix, trace_degeneracyHeckeMatrix]

/-- **The determinant of `η` in level raising.** When the determinant `c e` of
`U = !![t, c; -e, 0]` is `q s`, the determinant of `U ^ 2 - s` is `s ((q + 1) ^ 2 s - t ^ 2)`.
For `c = q ^ (k - 1)` and `s = q ^ (k - 2) e` this is `-s (t ^ 2 - e q ^ (k - 2) (q + 1) ^ 2)`. -/
theorem det_degeneracyHeckeMatrix_sq_sub_smul_one_of_mul_eq {q s : R} (h : c * e = q * s) :
    (degeneracyHeckeMatrix t c e ^ 2 - s • 1).det = s * ((q + 1) ^ 2 * s - t ^ 2) := by
  rw [det_degeneracyHeckeMatrix_sq_sub_smul_one, h]
  ring

/-- **Ribet's factorization of `η` in weight two.** For `U = !![t, q; -1, 0]`,
`U ^ 2 - 1 = !![-1, t; 0, -1] * !![q + 1, t; t, q + 1]`. -/
theorem degeneracyHeckeMatrix_sq_sub_one (q : R) :
    degeneracyHeckeMatrix t q 1 ^ 2 - 1 = !![-1, t; 0, -1] * !![q + 1, t; t, q + 1] := by
  have h := degeneracyHeckeMatrix_sq_sub_smul_one t q 1 1
  rw [one_smul] at h
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end HeckeMatrix

section LevelRaisingCondition

variable {K : Type*} [Field K]

/-- **Diamond's level-raising condition through `η`.** Let `A` be a `2 × 2` matrix over a field
with `det A = q s`, where `q ≠ 0` and `s ≠ 0`, and let `c e = q s`. Then the characteristic
polynomial of `A` is `(X - a) (X - q a)` for some `a` exactly when `η = U ^ 2 - s` is singular for
`U = !![trace A, c; -e, 0]` and `s` is a square. Over an algebraically closed field the square
condition always holds, and it follows from the first one unless `q = -1`. -/
theorem exists_charpoly_eq_X_sub_C_mul_X_sub_C_mul_iff_det_eq_zero_and_isSquare
    {A : Matrix (Fin 2) (Fin 2) K} {c e q s : K} (hq : q ≠ 0) (hs : s ≠ 0)
    (hce : c * e = q * s) (hA : A.det = q * s) :
    (∃ a, A.charpoly = (X - C a) * (X - C (q * a))) ↔
      (degeneracyHeckeMatrix A.trace c e ^ 2 - s • 1).det = 0 ∧ IsSquare s := by
  rw [exists_charpoly_eq_X_sub_C_mul_X_sub_C_mul_iff_fin_two A hq hA,
    det_degeneracyHeckeMatrix_sq_sub_smul_one_of_mul_eq _ _ _ hce, mul_eq_zero, or_iff_right hs,
    sub_eq_zero, eq_comm]

end LevelRaisingCondition

end TauCeti

namespace TauCeti.CuspForm

variable (k : ℤ) {M N q : ℕ} [NeZero q]

/-- The two degeneracy maps from level `M` to level `N`, for `q * M ∣ N`, combined into
`δ (f, g) = V₁ f + q ^ (k - 1) • V_q g`. The second component is the slash of `g` by
`diag(q, 1)`. -/
noncomputable def degeneracyPair (h : q * M ∣ N) :
    CuspForm ((Gamma1 M).map (mapGL ℝ)) k × CuspForm ((Gamma1 M).map (mapGL ℝ)) k →ₗ[ℂ]
      CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  (levelRaiseₗ 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd
      (by rw [one_mul]; exact dvd_of_mul_left_dvd h))).coprod
    ((q : ℂ) ^ (k - 1) • levelRaiseₗ q (Gamma1_map_le_conjAct_scaleGL_of_dvd h))

@[simp]
theorem degeneracyPair_apply (h : q * M ∣ N)
    (x : CuspForm ((Gamma1 M).map (mapGL ℝ)) k × CuspForm ((Gamma1 M).map (mapGL ℝ)) k) :
    degeneracyPair k h x =
      levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd
          (by rw [one_mul]; exact dvd_of_mul_left_dvd h)) x.1 +
        (q : ℂ) ^ (k - 1) • levelRaise q (Gamma1_map_le_conjAct_scaleGL_of_dvd h) x.2 := by
  simp [degeneracyPair]

end TauCeti.CuspForm

namespace HeckeRing.GL2

open TauCeti TauCeti.CuspForm

variable (k : ℤ) {M N q : ℕ} [NeZero N]

/-- **`U_q` on the image of the two degeneracy maps.** For a prime `q` with `q * M ∣ N`,
`U_q (δ (f, g)) = δ (T_q f + q ^ (k - 1) • g, -⟨q⟩ f)`, where `U_q` acts at level `N` and `T_q`,
`⟨q⟩` act at level `M`. When `q ∣ M` the diamond term vanishes and `T_q` is `U_q` at level `M`. -/
theorem heckeTCuspNat_degeneracyPair (hq : q.Prime) (h : q * M ∣ N)
    (f g : CuspForm ((Gamma1 M).map (mapGL ℝ)) k) :
    haveI : NeZero q := ⟨hq.ne_zero⟩
    haveI : NeZero M := .of_dvd (dvd_of_mul_left_dvd h)
    heckeTCuspNat k q (degeneracyPair k h (f, g)) =
      degeneracyPair k h
        (heckeTCuspNat k q f + (q : ℂ) ^ (k - 1) • g, -diamondOpCuspNat k q f) := by
  have e1 := heckeTCuspNat_levelRaise_eq_sub k hq (Nat.coprime_one_right q)
    (by rwa [one_mul] : 1 * q * M ∣ N) f
  have e2 := heckeTCuspNat_levelRaise_mul k (n := q) (e := 1) (by rwa [mul_one] : q * 1 * M ∣ N) g
  simp only [one_mul, mul_one] at e1 e2
  rw [degeneracyPair_apply, degeneracyPair_apply, map_add, map_smul, e1, e2]
  simp only [← levelRaiseₗ_apply, map_add, map_smul, map_neg]
  module

/-- **`U_q` on the plane of an eigenform.** If `T_q f = t • f` and `⟨q⟩ f = e • f` at level `M`,
then `U_q` maps `δ (x f, y f)` to `δ (x' f, y' f)`, where `(x', y')` is the image of `(x, y)` under
`degeneracyHeckeMatrix t (q ^ (k - 1)) e`. -/
theorem heckeTCuspNat_degeneracyPair_smul (hq : q.Prime) (h : q * M ∣ N)
    {f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k} {t e : ℂ}
    (ht : haveI : NeZero q := ⟨hq.ne_zero⟩
      haveI : NeZero M := .of_dvd (dvd_of_mul_left_dvd h)
      heckeTCuspNat k q f = t • f)
    (he : diamondOpCuspNat k q f = e • f) (v : Fin 2 → ℂ) :
    haveI : NeZero q := ⟨hq.ne_zero⟩
    heckeTCuspNat k q (degeneracyPair k h (v 0 • f, v 1 • f)) =
      degeneracyPair k h
        ((degeneracyHeckeMatrix t ((q : ℂ) ^ (k - 1)) e *ᵥ v) 0 • f,
          (degeneracyHeckeMatrix t ((q : ℂ) ^ (k - 1)) e *ᵥ v) 1 • f) := by
  rw [heckeTCuspNat_degeneracyPair k hq h, degeneracyHeckeMatrix_mulVec]
  simp only [map_smul, ht, he, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  congr 2 <;> module

/-- The powers of `U_q` on the plane of an eigenform act through the powers of
`degeneracyHeckeMatrix t (q ^ (k - 1)) e`. -/
theorem heckeTCuspNat_pow_degeneracyPair_smul (hq : q.Prime) (h : q * M ∣ N)
    {f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k} {t e : ℂ}
    (ht : haveI : NeZero q := ⟨hq.ne_zero⟩
      haveI : NeZero M := .of_dvd (dvd_of_mul_left_dvd h)
      heckeTCuspNat k q f = t • f)
    (he : diamondOpCuspNat k q f = e • f) (n : ℕ) (v : Fin 2 → ℂ) :
    haveI : NeZero q := ⟨hq.ne_zero⟩
    (heckeTCuspNat k q ^ n) (degeneracyPair k h (v 0 • f, v 1 • f)) =
      degeneracyPair k h
        ((degeneracyHeckeMatrix t ((q : ℂ) ^ (k - 1)) e ^ n *ᵥ v) 0 • f,
          (degeneracyHeckeMatrix t ((q : ℂ) ^ (k - 1)) e ^ n *ᵥ v) 1 • f) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, heckeTCuspNat_degeneracyPair_smul k hq h ht he,
      mulVec_mulVec, ← pow_succ']

/-- **The level-raising operator `η` on the plane of an eigenform.** For a scalar `s`, the operator
`U_q ^ 2 - s` maps `δ (x f, y f)` to `δ (x' f, y' f)`, where `(x', y')` is the image of `(x, y)`
under `U ^ 2 - s • 1` for `U = degeneracyHeckeMatrix t (q ^ (k - 1)) e`. -/
theorem heckeTCuspNat_sq_sub_smul_one_degeneracyPair_smul (hq : q.Prime) (h : q * M ∣ N)
    {f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k} {t e : ℂ}
    (ht : haveI : NeZero q := ⟨hq.ne_zero⟩
      haveI : NeZero M := .of_dvd (dvd_of_mul_left_dvd h)
      heckeTCuspNat k q f = t • f)
    (he : diamondOpCuspNat k q f = e • f) (s : ℂ) (v : Fin 2 → ℂ) :
    haveI : NeZero q := ⟨hq.ne_zero⟩
    (heckeTCuspNat k q ^ 2 - s • 1 : Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k))
        (degeneracyPair k h (v 0 • f, v 1 • f)) =
      degeneracyPair k h
        (((degeneracyHeckeMatrix t ((q : ℂ) ^ (k - 1)) e ^ 2 - s • 1) *ᵥ v) 0 • f,
          ((degeneracyHeckeMatrix t ((q : ℂ) ^ (k - 1)) e ^ 2 - s • 1) *ᵥ v) 1 • f) := by
  rw [LinearMap.sub_apply, heckeTCuspNat_pow_degeneracyPair_smul k hq h ht he, LinearMap.smul_apply,
    one_apply_eq_self, ← map_smul, ← map_sub]
  simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sub_smul, mul_smul, Prod.smul_mk, Prod.mk_sub_mk]

end HeckeRing.GL2
