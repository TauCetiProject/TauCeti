/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Rat
public import TauCeti.LinearAlgebra.Matrix.Hermitian.ApproximateRepresentation

/-!
# Normalized hermitian representation counts

Let `F / F₀` be an unramified quadratic extension of nonarchimedean local fields with uniformizer
`π ∈ F₀`, `q = #k_{F₀}` the residue cardinality of `F₀`, and `G`, `B` integral hermitian Gram
matrices of ranks `m` and `n` over `O_F`. The local density `Den(G, B)` of Li–Zhang is the limit,
as `N → ∞`, of the normalized counts

`#{X ∈ M_{m × n}(O_F / π ^ N) | Xᴴ G X = B} / q ^ (N n (2m - n))`,

where `n (2m - n)` is the dimension of the generic fibre of the representation scheme over `O_{F₀}`.
The exponent uses `q`, the residue cardinality of `F₀`, not `q ^ 2`: the representation scheme is
defined over `O_{F₀}`, and its points over `O_{F₀} / π ^ N` are the matrices over `O_F / π ^ N`.

This file defines the normalized count `Matrix.normalizedHermitianCount G B q N` over an arbitrary
finite ring `A` standing for `O_F / π ^ N`: the definition takes `A`, `q` and `N` as parameters, and
the identification of `A` with `O_F / π ^ N` is a hypothesis of the theorems that need it. It proves
the basic properties of the count: the empty source has count `1`, invertible changes of the source
and target coordinates preserve it, and it is positive exactly when a representation exists. When
the equation `Xᴴ G X = B` has no solution over a complete ring `R` with finite quotients
`R ⧸ I ^ N`, the normalized counts of the reductions vanish for large `N` and tend to `0`
(`Matrix.eventually_normalizedHermitianCount_map_eq_zero`), so the local density of a
representation problem without integral solution is `0`.

## Main definitions

* `Matrix.normalizedHermitianCount`: the representation count divided by
  `q ^ (N n (2m - n))`.

## Main statements

* `Matrix.normalizedHermitianCount_pos_iff`: the normalized count is positive exactly when a
  representation exists.
* `Matrix.eventually_normalizedHermitianCount_map_eq_zero` and
  `Matrix.tendsto_normalizedHermitianCount_map_atTop_nhds_zero`: without an exact solution over
  the complete ring, the normalized counts vanish eventually and tend to `0`.

## References

* Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, §3.1
  (arXiv:1908.01701v3).
-/

public section

open Filter Topology

namespace Matrix

section Basic

variable {A m n : Type*} [CommSemiring A] [StarRing A] [Fintype m] [Fintype n]

/-- The **normalized hermitian representation count** at level `N` with parameter `q`: the number
of matrices `X` with `Xᴴ * G * X = B`, divided by `q ^ (N * (n * (2 * m - n)))`, where `m` and `n`
are the sizes of `G` and `B`; for `n ≤ m` the exponent `n * (2 * m - n)` is the dimension of the
generic fibre of the representation scheme. When `A = O_F / π ^ N` for an unramified quadratic
extension `F / F₀` with `q = #k_{F₀}`, these are the normalized counts whose limit as `N → ∞`
defines the local density. As for `Matrix.hermitianRepresentationCount`, an infinite solution set
counts `0`, and for `q = 0` and a positive exponent the value is `0`. -/
noncomputable def normalizedHermitianCount (G : Matrix m m A) (B : Matrix n n A) (q N : ℕ) : ℚ :=
  hermitianRepresentationCount G B /
    (q : ℚ) ^ (N * (Fintype.card n * (2 * Fintype.card m - Fintype.card n)))

theorem normalizedHermitianCount_def (G : Matrix m m A) (B : Matrix n n A) (q N : ℕ) :
    normalizedHermitianCount G B q N = hermitianRepresentationCount G B /
      (q : ℚ) ^ (N * (Fintype.card n * (2 * Fintype.card m - Fintype.card n))) :=
  (rfl)

/-- At level `0` the normalization is trivial: the normalized count is the representation count. -/
@[simp]
theorem normalizedHermitianCount_zero (G : Matrix m m A) (B : Matrix n n A) (q : ℕ) :
    normalizedHermitianCount G B q 0 = hermitianRepresentationCount G B := by
  simp [normalizedHermitianCount_def]

/-- For sources and targets of rank one the normalizing exponent is `N`. -/
theorem normalizedHermitianCount_of_unique [Unique m] [Unique n] (G : Matrix m m A)
    (B : Matrix n n A) (q N : ℕ) :
    normalizedHermitianCount G B q N = hermitianRepresentationCount G B / (q : ℚ) ^ N := by
  simp [normalizedHermitianCount_def]

/-- An empty source has normalized count `1`. -/
@[simp]
theorem normalizedHermitianCount_of_isEmpty [IsEmpty n] (G : Matrix m m A) (B : Matrix n n A)
    (q N : ℕ) : normalizedHermitianCount G B q N = 1 := by
  simp [normalizedHermitianCount_def]

theorem normalizedHermitianCount_nonneg (G : Matrix m m A) (B : Matrix n n A) (q N : ℕ) :
    0 ≤ normalizedHermitianCount G B q N := by
  rw [normalizedHermitianCount_def]
  positivity

/-- For `q ≠ 0` the normalized count vanishes exactly when the representation count does. -/
theorem normalizedHermitianCount_eq_zero_iff {q : ℕ} (hq : q ≠ 0) (G : Matrix m m A)
    (B : Matrix n n A) (N : ℕ) :
    normalizedHermitianCount G B q N = 0 ↔ hermitianRepresentationCount G B = 0 := by
  simp [normalizedHermitianCount_def, hq]

/-- Over finite coefficients and for `q ≠ 0`, the normalized count is positive exactly when a
representation exists. -/
theorem normalizedHermitianCount_pos_iff [Finite A] {q : ℕ} (hq : q ≠ 0) (G : Matrix m m A)
    (B : Matrix n n A) (N : ℕ) :
    0 < normalizedHermitianCount G B q N ↔ ∃ X : Matrix m n A, Xᴴ * G * X = B := by
  rw [← hermitianRepresentationCount_pos_iff, (normalizedHermitianCount_nonneg G B q N).lt_iff_ne',
    Nat.pos_iff_ne_zero, Ne, Ne, normalizedHermitianCount_eq_zero_iff hq]

/-- The normalized count is independent of source coordinates. -/
@[simp]
theorem normalizedHermitianCount_conjTranspose_mul_mul_right [DecidableEq n] (G : Matrix m m A)
    (B : Matrix n n A) (Q : (Matrix n n A)ˣ) (q N : ℕ) :
    normalizedHermitianCount G (Q.valᴴ * B * Q.val) q N = normalizedHermitianCount G B q N := by
  simp [normalizedHermitianCount_def]

/-- The normalized count is independent of target coordinates. -/
@[simp]
theorem normalizedHermitianCount_conjTranspose_mul_mul_left [DecidableEq m] (G : Matrix m m A)
    (B : Matrix n n A) (P : (Matrix m m A)ˣ) (q N : ℕ) :
    normalizedHermitianCount (P.valᴴ * G * P.val) B q N = normalizedHermitianCount G B q N := by
  simp [normalizedHermitianCount_def]

/-- Interchanging the two arguments in both forms preserves the normalized count. -/
@[simp]
theorem normalizedHermitianCount_transpose (G : Matrix m m A) (B : Matrix n n A) (q N : ℕ) :
    normalizedHermitianCount Gᵀ Bᵀ q N = normalizedHermitianCount G B q N := by
  simp [normalizedHermitianCount_def]

end Basic

section Vanishing

variable {R m n : Type*} [CommRing R] [StarRing R] [Fintype m] [Fintype n]

/-- **Normalized counts without an exact solution vanish eventually.** Let `R` be complete and
Hausdorff for the `I`-adic topology, and for each `N` let `f N : R →+* A N` be a surjective ring
homomorphism onto a finite ring, compatible with the involutions, with kernel `I ^ N`. If the
equation `Xᴴ * G * X = B` has no solution in `R`, then for every `q` the normalized counts of the
reductions of `G` and `B` along `f N` vanish for all large `N`. -/
theorem eventually_normalizedHermitianCount_map_eq_zero {A : ℕ → Type*} [∀ N, CommRing (A N)]
    [∀ N, StarRing (A N)] [∀ N, Finite (A N)] (I : Ideal R) [IsAdicComplete I R]
    (f : ∀ N, R →+* A N) (hf : ∀ N, Function.Surjective (f N))
    (hker : ∀ N, RingHom.ker (f N) = I ^ N) (hstar : ∀ N x, f N (star x) = star (f N x))
    (G : Matrix m m R) (B : Matrix n n R) (h : ¬∃ X : Matrix m n R, Xᴴ * G * X = B) (q : ℕ) :
    ∀ᶠ N in atTop, normalizedHermitianCount (G.map (f N)) (B.map (f N)) q N = 0 :=
  (eventually_hermitianRepresentationCount_map_eq_zero I f hf hker hstar G B h).mono
    fun N hN ↦ by rw [normalizedHermitianCount_def, hN, Nat.cast_zero, zero_div]

/-- Without an exact solution in the complete ring `R`, the normalized counts of the reductions
modulo `I ^ N` tend to `0`, so the local density of such a representation problem is `0`. -/
theorem tendsto_normalizedHermitianCount_map_atTop_nhds_zero {A : ℕ → Type*}
    [∀ N, CommRing (A N)] [∀ N, StarRing (A N)] [∀ N, Finite (A N)] (I : Ideal R)
    [IsAdicComplete I R] (f : ∀ N, R →+* A N) (hf : ∀ N, Function.Surjective (f N))
    (hker : ∀ N, RingHom.ker (f N) = I ^ N) (hstar : ∀ N x, f N (star x) = star (f N x))
    (G : Matrix m m R) (B : Matrix n n R) (h : ¬∃ X : Matrix m n R, Xᴴ * G * X = B) (q : ℕ) :
    Tendsto (fun N ↦ normalizedHermitianCount (G.map (f N)) (B.map (f N)) q N) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' <| EventuallyEq.symm <|
    eventually_normalizedHermitianCount_map_eq_zero I f hf hker hstar G B h q

end Vanishing

end Matrix
