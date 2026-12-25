/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.LinearAlgebra.Matrix.Hermitian.RepresentationCount
import TauCeti.RingTheory.AdicCompletion.FiniteQuotient
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Approximate hermitian representations over a complete ring

Let `R` be a commutative ring with involution, complete and Hausdorff for the adic topology of an
ideal `I` stable under the involution, with every quotient `R ⧸ I ^ N` finite. An example is the
ring of integers `O_F` of a nonarchimedean local field `F` with its maximal ideal, for an involution
of `F` preserving `O_F` such as the Galois involution of a quadratic extension `F / F₀`. For Gram
matrices `G` and `B` over `R`, this file shows that if the equation `Xᴴ * G * X = B` is solvable
modulo every power of `I`, then it is solvable exactly in `R`
(`Matrix.exists_conjTranspose_mul_mul_eq_of_forall_exists`).

Contrapositively, an equation without exact solution has no solution modulo `I ^ N` for all large
`N`. In terms of the finite hermitian representation counts
(`Matrix.hermitianRepresentationCount`) over finite rings `A N` identified with `R ⧸ I ^ N` through
surjective involution-compatible ring homomorphisms, the counts vanish from some level on
(`Matrix.eventually_hermitianRepresentationCount_map_eq_zero`). This is the vanishing of the local
representation density when the representation problem has no solution, as in the definition of
local densities in Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of local
densities*, §3.1 (arXiv:1908.01701v3).

## Main statements

* `Matrix.exists_conjTranspose_mul_mul_eq_of_forall_exists`: solutions modulo every power of `I`
  give an exact solution.
* `Matrix.eventually_hermitianRepresentationCount_map_eq_zero`: without an exact solution, the
  finite representation counts modulo `I ^ N` vanish for all large `N`.

## Implementation notes

The proof is a compactness argument, treating matrices as coordinate families indexed by
`m × n`. König's lemma for the finite reductions modulo `I ^ N` (`TauCeti.exists_seq_sub_mem_pow`)
gives approximate solutions congruent modulo `I ^ N` from index `N` on; completeness gives their
limit (`TauCeti.exists_forall_sub_mem_pow`), which solves the equation modulo every `I ^ N`, hence
exactly.
-/

public section

open Filter

namespace Matrix

variable {R m n : Type*} [CommRing R] [StarRing R] [Fintype m]

/-- Modulo an ideal `J` stable under the involution, the Gram matrix `Xᴴ * G * X` depends only on
the reduction of `X` modulo `J`. -/
private theorem map_mk_conjTranspose_mul_mul_eq {J : Ideal R} (hJ : ∀ x ∈ J, star x ∈ J)
    (G : Matrix m m R) {X Y : Matrix m n R}
    (hXY : X.map (Ideal.Quotient.mk J) = Y.map (Ideal.Quotient.mk J)) :
    (Xᴴ * G * X).map (Ideal.Quotient.mk J) = (Yᴴ * G * Y).map (Ideal.Quotient.mk J) := by
  have hstar : Xᴴ.map (Ideal.Quotient.mk J) = Yᴴ.map (Ideal.Quotient.mk J) := by
    ext i j
    have hij := congr_fun₂ hXY j i
    simp only [map_apply, conjTranspose_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hij ⊢
    simpa only [star_sub] using hJ _ hij
  simp only [Matrix.map_mul, hstar, hXY]

/-- **Approximate solutions give exact solutions.** Let `R` be complete and Hausdorff for the
`I`-adic topology, where the ideal `I` is stable under the involution and every quotient
`R ⧸ I ^ N` is finite. If for every `N` the equation `Xᴴ * G * X = B` has a solution modulo
`I ^ N`, then it has a solution in `R`. -/
theorem exists_conjTranspose_mul_mul_eq_of_forall_exists [Finite n] (I : Ideal R)
    [IsAdicComplete I R] (hfin : ∀ N, Finite (R ⧸ I ^ N)) (hI : ∀ x ∈ I, star x ∈ I)
    (G : Matrix m m R) (B : Matrix n n R)
    (h : ∀ N, ∃ X : Matrix m n R, (Xᴴ * G * X).map (Ideal.Quotient.mk (I ^ N)) =
      B.map (Ideal.Quotient.mk (I ^ N))) :
    ∃ X : Matrix m n R, Xᴴ * G * X = B := by
  have hpow (N : ℕ) : ∀ x ∈ I ^ N, star x ∈ I ^ N := fun x hx ↦ by
    have hle : I.map (starRingEnd R) ≤ I := Ideal.map_le_iff_le_comap.2 hI
    have hx' := Ideal.mem_map_of_mem (starRingEnd R) hx
    rw [Ideal.map_pow] at hx'
    exact Ideal.pow_right_mono hle N hx'
  -- Matrices are treated as coordinate families indexed by `m × n`.
  obtain ⟨Y, hY, hYc⟩ := TauCeti.exists_seq_sub_mem_pow I hfin
    (fun N (Y : m × n → R) ↦ ((of fun i j ↦ Y (i, j))ᴴ * G * of fun i j ↦ Y (i, j)).map
      (Ideal.Quotient.mk (I ^ N)) = B.map (Ideal.Quotient.mk (I ^ N)))
    (fun _ hNN' hY ↦ by
      have := congr_arg (map · (Ideal.Quotient.factor (Ideal.pow_le_pow_right hNN'))) hY
      simpa only [map_map, Function.comp_def, Ideal.Quotient.factor_mk] using this)
    fun N ↦ by
      obtain ⟨X, hX⟩ := h N
      exact ⟨fun p ↦ X p.1 p.2, hX⟩
  obtain ⟨L, hL⟩ := TauCeti.exists_forall_sub_mem_pow I Y fun N p ↦ by
    rw [← neg_sub]
    exact neg_mem (hYc N.le_succ p)
  refine ⟨of fun i j ↦ L (i, j), ?_⟩
  -- The limit solves the equation modulo every `I ^ N`, hence exactly.
  have hmod (N : ℕ) : ((of fun i j ↦ L (i, j))ᴴ * G * of fun i j ↦ L (i, j)).map
      (Ideal.Quotient.mk (I ^ N)) = B.map (Ideal.Quotient.mk (I ^ N)) := by
    rw [← hY N]
    refine map_mk_conjTranspose_mul_mul_eq (hpow N) G ?_
    ext i j
    rw [map_apply, map_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact hL N (i, j)
  ext i j
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro N
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact congr_fun₂ (hmod N) i j

/-- An exact solution modulo the kernel `J` of a surjective ring homomorphism `f : R →+* A`
compatible with the involutions comes from a solution of `Xᴴ * G * X = B` modulo `J` in `R`. -/
private theorem exists_map_mk_eq_of_map {A : Type*} [CommRing A] [StarRing A] (f : R →+* A)
    (hf : Function.Surjective f) (hstar : ∀ x, f (star x) = star (f x))
    (G : Matrix m m R) (B : Matrix n n R) {Z : Matrix m n A}
    (hZ : Zᴴ * G.map f * Z = B.map f) :
    ∃ X : Matrix m n R, (Xᴴ * G * X).map (Ideal.Quotient.mk (RingHom.ker f)) =
      B.map (Ideal.Quotient.mk (RingHom.ker f)) := by
  refine ⟨Z.map (Function.surjInv hf), ?_⟩
  have hX : (Z.map (Function.surjInv hf)).map f = Z := by
    ext i j
    exact Function.surjInv_eq hf _
  have hmap : ((Z.map (Function.surjInv hf))ᴴ * G * Z.map (Function.surjInv hf)).map f =
      B.map f := by
    rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map f hstar, hX, hZ]
  ext i j
  have hij := congr_fun₂ hmap i j
  simp only [map_apply] at hij ⊢
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, RingHom.mem_ker, map_sub, hij, sub_self]

/-- **Representation counts without an exact solution vanish eventually.** Let `R` be complete and
Hausdorff for the `I`-adic topology, and for each `N` let `f N : R →+* A N` be a surjective ring
homomorphism onto a finite ring, compatible with the involutions, with kernel `I ^ N`. If the
equation `Xᴴ * G * X = B` has no solution in `R`, then the representation counts of the reductions
of `G` and `B` along `f N` vanish for all large `N`. -/
theorem eventually_hermitianRepresentationCount_map_eq_zero [Finite n] {A : ℕ → Type*}
    [∀ N, CommRing (A N)] [∀ N, StarRing (A N)] [∀ N, Finite (A N)] (I : Ideal R)
    [IsAdicComplete I R] (f : ∀ N, R →+* A N) (hf : ∀ N, Function.Surjective (f N))
    (hker : ∀ N, RingHom.ker (f N) = I ^ N) (hstar : ∀ N x, f N (star x) = star (f N x))
    (G : Matrix m m R) (B : Matrix n n R) (h : ¬∃ X : Matrix m n R, Xᴴ * G * X = B) :
    ∀ᶠ N in atTop, hermitianRepresentationCount (G.map (f N)) (B.map (f N)) = 0 := by
  have hfin (N : ℕ) : Finite (R ⧸ I ^ N) := by
    rw [← hker N]
    exact Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective (hf N)).symm.toEquiv
  have hI (x : R) (hx : x ∈ I) : star x ∈ I := by
    have hx1 : x ∈ RingHom.ker (f 1) := by rwa [hker, pow_one]
    rw [← pow_one I, ← hker 1, RingHom.mem_ker, hstar, RingHom.mem_ker.1 hx1, star_zero]
  contrapose! h
  refine exists_conjTranspose_mul_mul_eq_of_forall_exists I hfin hI G B fun N ↦ ?_
  obtain ⟨N', hNN', hN'⟩ := frequently_atTop.1 h N
  obtain ⟨Z, hZ⟩ := (hermitianRepresentationCount_pos_iff _ _).1 (Nat.pos_of_ne_zero hN')
  obtain ⟨X, hX⟩ := exists_map_mk_eq_of_map (f N') (hf N') (hstar N') G B hZ
  rw [hker] at hX
  refine ⟨X, ?_⟩
  have := congr_arg (map · (Ideal.Quotient.factor (Ideal.pow_le_pow_right hNN'))) hX
  simpa only [map_map, Function.comp_def, Ideal.Quotient.factor_mk] using this

end Matrix
