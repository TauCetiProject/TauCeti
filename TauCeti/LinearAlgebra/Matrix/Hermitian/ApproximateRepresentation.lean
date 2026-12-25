/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.LinearAlgebra.Matrix.Hermitian.RepresentationCount
import Mathlib.CategoryTheory.CofilteredSystem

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

The proof is a compactness argument. By König's lemma
(`nonempty_sections_of_finite_inverse_system`), the finite nonempty sets of reductions modulo
`I ^ N` of approximate solutions have a compatible family of elements; completeness gives a limit
of representatives, which solves the equation modulo every `I ^ N`, hence exactly.
-/

public section

open CategoryTheory Filter Opposite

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

omit [StarRing R] [Fintype m] in
/-- **König's lemma for reductions modulo powers of `I`.** If `R ⧸ I ^ N` is finite for every `N`
and `P N` is a nonempty condition on matrices, weakening as `N` decreases, then there is a sequence
`Y N` with `P N (Y N)` whose terms are congruent modulo `I ^ N` from index `N` on. -/
private theorem exists_seq_sub_mem_pow [Finite m] [Finite n] (I : Ideal R)
    (hfin : ∀ N, Finite (R ⧸ I ^ N))
    (P : ℕ → Matrix m n R → Prop) (hP : ∀ {N N'} X, N ≤ N' → P N' X → P N X)
    (hne : ∀ N, ∃ X, P N X) :
    ∃ Y : ℕ → Matrix m n R, (∀ N, P N (Y N)) ∧
      ∀ {N N'}, N ≤ N' → ∀ i j, Y N i j - Y N' i j ∈ I ^ N := by
  -- The reductions modulo `I ^ N` of matrices satisfying `P N` form a finite inverse system.
  let F : ℕᵒᵖ ⥤ Type _ :=
    { obj N := {x : Matrix m n (R ⧸ I ^ N.unop) //
        ∃ X, P N.unop X ∧ X.map (Ideal.Quotient.mk (I ^ N.unop)) = x}
      map {N N'} f := ↾fun x ↦ ⟨x.val.map (Ideal.Quotient.factor
          (Ideal.pow_le_pow_right (leOfHom f.unop))), by
        obtain ⟨X, hX, hXx⟩ := x.property
        refine ⟨X, hP X (leOfHom f.unop) hX, ?_⟩
        rw [← hXx, map_map]
        rfl⟩ }
  have (N : ℕᵒᵖ) : Nonempty (F.obj N) := by
    obtain ⟨X, hX⟩ := hne N.unop
    exact ⟨⟨_, X, hX, rfl⟩⟩
  have (N : ℕᵒᵖ) : Finite (F.obj N) := by
    have := hfin N.unop
    exact Subtype.finite
  obtain ⟨u, hu⟩ := nonempty_sections_of_finite_inverse_system F
  -- Representatives of a section are congruent modulo `I ^ N` from index `N` on.
  choose Y hY hYu using fun N : ℕ ↦ (u (op N)).property
  refine ⟨Y, hY, fun {N N'} hNN' i j ↦ ?_⟩
  have h1 : (u (op N')).val.map (Ideal.Quotient.factor (Ideal.pow_le_pow_right hNN')) =
      (u (op N)).val := congr_arg Subtype.val (hu (homOfLE hNN').op)
  have h2 := congr_fun₂ h1 i j
  have h3 := congr_fun₂ (hYu N) i j
  have h4 := congr_fun₂ (hYu N') i j
  simp only [map_apply, unop_op] at h2 h3 h4
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, h3, ← h2, ← h4, Ideal.Quotient.factor_mk]

omit [StarRing R] [Fintype m] in
/-- Over an `I`-adically precomplete ring, a sequence of matrices whose terms are congruent modulo
`I ^ N` from index `N` on has a limit, congruent to its `N`-th term modulo `I ^ N`. -/
private theorem exists_forall_sub_mem_pow (I : Ideal R) [IsPrecomplete I R]
    (Y : ℕ → Matrix m n R) (hY : ∀ {N N'}, N ≤ N' → ∀ i j, Y N i j - Y N' i j ∈ I ^ N) :
    ∃ X : Matrix m n R, ∀ N i j, Y N i j - X i j ∈ I ^ N := by
  have hlim (i : m) (j : n) : ∃ L : R, ∀ N, Y N i j - L ∈ I ^ N := by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) inferInstance (f := fun N ↦ Y N i j)
      fun {a b} hab ↦ by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        exact hY hab i j
    refine ⟨L, fun N ↦ ?_⟩
    have := hL N
    rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
  exact ⟨fun i j ↦ (hlim i j).choose, fun N i j ↦ (hlim i j).choose_spec N⟩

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
  obtain ⟨Y, hY, hYc⟩ := exists_seq_sub_mem_pow I hfin
    (fun N (X : Matrix m n R) ↦
      (Xᴴ * G * X).map (Ideal.Quotient.mk (I ^ N)) = B.map (Ideal.Quotient.mk (I ^ N)))
    (fun X hNN' hX ↦ by
      have := congr_arg (map · (Ideal.Quotient.factor (Ideal.pow_le_pow_right hNN'))) hX
      simpa only [map_map, Function.comp_def, Ideal.Quotient.factor_mk] using this) h
  obtain ⟨X, hX⟩ := exists_forall_sub_mem_pow I Y hYc
  refine ⟨X, ?_⟩
  -- The limit solves the equation modulo every `I ^ N`, hence exactly.
  have hmod (N : ℕ) : (Xᴴ * G * X).map (Ideal.Quotient.mk (I ^ N)) =
      B.map (Ideal.Quotient.mk (I ^ N)) := by
    rw [← hY N]
    refine map_mk_conjTranspose_mul_mul_eq (hpow N) G ?_
    ext i j
    rw [map_apply, map_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← neg_mem_iff, neg_sub]
    exact hX N i j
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
