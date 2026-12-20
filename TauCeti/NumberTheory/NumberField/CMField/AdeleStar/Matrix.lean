/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
public import TauCeti.Topology.Instances.Matrix.Transpose
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.BlockTriangular
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Matrices over the adeles of a CM field

The star structure on the finite adeles of a CM field `E` is complex conjugation
`NumberField.IsCMField.finiteAdeleConj` (`NumberField.IsCMField.coe_finiteAdeleConj`). So the
conjugate transpose `star M` of a square matrix over `𝔸_f` is the transpose of the entrywise
conjugate `M.map (finiteAdeleConj E)`, the twisted transpose that congruence lemmas for a ring
endomorphism `σ` (such as `Matrix.transpose_map_mul_mul_mul`) are stated with.

Writing an adelic matrix by its archimedean and finite components `M = (M_∞, M_f)`, the matrix `M`
is **orthonormal and integral** (`TauCeti.IsOrthoIntegral`) if `M_∞ᴴ M_∞ = 1` and every entry of
`M_f` lies in the integral finite adeles `Ô`. Since conjugation acts on `E_∞` place by place, the
first condition is equivalent to the complex column Gram equation `M_wᴴ M_w = 1` at every infinite
place `w` (`TauCeti.isOrthoIntegral_iff_forall_infinitePlace`).

The property is stable under products (`TauCeti.IsOrthoIntegral.mul`), block sums
(`TauCeti.IsOrthoIntegral.fromBlocks`), reindexing the rows along a bijection and choosing distinct
columns (`TauCeti.IsOrthoIntegral.submatrix`), and holds for the identity
(`TauCeti.IsOrthoIntegral.one`).

A left invertible frame over `E_∞` is made orthonormal by a change of basis that is block upper
triangular for any ranking of its columns by a preorder
(`TauCeti.exists_blockTriangular_infiniteAdeleRing_conjTranspose_mul_self_eq_one`): this is
block triangular Gram–Schmidt
(`Matrix.exists_blockTriangular_conjTranspose_mul_self_eq_one_of_injective`) at each infinite
place, glued through `TauCeti.infiniteAdeleHomeomorphPi`.

For an integral unit `c` of `𝔸_f` with `star c * c = -1`, the scaled conjugate transpose
`z ↦ c zᴴ` (`Units.mulStarSwapEquiv`) keeps the integral vectors
(`TauCeti.mulStarSwapEquiv_mem_piIntegralAdeles_iff`).

## Main results

* `Matrix.conjTranspose_eq_transpose_map_finiteAdeleConj`: `Mᴴ = (M.map (finiteAdeleConj E))ᵀ`
  for a rectangular `M`.
* `Matrix.conjTranspose_apply_mem_integralAdeles`: `Mᴴ` is integral when `M` is.
* `Matrix.star_eq_transpose_map_finiteAdeleConj`: `star M = (M.map (finiteAdeleConj E))ᵀ`.
* `Matrix.conjTranspose_mul_self_eq_one_iff_forall_infinitePlace`: `Mᴴ * M = 1` over `E_∞` iff
  `M_wᴴ * M_w = 1` in `ℂ` at every infinite place `w`.
* `TauCeti.IsOrthoIntegral`: adelic matrices orthonormal at the infinite places and integral at the
  finite places, with `TauCeti.isOrthoIntegral_iff_forall_infinitePlace` and closure lemmas
  `one`, `mul`, `fromBlocks`, `submatrix`.
* `TauCeti.exists_blockTriangular_infiniteAdeleRing_conjTranspose_mul_self_eq_one`: block
  triangular orthonormalization of a left invertible frame over `E_∞`.
* `TauCeti.mulStarSwapEquiv_mem_piIntegralAdeles_iff`: the scaled conjugate transpose `z ↦ c zᴴ`
  keeps the integral vectors.

## Attribution

`TauCeti.IsOrthoIntegral` and its closure properties follow `New.Exchange.IsOrthoIntegral` and the
lemmas in its namespace in `src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where the
infinite places are evaluated one at a time; the formalization here is independent of that code.

`TauCeti.mulStarSwapEquiv_mem_piIntegralAdeles_iff` is the field `finEquiv_mem` of
`New.flipCoords` in `src/Lib/Weil/DualPair/Flip.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace Matrix

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*}

/-- The conjugate transpose of a rectangular matrix over the finite adeles of a CM field is the
transpose of its entrywise complex conjugate `finiteAdeleConj`. -/
theorem conjTranspose_eq_transpose_map_finiteAdeleConj {m : Type*} (M : Matrix m n 𝔸ᶠ[E]) :
    Mᴴ = (M.map (finiteAdeleConj E))ᵀ := by
  ext i j
  simp [finiteAdeleConj_apply]

/-- The conjugate transpose of a matrix over the finite adeles of a CM field with entries in the
integral finite adeles `Ô` has entries in `Ô`. -/
theorem conjTranspose_apply_mem_integralAdeles {m : Type*} {M : Matrix m n 𝔸ᶠ[E]}
    (hM : ∀ i j, M i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) (i : n) (j : m) :
    Mᴴ i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  rw [conjTranspose_apply]
  exact star_mem_integralAdeles_iff.2 (hM j i)

/-- The conjugate transpose over the finite adeles of a CM field is the transpose of the entrywise
complex conjugate `finiteAdeleConj`. -/
theorem star_eq_transpose_map_finiteAdeleConj (M : Matrix n n 𝔸ᶠ[E]) :
    star M = (M.map (finiteAdeleConj E : 𝔸ᶠ[E] →+* 𝔸ᶠ[E]))ᵀ := by
  simp [star_eq_conjTranspose, conjTranspose_eq_transpose_map_finiteAdeleConj]

/-- **Placewise column Gram equation over the infinite adeles**: for any rectangular matrix `M`
over the infinite adeles of an algebraic CM field, `Mᴴ * M = 1` if and only if at every infinite
place `w` its complex image `M_w` satisfies `M_wᴴ * M_w = 1`. -/
theorem conjTranspose_mul_self_eq_one_iff_forall_infinitePlace
    {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]
    {m n : Type*} [Fintype m] [DecidableEq n]
    (M : Matrix m n (InfiniteAdeleRing E)) :
    Mᴴ * M = 1 ↔
      ∀ w : InfinitePlace E,
        let Mw : Matrix m n ℂ :=
          M.map fun a ↦ InfinitePlace.Completion.extensionEmbedding w (a w)
        Mwᴴ * Mw = 1 := by
  have hmap (w : InfinitePlace E) :
      (Mᴴ * M).map (TauCeti.infiniteAdeleToComplex E w) =
        (M.map fun a ↦ InfinitePlace.Completion.extensionEmbedding w (a w))ᴴ *
          M.map fun a ↦ InfinitePlace.Completion.extensionEmbedding w (a w) := by
    have hM : M.map (TauCeti.infiniteAdeleToComplex E w) =
        M.map fun a ↦ InfinitePlace.Completion.extensionEmbedding w (a w) := by
      ext i j
      rw [map_apply, map_apply, TauCeti.infiniteAdeleToComplex_apply]
    rw [Matrix.map_mul, Matrix.conjTranspose_map _ (TauCeti.infiniteAdeleToComplex_star w), hM]
  constructor
  · intro h w
    dsimp only
    rw [← hmap w, h, Matrix.map_one _ (map_zero _) (map_one _)]
  · intro hinf
    refine Matrix.ext_map_infiniteAdeleToComplex fun w ↦ ?_
    rw [hmap w, hinf w, Matrix.map_one _ (map_zero _) (map_one _)]

end Matrix

namespace TauCeti

/-- The scaled conjugate transpose `z ↦ c zᴴ` keeps the integral vectors, for an integral unit `c`
of the finite adeles of a CM field with `star c * c = -1`. It is not a `simp` lemma, since `simp`
first unfolds the membership in `piIntegralAdeles` coordinatewise. -/
theorem mulStarSwapEquiv_mem_piIntegralAdeles_iff {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {m n : Type*} {c : (𝔸ᶠ[E])ˣ} (hc : star (c : 𝔸ᶠ[E]) * c = -1)
    (hcO : (c : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) (x : m × n → 𝔸ᶠ[E]) :
    c.mulStarSwapEquiv x ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E (n × m) ↔
      x ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E (m × n) := by
  have hinv : star (↑c⁻¹ : 𝔸ᶠ[E]) = -c := by
    rw [Units.inv_eq_of_mul_eq_one_left (by rw [neg_mul, hc, neg_neg] : -star (c : 𝔸ᶠ[E]) * c = 1),
      star_neg, star_star]
  simp only [FiniteAdeleRing.mem_piIntegralAdeles, Units.mulStarSwapEquiv_apply]
  refine ⟨fun h q ↦ ?_, fun h p ↦ mul_mem hcO (star_mem_integralAdeles_iff.2 (h _))⟩
  rw [← congrFun (c.mulStarSwapEquiv.symm_apply_apply x) q, Units.mulStarSwapEquiv_symm_apply,
    hinv, Units.mulStarSwapEquiv_apply]
  exact mul_mem (neg_mem hcO) (star_mem_integralAdeles_iff.2 (h q.swap))

section Orthonormalization

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]
  {ι p α : Type*} [Fintype ι] [Fintype p] [DecidableEq p] [Preorder α]

/-- **Block triangular orthonormalization over `E_∞`.** A left invertible frame
`X : Matrix ι p E_∞` becomes orthonormal, `(X b)ᴴ (X b) = 1`, after right multiplication by some
`b ∈ GL_p(E_∞)` block upper triangular for a ranking `wt` of its columns by a preorder. -/
theorem exists_blockTriangular_infiniteAdeleRing_conjTranspose_mul_self_eq_one
    (wt : p → α) {X : Matrix ι p (InfiniteAdeleRing E)} {L : Matrix p ι (InfiniteAdeleRing E)}
    (hL : L * X = 1) :
    ∃ b : GL p (InfiniteAdeleRing E), (b : Matrix p p (InfiniteAdeleRing E)).BlockTriangular wt ∧
      (X * (b : Matrix p p (InfiniteAdeleRing E)))ᴴ * (X * (b : Matrix p p (InfiniteAdeleRing E))) =
        1 := by
  -- At each infinite place the frame is left invertible, so Gram–Schmidt applies there.
  have hinj (w : InfinitePlace E) :
      Function.Injective (X.map (infiniteAdeleToComplex E w)).mulVec :=
    mulVec_injective_of_mul_eq_one (L := L.map (infiniteAdeleToComplex E w)) <| by
      rw [← Matrix.map_mul, hL, Matrix.map_one _ (map_zero _) (map_one _)]
  choose b hb hbX using fun w ↦
    exists_blockTriangular_conjTranspose_mul_self_eq_one_of_injective wt (hinj w)
  -- Glue the changes of basis over the infinite places.
  let B : Matrix p p (InfiniteAdeleRing E) :=
    of fun i j ↦ (infiniteAdeleHomeomorphPi E).symm fun w ↦ (b w : Matrix p p ℂ) i j
  have hB (w : InfinitePlace E) : B.map (infiniteAdeleToComplex E w) = b w :=
    map_infiniteAdeleToComplex_of_infiniteAdeleHomeomorphPi_symm _ w
  have horth : (X * B)ᴴ * (X * B) = 1 := ext_map_infiniteAdeleToComplex fun w ↦ by
    rw [Matrix.map_mul, conjTranspose_map _ (infiniteAdeleToComplex_star w), Matrix.map_mul, hB,
      hbX w, Matrix.map_one _ (map_zero _) (map_one _)]
  have htri : B.BlockTriangular wt := fun i j hij ↦ by
    simp only [B, of_apply, (infiniteAdeleHomeomorphPi E).symm_apply_eq]
    ext w
    simp [hb w hij]
  -- `(X B)ᴴ X` is a left inverse of the square matrix `B`, hence also a right inverse.
  have hinv : B * ((X * B)ᴴ * X) = 1 :=
    mul_eq_one_comm.mp (by rw [Matrix.mul_assoc, horth])
  exact ⟨Units.mkOfMulEqOne B _ hinv, htri, horth⟩

end Orthonormalization

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {l m n o : Type*} [Fintype m] [DecidableEq n] [DecidableEq o]

/-- An adelic matrix `M = (M_∞, M_f)` is **orthonormal and integral** if `M_∞ᴴ M_∞ = 1`, that is
its columns are orthonormal for the standard positive definite hermitian form at every infinite
place, and every entry of `M_f` lies in the integral finite adeles `Ô`. -/
structure IsOrthoIntegral (M : Matrix m n (InfiniteAdeleRing E) × Matrix m n 𝔸ᶠ[E]) : Prop where
  /-- At the infinite places the columns are orthonormal: `M_∞ᴴ M_∞ = 1`. -/
  conjTranspose_mul_self : M.1ᴴ * M.1 = 1
  /-- At the finite places the entries are integral. -/
  mem_integralAdeles (i : m) (j : n) : M.2 i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E

/-- An adelic matrix `M = (M_∞, M_f)` is orthonormal and integral if and only if at every infinite
place `w` the complex matrix `M_w` has orthonormal columns (`M_wᴴ M_w = 1`) and every entry of
`M_f` lies in the integral finite adeles `Ô`. -/
theorem isOrthoIntegral_iff_forall_infinitePlace
    (M : Matrix m n (InfiniteAdeleRing E) × Matrix m n 𝔸ᶠ[E]) :
    IsOrthoIntegral M ↔
      (∀ w : InfinitePlace E,
        let Mw : Matrix m n ℂ :=
          M.1.map fun a ↦ InfinitePlace.Completion.extensionEmbedding w (a w)
        Mwᴴ * Mw = 1) ∧
      ∀ i j, M.2 i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  rw [← conjTranspose_mul_self_eq_one_iff_forall_infinitePlace]
  exact ⟨fun h ↦ ⟨h.conjTranspose_mul_self, h.mem_integralAdeles⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsOrthoIntegral

/-- The identity adelic matrix is orthonormal and integral. -/
theorem one [Fintype n] :
    IsOrthoIntegral ((1, 1) : Matrix n n (InfiniteAdeleRing E) × Matrix n n 𝔸ᶠ[E]) where
  conjTranspose_mul_self := by rw [conjTranspose_one, Matrix.one_mul]
  mem_integralAdeles i j :=
    one_mem (FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubring.matrix i j

/-- **Products**: the product of two orthonormal and integral adelic matrices is orthonormal and
integral. -/
theorem mul [Fintype n] {M : Matrix m n (InfiniteAdeleRing E) × Matrix m n 𝔸ᶠ[E]}
    {N : Matrix n o (InfiniteAdeleRing E) × Matrix n o 𝔸ᶠ[E]} (hM : IsOrthoIntegral M)
    (hN : IsOrthoIntegral N) : IsOrthoIntegral (M.1 * N.1, M.2 * N.2) where
  conjTranspose_mul_self := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M.1ᴴ, hM.conjTranspose_mul_self,
      Matrix.one_mul, hN.conjTranspose_mul_self]
  mem_integralAdeles i j := by
    dsimp only
    rw [Matrix.mul_apply]
    exact sum_mem fun k _ ↦ mul_mem (hM.mem_integralAdeles i k) (hN.mem_integralAdeles k j)

/-- **Block sums**: the block-diagonal sum of two orthonormal and integral adelic matrices is
orthonormal and integral. -/
theorem fromBlocks {l' o' : Type*} [Fintype l'] [DecidableEq o']
    {M : Matrix m n (InfiniteAdeleRing E) × Matrix m n 𝔸ᶠ[E]}
    {N : Matrix l' o' (InfiniteAdeleRing E) × Matrix l' o' 𝔸ᶠ[E]} (hM : IsOrthoIntegral M)
    (hN : IsOrthoIntegral N) :
    IsOrthoIntegral (Matrix.fromBlocks M.1 0 0 N.1, Matrix.fromBlocks M.2 0 0 N.2) where
  conjTranspose_mul_self := by
    classical
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, hM.conjTranspose_mul_self,
      hN.conjTranspose_mul_self]
    simp
  mem_integralAdeles
    | .inl i, .inl j => hM.mem_integralAdeles i j
    | .inl _, .inr _ => zero_mem _
    | .inr _, .inl _ => zero_mem _
    | .inr i, .inr j => hN.mem_integralAdeles i j

/-- **Reindexing and choosing columns**: reindexing the rows of an orthonormal and integral adelic
matrix along a bijection and choosing distinct columns gives an orthonormal and integral adelic
matrix. -/
theorem submatrix [Fintype l]
    {M : Matrix m n (InfiniteAdeleRing E) × Matrix m n 𝔸ᶠ[E]} (hM : IsOrthoIntegral M)
    (e : l ≃ m) {f : o → n} (hf : Function.Injective f) :
    IsOrthoIntegral (M.1.submatrix e f, M.2.submatrix e f) where
  conjTranspose_mul_self := by
    dsimp only
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ f e f e.bijective, hM.conjTranspose_mul_self,
      submatrix_one f hf]
  mem_integralAdeles i j := hM.mem_integralAdeles (e i) (f j)

end IsOrthoIntegral

end TauCeti
