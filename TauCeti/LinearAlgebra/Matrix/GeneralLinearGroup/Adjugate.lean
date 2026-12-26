/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `GL` occurs in the statements below.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- `Matrix.adjugate_eq_det_smul_of_mul_eq_one` and `Matrix.adjugate_mul_self_eq_one_iff_det_eq_one`.
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
-- `Matrix.GeneralLinearGroup.inverseTranspose` occurs in
-- `Matrix.GeneralLinearGroup.adjugateTranspose_eq_scalar_mul_inverseTranspose`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# The adjugate of an invertible matrix

The adjugate of an invertible matrix is invertible, so `Matrix.adjugate` restricts to a map
`GL n R → GL n R`. Its inverse is exhibited directly, without dividing by the determinant:
`adjugate` is anti-multiplicative and sends `1` to `1`, so `adjugate g⁻¹` inverts `adjugate g`
on the nose. That keeps the construction over an arbitrary commutative ring — no field, no
`det ≠ 0` side condition, and nothing to discharge at a call site.

Over a group of determinant-one matrices it is the inverse, and in size two it is an
involution. Those are the two ingredients a Hecke-pair anti-involution needs from the adjugate;
the anti-involution itself also requires stability of the group and the monoid under the map,
which is proved where those objects live, not here.

The adjugate and the transpose both reverse products, so their composite `g ↦ adj(g)ᵀ` preserves
them: it is a group endomorphism of `GL n R` (`Matrix.GeneralLinearGroup.adjugateTranspose`),
sending `g` to `det(g) (g⁻¹)ᵀ`, and in size two `!![a, b; c, d]` to `!![d, -c; -b, a]`. In size two
it is an involution, hence an automorphism. Precomposition with it is the adjugate right action of
`GL₂(ℤ/Nℤ)` on full level-`N` structures on elliptic curves: the column frame `F = (P, Q)ᵀ` of a
homomorphism `φ : (ℤ/Nℤ)² → E` with `φ (1, 0) = P` and `φ (0, 1) = Q` goes to
`φ ∘ adj(g)ᵀ`, the frame `adj(g) F = (dP - bQ, -cP + aQ)ᵀ`.

## Main definitions

* `Matrix.GeneralLinearGroup.adjugate`: the adjugate as a map `GL n R → GL n R`, written
  `g.adjugate`.
* `Matrix.GeneralLinearGroup.adjugateTranspose`: the group endomorphism `g ↦ adj(g)ᵀ` of `GL n R`.

## Main results

* `Matrix.GeneralLinearGroup.adjugate_one`, `Matrix.GeneralLinearGroup.adjugate_mul_distrib`:
  `adj(1) = 1` and `adj(gh) = adj(h) adj(g)`.
* `Matrix.GeneralLinearGroup.adjugate_eq_inv_iff`: `adj(g) = g⁻¹` exactly when `g` has
  determinant one.
* `Matrix.SpecialLinearGroup.adjugate_mapGL`: on a special-linear image,
  `adj(mapGL σ) = mapGL σ⁻¹`.
* `Matrix.GeneralLinearGroup.adjugate_adjugate`: in size two, `adj` is an involution.
* `Matrix.GeneralLinearGroup.det_smul_coe_inv_eq_adjugate_map`: for `g` the image of a matrix
  `G` under a ring map `f`, `det g • g⁻¹` is the image of `adj G` under `f`.
* `Matrix.GeneralLinearGroup.adjugate_eq_scalar_mul_inv`: `adj(g) = (det g · I) * g⁻¹`.
* `Matrix.GeneralLinearGroup.coe_adjugateTranspose`: the matrix of `adjugateTranspose g` is
  `adj(g)ᵀ`.
* `Matrix.GeneralLinearGroup.adjugateTranspose_eq_scalar_mul_inverseTranspose`:
  `adj(g)ᵀ = (det g · I) * (g⁻¹)ᵀ`, with `Matrix.GeneralLinearGroup.inverseTranspose`.
* `Matrix.GeneralLinearGroup.adjugateTranspose_adjugateTranspose`: in size two the adjugate
  transpose is an involution.
* `Matrix.GeneralLinearGroup.mapGL_S_mul_adjugateTranspose`: in size two the adjugate transpose
  is conjugation by `S = !![0, -1; 1, 0]`, `S adj(g)ᵀ = g S`.
* `Matrix.GeneralLinearGroup.map_adjugateTranspose`: the adjugate transpose commutes with change of
  coefficients along a ring homomorphism.

## References

* Adapted from the AINTLIB `LeanModularForms` project (Chris Birkbeck), Apache-2.0,
  [`HeckeRIngs/GL2/HeckeActionGeneral.lean`](https://github.com/CBirkbeck/AINTLIB) at commit
  `2baa76f742bdb4fb8ee323fabba41203bd390e08`, declarations `GL_adjugate`, `GL_adjugate_val`,
  `GL_adjugate_mul`, `GL_adjugate_involutive` and `GL_adjugate_eq_inv_of_det_one`. The source
  is stated for `GL (Fin 2) ℚ` and builds the element with a `det ≠ 0` obligation; here the
  inverse is exhibited directly, which removes that obligation and generalises the statements
  to `GL n R` over a commutative ring.
-/

public section

namespace Matrix

namespace GeneralLinearGroup

variable {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]

/-- **The adjugate of an invertible matrix**, again invertible.

The inverse is `adjugate g⁻¹` rather than anything built from the determinant: `adjugate` is
anti-multiplicative, so the two adjugates multiply to `adjugate (g⁻¹ g) = adjugate 1 = 1`. -/
protected def adjugate (g : GL n R) : GL n R where
  val := adjugate (g : Matrix n n R)
  inv := adjugate ((g⁻¹ : GL n R) : Matrix n n R)
  val_inv := by rw [← adjugate_mul_distrib, Units.inv_mul, adjugate_one]
  inv_val := by rw [← adjugate_mul_distrib, Units.mul_inv, adjugate_one]

@[simp] lemma coe_adjugate (g : GL n R) :
    (g.adjugate : Matrix n n R) = adjugate (g : Matrix n n R) := by rfl

/-- **The adjugate fixes the identity.** -/
@[simp] protected lemma adjugate_one : (1 : GL n R).adjugate = 1 := by
  ext
  simp

/-- **The adjugate is anti-multiplicative**, inherited entrywise from `Matrix.adjugate`. -/
@[simp] protected lemma adjugate_mul_distrib (g h : GL n R) :
    (g * h).adjugate = h.adjugate * g.adjugate := by
  ext
  simp [adjugate_mul_distrib]

/-- **The adjugate is the inverse exactly on determinant one.** This is what makes it restrict
to a group of determinant-one matrices, where it is then an anti-automorphism. -/
@[simp] lemma adjugate_eq_inv_iff {g : GL n R} :
    g.adjugate = g⁻¹ ↔ (g : Matrix n n R).det = 1 := by
  rw [eq_inv_iff_mul_eq_one, Units.ext_iff, Units.val_mul, coe_adjugate, Units.val_one,
    adjugate_mul_self_eq_one_iff_det_eq_one]

/-- **In size two the adjugate is an involution.** `adjugate` squares to
`det ^ (card n - 2) • id`, and the size-two hypothesis makes that exponent vanish. -/
protected lemma adjugate_adjugate (h2 : Fintype.card n = 2) (g : GL n R) :
    g.adjugate.adjugate = g := by
  ext
  simp [adjugate_adjugate _ (by omega : Fintype.card n ≠ 1), h2]

/-- **Clearing the denominators of an inverse.** If `g` is the image of a matrix `G` under a
ring map `f`, then `det g • g⁻¹` is the image of `adj G` under `f`; for `f = Int.castRingHom R`
this exhibits `det g • g⁻¹` as an integer matrix. This is
`Matrix.adjugate_eq_det_smul_of_mul_eq_one` transported along `f`. -/
theorem det_smul_coe_inv_eq_adjugate_map {S : Type*} [CommRing S] (f : S →+* R) {g : GL n R}
    {G : Matrix n n S} (hG : (g : Matrix n n R) = G.map f) :
    (g : Matrix n n R).det • ((g⁻¹ : GL n R) : Matrix n n R) = G.adjugate.map f := by
  rw [← adjugate_eq_det_smul_of_mul_eq_one (Units.mul_inv g), hG]
  exact (RingHom.map_adjugate f G).symm

/-- **The adjugate of an invertible matrix is its inverse rescaled by the determinant**:
`adj g = (det g · I) * g⁻¹`, in `GL n R`. Writing it as a product with a scalar matrix is what
lets a multiplicative action be *split* along the adjugate — the weight-`k` slash is, in
`TauCeti/NumberTheory/ModularForms/SlashAdjugate.lean`.

In size two, and only there, the adjugate is an involution
(`Matrix.GeneralLinearGroup.adjugate_adjugate`); it is that specialisation that the modular
literature calls the main involution and writes `α^ι`.

Adapted from AINTLIB (github.com/CBirkbeck/AINTLIB @ `6d87d596a537`, Apache-2.0),
`projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory.lean`, whose
`peterssonAdj` is `Matrix.GeneralLinearGroup.adjugate` at `GL (Fin 2) ℝ` and records the same
identity in its docstring ("`α† = det(α) · α⁻¹ = adjugate(α)`"). -/
theorem adjugate_eq_scalar_mul_inv (g : GL n R) :
    g.adjugate = scalar n (GeneralLinearGroup.det g) * g⁻¹ :=
  Units.ext <| by
    simp [adjugate_eq_det_smul_of_mul_eq_one (Units.mul_inv g), Matrix.smul_eq_diagonal_mul,
      Matrix.scalar_apply]

/-- **The adjugate transpose** `g ↦ adj(g)ᵀ`, a group endomorphism of `GL n R`: the adjugate of `g`
(`Matrix.GeneralLinearGroup.adjugate`), sent through Mathlib's transpose equivalence
`Matrix.GeneralLinearGroup.transposeMulEquiv` to the opposite group and read back with `unop`. The
adjugate and the transpose both reverse products, so their composite preserves them:
`adj(g h)ᵀ = (adj(h) adj(g))ᵀ = adj(g)ᵀ adj(h)ᵀ`. As `adj(g) = det(g) g⁻¹`
(`Matrix.GeneralLinearGroup.adjugate_eq_scalar_mul_inv`), it sends `g` to `det(g) (g⁻¹)ᵀ`; in size
two it sends `!![a, b; c, d]` to `!![d, -c; -b, a]`. -/
def adjugateTranspose : GL n R →* GL n R where
  toFun g := (transposeMulEquiv n g.adjugate).unop
  map_one' := by simp
  map_mul' g h := by simp

/-- The matrix of `adjugateTranspose g` is the transpose of the adjugate of `g`. -/
@[simp]
theorem coe_adjugateTranspose (g : GL n R) :
    (adjugateTranspose g : Matrix n n R) = (adjugate (g : Matrix n n R))ᵀ := by
  simp [adjugateTranspose]

/-- **The adjugate transpose is the inverse transpose rescaled by the determinant**:
`adj(g)ᵀ = (det g · I) * (g⁻¹)ᵀ`, in `GL n R`; the transpose of
`Matrix.GeneralLinearGroup.adjugate_eq_scalar_mul_inv`. -/
theorem adjugateTranspose_eq_scalar_mul_inverseTranspose (g : GL n R) :
    adjugateTranspose g = scalar n (GeneralLinearGroup.det g) * inverseTranspose g := by
  ext : 1
  simpa [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul] using
    congrArg (fun h : GL n R ↦ (h : Matrix n n R)ᵀ) (adjugate_eq_scalar_mul_inv g)

/-- **In size two the adjugate transpose is an involution**: the adjugate commutes with the
transpose, and in size two it is an involution (`Matrix.GeneralLinearGroup.adjugate_adjugate`). -/
@[simp]
theorem adjugateTranspose_adjugateTranspose (h2 : Fintype.card n = 2) (g : GL n R) :
    adjugateTranspose (adjugateTranspose g) = g := by
  ext : 1
  simpa [← adjugate_transpose] using congrArg Units.val (g.adjugate_adjugate h2)

/-- The adjugate transpose commutes with change of coefficients along a ring homomorphism `f`. -/
@[simp]
theorem map_adjugateTranspose {S : Type*} [CommRing S] (f : R →+* S) (g : GL n R) :
    map f (adjugateTranspose g) = adjugateTranspose (map f g) := by
  ext : 1
  simpa [transpose_map] using RingHom.map_adjugate f (g : Matrix n n R)

/-- **In size two the adjugate transpose is conjugation by `S`**: for the image
`S = !![0, -1; 1, 0]` of `ModularGroup.S`, `S adj(g)ᵀ = g S`. Both sides are `!![b, -a; d, -c]` for
`g = !![a, b; c, d]`. -/
theorem mapGL_S_mul_adjugateTranspose (g : GL (Fin 2) R) :
    SpecialLinearGroup.mapGL R ModularGroup.S * adjugateTranspose g =
      g * SpecialLinearGroup.mapGL R ModularGroup.S := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SpecialLinearGroup.mapGL_coe_matrix, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

end GeneralLinearGroup

namespace SpecialLinearGroup

variable {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]

/-- **Adjugate is inversion on a special-linear image.** An element of `SL n R` has determinant
one in every `R`-algebra `S`, so the adjugate is inversion on its image, and `mapGL S` is a
monoid map. This is `Matrix.GeneralLinearGroup.adjugate_eq_inv_iff` in the form its consumers
meet: the determinant hypothesis is discharged once here rather than at each call site. -/
lemma adjugate_mapGL {S : Type*} [CommRing S] [Algebra R S] (σ : SpecialLinearGroup n R) :
    (mapGL S σ).adjugate = mapGL S σ⁻¹ := by
  rw [GeneralLinearGroup.adjugate_eq_inv_iff.mpr (congrArg Units.val (det_mapGL (S := S) σ)),
    map_inv]

end SpecialLinearGroup

end Matrix
