/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Algebra.Algebra.IdempotentCut
public import TauCeti.RingTheory.Idempotents.Radical
import TauCeti.Algebra.Ring.Idempotent.Basic

-- Non-public: `linear_combination` is used only in the proof of `det_cut`.
import Mathlib.Tactic.LinearCombination

/-!
# Cutting general linear groups along idempotents

For an idempotent `e` in a commutative ring `A`, the map `g ↦ e • g + (1 - e) • 1` is a monoid
endomorphism of `Matrix n n A` (`IsIdempotentElem.cut`), hence induces a group endomorphism
`IsIdempotentElem.cutGL` of `GL n A`. Given `c, d : GL n A`, the product
`c * he.cutGL (c⁻¹ * d)` patches `c` and `d` along `e` into the invertible matrix
`e • d + (1 - e) • c` (`IsIdempotentElem.val_mul_cutGL_inv_mul`).

## Main definitions and results

* `IsIdempotentElem.cutGL`: the endomorphism `g ↦ e • g + (1 - e) • 1` of `GL n A`.
* `IsIdempotentElem.val_cutGL`: characterizing formula for the underlying matrix of `he.cutGL g`.
* `IsIdempotentElem.det_cut`, `IsIdempotentElem.val_det_cutGL`: the determinant of the cut of a
  matrix `M` along `e` is `e * det M + (1 - e)`, in particular for `he.cutGL g`.
* `IsIdempotentElem.val_cutGL_mulVec_smul`, `IsIdempotentElem.val_cutGL_mulVec_one_sub_smul`,
  `IsIdempotentElem.val_cutGL_mul_smul`, `IsIdempotentElem.val_cutGL_mul_one_sub_smul`: the cut of
  `g` acts as `g` on `e`-scaled vectors and matrices and as the identity on `(1 - e)`-scaled ones.
* `IsIdempotentElem.continuous_cutGL`: cutting is continuous when addition and multiplication by
  constants are.
* `IsIdempotentElem.val_mul_cutGL_inv_mul`: patching `c` and `d` along `e` gives
  `e • d + (1 - e) • c`.
* `IsIdempotentElem.val_map_mul_cutGL_inv_mul`: the same patch mapped along a ring hom `f` is
  `f e • map f d + (1 - f e) • map f c`.
* `IsIdempotentElem.cutGL_add_of_mul_eq_zero`: for idempotents `e` and `f` with `e * f = 0`, the
  cut along `e + f` is the product of the cuts along `e` and `f`.
* `IsIdempotentElem.cutGL_one`: cutting along `1` is the identity.
* `Matrix.GeneralLinearGroup.map_cutGL`: cutting along `e` commutes with a ring hom `f`, which
  carries it to cutting along `f e`.
* `IsIdempotentElem.cutGL_mul_cutGL_one_sub`: `g` is the product of its cuts along `e` and
  `1 - e`.
* `IsIdempotentElem.cutGL_cutGL`: cutting along `f` and then along `e` is cutting along `e * f`.
* `IsIdempotentElem.star_cutGL`: the conjugate transpose of the cut of `g` along `e` is the cut
  of the conjugate transpose of `g` along `star e`.
* `IsIdempotentElem.smul_add_smul_mul_smul_add_smul`: matrices cut along `e` and `1 - e` multiply
  blockwise.
* `IsIdempotentElem.val_cutGL_mul_cutGL_one_sub`,
  `IsIdempotentElem.val_inv_cutGL_mul_cutGL_one_sub`: the matrix `he.cutGL a * he.one_sub.cutGL b`
  is `e • a + (1 - e) • b`, with inverse `e • a⁻¹ + (1 - e) • b⁻¹`.
* `Matrix.GeneralLinearGroup.map_radicalHom`: entrywise ring homomorphisms preserve the
  unipotent radical attached to an idempotent matrix.
* `Matrix.GeneralLinearGroup.exists_val_eq_mul_add_smul_one_sub_mul`: if `S X = 1`, the matrix that
  is `1` on the image of `X` and a unit `u` on the kernel of `S` is invertible.

## References

* L. Alpöge and L. Sernau, Lean formalization of the generalized Riemann hypothesis for Dirichlet
  `L`-functions (`Lib/General/LinearAlgebra/IntegralLattices.lean`, `New.cutGL`;
  `Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean`,
  `New.Exchange.AgreesOnClosure.closurePart_self`,
  commit `72fead102f663d5c7a407964a13dc0cf9d977207`),
  <https://github.com/lsernau/grh-lean> (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace IsIdempotentElem

variable {A n : Type*} [CommRing A] [Fintype n] [DecidableEq n] {e : A}

/-- For an idempotent `e` of a commutative ring `A`, the endomorphism `g ↦ e • g + (1 - e) • 1`
of `GL n A`, induced by the cut `IsIdempotentElem.cut` of `Matrix n n A` along `e`. -/
def cutGL (he : IsIdempotentElem e) : GL n A →* GL n A :=
  Units.map he.cut

/-- Characterizing formula for the underlying matrix of `he.cutGL g`. -/
@[simp]
theorem val_cutGL (he : IsIdempotentElem e) (g : GL n A) :
    (he.cutGL g).val = e • g.val + (1 - e) • 1 :=
  he.cut_apply g.val

/-- The determinant of the cut of a matrix `M` along `e` is `e * det M + (1 - e)`: it is `det M`
where `e` is `1` and `1` where `e` is `0`. -/
theorem det_cut (he : IsIdempotentElem e) (M : Matrix n n A) :
    (he.cut M).det = e * M.det + (1 - e) := by
  -- Matrices that agree after multiplication by an idempotent have determinants that do.
  have key {c : A} (hc : IsIdempotentElem c) {M N : Matrix n n A} (h : c • M = c • N) :
      c * M.det = c * N.det := by
    cases isEmpty_or_nonempty n
    · simp
    · simpa only [det_smul, hc.pow_eq Fintype.card_ne_zero] using congrArg Matrix.det h
  have h₁ : e * (he.cut M).det = e * M.det :=
    key he (by simp [smul_smul, he.eq, he.mul_one_sub_self])
  have h₂ : (1 - e) * (he.cut M).det = (1 - e) * (1 : Matrix n n A).det :=
    key he.one_sub (by simp [smul_smul, he.one_sub.eq, he.one_sub_mul_self])
  simp only [det_one, mul_one] at h₂
  linear_combination h₁ + h₂

/-- The determinant of the cut of `g` along `e` is `e * det g + (1 - e)`: it is `det g` where `e`
is `1` and `1` where `e` is `0`. -/
theorem val_det_cutGL (he : IsIdempotentElem e) (g : GL n A) :
    (GeneralLinearGroup.det (he.cutGL g)).val = e * (GeneralLinearGroup.det g).val + (1 - e) := by
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply, val_cutGL, ← he.det_cut,
    he.cut_apply]

/-- On vectors of the form `e • v` the cut of `g` along `e` acts as `g`. -/
@[simp↓]
theorem val_cutGL_mulVec_smul (he : IsIdempotentElem e) (g : GL n A) (v : n → A) :
    (he.cutGL g).val *ᵥ (e • v) = g.val *ᵥ (e • v) := by
  simp [add_mulVec, smul_mulVec, mulVec_smul, smul_smul, he.eq, he.mul_one_sub_self]

/-- On vectors of the form `(1 - e) • v` the cut of `g` along `e` acts as the identity. -/
@[simp↓]
theorem val_cutGL_mulVec_one_sub_smul (he : IsIdempotentElem e) (g : GL n A) (v : n → A) :
    (he.cutGL g).val *ᵥ ((1 - e) • v) = (1 - e) • v := by
  simp [add_mulVec, smul_mulVec, mulVec_smul, smul_smul, he.one_sub_mul_self, he.one_sub.eq]

/-- On matrices of the form `e • K` the cut of `g` along `e` acts as `g`. -/
@[simp↓]
theorem val_cutGL_mul_smul {p : Type*} (he : IsIdempotentElem e) (g : GL n A)
    (K : Matrix n p A) :
    (he.cutGL g).val * (e • K) = g.val * (e • K) :=
  Matrix.ext_col fun j ↦ he.val_cutGL_mulVec_smul g (K.col j)

/-- On matrices of the form `(1 - e) • K` the cut of `g` along `e` acts as the identity. -/
@[simp↓]
theorem val_cutGL_mul_one_sub_smul {p : Type*} (he : IsIdempotentElem e) (g : GL n A)
    (K : Matrix n p A) :
    (he.cutGL g).val * ((1 - e) • K) = (1 - e) • K :=
  Matrix.ext_col fun j ↦ he.val_cutGL_mulVec_one_sub_smul g (K.col j)

/-- If addition and multiplication by constants are continuous on `A`, then cutting along an
idempotent is continuous. -/
@[fun_prop]
theorem continuous_cutGL [TopologicalSpace A] [ContinuousAdd A] [ContinuousConstSMul A A]
    (he : IsIdempotentElem e) :
    Continuous (he.cutGL (n := n)) :=
  Units.continuous_map (by simp_rw [funext he.cut_apply]; fun_prop)

/-- Patching two invertible matrices `c` and `d` along an idempotent `e` gives
`e • d + (1 - e) • c`. -/
theorem val_mul_cutGL_inv_mul (he : IsIdempotentElem e) (c d : GL n A) :
    (c * he.cutGL (c⁻¹ * d)).val = e • d.val + (1 - e) • c.val := by
  rw [Units.val_mul, val_cutGL]
  simp [mul_add, -Matrix.coe_units_inv]

/-- Patching `c` and `d` along an idempotent `e`, then mapping along a ring hom `f`, gives
`f e • map f d + (1 - f e) • map f c`. -/
theorem val_map_mul_cutGL_inv_mul {B : Type*} [CommRing B] (f : A →+* B)
    (he : IsIdempotentElem e) (c d : GL n A) :
    (GeneralLinearGroup.map f (c * he.cutGL (c⁻¹ * d))).val =
      f e • (GeneralLinearGroup.map f d).val + (1 - f e) • (GeneralLinearGroup.map f c).val := by
  ext k l
  rw [GeneralLinearGroup.map_apply, he.val_mul_cutGL_inv_mul]
  simp

/-- For idempotents `e` and `f` with `e * f = 0`, the cut of `g` along `e + f` is the product of
its cuts along `e` and `f`. -/
theorem cutGL_add_of_mul_eq_zero (he : IsIdempotentElem e) {f : A} (hf : IsIdempotentElem f)
    (h0 : e * f = 0) (g : GL n A) :
    (he.add hf (by rw [mul_comm f, h0, add_zero])).cutGL g = he.cutGL g * hf.cutGL g := by
  ext : 1
  simp only [Units.val_mul, val_cutGL, add_mul, mul_add, smul_mul_smul_comm, mul_sub, sub_mul, h0,
    mul_one, one_mul]
  module

/-- An invertible matrix is the product of its cuts along the complementary idempotents `e` and
`1 - e`. -/
@[simp]
theorem cutGL_mul_cutGL_one_sub (he : IsIdempotentElem e) (g : GL n A) :
    he.cutGL g * he.one_sub.cutGL g = g := by
  rw [← he.cutGL_add_of_mul_eq_zero he.one_sub he.mul_one_sub_self]
  ext : 1
  simp

/-- Cutting along the idempotent `1` is the identity. -/
@[simp]
theorem cutGL_one (he : IsIdempotentElem (1 : A)) (g : GL n A) : he.cutGL g = g := by
  ext : 1
  simp

/-- Cutting along `f` and then along `e` is cutting along `e * f`. -/
@[simp]
theorem cutGL_cutGL (he : IsIdempotentElem e) {f : A} (hf : IsIdempotentElem f) (g : GL n A) :
    he.cutGL (hf.cutGL g) = (he.mul hf).cutGL g := by
  ext : 1
  simp only [val_cutGL, smul_add, smul_smul]
  module

/-- The conjugate transpose of the cut of `g` along an idempotent `e` is the cut of the conjugate
transpose of `g` along the idempotent `star e`. -/
@[simp]
theorem star_cutGL [StarRing A] (he : IsIdempotentElem e) (g : GL n A) :
    Star.star (he.cutGL g) = he.star.cutGL (Star.star g) := by
  ext : 1
  simp [Matrix.star_eq_conjTranspose]

omit [DecidableEq n] in
/-- Matrices cut along an idempotent `e` and `1 - e` multiply blockwise:
`(e • a + (1 - e) • b) (e • c + (1 - e) • d) = e • a c + (1 - e) • b d`. -/
theorem smul_add_smul_mul_smul_add_smul (he : IsIdempotentElem e) (a b c d : Matrix n n A) :
    (e • a + (1 - e) • b) * (e • c + (1 - e) • d) = e • (a * c) + (1 - e) • (b * d) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    smul_smul, he.eq, he.one_sub.eq, he.mul_one_sub_self, he.one_sub_mul_self, zero_smul,
    add_zero, zero_add]

/-- The matrix equal to `a` along `e` and to `b` along `1 - e`: the matrix underlying
`he.cutGL a * he.one_sub.cutGL b` is `e • a + (1 - e) • b`. -/
theorem val_cutGL_mul_cutGL_one_sub (he : IsIdempotentElem e) (a b : GL n A) :
    ((he.cutGL a * he.one_sub.cutGL b : GL n A) : Matrix n n A) =
      e • (a : Matrix n n A) + (1 - e) • (b : Matrix n n A) := by
  have h := he.smul_add_smul_mul_smul_add_smul (a : Matrix n n A) 1 1 b
  rw [Matrix.mul_one, Matrix.one_mul] at h
  rw [Units.val_mul, val_cutGL, val_cutGL, sub_sub_cancel, add_comm (_ • (b : Matrix n n A)), h]

/-- The matrix underlying the inverse of `he.cutGL a * he.one_sub.cutGL b` is
`e • a⁻¹ + (1 - e) • b⁻¹`. -/
theorem val_inv_cutGL_mul_cutGL_one_sub (he : IsIdempotentElem e) (a b : GL n A) :
    (((he.cutGL a * he.one_sub.cutGL b)⁻¹ : GL n A) : Matrix n n A) =
      e • ((a⁻¹ : GL n A) : Matrix n n A) + (1 - e) • ((b⁻¹ : GL n A) : Matrix n n A) := by
  have h := he.smul_add_smul_mul_smul_add_smul 1 ((b⁻¹ : GL n A) : Matrix n n A)
    ((a⁻¹ : GL n A) : Matrix n n A) 1
  rw [Matrix.mul_one, Matrix.one_mul] at h
  rw [_root_.mul_inv_rev, Units.val_mul, ← map_inv, ← map_inv, val_cutGL, val_cutGL,
    sub_sub_cancel, add_comm ((1 - e) • _), h]

end IsIdempotentElem

namespace Matrix.GeneralLinearGroup

/-- **Dilation along the kernel of a retraction.** If `S X = 1`, then for every unit `u` the matrix
`X S + u (1 - X S)`, which is `1` on the image of `X` and `u` on the kernel of `S`, is invertible.
It fixes `X` under left multiplication and `S` under right multiplication. -/
theorem exists_val_eq_mul_add_smul_one_sub_mul {n m A : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [CommRing A] {X : Matrix n m A} {S : Matrix m n A}
    (hSX : S * X = 1) (u : Aˣ) :
    ∃ d : GL n A, d.val = X * S + (u : A) • (1 - X * S) ∧ d.val * X = X ∧ S * d.val = S := by
  have hXS : IsIdempotentElem (X * S) := by
    rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc S, hSX, Matrix.one_mul]
  have h_mul (a b : A) (hab : a * b = 1) :
      (X * S + a • (1 - X * S)) * (X * S + b • (1 - X * S)) = 1 := by
    simpa [hab] using hXS.smul_add_smul_one_sub_mul_smul_add_smul_one_sub 1 a 1 b
  refine ⟨⟨_, X * S + (↑u⁻¹ : A) • (1 - X * S), h_mul _ _ u.mul_inv, h_mul _ _ u.inv_mul⟩,
    rfl, ?_, ?_⟩
  · simp [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hSX]
  · simp [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, hSX]

/-- **Cutting commutes with ring homomorphisms.** Applying a ring homomorphism `f` entrywise to
the cut of `g` along an idempotent `e` gives the cut of the image of `g` along the idempotent
`f e`. -/
@[simp]
theorem map_cutGL {n A B : Type*} [Fintype n] [DecidableEq n] [CommRing A] [CommRing B]
    (f : A →+* B) {e : A} (he : IsIdempotentElem e) (g : GL n A) :
    map f (he.cutGL g) = (he.map f).cutGL (map f g) := by
  ext i j
  simp [map_apply, Matrix.one_apply, apply_ite f]

/-- **Naturality of `radicalHom` in `GL n`.** Applying a ring homomorphism `f : R → S` entrywise
to `1 + e * y * (1 - e) ∈ GL n R`, for an idempotent matrix `e` with `e.map f = e'`, gives
`1 + e' * y.map f * (1 - e') ∈ GL n S`. -/
theorem map_radicalHom {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (f : R →+* S) {e : Matrix n n R} (he : IsIdempotentElem e)
    {e' : Matrix n n S} (he' : IsIdempotentElem e') (hf : e.map f = e')
    (y : Multiplicative (Matrix n n R)) :
    map f (he.radicalHom y) = he'.radicalHom (Multiplicative.ofAdd (y.toAdd.map f)) :=
  -- `GeneralLinearGroup.map f` is by definition `Units.map` of the entrywise map `f.mapMatrix`.
  he.units_map_radicalHom he' f.mapMatrix hf y

end Matrix.GeneralLinearGroup
