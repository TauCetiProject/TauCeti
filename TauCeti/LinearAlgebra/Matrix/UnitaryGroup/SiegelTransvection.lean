/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.FormAdjoint
public import TauCeti.LinearAlgebra.Matrix.SiegelTransvection
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import Mathlib.Algebra.Ring.Invertible
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.AddChar.Star
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian

/-!
# Siegel (Eichler) transformations in the unitary group of a hermitian form

Let `R` be a commutative ring with an involution `star`, `J` a hermitian matrix over `R`, and
`h(v, w) = star v ⬝ᵥ J *ᵥ w` its sesquilinear form. For an isotropic vector `x`, a vector `w`
with `h(x, w) = 0` and a scalar `c` with `c + star c + h(w, w) = 0`, the Siegel transformation
(or Eichler transformation)

```text
S(x, w, c) : v ↦ v + h(x, v) (w + c x) - h(w, v) x
```

of `Matrix.siegelTransvection` (for the involution `starRingEnd R` and the sign `1`) preserves
`h` (`Matrix.star_siegelTransvection_mul_mul_self`), so it is an element of the unitary group
`Matrix.unitaryGroupOf J`, with inverse `S(x, -w, star c)`
(`Matrix.unitaryGroupOf.siegelTransvection`). For this unitarity construction, nothing is assumed
of `R` beyond commutativity, and `J` need not be invertible; this is the generality in which these
transformations, with integral data, serve for Witt's theorem over rings such as the integral
finite adeles of a CM field.

With `w = -u` and `c = -ς`, `S(x, w, c)` is the Eichler map
`v ↦ v + h(u, v) x - h(x, v) (u + ς x)`, and the condition on `c` becomes `ς + star ς = h(u, u)`.
When `2` is invertible in `R`, `ς = h(u, u) / 2` is admissible
(`Matrix.IsHermitian.neg_half_norm_add_star_add_norm`). Under the additional hypotheses that `2`
is invertible, `det J` is a unit, `J'` is Hermitian, `j` is skew-adjoint (`star j = -j`), and
`ψ : AddChar R M` is `star`-invariant, `ψ` evaluates
`⅟2 * j * tr (formAdjoint J J' y * (y * S(v, -x, -⅟2 * ⟨x, J x⟩)))` to
`ψ (j * ⟨x, yᴴ J' y v⟩)` (`Matrix.map_invOf_two_mul_trace_formAdjoint_mul_siegelTransvection`).

## Main definitions

* `Matrix.unitaryGroupOf.siegelTransvection`: for hermitian `J`, isotropic `x`, `h(x, w) = 0` and
  `c + star c + h(w, w) = 0`, the Siegel transformation `S(x, w, c)` as an element of
  `unitaryGroupOf J`.

## Main results

* `Matrix.star_siegelTransvection_mul_mul_self`: `star S J S = J` under the same hypotheses.
* `Matrix.map_invOf_two_mul_trace_formAdjoint_mul_siegelTransvection`: for invertible `2`,
  Hermitian `J` with unit `det J`, Hermitian `J'`, skew-adjoint `j`, and `star`-invariant `ψ`,
  evaluates `ψ (⅟2 * j * tr (y† * (y * S(v, -x, -⅟2 * ⟨x, J x⟩))))` as
  `ψ (j * ⟨x, yᴴ J' y v⟩)`.

## Attribution

Placing the Eichler map in the unitary group of `J` follows `New.exists_unitary_eq_eichlerMap`
from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
file `src/Lib/Adelic/Witt/WittTheorem.lean`.

## References

* M. Eichler, *Quadratische Formen und orthogonale Gruppen*, Grundlehren der mathematischen
  Wissenschaften 63, Springer (1952).
* A. J. Hahn and O. T. O'Meara, *The Classical Groups and K-Theory*, Grundlehren der
  mathematischen Wissenschaften 291, Springer (1989).
-/

public section

namespace Matrix

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]
  {J : Matrix n n R} {x w : n → R} {c : R}

/-- **Admissible Siegel transformations preserve a hermitian form.** For hermitian `J`, an
isotropic `x` with `h(x, w) = 0` and `c + star c + h(w, w) = 0`, the Siegel transformation
`S(x, w, c)` for the involution `star` satisfies `star S J S = J`. -/
theorem star_siegelTransvection_mul_mul_self (hJ : J.IsHermitian) (hx : star x ⬝ᵥ J *ᵥ x = 0)
    (hxw : star x ⬝ᵥ J *ᵥ w = 0) (hc : c + star c + star w ⬝ᵥ J *ᵥ w = 0) :
    star (J.siegelTransvection (starRingEnd R) 1 x w c) * J *
      J.siegelTransvection (starRingEnd R) 1 x w c = J := by
  have hstar (M : Matrix n n R) : star M = (M.map (starRingEnd R))ᵀ := by
    ext; simp [starRingEnd_apply]
  have hQ : (J.map (starRingEnd R))ᵀ = (1 : R) • J := by rw [one_smul, ← hstar, hJ.star_eq]
  rw [hstar]
  exact transpose_map_siegelTransvection_mul_mul_self star_involutive hQ hx hxw
    (by rwa [one_mul, one_mul])

omit [DecidableEq n] in
/-- For a Hermitian form with invertible `2`, minus half the norm is an admissible
scalar parameter for a Siegel transformation. -/
theorem IsHermitian.neg_half_norm_add_star_add_norm [Invertible (2 : R)]
    (hJ : J.IsHermitian) (w : n → R) :
    -(⅟2 * (star w ⬝ᵥ J *ᵥ w)) + star (-(⅟2 * (star w ⬝ᵥ J *ᵥ w))) +
      star w ⬝ᵥ J *ᵥ w = 0 := by
  have h2 : star (⅟2 : R) = ⅟2 := ((IsSelfAdjoint.invOf_iff (2 : R)).2 (.ofNat 2)).star_eq
  simp only [star_neg, star_mul', hJ.star_dotProduct_mulVec_comm w w, h2]
  rw [← neg_add, ← smul_eq_mul, invOf_two_smul_add_invOf_two_smul R, neg_add_cancel]

/-- For Hermitian `J` (invertible) and `J'`, skew-adjoint `j`, and the Eichler map
`u = S(v, -x, -⅟2 * ⟨x, J x⟩)`, a `star`-invariant additive character `ψ` evaluates
`⅟2 * j * tr (y† * (y * u))` to `ψ (j * ⟨x, yᴴ J' y v⟩)`. -/
theorem map_invOf_two_mul_trace_formAdjoint_mul_siegelTransvection {M m : Type*}
    [Invertible (2 : R)] [Monoid M] [Fintype m]
    {J' : Matrix m m R} (hJ : J.IsHermitian) (hJu : IsUnit J.det)
    (hJ' : J'.IsHermitian) {j : R} (hjs : star j = -j) {ψ : AddChar R M}
    (hψ_star : ∀ z, ψ (star z) = ψ z) (y : Matrix m n R) (v x : n → R) :
    ψ (⅟2 * j * (formAdjoint J J' y *
        (y * J.siegelTransvection (starRingEnd R) 1 v (-x)
          (-(⅟2 * (star x ⬝ᵥ J *ᵥ x))))).trace) =
      ψ (j * (star x ⬝ᵥ (yᴴ * J' * y) *ᵥ v)) := by
  refine AddChar.map_eq_of_add_star_eq R ψ hψ_star ?_
  set H : Matrix n n R := yᴴ * J' * y with hH_def
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul y hJ'
  have hstar2 : star (⅟2 : R) = ⅟2 := by simpa using star_invOf (2 : R)
  have hJA : J * (formAdjoint J J' y * y) = H := by
    rw [← Matrix.mul_assoc, mul_formAdjoint hJu, hH_def]
  have h_star_tr : star (formAdjoint J J' y * y).trace = (formAdjoint J J' y * y).trace := by
    rw [formAdjoint_def, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc yᴴ, ← hH_def,
      hH.star_trace_mul J⁻¹, hJ.inv.eq]
  rw [← Matrix.mul_assoc, trace_mul_siegelTransvection, hJA]
  simp only [TauCeti.starRingEnd_comp_eq_star, star_neg, neg_dotProduct, mulVec_add, mulVec_neg,
    mulVec_smul, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul, one_mul,
    star_mul', star_add, star_sub, star_neg, hstar2, hjs, h_star_tr,
    hH.star_dotProduct_mulVec_comm, hJ.star_dotProduct_mulVec_comm]
  linear_combination (star x ⬝ᵥ H *ᵥ v - star v ⬝ᵥ H *ᵥ x) * j *
    invOf_two_add_invOf_two (R := R)

namespace unitaryGroupOf

/-- **The Siegel (Eichler) transformation as an element of the unitary group.** For hermitian `J`,
an isotropic `x` with `h(x, w) = 0` and `c + star c + h(w, w) = 0`, the Siegel transformation
`S(x, w, c) : v ↦ v + h(x, v) (w + c x) - h(w, v) x` is an element of `unitaryGroupOf J`, with
inverse `S(x, -w, star c)`. -/
def siegelTransvection (hJ : J.IsHermitian) (hx : star x ⬝ᵥ J *ᵥ x = 0)
    (hxw : star x ⬝ᵥ J *ᵥ w = 0) (hc : c + star c + star w ⬝ᵥ J *ᵥ w = 0) :
    unitaryGroupOf J :=
  have hinv : J.siegelTransvection (starRingEnd R) 1 x w c *
      J.siegelTransvection (starRingEnd R) 1 x (-w) (star c) = 1 := by
    have hwx : star w ⬝ᵥ J *ᵥ x = 0 := by rw [← hJ.star_dotProduct_mulVec_comm, hxw, star_zero]
    have hc' : -c - 1 * (star w ⬝ᵥ J *ᵥ w) = star c := by
      linear_combination (-1 : R) * hc
    rw [← hc']
    exact siegelTransvection_mul_siegelTransvection_neg_eq_one hx hxw hwx c
  ⟨⟨J.siegelTransvection (starRingEnd R) 1 x w c,
      J.siegelTransvection (starRingEnd R) 1 x (-w) (star c), hinv, mul_eq_one_comm.mp hinv⟩,
    mem_unitaryGroupOf_iff.2 (star_siegelTransvection_mul_mul_self hJ hx hxw hc)⟩

/-- The matrix of the Siegel transformation in the unitary group is `S(x, w, c)`. -/
@[simp]
theorem val_siegelTransvection (hJ : J.IsHermitian) (hx : star x ⬝ᵥ J *ᵥ x = 0)
    (hxw : star x ⬝ᵥ J *ᵥ w = 0) (hc : c + star c + star w ⬝ᵥ J *ᵥ w = 0) :
    ((siegelTransvection hJ hx hxw hc : GL n R) : Matrix n n R) =
      J.siegelTransvection (starRingEnd R) 1 x w c :=
  (rfl)

/-- The matrix of the inverse of the Siegel transformation in the unitary group is
`S(x, -w, star c)`. This is not a simp lemma: simp rewrites the left-hand side to the matrix
inverse of `S(x, w, c)` through `val_siegelTransvection`. -/
theorem val_inv_siegelTransvection (hJ : J.IsHermitian) (hx : star x ⬝ᵥ J *ᵥ x = 0)
    (hxw : star x ⬝ᵥ J *ᵥ w = 0) (hc : c + star c + star w ⬝ᵥ J *ᵥ w = 0) :
    ((((siegelTransvection hJ hx hxw hc)⁻¹ : unitaryGroupOf J) : GL n R) : Matrix n n R) =
      J.siegelTransvection (starRingEnd R) 1 x (-w) (star c) :=
  (rfl)

end unitaryGroupOf

end Matrix
