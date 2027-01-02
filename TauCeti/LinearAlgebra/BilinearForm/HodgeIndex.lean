/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import Mathlib.Tactic.Linarith

/-!
# Symmetric forms that are negative semidefinite on a hyperplane

Let `B` be a symmetric bilinear form on a module `M` over a linearly ordered commutative ring.
This file studies the condition that `B` is negative semidefinite on the orthogonal complement
`h^⊥ = {d | B d h = 0}` of a vector `h`. It is the shape of the Hodge index theorem for the
intersection form on the Picard group of a projective surface, where `h` is a divisor class of
positive square, for instance an ample one. The facts below are the lattice-theoretic half of that
theorem:

* negativity on one hyperplane propagates: if `B` is negative semidefinite on `a^⊥` for one vector
  `a`, then it is negative semidefinite on `h^⊥` for every `h` with `B h h > 0`
  (`LinearMap.BilinForm.apply_self_nonpos_of_apply_eq_zero`). For a surface this deduces the
  Hodge index theorem for every class of positive square from the theorem for one ample class;
* on such a hyperplane the Cauchy–Schwarz inequality of the semidefinite form `-B` holds,
  `B x y ^ 2 ≤ B x x * B y y` (`LinearMap.BilinForm.apply_sq_le_of_apply_eq_zero`); this is the
  inequality behind the Castelnuovo–Severi bound and Weil's bound for curves over finite fields;
* when `B h h ≠ 0`, a vector of `h^⊥` with `B d d = 0` lies in the radical of `B`
  (`LinearMap.BilinForm.apply_eq_zero_of_apply_self_eq_zero`); for a surface this is the equality
  case of the Hodge index theorem: a class orthogonal to `h` with zero square is numerically
  trivial;
* the Hodge inequality `B h h * B d d ≤ B h d ^ 2` for `B h h ≥ 0`, a reversed Cauchy–Schwarz
  inequality (`LinearMap.BilinForm.apply_mul_apply_le_sq`), and its converse: for `B a a > 0`,
  negativity on `a^⊥` is equivalent to the Hodge inequality for all pairs
  (`LinearMap.BilinForm.forall_apply_self_nonpos_iff`);
* when `B h h > 0` and `x`, `y` have nonnegative square, `B h h * B x y` lies between `0` and
  `2 * (B x h * B y h)` (`LinearMap.BilinForm.abs_apply_mul_apply_sub_le`). So
  `B h h * |B x y| ≤ 2 * |B x h * B y h|` (`LinearMap.BilinForm.apply_mul_abs_apply_le`), and a
  nonzero `B x y` has the sign of `B x h * B y h`
  (`LinearMap.BilinForm.sign_apply_eq_sign_apply_mul_apply`);
* in particular, two vectors of nonnegative square that pair nonnegatively with `h` pair
  nonnegatively with each other (`LinearMap.BilinForm.apply_nonneg_of_apply_self_nonneg`): the
  closure of the component of the positive cone containing `h` pairs nonnegatively with itself.
  If one pairs positively with `h` and the other has positive square, their pairing is positive
  even without assuming `B h h > 0` (`LinearMap.BilinForm.apply_pos_of_apply_self_pos`).

Nothing here assumes that `B` is nondegenerate or that `M` is finite free: the intersection form on
a Picard group is degenerate in general and the Picard group may have torsion. For a nondegenerate
form on a finite-dimensional real space, the condition at some `h` with `B h h > 0` says that `-B`
is Lorentzian (`LinearMap.BilinForm.IsLorentzian`).

## References

* R. Hartshorne, *Algebraic Geometry*, Springer, 1977, Chapter V, Theorem 1.9, Remark 1.9.1 and
  Exercise 1.9.
* The nonnegative pairing on the closed positive cone is the hyperplane form, over an ordered ring
  and without nondegeneracy, of `polar_nonneg_of_mem_closure_connectedComponentIn_pos` in
  [QPainleve's positive cone file](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/Topology/Algebra/QuadraticForm/PositiveCone.lean)
  (Apache-2.0), stated there for nondegenerate real quadratic forms of positive index one.
-/

public section

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] {B : LinearMap.BilinForm R M}

/-- **Cauchy–Schwarz on a negative hyperplane.** If a symmetric form `B` is negative semidefinite
on `h^⊥ = {d | B d h = 0}`, then any two vectors `x`, `y` of `h^⊥` satisfy
`B x y ^ 2 ≤ B x x * B y y`. -/
theorem apply_sq_le_of_apply_eq_zero (hB : B.IsSymm) {h : M}
    (hneg : ∀ d, B d h = 0 → B d d ≤ 0) {x y : M} (hx : B x h = 0) (hy : B y h = 0) :
    B x y ^ 2 ≤ B x x * B y y := by
  -- Apply Mathlib's Cauchy–Schwarz inequality to `-B` restricted to `h^⊥`.
  let W : Submodule R M := LinearMap.ker (B.flip h)
  have hW (w : W) : B w h = 0 := LinearMap.mem_ker.mp w.property
  have hsymm : LinearMap.IsSymm (-B.restrict W) := isSymm_iff.mp (hB.restrict W).neg
  have h := (-B.restrict W).apply_sq_le_of_symm
    (fun w ↦ by simpa using hneg w (hW w)) hsymm ⟨x, LinearMap.mem_ker.mpr hx⟩
    ⟨y, LinearMap.mem_ker.mpr hy⟩
  simpa using h

/-- **Isotropic vectors of a negative hyperplane are in the radical.** Let `B` be symmetric and
negative semidefinite on `h^⊥ = {d | B d h = 0}`, where `B h h ≠ 0`. A vector `d` of `h^⊥` with
`B d d = 0` then satisfies `B d m = 0` for every `m`. -/
theorem apply_eq_zero_of_apply_self_eq_zero (hB : B.IsSymm) {h : M} (hh : B h h ≠ 0)
    (hneg : ∀ d, B d h = 0 → B d d ≤ 0) {d : M} (hd : B d h = 0) (hdd : B d d = 0) (m : M) :
    B d m = 0 := by
  -- `d` is isotropic for the positive semidefinite form `-B` on `h^⊥`, so it is orthogonal to
  -- `h^⊥`, which contains `B h h • m - B m h • h`; that pairing is `B h h * B d m`.
  let W : Submodule R M := LinearMap.ker (B.flip h)
  have hdW : d ∈ (-B).orthogonal W :=
    hB.neg.mem_orthogonal_of_apply_self_eq_zero
      (fun x hx ↦ by simpa using hneg x (LinearMap.mem_ker.mp hx))
      (LinearMap.mem_ker.mpr hd) (by simp [hdd])
  have hm : B h h • m - B m h • h ∈ W := LinearMap.mem_ker.mpr (by simp [mul_comm])
  have hzero : B h h = 0 ∨ B m d = 0 := by
    simpa [hB.eq h d, hd] using mem_orthogonal_iff.mp hdW _ hm
  rw [hB.eq]
  exact hzero.resolve_left hh

/-- **Negativity on one hyperplane propagates.** Let `B` be symmetric and negative semidefinite on
`a^⊥ = {d | B d a = 0}` for some vector `a`. Then `B` is negative semidefinite on `h^⊥` for every
`h` with `B h h > 0`: a vector `d` with `B d h = 0` has `B d d ≤ 0`.

For the intersection form of a projective surface, this deduces the Hodge index theorem for every
class `h` of positive square from the theorem for one ample class `a`. -/
theorem apply_self_nonpos_of_apply_eq_zero (hB : B.IsSymm) {a : M}
    (hneg : ∀ d, B d a = 0 → B d d ≤ 0) {h : M} (hh : 0 < B h h) {d : M} (hd : B d h = 0) :
    B d d ≤ 0 := by
  by_contra! hdd
  -- `h` is not orthogonal to `a`, since `B` is negative semidefinite on `a^⊥`.
  have hha : B h a ≠ 0 := fun hha ↦ (hneg h hha).not_gt hh
  -- The vector `e = B d a • h - B h a • d` lies in `a^⊥`, but has positive square
  -- `B d a ^ 2 * B h h + B h a ^ 2 * B d d`.
  have hea : B (B d a • h - B h a • d) a = 0 := by
    simp [mul_comm]
  have hee := hneg _ hea
  have hhd : B h d = 0 := by rw [hB.eq, hd]
  simp only [map_sub, map_smul, smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply, hd, hhd,
    mul_zero, sub_zero, zero_sub] at hee
  nlinarith [mul_nonneg (mul_self_nonneg (B d a)) hh.le, mul_pos (mul_self_pos.mpr hha) hdd]

/-- **The Hodge inequality.** Let `B` be symmetric and negative semidefinite on
`h^⊥ = {d | B d h = 0}`, where `B h h ≥ 0`. Then `B h h * B d d ≤ B h d ^ 2` for every `d`. This is
a reversed Cauchy–Schwarz inequality; `LinearMap.BilinForm.IsLorentzian.apply_mul_apply_le_sq` is
the nondegenerate real case, with the opposite sign convention. -/
theorem apply_mul_apply_le_sq (hB : B.IsSymm) {h : M} (hh : 0 ≤ B h h)
    (hneg : ∀ d, B d h = 0 → B d d ≤ 0) (d : M) : B h h * B d d ≤ B h d ^ 2 := by
  rcases hh.eq_or_lt with hh | hh
  · rw [← hh, zero_mul]
    exact sq_nonneg _
  -- `B h d • h - B h h • d` lies in `h^⊥`, so `B` is nonpositive on it.
  have hneg' := hneg (B h d • h - B h h • d) (by simp [hB.eq h d, mul_comm])
  rw [apply_smul_sub_smul_sub_eq, hB.eq d h] at hneg'
  nlinarith

/-- **Negativity on a hyperplane is the Hodge inequality.** Let `B` be symmetric and `a` a vector
with `B a a > 0`. Then `B` is negative semidefinite on `a^⊥ = {d | B d a = 0}` exactly when
`B h h * B d d ≤ B h d ^ 2` for all `d` and all `h` with `B h h ≥ 0`. -/
theorem forall_apply_self_nonpos_iff (hB : B.IsSymm) {a : M} (ha : 0 < B a a) :
    (∀ d, B d a = 0 → B d d ≤ 0) ↔
      ∀ d h, 0 ≤ B h h → B h h * B d d ≤ B h d ^ 2 := by
  refine ⟨fun hneg d h hh ↦ ?_, fun hineq d hd ↦ ?_⟩
  · rcases hh.eq_or_lt with hh | hh
    · rw [← hh, zero_mul]
      exact sq_nonneg _
    exact apply_mul_apply_le_sq hB hh.le
      (fun _ ↦ apply_self_nonpos_of_apply_eq_zero hB hneg hh) d
  · have h := hineq d a ha.le
    rw [hB.eq a d, hd, sq, zero_mul] at h
    exact nonpos_of_mul_nonpos_right h ha

/-- **Two vectors of nonnegative square and a vector of positive square.** Let `B` be symmetric and
negative semidefinite on `h^⊥ = {d | B d h = 0}`, where `B h h > 0`. If `x` and `y` have nonnegative
square, then `|B h h * B x y - B x h * B y h| ≤ |B x h * B y h|`. In other words `B h h * B x y`
lies between `0` and `2 * (B x h * B y h)`. -/
theorem abs_apply_mul_apply_sub_le (hB : B.IsSymm) {h : M} (hh : 0 < B h h)
    (hneg : ∀ d, B d h = 0 → B d d ≤ 0) {x y : M} (hx : 0 ≤ B x x) (hy : 0 ≤ B y y) :
    |B h h * B x y - B x h * B y h| ≤ |B x h * B y h| := by
  -- Project `x` and `y` to `h^⊥` and apply Cauchy–Schwarz there. The squares of the projections
  -- are bounded below by `-B h h * B x h ^ 2` and `-B h h * B y h ^ 2`, which bounds their pairing
  -- `B h h * (B h h * B x y - B x h * B y h)`.
  have hperp (z : M) : B (B h z • h - B h h • z) h = 0 := by
    simp [hB.eq h z, mul_comm]
  have hcs := apply_sq_le_of_apply_eq_zero hB hneg (hperp x) (hperp y)
  have hxy : B (B h x • h - B h h • x) (B h y • h - B h h • y) =
      B h h * (B h h * B x y - B x h * B y h) := calc
    _ = -(B h h * B (B h x • h - B h h • x) y) := by
      simp only [map_sub (B _), map_smul (B _), smul_eq_mul, hperp x, mul_zero, zero_sub]
    _ = _ := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hB.eq h x, hB.eq h y]
      ring
  have hnx := hneg _ (hperp x)
  have hny := hneg _ (hperp y)
  rw [hxy] at hcs
  rw [B.apply_smul_sub_smul_sub_eq h x, hB.eq h x, ← sq] at hcs hnx
  rw [B.apply_smul_sub_smul_sub_eq h y, hB.eq h y, ← sq] at hcs hny
  -- Cancel the positive factor `B h h ^ 2` and bound the product of the two nonpositive factors.
  have ha : B h h * B x x - B x h ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnx hh
  have hb : B h h * B y y - B y h ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hny hh
  rw [← sq_le_sq]
  have hcs' : (B h h * B x y - B x h * B y h) ^ 2 ≤
      (B h h * B x x - B x h ^ 2) * (B h h * B y y - B y h ^ 2) := by
    have h2 : 0 < B h h ^ 2 := by positivity
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg hh.le hx) (mul_nonneg hh.le hy),
    mul_nonneg (neg_nonneg.mpr ha) (mul_nonneg hh.le hy),
    mul_nonneg (neg_nonneg.mpr hb) (mul_nonneg hh.le hx)]

/-- **The size of a pairing in terms of a vector of positive square.** Let `B` be symmetric and
negative semidefinite on `h^⊥ = {d | B d h = 0}`, where `B h h > 0`. If `x` and `y` have nonnegative
square, then `B h h * |B x y| ≤ 2 * |B x h * B y h|`. -/
theorem apply_mul_abs_apply_le (hB : B.IsSymm) {h : M} (hh : 0 < B h h)
    (hneg : ∀ d, B d h = 0 → B d d ≤ 0) {x y : M} (hx : 0 ≤ B x x) (hy : 0 ≤ B y y) :
    B h h * |B x y| ≤ 2 * |B x h * B y h| := by
  have h₁ := abs_apply_mul_apply_sub_le hB hh hneg hx hy
  have h₂ := abs_sub_abs_le_abs_sub (B h h * B x y) (B x h * B y h)
  rw [abs_mul (B h h), abs_of_pos hh] at h₂
  linarith

/-- **The sign of a pairing in terms of a vector of positive square.** Let `B` be symmetric and
negative semidefinite on `h^⊥ = {d | B d h = 0}`, where `B h h > 0`. If `x` and `y` have nonnegative
square and `B x y ≠ 0`, then `B x y` has the sign of `B x h * B y h`. -/
theorem sign_apply_eq_sign_apply_mul_apply (hB : B.IsSymm) {h : M} (hh : 0 < B h h)
    (hneg : ∀ d, B d h = 0 → B d d ≤ 0) {x y : M} (hx : 0 ≤ B x x) (hy : 0 ≤ B y y)
    (hxy : B x y ≠ 0) : SignType.sign (B x y) = SignType.sign (B x h * B y h) := by
  have hle := abs_apply_mul_apply_sub_le hB hh hneg hx hy
  rcases lt_trichotomy (B x h * B y h) 0 with h0 | h0 | h0
  · rw [abs_of_neg h0] at hle
    rw [sign_neg h0, sign_neg (hxy.lt_of_le
      (nonpos_of_mul_nonpos_right (by linarith [abs_le.1 hle]) hh))]
  · rw [h0, sub_zero, abs_zero, abs_nonpos_iff] at hle
    exact absurd ((mul_eq_zero.1 hle).resolve_left hh.ne') hxy
  · rw [abs_of_pos h0] at hle
    rw [sign_pos h0, sign_pos (hxy.lt_of_le'
      (nonneg_of_mul_nonneg_right (by linarith [abs_le.1 hle]) hh))]

/-- **The closed positive cone pairs nonnegatively.** Let `B` be symmetric and negative
semidefinite on `h^⊥ = {d | B d h = 0}`, where `B h h > 0`. If `x` and `y` both have nonnegative
square and pair nonnegatively with `h`, then `B x y ≥ 0`.

For the intersection form of a surface and an ample class `h`, the vectors in question form the
closure of the component of the positive cone containing `h`. It contains the classes of the curves
of nonnegative square, since such a curve meets `h` positively. -/
theorem apply_nonneg_of_apply_self_nonneg (hB : B.IsSymm) {h : M} (hh : 0 < B h h)
    (hneg : ∀ d, B d h = 0 → B d d ≤ 0) {x y : M} (hx : 0 ≤ B x x) (hy : 0 ≤ B y y)
    (hxh : 0 ≤ B x h) (hyh : 0 ≤ B y h) : 0 ≤ B x y := by
  have hlow := neg_le_of_abs_le (abs_apply_mul_apply_sub_le hB hh hneg hx hy)
  rw [abs_of_nonneg (mul_nonneg hxh hyh)] at hlow
  exact nonneg_of_mul_nonneg_right (by linarith) hh

/-- A vector of nonnegative square and positive height pairs strictly positively
with every vector of positive square and nonnegative height. -/
theorem apply_pos_of_apply_self_pos {h : M} (hB : B.IsSymm)
    (hneg : ∀ d, B d h = 0 → B d d ≤ 0) {x y : M} (hx : 0 ≤ B x x) (hy : 0 < B y y)
    (hxh : 0 < B x h) (hyh : 0 ≤ B y h) : 0 < B x y := by
  -- If the pairing were nonpositive, this vector in the hyperplane would have positive square.
  by_contra! hxy
  have hd := hneg (B x h • y - B y h • x) (by simp [mul_comm])
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hB.eq y x] at hd
  linarith only [hd, mul_pos (mul_pos hxh hxh) hy, mul_nonneg (mul_self_nonneg (B y h)) hx,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hxh.le hyh) hxy]

end LinearMap.BilinForm
