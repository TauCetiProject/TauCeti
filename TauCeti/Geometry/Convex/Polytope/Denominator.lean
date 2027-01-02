/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Polytope.Rational
import TauCeti.Geometry.Convex.Polytope.Basic

/-!
# The denominator of a rational polytope

Let `L` be a subgroup of a module over a partially ordered semiring `𝕜`. The denominator of a
rational point `x` is the least positive integer `n` with `n • x ∈ L` (`Submodule.den`). The
denominator of a rational polytope `P` is the least common multiple of the denominators of its
vertices. Over the real numbers it is also the least positive integer `n` for which the dilate
`n • P` is a lattice polytope, and the natural numbers with this property are its multiples.

When `L` is a lattice, Ehrhart's theorem says that the number of points of `L` in `n • P` is a
quasipolynomial in `n`, and that the denominator of `P` is a period of this quasipolynomial.

## Main definitions

* `Submodule.polytopeDen 𝕜 L P`: the denominator of `P`, the least common multiple of the
  denominators of its extreme points.

## Main statements

* `Set.Finite.polytopeDen_eq_lcm`: `L.polytopeDen 𝕜 P` as a least common multiple.
* `Set.IsConvexPolytope.polytopeDen_dvd_iff_isLatticePolytope_natCast_smul`: for a convex
  polytope `P`, the multiples of the denominator are the `n` for which `n • P` is a lattice
  polytope.
* `Set.IsConvexPolytope.polytopeDen_pos_iff`, `Set.IsConvexPolytope.polytopeDen_eq_one_iff`: a
  convex polytope is rational exactly when its denominator is positive, and is a lattice polytope
  exactly when its denominator is `1`.
* `Submodule.IsRationalPolytope.isLeast_polytopeDen`: the denominator of a rational polytope `P` is
  the least positive `n` for which `n • P` is a lattice polytope.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 4.6.2.
-/

public section

open scoped Pointwise

namespace Submodule

variable {𝕜 E : Type*} [AddCommGroup E] {L : Submodule ℤ E} {P : Set E}

section Semiring

variable [Semiring 𝕜] [PartialOrder 𝕜] [Module 𝕜 E]

variable (𝕜) in
/-- The denominator of a set `P` with respect to `L`: the least common multiple of the denominators
of the extreme points of `P`, that is, the least positive `n` such that `n • v ∈ L` for every
extreme point `v` of `P`. It is `0` if there is no such `n`. -/
noncomputable def polytopeDen (L : Submodule ℤ E) (P : Set E) : ℕ :=
  (pi Set.univ fun _ : P.extremePoints 𝕜 => L).den Subtype.val

/-- The denominator of `P` is the denominator of the family of its extreme points with respect to
the product of copies of `L`. -/
theorem polytopeDen_def (L : Submodule ℤ E) (P : Set E) : L.polytopeDen 𝕜 P =
    (pi Set.univ fun _ : P.extremePoints 𝕜 => L).den Subtype.val :=
  (rfl)

/-- The multiples of the denominator of `P` are the common multiples of the denominators of its
extreme points. -/
theorem polytopeDen_dvd_iff {n : ℕ} :
    L.polytopeDen 𝕜 P ∣ n ↔ ∀ v ∈ P.extremePoints 𝕜, L.den v ∣ n := by
  simp only [polytopeDen_def, den_pi_dvd_iff, Subtype.forall]

/-- The denominator of an extreme point of `P` divides the denominator of `P`. -/
theorem den_dvd_polytopeDen {v : E} (hv : v ∈ P.extremePoints 𝕜) :
    L.den v ∣ L.polytopeDen 𝕜 P :=
  polytopeDen_dvd_iff.1 dvd_rfl v hv

/-- The denominator of a set with finitely many extreme points is the least common multiple of their
denominators. -/
theorem _root_.Set.Finite.polytopeDen_eq_lcm (hP : (P.extremePoints 𝕜).Finite) :
    L.polytopeDen 𝕜 P = hP.toFinset.lcm L.den :=
  eq_of_forall_dvd fun _ => by simp [polytopeDen_dvd_iff]

/-- The empty set has denominator `1`. -/
@[simp]
theorem polytopeDen_empty : L.polytopeDen 𝕜 ∅ = 1 :=
  eq_of_forall_dvd fun _ => by simp [polytopeDen_dvd_iff]

/-- The denominator of a single point is the denominator of the point. -/
@[simp]
theorem polytopeDen_singleton (x : E) : L.polytopeDen 𝕜 {x} = L.den x :=
  eq_of_forall_dvd fun _ => by simp [polytopeDen_dvd_iff]

end Semiring

end Submodule

namespace Set.IsConvexPolytope

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E} {P : Set E}

/-- The multiples of the denominator of a convex polytope `P` are the natural numbers `n` for which
the dilate `n • P` is a lattice polytope. -/
theorem polytopeDen_dvd_iff_isLatticePolytope_natCast_smul (hP : P.IsConvexPolytope) {n : ℕ} :
    L.polytopeDen ℝ P ∣ n ↔ L.IsLatticePolytope ℝ ((n : ℝ) • P) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rcases P.eq_empty_or_nonempty with rfl | hne
    · simp
    · simp [Set.zero_smul_set hne, ← Set.singleton_zero]
  have he : (n : ℝ) • P = LinearEquiv.smulOfNeZero ℝ E (n : ℝ) (by exact_mod_cast hn) '' P := by
    simp [← Set.image_smul]
  have hnP : ((n : ℝ) • P).IsConvexPolytope := by
    rw [he]
    exact hP.image (LinearEquiv.toLinearMap _).toAffineMap
  rw [Submodule.isLatticePolytope_iff_extremePoints_subset, and_iff_right hnP, he,
    ← image_extremePoints, Set.image_subset_iff, Submodule.polytopeDen_dvd_iff]
  simp [Set.subset_def, Submodule.den_dvd_iff, Nat.cast_smul_eq_nsmul]

/-- A convex polytope has denominator `1` exactly when it is a lattice polytope. -/
theorem polytopeDen_eq_one_iff (hP : P.IsConvexPolytope) :
    L.polytopeDen ℝ P = 1 ↔ L.IsLatticePolytope ℝ P := by
  rw [← Nat.dvd_one, hP.polytopeDen_dvd_iff_isLatticePolytope_natCast_smul, Nat.cast_one, one_smul]

/-- The denominator of a convex polytope is positive exactly when the polytope is rational. -/
theorem polytopeDen_pos_iff (hP : P.IsConvexPolytope) :
    0 < L.polytopeDen ℝ P ↔ L.IsRationalPolytope ℝ P := by
  rw [Submodule.isRationalPolytope_iff_extremePoints_subset, and_iff_right hP,
    hP.finite_extremePoints.polytopeDen_eq_lcm, Nat.pos_iff_ne_zero, Ne,
    Finset.lcm_eq_zero_iff]
  simp [Set.subset_def]

end Set.IsConvexPolytope

/-- The denominator of a rational polytope `P` is the least positive `n` for which the dilate
`n • P` is a lattice polytope. -/
theorem Submodule.IsRationalPolytope.isLeast_polytopeDen {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Submodule ℤ E} {P : Set E} (hP : L.IsRationalPolytope ℝ P) :
    IsLeast {n : ℕ | 0 < n ∧ L.IsLatticePolytope ℝ ((n : ℝ) • P)} (L.polytopeDen ℝ P) := by
  have hdvd {n : ℕ} :=
    hP.isConvexPolytope.polytopeDen_dvd_iff_isLatticePolytope_natCast_smul (L := L) (n := n)
  exact ⟨⟨hP.isConvexPolytope.polytopeDen_pos_iff.2 hP, hdvd.1 dvd_rfl⟩,
    fun _ hn => Nat.le_of_dvd hn.1 (hdvd.2 hn.2)⟩
