/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# A function satisfying the parallelogram law is a quadratic form

Let `M` and `N` be additive commutative groups, suppose doubling is injective on `N`,
and let `f : M → N` satisfy the **parallelogram law**

```
f (x + y) + f (x - y) = 2 • f x + 2 • f y.
```

Then `f` is a quadratic form: its polarisation `QuadraticMap.polar f x y = f (x + y) - f x - f y`
is biadditive, and `f (n • x) = (n * n) • f x`. This file proves that, and packages it as a
`QuadraticMap ℤ M N`. Both `f 0 = 0` and evenness of `f` come free from the law rather than being
assumed.

Mathlib has the converse direction — `QuadraticMap.polar_add_left` and friends read biadditivity
*off* a `QuadraticMap`, and `LinearMap.BilinMap.toQuadraticMap` builds one from a bilinear map —
but nothing in the other direction from the parallelogram law alone. Its `parallelogram_law` and
`parallelogram_law_with_norm` are statements about inner product spaces, and the Jordan–von Neumann
construction in `Analysis/InnerProductSpace/OfNorm.lean` recovers an inner product from a *norm* on
a real or complex space, using continuity. Neither applies to a function on a bare abelian group.

The elementary helpers need less: evenness holds without any condition on doubling, and
zero and evenness need only a left-cancellative additive monoid as target. Natural quadratic
scaling needs only a right-cancellative additive monoid as target, while integer scaling needs
an additive group. Both scaling results allow arbitrary additive groups as sources and assume
`f 0 = 0`. Thus scaling also applies to targets with `2`-torsion, and so does homogeneity of the
polarisation in its left argument for a function between abelian groups. This is the form that
applies to Picard groups, which may have `2`-torsion.

## The quadratic-map construction requires absence of `2`-torsion

`htwo : IsSMulRegular N 2` says that doubling is injective on `N`. It is sharp in both directions.

It is *not* `IsAddTorsionFree N`, which is strictly stronger and excludes codomains where the
conclusion holds: `IsSMulRegular (ZMod 3) 2` is true even though `ZMod 3` has `3`-torsion.

Nor can it be weakened away. With `M = N = ZMod 2` *every* function satisfies the parallelogram
law, because `x - y = x + y` and `2 • z = 0` there; the constant function `1` is then one that
satisfies it while failing even `f 0 = 0`, which every quadratic form obeys — and correspondingly
`¬ IsSMulRegular (ZMod 2) 2`. Even assuming `f 0 = 0` is insufficient for biadditivity:
on `(ZMod 2)³`, the function `f(x) = x₁x₂x₃` satisfies the law and preserves zero, but violates
the three-variable identity at the three standard basis vectors.

For a torsion-free codomain it is one term: `smul_right_injective N two_ne_zero` supplies it for
`N = ℝ`, the canonical height's target, and for `N = ℤ`, the degree form's.

## Main results

* `TauCeti.QuadraticMap.map_zero_of_parallelogram`: `f 0 = 0` when doubling is injective.
* `TauCeti.QuadraticMap.map_neg_of_parallelogram`: `f (-x) = f x`.
* `TauCeti.QuadraticMap.map_add_add_add_map_of_parallelogram`: the three-variable identity
  `f (x + y + z) + (f x + f y + f z) = f (x + y) + f (y + z) + f (z + x)`, stated exactly as
  `QuadraticMap.map_add_add_add_map`.
* `TauCeti.QuadraticMap.polar_add_left_of_parallelogram`: the polarisation is additive on the
  left.
* `TauCeti.QuadraticMap.polar_add_add_polar_sub_of_parallelogram`: the parallelogram law
  `polar f (x + y) z + polar f (x - y) z = 2 • polar f x z` for the polarisation, for any abelian
  target.
* `TauCeti.QuadraticMap.polar_add_zsmul_left_of_parallelogram`: the polarisation is affine along
  integer multiples, `polar f (x + n • y) z = (1 - n) • polar f x z + n • polar f (x + y) z`, for
  any abelian target and without assuming `f 0 = 0`.
* `TauCeti.QuadraticMap.polar_nsmul_left_of_parallelogram` and
  `polar_zsmul_left_of_parallelogram`: `polar f (n • x) y = n • polar f x y`, assuming `f 0 = 0`,
  for any abelian target. Homogeneity thus survives `2`-torsion in the target, although
  additivity does not.
* `TauCeti.QuadraticMap.map_nsmul_of_parallelogram`: `f (n • x) = (n * n) • f x` for `n : ℕ`,
  assuming `f 0 = 0`, for an additive group `M` and right-cancellative additive monoid `N`.
* `TauCeti.QuadraticMap.map_zsmul_of_parallelogram`: `f (n • x) = (n * n) • f x` for `n : ℤ`,
  assuming `f 0 = 0`, without commutativity of either group or injectivity of doubling on `N`.
* `TauCeti.QuadraticMap.ofParallelogram`: `f` as a `QuadraticMap ℤ M N`, with the polarisation as
  its companion bilinear map.

## Applications

Two constructions in arithmetic geometry arrive at a function *known to satisfy the parallelogram
law* and want it as a quadratic form.

The canonical height of an elliptic curve is one. It satisfies the parallelogram law exactly, and
its polarisation is the Néron–Tate height pairing **up to a factor of two**: by
`QuadraticMap.polar_self` the polarisation here has `polar f x x = 2 • f x`, whereas the pairing
whose Gram determinant on a basis of the free part of the Mordell–Weil group is the regulator is
normalised so that `⟨P, P⟩` is the height itself. A consumer wanting the regulator convention
halves this one; the choice is not made here, since halving is not available in a general abelian
group.

The degree form on `End E` is the other: its polarisation is the trace form, and non-negativity of
the degree gives the Hasse bound by Cauchy–Schwarz (Silverman, *The Arithmetic of Elliptic
Curves*, V.1.2).

Both take values in a torsion-free group — `ℝ` and `ℤ` respectively — so both satisfy the
hypothesis below with room to spare. Stated for a general abelian group so that neither carries
its own copy.

## Provenance

`TauCeti.QuadraticMap.polar_add_add_polar_sub_of_parallelogram`,
`polar_nsmul_left_of_parallelogram` and the doubling-free `polar_zsmul_left_of_parallelogram` are
adapted from [Tau Ceti PR #50491](https://github.com/TauCetiProject/TauCeti/pull/50491) by
@righi, at commit `b1e5eb414b97dbb97f7504de32a1d9aea49718da`.

`TauCeti.QuadraticMap.polar_add_zsmul_left_of_parallelogram` is adapted from the recurrence in the
proof of `New.ThetaObject.pairing_smul_adjoint` in
`src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

namespace TauCeti

namespace QuadraticMap

open _root_.QuadraticMap

section MapZero

variable {M N : Type*} [SubNegZeroMonoid M] [AddLeftCancelMonoid N] {f : M → N}
  (htwo : IsSMulRegular N (2 : ℕ))
  (hf : ∀ x y : M, f (x + y) + f (x - y) = 2 • f x + 2 • f y)

include htwo hf in
-- The parallelogram law at `x = y = 0`.
/-- **A parallelogram-law function preserves zero.** -/
theorem map_zero_of_parallelogram : f 0 = 0 := by
  apply htwo
  apply add_left_cancel (a := 2 • f 0)
  simpa only [add_zero, sub_zero, smul_zero, two_nsmul] using (hf 0 0).symm

include hf in
-- Combine the parallelogram law at `(0, x)` and `(0, 0)`; no cancellation of doubling.
/-- **A parallelogram-law function is even.** -/
theorem map_neg_of_parallelogram (x : M) : f (-x) = f x := by
  have h₀ : 2 • f 0 = 0 := by
    apply add_left_cancel (a := 2 • f 0)
    simpa only [add_zero, sub_zero, two_nsmul] using (hf 0 0).symm
  apply add_left_cancel (a := f x)
  simpa only [zero_add, zero_sub, h₀, two_nsmul] using hf 0 x

end MapZero

section NatSmul

variable {M N : Type*} [AddGroup M] [AddRightCancelMonoid N] {f : M → N}
  (hzero : f 0 = 0)
  (hf : ∀ x y : M, f (x + y) + f (x - y) = 2 • f x + 2 • f y)

include hzero hf

/-- **Quadraticity**: a parallelogram-law function that preserves zero satisfies
`f (n • x) = (n * n) • f x` for a natural number `n`, with an additive group source and a
right-cancellative additive monoid target. -/
theorem map_nsmul_of_parallelogram (n : ℕ) (x : M) :
    f (n • x) = (n * n) • f x := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using hzero
  | one => simp
  | more n ih ih' =>
    -- The recurrence involves only multiples of `f x`, which commute even when `N` does not.
    have h := hf ((n + 1) • x) x
    -- Reshape the arguments of the arbitrary function before using the induction hypotheses.
    rw [← succ_nsmul x (n + 1), show (n + 1) • x - x = n • x by
      rw [succ_nsmul, add_sub_cancel_right], ih, ih'] at h
    apply add_right_cancel (b := (n * n) • f x)
    rw [h, smul_smul, ← add_nsmul, ← add_nsmul]
    congr 1
    ring

end NatSmul

section IntSmul

variable {M N : Type*} [AddGroup M] [AddGroup N] {f : M → N}
  (hzero : f 0 = 0)
  (hf : ∀ x y : M, f (x + y) + f (x - y) = 2 • f x + 2 • f y)

include hzero hf

-- Written `(n * n) • f x` rather than `n ^ 2 • f x` to match the `toFun_smul` field of
-- `QuadraticMap` syntactically. The negative case composes the natural one with evenness.
/-- **Quadraticity**: a parallelogram-law function that preserves zero satisfies
`f (n • x) = (n * n) • f x` for an integer `n`, even for noncommutative additive groups. -/
theorem map_zsmul_of_parallelogram (n : ℤ) (x : M) : f (n • x) = (n * n) • f x := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;>
    simp only [neg_zsmul, map_neg_of_parallelogram hf, neg_mul_neg, ← Int.natCast_mul,
      natCast_zsmul, map_nsmul_of_parallelogram hzero hf]

end IntSmul

section PolarSmul

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] {f : M → N}
  (hf : ∀ x y : M, f (x + y) + f (x - y) = 2 • f x + 2 • f y)

include hf

-- The parallelogram laws at `(x + z, y)` and at `(x, y)`; no cancellation of doubling.
/-- **The parallelogram law for the polarisation** in its left argument, which holds without any
condition on doubling. -/
theorem polar_add_add_polar_sub_of_parallelogram (x y z : M) :
    polar f (x + y) z + polar f (x - y) z = 2 • polar f x z := by
  have p1 := hf (x + z) y
  have p2 := hf x y
  rw [add_right_comm x z y, add_sub_right_comm x z y] at p1
  simp only [polar]
  linear_combination (norm := module) p1 - p2

/-- **The polarisation is affine along integer multiples in its left argument**:
`polar f (x + n • y) z = (1 - n) • polar f x z + n • polar f (x + y) z`, without any condition on
doubling or on `f 0`. -/
theorem polar_add_zsmul_left_of_parallelogram (x y z : M) (n : ℤ) :
    polar f (x + n • y) z = (1 - n) • polar f x z + n • polar f (x + y) z := by
  -- The parallelogram law for the polarisation at `(x + (k + 1) • y, y)` is a recurrence in `k`;
  -- two consecutive values are carried through the induction.
  have hrec (k : ℤ) : polar f (x + (k + 1 + 1) • y) z + polar f (x + k • y) z =
      2 • polar f (x + (k + 1) • y) z := by
    have h := polar_add_add_polar_sub_of_parallelogram hf (x + (k + 1) • y) y z
    have hsub : (k + 1) • y - y = k • y := by rw [add_zsmul, one_zsmul, add_sub_cancel_right]
    rwa [add_assoc, ← add_one_zsmul, add_sub_assoc, hsub] at h
  suffices h : polar f (x + n • y) z = (1 - n) • polar f x z + n • polar f (x + y) z ∧
      polar f (x + (n + 1) • y) z =
        (1 - (n + 1)) • polar f x z + (n + 1) • polar f (x + y) z from h.1
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h := hrec k
    rw [ih.1, ih.2] at h
    linear_combination (norm := module) h
  | pred k ih =>
    rw [sub_add_cancel]
    refine ⟨?_, ih.1⟩
    have h := hrec (-k - 1)
    rw [sub_add_cancel, ih.1, ih.2] at h
    linear_combination (norm := module) h

variable (hzero : f 0 = 0)

include hzero

-- The two homogeneity lemmas fire under `simp [hf, hzero]`: both side conditions then simplify
-- to `True`.
/-- **The polarisation is homogeneous for natural multiples in its left argument**:
`polar f (n • x) y = n • polar f x y`, without any condition on doubling. -/
@[simp]
theorem polar_nsmul_left_of_parallelogram (n : ℕ) (x y : M) :
    polar f (n • x) y = n • polar f x y := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polar, hzero]
  | one => simp
  | more n ih ih' =>
    -- The parallelogram law for the polarisation at `((n + 1) • x, x)`.
    have h := polar_add_add_polar_sub_of_parallelogram hf ((n + 1) • x) x y
    -- `(n + 1) • x - x = n • x`, to match the induction hypothesis `ih`.
    have hsub : (n + 1) • x - x = n • x := by rw [succ_nsmul, add_sub_cancel_right]
    rw [← succ_nsmul x (n + 1), hsub, ih, ih'] at h
    linear_combination (norm := module) h

/-- **The polarisation is homogeneous for integer multiples in its left argument**:
`polar f (a • x) y = a • polar f x y`, without any condition on doubling. -/
@[simp]
theorem polar_zsmul_left_of_parallelogram (a : ℤ) (x y : M) :
    polar f (a • x) y = a • polar f x y := by
  -- The parallelogram law for the polarisation at `(0, x)` makes it odd in `x`.
  have hneg (x : M) : polar f (-x) y = -polar f x y := by
    have h := polar_add_add_polar_sub_of_parallelogram hf 0 x y
    have h₀ : polar f 0 y = 0 := by simp [polar, hzero]
    rw [zero_add, zero_sub, h₀, smul_zero] at h
    linear_combination (norm := module) h
  obtain ⟨m, rfl | rfl⟩ := a.eq_nat_or_neg <;>
    simp only [neg_zsmul, hneg, natCast_zsmul, polar_nsmul_left_of_parallelogram hf hzero]

end PolarSmul

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] {f : M → N}
  (htwo : IsSMulRegular N (2 : ℕ))
  (hf : ∀ x y : M, f (x + y) + f (x - y) = 2 • f x + 2 • f y)

include htwo hf

-- This is the substantive step: biadditivity of the polarisation below is a rearrangement of it.
-- Stated exactly as `QuadraticMap.map_add_add_add_map`, the same identity read off a quadratic
-- map instead of derived from the parallelogram law — `f (z + x)` included, which is what lets
-- `polar_add_left_iff.mpr` consume it with no reshaping at the use site.
/-- **The three-variable identity** satisfied by every quadratic form, in subtraction-free form. -/
theorem map_add_add_add_map_of_parallelogram (x y z : M) :
    f (x + y + z) + (f x + f y + f z) = f (x + y) + f (y + z) + f (z + x) := by
  -- `f (z + x)` is the goal's spelling but `f (x + z)` is what the instances below produce, and
  -- commutativity inside an argument of an opaque `f` is invisible to `abel`, `module` and
  -- `linear_combination`; pay for it once here rather than at every use site.
  rw [add_comm z x]
  -- Four instances of the law. `x + z - y` and `x - (y - z)` are the same point, which is what
  -- lets the two occurrences of `f` at that point cancel; halving at the end is the only place
  -- torsion-freeness is used.
  have p1 := hf (x + y) z
  have p2 := hf x (y - z)
  have p3 := hf y z
  have p4 := hf (x + z) y
  -- `f` is an arbitrary function, so `abel` cannot normalise *under* it: the arguments have to be
  -- rewritten explicitly before the four instances share syntactic subterms and can be combined.
  rw [show x + y - z = x + (y - z) by abel] at p1
  rw [show x - (y - z) = x + z - y by abel] at p2
  rw [show x + z + y = x + y + z by abel] at p4
  apply htwo
  linear_combination (norm := module) p1 + p4 - p2 - (2 : ℤ) • p3

-- Exactly how Mathlib proves `QuadraticMap.polar_add_left` from `map_add_add_add_map`.
/-- **The polarisation is additive in its left argument.** -/
theorem polar_add_left_of_parallelogram (x x' y : M) :
    polar f (x + x') y = polar f x y + polar f x' y :=
  polar_add_left_iff.mpr <| map_add_add_add_map_of_parallelogram htwo hf x x' y

-- Built with `QuadraticMap.ofPolar`, which asks for exactly the three facts above and assembles
-- the companion bilinear map itself, so no bilinear map is defined here. Additivity on the right
-- is not stated separately: it is `QuadraticMap.polar_add_right` of `ofParallelogram`.
/-- **A function satisfying the parallelogram law is a quadratic form.** Its companion bilinear
map is `QuadraticMap.polarBilin` of it, which is the polarisation. -/
def ofParallelogram : _root_.QuadraticMap ℤ M N :=
  .ofPolar f (map_zsmul_of_parallelogram (map_zero_of_parallelogram htwo hf) hf)
    (polar_add_left_of_parallelogram htwo hf)
    (polar_zsmul_left_of_parallelogram hf (map_zero_of_parallelogram htwo hf))

-- Stated at the level of functions rather than only pointwise because `QuadraticMap.polar` takes
-- the function as its argument: this is the form that rewrites `polar ⇑(ofParallelogram htwo hf)`
-- into `polar f` and so reaches Mathlib's polar API.
/-- `ofParallelogram` coerces back to the function it was built from. -/
@[simp]
theorem coe_ofParallelogram : (ofParallelogram htwo hf : M → N) = f := by
  funext x
  simp [ofParallelogram]

/-- `ofParallelogram` evaluated at a point is the original function there. -/
@[simp]
theorem ofParallelogram_apply (x : M) : ofParallelogram htwo hf x = f x := by
  simp

end QuadraticMap

end TauCeti
