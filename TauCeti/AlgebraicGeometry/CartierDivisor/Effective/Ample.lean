/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import TauCeti.AlgebraicGeometry.Morphisms.Proper.Basic

/-!
# Positive powers of ample classes are effective

Let `X` be an integral scheme with more than one point, universally closed over a field `k`
(for instance proper over `k`). For every ample line-bundle class `a` on `X`, some positive power
`a ^ n` is the line-bundle class of a nonzero effective Cartier divisor
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_isEffective_toLineBundleClass_eq_pow`).

By ampleness some power `a ^ n` is the class of a line bundle `L` with a global section `s` whose
nonvanishing locus is affine and nonempty. The zero locus of `s` is an effective Cartier divisor
of class `a ^ n` (`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isEffectiveCartier_of_ne_zero`).
If that divisor were zero, then `L` would be trivial, so `s` would vanish nowhere, because the
global functions on `X` form a field. Then `X` itself would be affine, which is impossible for a
connected scheme with more than one point universally closed over a field
(`AlgebraicGeometry.IsAffineOpen.ne_top_of_universallyClosed`).

This supplies effective representatives for intersection-theoretic positivity of ample classes,
for instance on surfaces.

## References

* [The Stacks Project, Lemma 33.44.14, Tag 0B5X](https://stacks.math.columbia.edu/tag/0B5X),
  whose proof uses the same affine nonvanishing locus argument on a proper curve.
* The effective representative construction follows `exists_effectiveCartier_pow_ne_top` in
  [QPainleve's LineBundle/Ample.lean](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/LineBundle/Ample.lean)
  (Apache 2.0).
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [Nontrivial X]

/-- **Some positive power of an ample class is the class of a nonzero effective Cartier divisor.**
Here `X` is an integral scheme with more than one point, universally closed over a field `k`, such
as an integral proper scheme of positive dimension over `k`, with structure morphism `f`. -/
theorem IsAmple.exists_isEffective_toLineBundleClass_eq_pow {a : LineBundleClass X}
    (ha : a.IsAmple) (f : X ⟶ Spec (.of k)) [UniversallyClosed f] :
    ∃ n : ℕ, 0 < n ∧ ∃ D : Scheme.CartierDivisor X,
      D.IsEffective ∧ D ≠ 0 ∧ D.toLineBundleClass = a ^ n := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨n, hn, L, hL, s, hx, hs⟩ := ha.exists_isAffineOpen_nonvanishingLocus x
  have hs₀ : s ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨I, hI, hIL⟩ := L.exists_isEffectiveCartier_of_ne_zero s hs₀
  have hclass : hI.toCartierDivisor.toLineBundleClass = LineBundleClass.mk L := by
    rw [hI.toLineBundleClass_toCartierDivisor, hIL, inv_inv]
  refine ⟨n, hn, hI.toCartierDivisor, hI.isEffective_toCartierDivisor, fun h₀ ↦ ?_,
    hclass.trans hL⟩
  -- A zero divisor would make `L` trivial, so `s` would vanish nowhere and `X` would be affine.
  rw [h₀, Scheme.CartierDivisor.toLineBundleClass_zero] at hclass
  refine hs.ne_top_of_universallyClosed f ?_
  refine (InvertibleSheaf.nonvanishingLocus_eq_bot_or_eq_top_of_isField_of_mk_eq_one
    (isField_of_universallyClosed k f) hclass.symm s).resolve_left fun hbot ↦ ?_
  simp [hbot] at hx

end TauCeti.AlgebraicGeometry.LineBundleClass
