/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import TauCeti.Algebra.Ring.CayleyChart
import Mathlib.Tactic.LinearCombination

/-!
# The Cayley transform for a bilinear form

Let `B` be a bilinear form on a module `M` over a commutative ring `R`. The **Cayley transform**
of an endomorphism `h` with `1 + h` invertible is

`C = (1 - h)(1 + h)⁻¹` (`TauCeti.cayleyCoord 1 h`).

Writing `v = (1 + h) u` and `w = (1 + h) u'`, so that `C v = (1 - h) u` and `C w = (1 - h) u'`,

`B (C v) w + B v (C w) = 2 (B u u' - B (h u) (h u'))`.

So when `2` is a unit, `h` preserves `B` exactly when `C` is skew-adjoint for `B`, an element of
`skewAdjointLieSubalgebra B`
(`LinearMap.BilinForm.cayleyCoord_one_mem_skewAdjointLieSubalgebra_iff`). Conversely, for `X`
skew-adjoint with `1 + X` invertible, `B ((1 - X) u) ((1 - X) u') = B ((1 + X) u) ((1 + X) u')`,
so the Cayley transform of `X` preserves `B`, with no hypothesis on `2`
(`LinearMap.BilinForm.forall_apply_cayleyCoord_one_apply_eq`). These are the basis-free forms of
`Matrix.star_cayleyCoord_one_mul_add_mul_cayleyCoord_one` and
`Matrix.star_cayleyCoord_one_mul_mul_cayleyCoord_one`. For a symplectic form they say that the
Cayley transform exchanges the linear symplectic maps `h` with `1 + h` invertible and the elements
`X` of `sp(V, ω)` with `1 + X` invertible; through the linear diagonal chart
`TauCeti.SymplecticForm.diagonalChart` this is the statement that the graph of `h` is isotropic
exactly when its image, the graph of `a ↦ ω(2 C a, ·)`, is the graph of a symmetric pairing.

## Main results

* `LinearMap.BilinForm.cayleyCoord_one_mem_skewAdjointLieSubalgebra_iff`: if `2` and `1 + h` are
  units, `h` preserves `B` exactly when its Cayley transform is skew-adjoint for `B`.
* `LinearMap.BilinForm.forall_apply_cayleyCoord_one_apply_eq`: the Cayley transform of a
  skew-adjoint `X` with `1 + X` invertible preserves `B`.

## References

* H. Weyl, *The Classical Groups*, Princeton University Press, 1939, Chapter II, §10 (Cayley's
  rational parametrization).
-/

public section

open TauCeti

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M}
  {h : Module.End R M}

/-- The Cayley transform sends `(1 + h) u` to `(1 - h) u`. -/
private lemma cayleyCoord_one_apply_add_apply (hh : IsUnit (1 + h)) (u : M) :
    cayleyCoord 1 h (u + h u) = u - h u := by
  simpa using congrArg (fun f : Module.End R M ↦ f u) (cayleyCoord_mul_add hh)

/-- **Form-preserving endomorphisms are the Cayley transforms of skew-adjoint ones.** If `2` and
`1 + h` are units, `h` preserves `B` exactly when its Cayley transform `(1 - h)(1 + h)⁻¹` is
skew-adjoint for `B`. -/
theorem cayleyCoord_one_mem_skewAdjointLieSubalgebra_iff (h2 : IsUnit (2 : R))
    (hh : IsUnit (1 + h)) :
    cayleyCoord 1 h ∈ skewAdjointLieSubalgebra B ↔ ∀ v w, B (h v) (h w) = B v w := by
  have hs := ((Module.End.isUnit_iff _).1 hh).2
  -- On `v = (1 + h) u` and `w = (1 + h) u'` the skew-adjointness defect is
  -- `2 (B u u' - B (h u) (h u'))`.
  have key (u u' : M) : B (cayleyCoord 1 h (u + h u)) (u' + h u') +
      B (u + h u) (cayleyCoord 1 h (u' + h u')) = 2 * (B u u' - B (h u) (h u')) := by
    simp only [cayleyCoord_one_apply_add_apply hh, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply]
    ring
  refine (LinearMap.mem_skewAdjointSubmodule _).trans ⟨fun hC u u' ↦ ?_, fun hh' v w ↦ ?_⟩
  · have hC' := hC (u + h u) (u' + h u')
    rw [Pi.neg_apply, map_neg, ← add_eq_zero_iff_eq_neg, key, h2.mul_right_eq_zero,
      sub_eq_zero] at hC'
    exact hC'.symm
  · obtain ⟨u, rfl⟩ := hs v
    obtain ⟨u', rfl⟩ := hs w
    simp only [LinearMap.add_apply, one_apply_eq_self]
    rw [Pi.neg_apply, map_neg, ← add_eq_zero_iff_eq_neg, key, hh', sub_self, mul_zero]

/-- **The Cayley transform of a skew-adjoint endomorphism preserves the form.** For `X`
skew-adjoint for `B` with `1 + X` invertible, the Cayley transform `(1 - X)(1 + X)⁻¹` preserves
`B`. -/
theorem forall_apply_cayleyCoord_one_apply_eq {X : Module.End R M}
    (hX : X ∈ skewAdjointLieSubalgebra B) (h1 : IsUnit (1 + X)) :
    ∀ v w, B (cayleyCoord 1 X v) (cayleyCoord 1 X w) = B v w := by
  intro v w
  obtain ⟨u, rfl⟩ := ((Module.End.isUnit_iff _).1 h1).2 v
  obtain ⟨u', rfl⟩ := ((Module.End.isUnit_iff _).1 h1).2 w
  have hX' := (LinearMap.mem_skewAdjointSubmodule X).1 hX u u'
  simp only [LinearMap.add_apply, one_apply_eq_self, cayleyCoord_one_apply_add_apply h1,
    map_add, map_sub, LinearMap.sub_apply, Pi.neg_apply,
    map_neg] at hX' ⊢
  linear_combination (-2 : R) * hX'

end LinearMap.BilinForm
