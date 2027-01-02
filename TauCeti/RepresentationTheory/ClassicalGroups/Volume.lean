/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Exterior.Power
public import TauCeti.RepresentationTheory.ClassicalGroups.Restriction

/-!
# The determinant form preserved by the special linear group

This file applies the determinant transformation law to matrices of determinant one, giving the
invariant alternating form required for the standard representation of `SL(n, k)`.

The same computation, read on the top exterior power rather than on the determinant form, says
that the volume element `e₁ ∧ ⋯ ∧ eₙ` of `⋀[k]^n (Fin n → k)` is an invariant vector: the top
exterior power of the standard representation of `SL(n, k)` is the trivial one-dimensional
representation. (The volume *form* is the alternating covector `Matrix.detRowAlternating`; the
volume element is the multivector dual to it.)

## Main definitions

* `TauCeti.topExtPowerSLEquivTrivial` identifies the top exterior power of the standard
  representation of the special linear group with the trivial representation.

## Main results

* `TauCeti.detRowAlternating_stdSLRep` states the invariance of the determinant form under the
  standard representation of the special linear group.
* `TauCeti.detRowAlternating_compLinearMap_stdSLRep_comp` gives the same invariance after
  restriction along a homomorphism.
* `TauCeti.stdSLRep_exteriorPower_self_apply` says the special linear group acts trivially on the
  top exterior power.

-/

public section

namespace TauCeti

open Matrix

universe u

variable (k : Type u) (n : ℕ)

section CommRing

variable [CommRing k]

/-- The standard action of `SL(n, k)` preserves the standard-basis determinant form.

This is deliberately not a `simp` lemma: `stdSLRep_apply` already rewrites `stdSLRep k n g` to
`Matrix.mulVecLin ↑g`, so the left-hand side here is not in `simp` normal form and the rewrite
could never fire. Use `Matrix.detRowAlternating_mulVec` for the `simp`-normal statement. -/
theorem detRowAlternating_stdSLRep (g : Matrix.SpecialLinearGroup (Fin n) k)
    (v : Fin n → Fin n → k) :
    Matrix.detRowAlternating (fun i => stdSLRep k n g (v i)) =
      Matrix.detRowAlternating v := by
  simpa only [stdSLRep_apply_apply, g.det_coe, one_mul] using
    Matrix.detRowAlternating_mulVec (ι := Fin n) (g : Matrix (Fin n) (Fin n) k) v

/-- Restricting the standard representation along `f` preserves the determinant form, since
each matrix `f g` has determinant one. -/
theorem detRowAlternating_compLinearMap_stdSLRep_comp {G : Type*} [MulOneClass G]
    (f : G →* Matrix.SpecialLinearGroup (Fin n) k) (g : G) :
    Matrix.detRowAlternating.compLinearMap ((stdSLRep k n).comp f g) =
      Matrix.detRowAlternating := by
  rw [MonoidHom.comp_apply]
  ext v
  rw [AlternatingMap.compLinearMap_apply]
  exact detRowAlternating_stdSLRep k n (f g) v

/-- The special linear group acts trivially on the top exterior power of the standard
representation: a matrix acts there by its determinant, which is one.

As with `TauCeti.detRowAlternating_stdSLRep`, this is deliberately not a `simp` lemma:
`Representation.exteriorPower_apply` and `stdSLRep_apply` already rewrite the left-hand side to
`exteriorPower.map n (Matrix.mulVecLin ↑g)`, so it is not in `simp` normal form and the rewrite
could never fire. -/
theorem stdSLRep_exteriorPower_self_apply (g : Matrix.SpecialLinearGroup (Fin n) k) :
    (stdSLRep k n).exteriorPower n g = LinearMap.id := by
  rw [Representation.exteriorPower_apply, stdSLRep_apply,
    (Pi.basisFun k (Fin n)).map_exteriorPower_top_eq_det_smul, Matrix.det_mulVecLin,
    g.det_coe, one_smul]

/-- **The volume element is invariant**: the top exterior power of the standard representation of
`SL(n, k)` is the trivial one-dimensional representation. -/
noncomputable def topExtPowerSLEquivTrivial : ((stdSLRep k n).exteriorPower n).Equiv
      (Representation.trivial k (Matrix.SpecialLinearGroup (Fin n) k) k) :=
  .mk ((Pi.basisFun k (Fin n)).exteriorPowerTopEquiv) fun g ↦ by
    rw [stdSLRep_exteriorPower_self_apply]
    ext x
    simp [Representation.isTrivial_def]

/-- The underlying linear equivalence of `TauCeti.topExtPowerSLEquivTrivial` is the top-degree
identification of the exterior power with the scalars. -/
@[simp]
theorem topExtPowerSLEquivTrivial_toLinearEquiv : (topExtPowerSLEquivTrivial k n).toLinearEquiv =
      (Pi.basisFun k (Fin n)).exteriorPowerTopEquiv :=
  (rfl)

/-- The identification sends a wedge of `n` vectors to the determinant of the matrix they form. -/
@[simp]
theorem topExtPowerSLEquivTrivial_apply_ιMulti (v : Fin n → (Fin n → k)) :
    topExtPowerSLEquivTrivial k n (exteriorPower.ιMulti k n v) = (Matrix.of v).det := by
  rw [← Representation.Equiv.coe_toIntertwiningMap,
    ← Representation.Equiv.toLinearEquiv_apply, topExtPowerSLEquivTrivial_toLinearEquiv,
    Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Pi.basisFun_det_apply]

end CommRing

end TauCeti
