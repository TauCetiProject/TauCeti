/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.KottwitzInvariant
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
import TauCeti.NumberTheory.HeckeStacks.ADLV.Framing
import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.IwahoriWeyl

/-!
# The Kottwitz obstruction for affine Deligne–Lusztig sets of `GL_n`

Let `L` be a commutative ring with an endomorphism `σ` and a `σ`-invariant valuation `v` with values
in `ℤᵐ⁰`, and let `u` be a unit of `L` with `v u = exp (-1)`. Let `I` be a subgroup of `GL_n(L)`
which consists of images of invertible matrices over a ring `O` on which `v ≤ 1`, for instance an
Iwahori subgroup. For `w = (x, r)` in `ℤ ^ n ⋊ S_n` let `X_w(b)` be the affine Deligne–Lusztig set
at level `I` of the monomial lift of `w` for `u` (`TauCeti.GeneralLinear.iwahoriWeylLift`).

The Kottwitz invariant, the order of the determinant, is trivial on `I`. So if `X_w(b)` is nonempty,
the Kottwitz invariant of `b` is that of the lift of `w`, which is `-∑ x i`.

## Main results

* `TauCeti.ADLV.kottwitzInvariant_eq_of_affineDeligneLusztigPoints_nonempty`: the Kottwitz
  obstruction to nonemptiness.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §6.
-/

public section

open Equiv Matrix MonoidHom SemidirectProduct TauCeti.GeneralLinear
open scoped MatrixGroups WithZero

namespace TauCeti.ADLV

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [CommRing L] {σ : L →+* L} {v : Valuation L ℤᵐ⁰}
  {u : Lˣ} {b : GL ι L}

/-- **The Kottwitz obstruction.** Let `I` be a subgroup of `GL_n(L)` which consists of images of
invertible matrices over a ring `O` on which `v ≤ 1`. If `X_w(b)` is nonempty at level `I` for
`w = (x, r)`, the Kottwitz invariant of `b` is `-∑ x i`. -/
theorem kottwitzInvariant_eq_of_affineDeligneLusztigPoints_nonempty {O : Type*} [CommRing O]
    [Algebra O L] (hv : ∀ x, v (σ x) = v x) (hvO : ∀ x, v (algebraMap O L x) ≤ 1)
    (hvu : v u = WithZero.exp (-1)) {I : Subgroup (GL ι L)}
    (hI : I ≤ (GeneralLinearGroup.map (algebraMap O L)).range)
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι}
    (h : (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
      (iwahoriWeylLift u w)).Nonempty) :
    TwistedConjClasses.kottwitzInvariant hv (.mk _ b) = -∑ i, (w.left i).toAdd := by
  obtain ⟨x, hx⟩ := exists_twistedConjugate_eq_of_nonempty (κ := GeneralLinearGroup.kottwitzHom v)
    (τ := .id _) (MonoidHom.ext fun x ↦ GeneralLinearGroup.kottwitzHom_map hv x)
    (hI.trans (GeneralLinearGroup.range_map_le_ker_kottwitzHom hvO)) h
  rw [twistedConjugate_apply, MonoidHom.id_apply, mul_right_comm, inv_mul_cancel, one_mul] at hx
  rw [TwistedConjClasses.kottwitzInvariant_mk, ← GeneralLinearGroup.toAdd_kottwitzHom_apply, hx,
    GeneralLinearGroup.toAdd_kottwitzHom_apply, ← TwistedConjClasses.kottwitzInvariant_mk hv,
    TwistedConjClasses.kottwitzInvariant_mk_iwahoriWeylLift hv hvu]

end TauCeti.ADLV
