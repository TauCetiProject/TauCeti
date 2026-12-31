/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.NumberTheory.HeckeRing.Commutativity
public import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose

/-!
# Double-coset Hecke rings over valuation subrings

For a valuation subring `O` of a field `F`, put `K = GL_n(O)`. A double coset in `GL_n(F)`
can contain infinitely many left cosets. The commensurator of `K` gives the largest Hecke
pair at this level. Its Hecke ring is commutative over any commutative semiring.

In fact the argument applies to every Hecke monoid at this level. Transposition fixes each
double coset by `ValuationSubring.exists_inverseTranspose_inv_mem_doubleCoset`, so it preserves
the monoid even when inversion does not. This permits Shimura's criterion to be applied
directly to the double-coset product.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions* (1971),
  Proposition 3.8.
* J. Tits, *Reductive groups over local fields*, Corvallis (1979), §3.3.3.
-/

public section

open Matrix Matrix.GeneralLinearGroup HeckeRing.GLn DoubleCoset
open scoped HeckeCosetModule

namespace ValuationSubring

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n] (O : ValuationSubring F)

/-- The double-coset Hecke ring at level `GL_n(O)` is commutative for every Hecke monoid,
in particular for the commensurator of `GL_n(O)`. -/
noncomputable instance commSemiringIntegralGLHeckeRing {A : Type*} [CommSemiring A]
    {Δ : Submonoid (GL n F)} [IsHeckeTriple Δ (integralGL O F n) (integralGL O F n)] :
    CommSemiring (𝕋 Δ (integralGL O F n) A) where
  mul_comm := by
    have hτ (g : GL n F) :
        (transposeMulEquiv n g).unop ∈ doubleCoset g (integralGL O F n) (integralGL O F n) := by
      rw [unop_transposeMulEquiv_eq_inverseTranspose_inv, mem_doubleCoset]
      exact O.exists_inverseTranspose_inv_mem_doubleCoset g
    let τ : HeckeAntiInvolution Δ (integralGL O F n) :=
      HeckeAntiInvolution.ofAmbient (transposeMulEquiv (R := F) n).toMonoidHom
        transposeMulEquiv_transposeMulEquiv (fun _ hg ↦ transposeMulEquiv_mem_integralGL hg)
        (fun g hg ↦ IsHeckeTriple.mem_of_mem_doubleCoset hg (hτ g))
    refine HeckeCosetModule.mul_comm_of_antiInvolution A τ ?_
    intro D
    induction D using HeckeCoset.induction with
    | h g =>
      rw [HeckeAntiInvolution.onHeckeCoset_mk]
      apply HeckeCoset.mk_eq_mk_of_mem
      have hbar : τ.bar (g : GL n F) g.property = (transposeMulEquiv n (g : GL n F)).unop :=
        HeckeAntiInvolution.ofAmbient_bar _ _ _ _ _ _
      simpa only [hbar] using hτ (g : GL n F)

end ValuationSubring
