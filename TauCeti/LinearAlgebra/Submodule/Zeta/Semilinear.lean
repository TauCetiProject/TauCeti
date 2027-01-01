/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Zeta

import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The submodule zeta function under semilinear equivalences

An equivalence of modules over isomorphic rings identifies their submodules and preserves the
index of a submodule, so it preserves the submodule zeta function `Module.submoduleZeta`. In
particular the zeta function `ζ_R(s) = ∑_I [R : I]^(-s)` of a ring `R`, the sum over its left ideals
`I` of finite index, depends only on the isomorphism class of `R`. This allows the zeta function of
a ring of integers to be computed in an explicit presentation of that ring.

For a linear equivalence of modules over one ring this is `Module.submoduleZeta_congr`.
-/

public section

/-- A semilinear equivalence over a ring isomorphism preserves the submodule zeta function. -/
theorem LinearEquiv.submoduleZeta_eq_of_semilinear {R S M N : Type*} [Ring R] [Ring S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : M ≃ₛₗ[σ] N) (s : ℕ) :
    Module.submoduleZeta R M s = Module.submoduleZeta S N s := by
  have : RingHomSurjective σ := .invPair (σ₂ := σ')
  -- Taking preimages under `e` matches the submodules of `N` with those of `M`.
  let o : Submodule S N ≃o Submodule R M := (Submodule.orderIsoMapComap e).symm
  have ho (J : Submodule S N) : (o J).cardQuot = J.cardQuot := by
    rw [Submodule.orderIsoMapComap_symm_apply]
    exact Submodule.cardQuot_comap_of_surjective e.surjective J
  let E : {J : Submodule S N // J.cardQuot ≠ 0} ≃ {I : Submodule R M // I.cardQuot ≠ 0} :=
    o.toEquiv.subtypeEquiv fun J ↦ by simp [ho]
  rw [Module.submoduleZeta_def, Module.submoduleZeta_def, ← E.tsum_eq]
  exact tsum_congr fun J ↦ by simp [E, ho]

/-- **Isomorphic rings have the same zeta function.** If `R ≃+* S`, the sums of `[R : I]^(-s)` over
the left ideals `I` of finite index of `R` and of `[S : J]^(-s)` over those of `S` agree. -/
theorem RingEquiv.submoduleZeta_self_eq {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (s : ℕ) :
    Module.submoduleZeta R R s = Module.submoduleZeta S S s := by
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.symm (e : R →+* S) (e.symm : S →+* R)
  exact e.toSemilinearEquiv.submoduleZeta_eq_of_semilinear s
