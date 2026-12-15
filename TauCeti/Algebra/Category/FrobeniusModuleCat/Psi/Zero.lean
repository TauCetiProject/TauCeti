/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Psi.Basic

/-!
# The `ψ = 0` decomposition of a linearized Frobenius module

Let `M` be a linearized Frobenius module over `(S, σ)` with Frobenius `F`, and let `ψ = M.psi r`
be its operator `ψ` along a scalar `ψ` `r`. Both `F` and `ψ` are additive but not `S`-linear;
since `F (a • m) = σ a • F m` and `ψ (σ a • x) = a • ψ x`, both are linear over the fixed ring
`S^{σ = 1}`. This file records `ψ` as an `S^{σ = 1}`-linear endomorphism, the counterpart of
`TauCeti.FrobeniusModuleCat.fixedRingFrobenius`, so that the theory of linear endomorphisms
applies to it, for instance the `ψ` complex `Module.End.psiComplex`.

When `r 1 = 1`, `ψ` is a left inverse of `F`, so `M` is the direct sum of `F(M)` and the kernel
`M^{ψ = 0}` of `ψ` (`LinearMap.isCompl_range_ker_of_leftInverse` in
`TauCeti.LinearAlgebra.LinearMap.Comp`, applied to
`TauCeti.FrobeniusModuleCat.leftInverse_fixedRingPsi_fixedRingFrobenius`), and `1 - F ∘ ψ` is the
projection onto `M^{ψ = 0}` along `F(M)` (`LinearMap.projection_ker_range_of_comp_eq_id` in
`TauCeti.LinearAlgebra.Projection.LeftInverse`).

## Main definitions

* `TauCeti.FrobeniusModuleCat.fixedRingPsi`: the operator `ψ` as an `S^{σ = 1}`-linear
  endomorphism.

## Main results

* `TauCeti.FrobeniusModuleCat.leftInverse_fixedRingPsi_fixedRingFrobenius`: if `r 1 = 1`, then
  `ψ ∘ F = id` as `S^{σ = 1}`-linear endomorphisms.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), Definition 2.2.6.
-/

public section

universe u

namespace TauCeti.FrobeniusModuleCat

variable {S : Type u} [CommRing S] {σ : S →+* S}
  (r : (ModuleCat.restrictScalars σ).obj (ModuleCat.of S S) →ₗ[S] S) (M : FrobeniusModuleCat σ)

/-- The operator `ψ` of a linearized Frobenius module as an endomorphism linear over the fixed
ring `S^{σ = 1}`, which it is because `ψ (σ a • x) = a • ψ x`. -/
noncomputable def fixedRingPsi : Module.End (σ.eqLocus (RingHom.id S)) M.carrier where
  toFun := M.psi r
  map_add' := (M.psi r).hom.map_add
  map_smul' a m := by
    have ha : σ a = a := a.prop
    simpa only [Subring.smul_def, ha, RingHom.id_apply] using M.psi_smul r a m

@[simp]
theorem fixedRingPsi_apply (m : M.carrier) : M.fixedRingPsi r m = M.psi r m := (rfl)

/-- If `r 1 = 1`, then `ψ` is a left inverse of the Frobenius, as `S^{σ = 1}`-linear
endomorphisms. -/
theorem leftInverse_fixedRingPsi_fixedRingFrobenius (h : r (1 : S) = 1) :
    Function.LeftInverse (M.fixedRingPsi r) M.fixedRingFrobenius := fun m ↦ by
  rw [fixedRingPsi_apply, fixedRingFrobenius_apply, M.leftInverse_psi_frobenius r h m]

end TauCeti.FrobeniusModuleCat
