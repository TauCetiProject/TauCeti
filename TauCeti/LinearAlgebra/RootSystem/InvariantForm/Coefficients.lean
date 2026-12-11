/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Basis
public import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice

/-!
# The canonical root form on simple-root coefficients and fundamental weights

For a base `b` of a finite root system, the canonical root form `P.RootForm` reads off simple-root
coefficients: against the fundamental weight `ϖ_i` (a fundamental coweight of the coroot flip
`b.flip`) it gives `2 (α_r, ϖ_i) = (α_i, α_i) [α_r : α_i]`, and the coefficients of a coroot
`α_r^∨` in the simple coroots are those of `α_r` rescaled by root lengths,
`(α_r, α_r) [α_r^∨ : α_i^∨] = (α_i, α_i) [α_r : α_i]`.

## Main results

* `RootPairing.flip_root'`: the root functionals of the coroot flip are the coroot functionals.
* `RootPairing.InvariantForm.apply_weylGroup_smul_left`: moving a Weyl group element across an
  invariant form.
* `RootPairing.Base.coroot'_fundamentalCoweightBasis_flip`: the fundamental weights are dual to
  the simple coroots.
* `RootPairing.Base.two_mul_rootForm_fundamentalWeight`: the root form against a fundamental
  weight.
* `RootPairing.Base.rootForm_mul_rootCoefficients_flip`: coroot coefficients from root
  coefficients.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N}

variable (P) in
/-- The root functionals of the coroot flip are the coroot functionals. -/
@[simp]
theorem flip_root' (i : ι) : P.flip.root' i = P.coroot' i := by
  ext x
  simp only [root', coroot', flip_toLinearMap, flip_root, LinearMap.flip_apply]

/-- An invariant form moves a Weyl group element `g` from its first argument to its second as
`g⁻¹`. -/
theorem InvariantForm.apply_weylGroup_smul_left (B : P.InvariantForm) (g : P.weylGroup)
    (u v : M) : B.form (g • u) v = B.form u (g⁻¹ • v) := by
  rw [← InvariantForm.apply_weylGroup_smul P (B := B) g u (g⁻¹ • v), smul_inv_smul]

namespace Base

variable (b : P.Base)

/-- The fundamental weights `ϖ_i` (the fundamental coweights of the coroot flip `b.flip`) are dual
to the simple coroots: `⟨ϖ_i, α_j^∨⟩ = δ_{ji}`. -/
theorem coroot'_fundamentalCoweightBasis_flip [P.IsRootSystem] [DecidableEq ι] (j i : b.support) :
    P.coroot' j (b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm i)) =
      if j = i then 1 else 0 := by
  have hj : ((b.flipSupportEquiv.symm j : b.flip.support) : ι) = j := by
    rw [← b.coe_flipSupportEquiv_apply, Equiv.apply_symm_apply]
  rw [← P.flip_root', ← hj, b.flip.root'_fundamentalCoweightBasis]
  exact if_congr b.flipSupportEquiv.symm.injective.eq_iff rfl rfl

variable [CharZero R] [Fintype ι]

/-- **The root form against a fundamental weight** reads off a simple-root coefficient:
`2 (α_r, ϖ_i) = (α_i, α_i) [α_r : α_i]`, where the fundamental weight `ϖ_i` is the fundamental
coweight of the coroot flip `b.flip`. -/
theorem two_mul_rootForm_fundamentalWeight [P.IsRootSystem] (r : ι) (i : b.support) :
    2 * P.RootForm (P.root r) (b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm i)) =
      P.RootForm (P.root i) (P.root i) * (b.rootCoefficients r i : R) := by
  classical
  let ω := b.flip.fundamentalCoweightBasis (b.flipSupportEquiv.symm i)
  have hterm (k : b.support) : 2 * P.RootForm (P.root k) ω =
      if k = i then P.RootForm (P.root i) (P.root i) else 0 := by
    -- `P.flip.CorootForm` is `P.RootForm` and `P.flip.coroot` is `P.root` by definition.
    have h2 : 2 * P.RootForm (P.root k) ω =
        P.RootForm (P.root k) (P.root k) * P.flip.root' k ω :=
      P.flip.two_mul_corootForm_coroot_apply k ω
    rw [h2, P.flip_root', b.coroot'_fundamentalCoweightBasis_flip]
    split_ifs with hki
    · rw [hki, mul_one]
    · rw [mul_zero]
  have hsum : P.root r = ∑ k : b.support, (b.rootCoefficients r k : R) • P.root (k : ι) := by
    simpa only [Int.cast_smul_eq_zsmul] using (b.sum_rootCoefficients_smul_root r).symm
  rw [hsum, map_sum, LinearMap.sum_apply, Finset.mul_sum, Finset.sum_eq_single i]
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm, hterm, ite_eq_left rfl,
      mul_comm]
  · intro k _ hk
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm, hterm, ite_eq_right hk,
      mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- **Coroot coefficients from root coefficients**: the coefficient of `α_i^∨` in a coroot
`α_r^∨` is that of `α_i` in `α_r` rescaled by root lengths,
`(α_r, α_r) [α_r^∨ : α_i^∨] = (α_i, α_i) [α_r : α_i]`. -/
theorem rootForm_mul_rootCoefficients_flip (r : ι) (i : b.support) :
    P.RootForm (P.root r) (P.root r) * (b.flip.rootCoefficients r (b.flipSupportEquiv.symm i) : R) =
      P.RootForm (P.root (i : ι)) (P.root (i : ι)) * (b.rootCoefficients r i : R) := by
  classical
  let e := b.flipSupportEquiv
  have he (k : b.support) : ((e.symm k : b.flip.support) : ι) = k := by
    rw [← b.coe_flipSupportEquiv_apply, Equiv.apply_symm_apply]
  have hcor : P.coroot r =
      ∑ k : b.support, (b.flip.rootCoefficients r (e.symm k) : R) • P.coroot (k : ι) := by
    have h := (b.flip.sum_rootCoefficients_smul_root r).symm
    rw [← e.symm.sum_comp] at h
    simpa only [Int.cast_smul_eq_zsmul, P.flip_root, he] using h
  have hroot : P.root r = ∑ k : b.support, (b.rootCoefficients r k : R) • P.root (k : ι) := by
    simpa only [Int.cast_smul_eq_zsmul] using (b.sum_rootCoefficients_smul_root r).symm
  have hpol : (2 : R) • P.Polarization (P.root r) =
      ∑ k : b.support, (P.RootForm (P.root r) (P.root r) *
        (b.flip.rootCoefficients r (e.symm k) : R)) • P.coroot (k : ι) := by
    rw [two_smul R, ← two_nsmul, ← P.rootForm_self_smul_coroot r, hcor, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  have hpol2 : (2 : R) • P.Polarization (P.root r) =
      ∑ k : b.support, (P.RootForm (P.root (k : ι)) (P.root (k : ι)) *
        (b.rootCoefficients r k : R)) • P.coroot (k : ι) := by
    rw [hroot, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [LinearMap.map_smul, smul_comm (2 : R), two_smul R, ← two_nsmul,
        ← P.rootForm_self_smul_coroot (k : ι), smul_smul, mul_comm (P.RootForm _ _)]
  have hzero : ∑ k : b.support,
      (P.RootForm (P.root r) (P.root r) * (b.flip.rootCoefficients r (e.symm k) : R) -
        P.RootForm (P.root (k : ι)) (P.root (k : ι)) * (b.rootCoefficients r k : R)) •
        P.coroot (k : ι) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hpol, ← hpol2, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndepOn_coroot _ hzero i)

end Base

end RootPairing
