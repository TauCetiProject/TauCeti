/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Companion.Basic
import TauCeti.LinearAlgebra.End.CyclicDifference
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Cyclic Frobenius modules

Let `σ` be an endomorphism of a commutative ring `S` and let `u` be a unit of `S`. The companion
system of `X ^ (h + 1) - u` is a free module of rank `h + 1` over `S` whose Frobenius `F` sends each
vector of a basis to the next one and the last one to `u` times the first. If `u` is fixed by `σ`,
eliminating all coordinates but the first identifies the kernel and the cokernel of `F - 1`, which
are the degree-zero and degree-one Frobenius cohomology of the module, with those of
`u σ ^ (h + 1) - 1` on `S`, linearly over the fixed ring `S^{σ = 1}`.

## Main definitions

* `TauCeti.FrobeniusModuleCat.cyclicModule`: the companion system of `X ^ (h + 1) - u`, with the
  basis `TauCeti.FrobeniusModuleCat.cyclicModuleBasis`.
* `TauCeti.FrobeniusModuleCat.kerCyclicModuleEquiv`: its Frobenius invariants are the kernel of
  `u σ ^ (h + 1) - 1`.
* `TauCeti.FrobeniusModuleCat.cokerCyclicModuleEquiv`: its Frobenius coinvariants are the cokernel
  of `u σ ^ (h + 1) - 1`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section II.2.
-/

public section

open Matrix

namespace TauCeti.FrobeniusModuleCat

variable {S : Type*} [CommRing S] (σ : S →+* S)

section Basis

variable {u : S} (hu : IsUnit u) (h : ℕ)

/-- **The cyclic Frobenius module of rank `h + 1`** attached to a unit `u`: the companion
system of `X ^ (h + 1) - u`. Its Frobenius sends each vector of the basis `cyclicModuleBasis` to the
next one and the last one to `u` times the first. -/
noncomputable def cyclicModule : FrobeniusModuleCat σ :=
  (MatrixDifferenceSystem.ofCompanion
    (SkewPolynomial.monomial (h + 1) 1 - SkewPolynomial.C u) h σ <| by
      simpa using hu).toFrobeniusModule

/-- The basis of the cyclic module that its Frobenius permutes cyclically, up to the factor `u`. -/
noncomputable def cyclicModuleBasis :
    Module.Basis (Fin (h + 1)) S (cyclicModule σ hu h).carrier :=
  Pi.basisFun _ _

variable {σ h}

/-- The last column of the companion matrix of `X ^ (h + 1) - c` is `(c, 0, …, 0)`. -/
private theorem neg_coeff_monomial_sub_C (c : S) (i : Fin (h + 1)) :
    -(SkewPolynomial.monomial (h + 1) 1 - SkewPolynomial.C c : SkewPolynomial S).coeff i =
      (Pi.single 0 c : Fin (h + 1) → S) i := by
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp [SkewPolynomial.coeff_monomial, i.isLt.ne]

/-- The matrix of the Frobenius of the cyclic module in `cyclicModuleBasis` is the companion matrix
with last column `(u, 0, …, 0)`. -/
theorem coe_systemMatrix_cyclicModuleBasis_inv :
    ((cyclicModule σ hu h).systemMatrix (cyclicModuleBasis σ hu h))⁻¹.val =
      Matrix.companion (Pi.single 0 u) := by
  -- By definition, `cyclicModuleBasis` is the standard basis of the realization of a system.
  refine (congrArg (fun A : GL (Fin (h + 1)) S ↦ A⁻¹.val)
    (MatrixDifferenceSystem.systemMatrix_toFrobeniusModule _)).trans ?_
  rw [inv_inv, Matrix.GeneralLinearGroup.val_mk'', SkewPolynomial.companion_def,
    funext (neg_coeff_monomial_sub_C u)]

/-- The Frobenius of the cyclic module sends each basis vector before the last to the next one. -/
@[simp]
theorem frobenius_cyclicModuleBasis_castSucc (i : Fin h) :
    (cyclicModule σ hu h).frobenius (cyclicModuleBasis σ hu h i.castSucc) =
      cyclicModuleBasis σ hu h i.succ :=
  -- By definition, `cyclicModuleBasis` is the standard basis of a companion system.
  (congrArg _ (Pi.basisFun_apply _ _ i.castSucc)).trans
    (MatrixDifferenceSystem.ofCompanion_frobenius_basis_castSucc _ _ i)

/-- The Frobenius of the cyclic module sends the last basis vector to `u` times the first. -/
@[simp]
theorem frobenius_cyclicModuleBasis_last :
    (cyclicModule σ hu h).frobenius (cyclicModuleBasis σ hu h (Fin.last h)) =
      u • cyclicModuleBasis σ hu h 0 := by
  have hsum : ∑ i : Fin (h + 1), (Pi.single 0 u : _ → S) i • Pi.basisFun S _ i =
      u • Pi.basisFun S (Fin (h + 1)) 0 := by
    simp [Pi.single_apply, -Pi.basisFun_apply]
  simp only [← neg_coeff_monomial_sub_C] at hsum
  -- By definition, `cyclicModuleBasis` is the standard basis of a companion system.
  exact ((congrArg _ (Pi.basisFun_apply _ _ (Fin.last h))).trans
    (MatrixDifferenceSystem.ofCompanion_frobenius_basis_last _ _)).trans hsum

end Basis

section Cohomology

variable {u : σ.eqLocus (RingHom.id S)} (hu : IsUnit (u : S)) (h : ℕ)

/-- The coordinates in `cyclicModuleBasis`, linear over the fixed ring. -/
private noncomputable abbrev cyclicModuleCoord :
    (cyclicModule σ hu h).carrier ≃ₗ[σ.eqLocus (RingHom.id S)] (Fin (h + 1) → S) :=
  (cyclicModuleBasis σ hu h).equivFun.restrictScalars (σ.eqLocus (RingHom.id S))

/-- In coordinates, `F - 1` for the Frobenius `F` of the cyclic module is a cyclic difference
operator. -/
private theorem cyclicModuleCoord_comp_frobeniusSubOne :
    (cyclicModuleCoord σ hu h).toLinearMap ∘ₗ (cyclicModule σ hu h).frobeniusSubOne =
      ((unitFrobenius σ).cyclicDifference u h - 1) ∘ₗ (cyclicModuleCoord σ hu h).toLinearMap := by
  refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
  have hx := congrFun ((cyclicModule σ hu h).repr_frobenius (cyclicModuleBasis σ hu h) x) i
  rw [coe_systemMatrix_cyclicModuleBasis_inv] at hx
  induction i using Fin.cases with
  | zero => simpa [Subring.smul_def] using hx
  | succ i => simpa using hx

/-- The Frobenius invariants of the cyclic module of rank `h + 1` are the kernel of
`u σ ^ (h + 1) - 1`, by the first coordinate. -/
noncomputable def kerCyclicModuleEquiv :
    LinearMap.ker (cyclicModule σ hu h).frobeniusSubOne ≃ₗ[σ.eqLocus (RingHom.id S)]
      LinearMap.ker (u • unitFrobenius σ ^ (h + 1) - 1) :=
  (LinearMap.kerEquivOfComp _ _ (cyclicModuleCoord_comp_frobeniusSubOne σ hu h)).trans
    (Module.End.cyclicFixedEquiv _ _ _)

/-- The Frobenius coinvariants of the cyclic module of rank `h + 1` are the cokernel of
`u σ ^ (h + 1) - 1`: the class of the vector with coordinates `y` corresponds to the class of
`∑ i, u σ ^ (h + 1 - i) y_i`, and the class of `m` times the first basis vector to the class
of `m`. -/
noncomputable def cokerCyclicModuleEquiv :
    ((cyclicModule σ hu h).carrier ⧸ LinearMap.range (cyclicModule σ hu h).frobeniusSubOne)
      ≃ₗ[σ.eqLocus (RingHom.id S)] S ⧸ LinearMap.range (u • unitFrobenius σ ^ (h + 1) - 1) :=
  (LinearMap.cokerEquivOfComp _ _ (cyclicModuleCoord_comp_frobeniusSubOne σ hu h)).trans
    (Module.End.cyclicCokerEquiv _ _ _)

variable {σ h}

@[simp]
theorem coe_kerCyclicModuleEquiv_apply
    (x : LinearMap.ker (cyclicModule σ hu h).frobeniusSubOne) :
    (kerCyclicModuleEquiv σ hu h x : S) = (cyclicModuleBasis σ hu h).repr x.val 0 := by
  simp [kerCyclicModuleEquiv]

/-- The coordinate of index `i` of the invariant vector attached to `r` is `σ ^ i r`. -/
@[simp]
theorem repr_kerCyclicModuleEquiv_symm_apply
    (r : LinearMap.ker (u • unitFrobenius σ ^ (h + 1) - 1)) (i : Fin (h + 1)) :
    (cyclicModuleBasis σ hu h).repr ((kerCyclicModuleEquiv σ hu h).symm r).val i =
      (unitFrobenius σ ^ (i : ℕ)) (r : S) := by
  obtain ⟨x, rfl⟩ := (kerCyclicModuleEquiv σ hu h).surjective r
  rw [LinearEquiv.symm_apply_apply, coe_kerCyclicModuleEquiv_apply]
  have hx := Module.End.eq_pow_apply_zero_of_mem_ker_cyclicDifference_sub_one _ _ _
    (LinearMap.kerEquivOfComp _ _ (cyclicModuleCoord_comp_frobeniusSubOne σ hu h) x).property i
  simpa only [LinearMap.coe_kerEquivOfComp_apply, LinearEquiv.restrictScalars_apply,
    Module.Basis.equivFun_apply] using hx

@[simp]
theorem cokerCyclicModuleEquiv_mk (y : (cyclicModule σ hu h).carrier) :
    cokerCyclicModuleEquiv σ hu h (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (∑ i : Fin (h + 1),
        u • (unitFrobenius σ ^ (h + 1 - (i : ℕ))) ((cyclicModuleBasis σ hu h).repr y i)) := by
  simp [cokerCyclicModuleEquiv]

@[simp]
theorem cokerCyclicModuleEquiv_symm_mk (m : S) :
    (cokerCyclicModuleEquiv σ hu h).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (m • cyclicModuleBasis σ hu h 0) := by
  have hm : (cyclicModuleBasis σ hu h).equivFun (m • cyclicModuleBasis σ hu h 0) =
      Pi.single 0 m := by
    ext i
    simp [Finsupp.single_apply, Pi.single_apply]
  rw [LinearEquiv.symm_apply_eq]
  -- Read the class of `(m, 0, …, 0)` as the preimage of the class of `m`, not as a sum.
  simp [cokerCyclicModuleEquiv, hm, ← Module.End.cyclicCokerEquiv_symm_mk,
    -Module.End.cyclicCokerEquiv_mk]

end Cohomology

end TauCeti.FrobeniusModuleCat
