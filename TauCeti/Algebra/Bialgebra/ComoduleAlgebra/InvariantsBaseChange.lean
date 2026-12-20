/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.ScalarExtension
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Basic

import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Invariants that commute with every change of coefficients

Let `A` be a comodule algebra over a bialgebra `H` over a commutative ring `R`. Neither `A` nor `H`
has to be commutative. The algebra of invariants is the kernel of the first Hochschild differential
`a ↦ coact a - a ⊗ 1`. This file compares the invariants of `S ⊗ A` with `S ⊗ A^{co H}` for every
coefficient algebra `S`. If the cokernel of this differential is flat, then the canonical map from
`S ⊗ A^{co H}` to the invariants of `S ⊗ A` is surjective.

Over a Dedekind domain, and for flat `H` and `A`, the canonical map is injective. If moreover the
first Hochschild cohomology `H¹(H, A)` is torsion-free, then the cokernel is flat, and the canonical
map is an isomorphism. In particular, this holds if `H¹(H, A) = 0`. When `H` is the
coordinate algebra of a reductive group over `ℤ_ℓ`, this is the base change of rings of invariants
from `ℤ_ℓ` to `𝔽_ℓ`, for which the change of coefficients is not flat.

## Main results

* `TauCeti.Comodule.Cohomology.flat_quotient_range_hochschildDifferential_zero`: over a Dedekind
  domain, the cokernel of the first differential is flat if `H¹` is torsion-free.
* `TauCeti.ComoduleAlgebra.mem_coinvariants_scalarExtension_iff`: the invariants of a scalar
  extension as a kernel.
* `TauCeti.ComoduleAlgebra.range_map_val_coinvariants_eq`: the canonical map is surjective onto the
  invariants if the cokernel is flat.
* `TauCeti.ComoduleAlgebra.map_val_coinvariants_injective`: the canonical map is injective over a
  Dedekind domain, for flat `H` and `A`.
* `TauCeti.ComoduleAlgebra.coinvariantsScalarExtensionEquivOfIsTorsionFree`: over a Dedekind domain
  the invariants commute with every change of coefficients, for flat `H` and `A` with torsion-free
  `H¹`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1 and Theorem VIII.5.2](https://arxiv.org/abs/2102.13459)
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §4.18.
-/

public section

open scoped TensorProduct

universe u v w x

namespace TauCeti

namespace Comodule.Cohomology

variable (R : Type u) [CommRing R] (H : Type v) [Semiring H] [Bialgebra R H]
  (M : Type (max v w)) [AddCommGroup M] [Module R M] [Comodule R H M]

omit [Comodule R H M] in
/-- The Hochschild cochains of a flat comodule over a flat bialgebra are flat. -/
private theorem flat_hochschildCochains [Module.Flat R H] [Module.Flat R M] :
    ∀ n, Module.Flat R (hochschildCochains.{u, v, max v w} R H M n)
  | 0 => inferInstanceAs (Module.Flat R M)
  | n + 1 =>
    have := flat_hochschildCochains n
    inferInstanceAs (Module.Flat R (hochschildCochains.{u, v, max v w} R H M n ⊗[R] H))

/-- Over a Dedekind domain, if the first Hochschild cohomology of a flat comodule is torsion-free,
then the cokernel of the first Hochschild differential `m ↦ coact m - m ⊗ 1` is flat. -/
theorem flat_quotient_range_hochschildDifferential_zero [IsDedekindDomain R] [Module.Flat R H]
    [Module.Flat R M] [Module.IsTorsionFree R (cohomology.{u, v, w} R H M 1)] :
    Module.Flat R (hochschildCochains.{u, v, max v w} R H M 1 ⧸
      LinearMap.range (hochschildDifferential.{u, v, max v w} R H M 0)) := by
  suffices Module.IsTorsionFree R (hochschildCochains.{u, v, max v w} R H M 1 ⧸
      LinearMap.range (hochschildDifferential.{u, v, max v w} R H M 0)) from inferInstance
  have := flat_hochschildCochains R H M 2
  let K := hochschildComplex.{u, v, max v w} R H M
  have hn : (ComplexShape.up ℕ).next 1 = 2 := by simp
  have hp : (ComplexShape.up ℕ).prev 1 = 0 := by simp
  have hd (n : ℕ) (y : hochschildCochains.{u, v, max v w} R H M n) :
      (K.d n (n + 1)).hom y = hochschildDifferential.{u, v, max v w} R H M n y := by
    rw [hochschildComplex_d]; rfl
  refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun r q hq ↦ or_iff_not_imp_left.mpr fun hr ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨x, hx⟩ := hq
  -- The differential of `y` is killed by `r`, so `y` is a cocycle.
  have hy : hochschildDifferential.{u, v, max v w} R H M 1 y = 0 := by
    have h := congrArg (hochschildDifferential.{u, v, max v w} R H M 1) hx
    rw [map_smul, ← LinearMap.comp_apply, hochschildDifferential_comp_hochschildDifferential,
      LinearMap.zero_apply] at h
    exact (smul_eq_zero.mp h.symm).resolve_left hr
  let z : LinearMap.ker (K.d 1 2).hom := ⟨y, LinearMap.mem_ker.mpr ((hd 1 y).trans hy)⟩
  -- The class of `y` is killed by `r`, so it is zero and `y` is a coboundary.
  let c := K.moduleCatHomologyClass hn (LinearMap.ker (K.d 1 2).hom).subtype fun z ↦ z.property
  have hz : r • c z = 0 := by
    rw [← map_smul]
    exact (K.moduleCatHomologyClass_eq_zero_iff hn _ _ hp (r • z)).mpr ⟨x, (hd 0 x).trans hx⟩
  obtain ⟨x', hx'⟩ := (K.moduleCatHomologyClass_eq_zero_iff hn _ _ hp z).mp
    ((smul_eq_zero.mp hz).resolve_left hr)
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x', (hd 0 x').symm.trans hx'⟩

end Comodule.Cohomology

namespace ComoduleAlgebra

open Comodule

section Difference

variable (R : Type u) (H : Type v) (A : Type w) [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The linear map `a ↦ coact a - a ⊗ 1`. -/
private noncomputable def coactSubInclude : A →ₗ[R] A ⊗[R] H :=
  (coactAlgHom R H A).toLinearMap -
    (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H).toLinearMap

/-- The invariants are the kernel of `a ↦ coact a - a ⊗ 1`. -/
private theorem ker_coactSubInclude :
    LinearMap.ker (coactSubInclude R H A) = Subalgebra.toSubmodule (coinvariants R H A) := by
  ext a
  simp [coactSubInclude, mem_coinvariants, sub_eq_zero]

/-- **Injectivity of the change of coefficients.** If `H` and `A` are flat over a Dedekind domain,
then for every coefficient algebra `S` the canonical map `S ⊗ A^{co H} → S ⊗ A` is injective. -/
theorem map_val_coinvariants_injective (S : Type x) [CommRing S] [Algebra R S]
    [IsDedekindDomain R] [Module.Flat R H] [Module.Flat R A] : Function.Injective
    (Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val) := by
  let d := coactSubInclude R H A
  -- The image of `d` is flat, because it is a submodule of a flat module over a Dedekind domain.
  have h := LinearMap.lTensor_injective_of_exact_of_flat d.rangeRestrict
    d.surjective_rangeRestrict (Subalgebra.toSubmodule (coinvariants R H A)).subtype
    (Submodule.injective_subtype _) (LinearMap.exact_iff.mpr (by
      rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype]
      exact ker_coactSubInclude R H A)) S
  -- The two maps are the same function `id ⊗ val`.
  exact h

end Difference

variable (R : Type u) (H : Type v) (A : Type (max v w)) [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A] (S : Type x) [CommRing S] [Algebra R S]

/-- The first Hochschild differential is `a ↦ coact a - a ⊗ 1`. -/
private theorem hochschildDifferential_zero_eq :
    hochschildDifferential.{u, v, max v w} R H A 0 = coactSubInclude R H A :=
  LinearMap.ext fun a ↦
    (hochschildDifferential_zero_apply.{u, v, max v w} R H A a).trans (by simp [coactSubInclude])

/-- An element of `S ⊗ A` is invariant if and only if the scalar extension of the first Hochschild
differential `a ↦ coact a - a ⊗ 1` kills it. -/
theorem mem_coinvariants_scalarExtension_iff (z : S ⊗[R] A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    z ∈ coinvariants S (S ⊗[R] H) (S ⊗[R] A) ↔
      (hochschildDifferential.{u, v, max v w} R H A 0).baseChange S z = 0 := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  have h (z : S ⊗[R] A) : Algebra.TensorProduct.baseChangeTensorAlgEquiv R S A H
      ((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H).toLinearMap.baseChange S z) =
        z ⊗ₜ[S] 1 := by
    induction z with
    | tmul s a => simp [Algebra.TensorProduct.one_def]
    | add z w hz hw => simp only [map_add, hz, hw, TensorProduct.add_tmul]
  rw [mem_coinvariants, coact_scalarExtension, ← h, hochschildDifferential_zero_eq,
    coactSubInclude, LinearMap.baseChange_sub, LinearMap.sub_apply, sub_eq_zero]
  exact (Algebra.TensorProduct.baseChangeTensorAlgEquiv R S A H).injective.eq_iff

/-- **Surjectivity onto the invariants of a scalar extension.** If the cokernel of
`a ↦ coact a - a ⊗ 1` is flat, then for every coefficient algebra `S` the invariants of `S ⊗ A` are
the image of `S ⊗ A^{co H}`. -/
theorem range_map_val_coinvariants_eq
    [Module.Flat R (hochschildCochains.{u, v, max v w} R H A 1 ⧸
      LinearMap.range (hochschildDifferential.{u, v, max v w} R H A 0))] :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    (Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val).range =
      coinvariants S (S ⊗[R] H) (S ⊗[R] A) := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  ext z
  rw [mem_coinvariants_scalarExtension_iff, ← LinearMap.mem_ker,
    LinearMap.ker_baseChange_of_flat_quotient_range, hochschildDifferential_zero_eq,
    ker_coactSubInclude]
  -- Both ranges are the image of the same function `id ⊗ val`.
  rfl

section Dedekind

variable [IsDedekindDomain R] [Module.Flat R H] [Module.Flat R A]

variable [Module.IsTorsionFree R (Cohomology.cohomology.{u, v, w} R H A 1)]

/-- If `H` and `A` are flat over a Dedekind domain and `H¹(H, A)` is torsion-free, then for every
coefficient algebra `S` the invariants of `S ⊗ A` are the image of `S ⊗ A^{co H}`. -/
theorem range_map_val_coinvariants_eq_of_isTorsionFree :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    (Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val).range =
      coinvariants S (S ⊗[R] H) (S ⊗[R] A) :=
  have := Cohomology.flat_quotient_range_hochschildDifferential_zero.{u, v, w} R H A
  range_map_val_coinvariants_eq.{u, v, w} R H A S

/-- **Invariants commute with every change of coefficients over a Dedekind domain.** If `H` and `A`
are flat and `H¹(H, A)` is torsion-free, then for every coefficient algebra `S` the canonical map
from `S ⊗ A^{co H}` to the invariants of `S ⊗ A` is an isomorphism of `S`-algebras. -/
noncomputable def coinvariantsScalarExtensionEquivOfIsTorsionFree :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    S ⊗[R] coinvariants R H A ≃ₐ[S] coinvariants S (S ⊗[R] H) (S ⊗[R] A) :=
  letI := scalarExtension (R := R) (H := H) (A := A) S
  (AlgEquiv.ofInjective _ (map_val_coinvariants_injective R H A S)).trans
    (Subalgebra.equivOfEq _ _ (range_map_val_coinvariants_eq_of_isTorsionFree.{u, v, w} R H A S))

/-- The isomorphism is the canonical map induced by the inclusion of the invariants. -/
@[simp]
theorem coe_coinvariantsScalarExtensionEquivOfIsTorsionFree (z : S ⊗[R] coinvariants R H A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    (coinvariantsScalarExtensionEquivOfIsTorsionFree.{u, v, w} R H A S z : S ⊗[R] A) =
      Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val z :=
  (rfl)

end Dedekind

end ComoduleAlgebra

end TauCeti
