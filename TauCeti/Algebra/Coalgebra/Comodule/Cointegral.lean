/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.Algebra.HopfAlgebra.Cointegral.Basic
public import Mathlib.LinearAlgebra.Projection

/-!
# Projecting a comodule onto its invariants

Applying a left cointegral to the coalgebra factor of a right coaction gives an invariant
vector. For a normalized cointegral this is the Reynolds projection onto the fixed submodule.
Mathlib's `LinearMap.IsProj` then supplies the retraction, its kernel complement over rings,
and the characterization of invariants as the vectors fixed by the projection. For a two-sided
cointegral the average also commutes with the coaction, so it is a comodule endomorphism.

For the coordinate algebra of a linearly reductive group, this is averaging a rational
representation against the invariant integral (J. S. Milne, *Algebraic Groups*, §12.l).
-/

public section

open scoped TensorProduct

namespace TauCeti.IsRightCointegral

open Comodule

variable {R H : Type*} [CommSemiring R] [AddCommMonoid H] [One H] [Module R H] [Coalgebra R H]
variable {I : H →ₗ[R] R} {M : Type*} [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- Averaging the first factor of a right coaction against a right cointegral leaves the unit in
the coalgebra factor: `∑ I(m₁) m₀ ⊗ m₂ = ∑ I(m₁) m₀ ⊗ 1`. -/
theorem rTensor_coactComponent_coact (hI : IsRightCointegral I) (m : M) :
    (coactComponent I).rTensor H (coact (R := R) (C := H) m) =
      coactComponent I m ⊗ₜ[R] (1 : H) := by
  rw [Comodule.rTensor_coactComponent_coact, coactComponent_apply]
  induction coact (R := R) (C := H) m using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | tmul x a =>
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.tensorComponent_tmul]
    rw [LinearEquiv.coe_toLinearMap, (isRightCointegral_def I).mp hI a, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']

end TauCeti.IsRightCointegral

namespace TauCeti.IsLeftCointegral

open Comodule

variable {R H : Type*} [CommSemiring R] [AddCommMonoid H] [One H] [Module R H] [Coalgebra R H]
variable {I : H →ₗ[R] R} {M : Type*} [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- Averaging a right coaction against a left cointegral gives a fixed vector, for any value
of the integral on the unit. -/
theorem coactComponent_mem_fixedSubcomodule (hI : IsLeftCointegral I) (m : M) :
    coactComponent I m ∈ fixedSubcomodule R H M := by
  rw [mem_fixedSubcomodule, coact_coactComponent, coactComponent_apply]
  induction coact (R := R) (C := H) m using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | tmul x a =>
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.tensorComponent_tmul]
    rw [hI.tensorComponent_comul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- The Reynolds projection of a comodule for a normalized left cointegral. -/
theorem isProj_coactComponent (hI : IsLeftCointegral I) (h1 : I 1 = 1) (M : Type*)
    [AddCommMonoid M] [Module R M] [Comodule R H M] :
    LinearMap.IsProj (fixedSubcomodule R H M).toSubmodule (coactComponent I) where
  map_mem := hI.coactComponent_mem_fixedSubcomodule
  map_id m hm := by
    rw [coactComponent_apply, mem_fixedSubcomodule.mp hm, LinearMap.tensorComponent_tmul,
      h1, one_smul]

/-- The Reynolds retraction commutes with a comodule morphism and its restriction to invariants. -/
theorem fixedMap_comp_codRestrict_coactComponent (hI : IsLeftCointegral I) (h1 : I 1 = 1)
    {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R H N] (f : Hom R H M N) :
    f.fixedMap.comp (hI.isProj_coactComponent h1 M).codRestrict =
      (hI.isProj_coactComponent h1 N).codRestrict.comp f.toLinearMap := by
  refine LinearMap.ext fun m ↦ Subtype.ext ?_
  calc
    _ = f ((hI.isProj_coactComponent h1 M).codRestrict m) := f.fixedMap_apply _
    _ = f (coactComponent I m) := congrArg f ((hI.isProj_coactComponent h1 M).codRestrict_apply m)
    _ = coactComponent I (f m) := f.map_coactComponent I m
    _ = _ := ((hI.isProj_coactComponent h1 N).codRestrict_apply (f m)).symm

/-- Averaging against a two-sided cointegral commutes with the coaction:
`ρ (∑ I(m₁) m₀) = ∑ I(m₁) m₀ ⊗ m₂`. So the average is a comodule endomorphism, not only a
linear one. -/
theorem coact_coactComponent_eq_rTensor (hI : IsLeftCointegral I) (hI' : IsRightCointegral I)
    (m : M) :
    coact (coactComponent I m) = (coactComponent I).rTensor H (coact (R := R) (C := H) m) :=
  (mem_fixedSubcomodule.mp (hI.coactComponent_mem_fixedSubcomodule m)).trans
    (hI'.rTensor_coactComponent_coact m).symm

end TauCeti.IsLeftCointegral
