/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.Square
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Module.Torsion.Localization

/-!
# Scalar extension of exterior powers

Mathlib's `exteriorPower.baseChangeEquiv` identifies `A ⊗[R] (⋀[R]^n M)` with
`⋀[A]^n (A ⊗[R] M)` for every commutative `R`-algebra `A`. This file relates it to the
exterior-algebra comparison `ExteriorAlgebra.baseChangeEquiv`, and shows that it is natural
in `M`. No flatness or freeness assumption is needed: the grading splits the inclusion of each
exterior power into the exterior algebra before scalar extension.
On the wedges `(1 ⊗ m₁) ∧ ⋯ ∧ (1 ⊗ mₙ)` its inverse is
`exteriorPower.baseChangeEquiv_symm_ιMulti_one_tmul`.
It also shows that binary antisymmetrization `⋀²M → M ⊗ M` commutes with the comparison.

Over a domain `R`, extending scalars to the fraction field shows that every exterior power of an
injective map with torsion-free exterior power of the source is injective
(`TauCeti.exteriorPower.map_injective_of_isDomain`), extending Mathlib's
`exteriorPower.map_injective_field`.

These comparisons allow exterior powers of algebraic-group representations to be evaluated
on arbitrary value algebras, and identify scalar extensions of their exterior lines.
-/

public section

open scoped TensorProduct

variable {R : Type*} (A : Type*) {M N : Type*}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The inverse exterior-algebra base-change comparison preserves each homogeneous degree. -/
@[simp]
theorem ExteriorAlgebra.baseChangeEquiv_symm_map_exteriorPower (n : ℕ) :
    (⋀[A]^n (A ⊗[R] M)).map (ExteriorAlgebra.baseChangeEquiv R M A).symm.toLinearMap =
      (⋀[R]^n M).baseChange A := by
  simp only [ExteriorAlgebra.exteriorPower]
  rw [← AlgEquiv.toLinearEquiv_toLinearMap, ← AlgEquiv.toAlgHom_toLinearMap,
    Submodule.map_pow, Submodule.baseChange_pow]
  simp only [AlgEquiv.toAlgHom_toLinearMap, AlgEquiv.toLinearEquiv_toLinearMap]
  congr 1
  rw [← LinearMap.range_comp]
  have h : (ExteriorAlgebra.baseChangeEquiv R M A).symm.toLinearMap.comp
      (ExteriorAlgebra.ι A) = (ExteriorAlgebra.ι R).baseChange A :=
    LinearMap.ext (ExteriorAlgebra.baseChangeEquiv_symm_ι A)
  rw [h]
  ext x
  exact SetLike.ext_iff.mp (LinearMap.lTensor_range
    (Q := A) (g := ExteriorAlgebra.ι R)) x

namespace TauCeti.exteriorPower

omit [CommRing A] [Algebra R A] in
/-- Scalar extension of the inclusion of a homogeneous exterior power into the exterior algebra
remains injective, because the grading splits the inclusion. -/
theorem baseChange_subtype_injective [Semiring A] [Algebra R A] (n : ℕ) :
    Function.Injective ((⋀[R]^n M).subtype.baseChange A) := by
  rw [LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_inj_iff_rTensor_inj]
  exact DirectSum.subtype_rTensor_injective (fun i ↦ ⋀[R]^i M) A n

/-- Mathlib's inverse exterior-power comparison is the restriction of the inverse
exterior-algebra comparison. -/
@[simp]
theorem subtype_baseChange_baseChangeEquiv_symm (n : ℕ) (x : ⋀[A]^n (A ⊗[R] M)) :
    (⋀[R]^n M).subtype.baseChange A ((_root_.exteriorPower.baseChangeEquiv R M A n).symm x) =
      (ExteriorAlgebra.baseChangeEquiv R M A).symm (x : ExteriorAlgebra A (A ⊗[R] M)) := by
  obtain ⟨y, rfl⟩ := (_root_.exteriorPower.baseChangeEquiv R M A n).surjective x
  rw [LinearEquiv.symm_apply_apply]
  have h : (⋀[R]^n M).subtype.baseChange A =
      (ExteriorAlgebra.baseChangeEquiv R M A).symm.toLinearMap ∘ₗ
        ((⋀[A]^n (A ⊗[R] M)).subtype ∘ₗ
          (_root_.exteriorPower.baseChangeEquiv R M A n).toLinearMap) := by
    ext m
    simp [_root_.exteriorPower.ιMulti_apply_coe]
  exact LinearMap.congr_fun h y

/-- In the exterior algebra, Mathlib's exterior-power comparison is the exterior-algebra
comparison. -/
@[simp]
theorem coe_baseChangeEquiv_tmul (n : ℕ) (a : A) (x : ⋀[R]^n M) :
    (_root_.exteriorPower.baseChangeEquiv R M A n (a ⊗ₜ[R] x) : ExteriorAlgebra A (A ⊗[R] M)) =
      ExteriorAlgebra.baseChangeEquiv R M A (a ⊗ₜ[R] (x : ExteriorAlgebra R M)) := by
  rw [← AlgEquiv.symm_apply_eq, ← subtype_baseChange_baseChangeEquiv_symm,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, Submodule.coe_subtype]

/-- The inverse exterior-power comparison intertwines the maps induced by any linear map. -/
@[simp]
theorem baseChangeEquiv_symm_map (n : ℕ) (f : M →ₗ[R] N) (x : ⋀[A]^n (A ⊗[R] M)) :
    (_root_.exteriorPower.baseChangeEquiv R N A n).symm
        (_root_.exteriorPower.map n (f.baseChange A) x) =
      (_root_.exteriorPower.map n f).baseChange A
        ((_root_.exteriorPower.baseChangeEquiv R M A n).symm x) := by
  apply baseChange_subtype_injective A n
  rw [subtype_baseChange_baseChangeEquiv_symm, _root_.exteriorPower.coe_map]
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    _root_.exteriorPower.subtype_comp_map_eq, LinearMap.baseChange_comp,
    LinearMap.comp_apply, subtype_baseChange_baseChangeEquiv_symm]
  exact ExteriorAlgebra.baseChangeEquiv_symm_map A f x

/-- Over a domain, the `n`-th exterior power of an injective linear map `f : M → N` is injective
when `⋀ⁿM` is torsion-free, for example when `M` is projective. Over the fraction field `K` this is
`exteriorPower.map_injective_field`; the torsion-free module `⋀ⁿM` embeds into its scalar extension
to `K`, and `exteriorPower.baseChangeEquiv` identifies the scalar extension of `⋀ⁿf` with
`⋀ⁿ(K ⊗ f)`. -/
theorem map_injective_of_isDomain [IsDomain R] {f : M →ₗ[R] N} (hf : Function.Injective f) (n : ℕ)
    [Module.IsTorsionFree R (⋀[R]^n M)] : Function.Injective (_root_.exteriorPower.map n f) := by
  let K := FractionRing R
  have hfK : Function.Injective (f.baseChange K) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap f hf
  -- The scalar extension of `⋀ⁿf` is `⋀ⁿ(K ⊗ f)` up to the base-change comparisons.
  have hK : Function.Injective ((_root_.exteriorPower.map n f).baseChange K) := by
    have h : ⇑((_root_.exteriorPower.map n f).baseChange K) =
        (_root_.exteriorPower.baseChangeEquiv R N K n).symm ∘
          _root_.exteriorPower.map n (f.baseChange K) ∘
            _root_.exteriorPower.baseChangeEquiv R M K n := by
      ext x
      simp [baseChangeEquiv_symm_map]
    rw [h]
    exact (_root_.exteriorPower.baseChangeEquiv R N K n).symm.injective.comp
      ((_root_.exteriorPower.map_injective_field hfK).comp
        (_root_.exteriorPower.baseChangeEquiv R M K n).injective)
  intro x y hxy
  apply Module.IsTorsionFree.mk_one_injective_of_isFractionRing (R := R) (N := ⋀[R]^n M) K
  apply hK
  simp [hxy]

end TauCeti.exteriorPower

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The inverse of the base change comparison `S ⊗[R] ⋀ⁿ M ≃ ⋀ⁿ (S ⊗[R] M)` sends
`(1 ⊗ m₁) ∧ ⋯ ∧ (1 ⊗ mₙ)` to `1 ⊗ (m₁ ∧ ⋯ ∧ mₙ)`. -/
theorem baseChangeEquiv_symm_ιMulti_one_tmul (S : Type*) [CommRing S] [Algebra R S] {n : ℕ}
    (m : Fin n → M) :
    (baseChangeEquiv R M S n).symm (ιMulti S n fun i ↦ (1 : S) ⊗ₜ[R] m i) =
      (1 : S) ⊗ₜ[R] ιMulti R n m := by
  simpa only [Finset.prod_const_one] using
    baseChangeEquiv_symm_ιMulti_tmul (R := R) (S := S) (fun _ : Fin n ↦ (1 : S)) m

/-- Binary antisymmetrization commutes with extension of scalars to a commutative `R`-algebra
`S`: through Mathlib's comparison `S ⊗[R] ⋀²M ≃ ⋀²(S ⊗[R] M)` and the distribution of `S` over
the tensor square, it is the scalar extension of the antisymmetrization of `M`. -/
theorem antisymmetrizeTwo_comp_baseChangeEquiv (S : Type*) [CommRing S] [Algebra R S] :
    antisymmetrizeTwo ∘ₗ (baseChangeEquiv R M S 2).toLinearMap =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R S M M).toLinearMap ∘ₗ
        antisymmetrizeTwo.baseChange S := by
  apply TensorProduct.AlgebraTensorModule.curry_injective
  apply LinearMap.ext_ring
  -- The codomain is named so that its instances are known before unification.
  refine linearMap_ext_ιMulti_two (N := (S ⊗[R] M) ⊗[S] (S ⊗[R] M)) fun u w ↦ ?_
  have h : (fun i : Fin 2 ↦ (1 : S) ⊗ₜ[R] ![u, w] i) = ![1 ⊗ₜ u, 1 ⊗ₜ w] := by
    ext i
    fin_cases i <;> rfl
  simp [h, TensorProduct.tmul_sub]

end exteriorPower
