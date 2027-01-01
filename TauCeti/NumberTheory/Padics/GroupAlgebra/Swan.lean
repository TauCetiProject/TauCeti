/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.RepresentationTheory.AsModule.Projective.Character.Equivalence
import TauCeti.RepresentationTheory.OfModule

/-!
# Swan's theorem for `ℤ_p[G]`

For a finite group `G`, two finitely generated projective `ℤ_p[G]`-modules are isomorphic when
their rationalizations are isomorphic. This is Swan's theorem, NSW (5.6.10)(ii).

It is the case `O = ℤ_p`, `L = ℚ_p` of
`Representation.nonempty_equiv_baseChange_iff_of_projective`, which says that projective
representations of `G` over a local ring `O` are determined by their scalar extensions to any
nontrivial commutative `O`-algebra `L`. This file translates that statement from representations to
modules. An isomorphism of rationalizations is assumed to be linear over `ℤ_p[G]` only; it is then
linear over `ℚ_p`, since `ℚ_p` is a localization of `ℤ_p`.

## Main result

* `TauCeti.nonempty_linearEquiv_of_projective_of_tensorRat`: finitely generated projective
  `ℤ_p[G]`-modules with isomorphic rationalizations are isomorphic.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, second edition,
  Proposition (5.6.10)(ii).
* R. G. Swan, *Induced representations and projective modules*, Ann. of Math. 71 (1960).
-/

open scoped TensorProduct MonoidAlgebra

namespace TauCeti

universe u v w

/-- On `ℚ_p ⊗ X`, a group element acts as on `X ⊗ ℚ_p`. -/
private theorem baseChange_ofModule'_comm (p : ℕ) [Fact p.Prime] {G X : Type*} [Group G]
    [AddCommGroup X] [Module ℤ_[p] X] [Module ℤ_[p][G] X] [IsScalarTower ℤ_[p] ℤ_[p][G] X]
    (g : G) (y : X ⊗[ℤ_[p]] ℚ_[p]) :
    _root_.Representation.baseChange ℚ_[p]
        (_root_.Representation.ofModule' (k := ℤ_[p]) (G := G) X) g
        (TensorProduct.comm ℤ_[p] X ℚ_[p] y) =
      TensorProduct.comm ℤ_[p] X ℚ_[p] (MonoidAlgebra.single g (1 : ℤ_[p]) • y) := by
  induction y with
  | add y z hy hz => simp only [map_add, smul_add, hy, hz]
  | tmul x a => simp [TensorProduct.smul_tmul', _root_.Representation.baseChange_apply]

public section

/-- **Swan's theorem for `ℤ_p[G]`** (NSW (5.6.10)(ii)). Two finitely generated projective
`ℤ_p[G]`-modules with isomorphic rationalizations are isomorphic. -/
theorem nonempty_linearEquiv_of_projective_of_tensorRat
    (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (M : Type v) (N : Type w) [AddCommGroup M] [Module ℤ_[p] M]
    [Module (MonoidAlgebra ℤ_[p] G) M]
    [IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] G) M]
    [Module.Finite (MonoidAlgebra ℤ_[p] G) M]
    [Module.Projective (MonoidAlgebra ℤ_[p] G) M]
    [AddCommGroup N] [Module ℤ_[p] N] [Module (MonoidAlgebra ℤ_[p] G) N]
    [IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] G) N]
    [Module.Finite (MonoidAlgebra ℤ_[p] G) N]
    [Module.Projective (MonoidAlgebra ℤ_[p] G) N]
    (h : Nonempty ((M ⊗[ℤ_[p]] ℚ_[p]) ≃ₗ[MonoidAlgebra ℤ_[p] G]
      (N ⊗[ℤ_[p]] ℚ_[p]))) :
    Nonempty (M ≃ₗ[MonoidAlgebra ℤ_[p] G] N) := by
  obtain ⟨e⟩ := h
  have : Module.Finite ℤ_[p] M := .trans ℤ_[p][G] M
  have : Module.Finite ℤ_[p] N := .trans ℤ_[p][G] N
  let ρ := _root_.Representation.ofModule' (k := ℤ_[p]) (G := G) M
  let σ := _root_.Representation.ofModule' (k := ℤ_[p]) (G := G) N
  have : Module.Projective ℤ_[p][G] ρ.asModule :=
    .of_equiv (Representation.ofModule'AsModuleEquiv M).symm
  have : Module.Projective ℤ_[p][G] σ.asModule :=
    .of_equiv (Representation.ofModule'AsModuleEquiv N).symm
  -- The isomorphism of rationalizations is linear over `ℚ_p`.
  let e' : ℚ_[p] ⊗[ℤ_[p]] M ≃ₗ[ℚ_[p]] ℚ_[p] ⊗[ℤ_[p]] N :=
    ((TensorProduct.comm ℤ_[p] M ℚ_[p]).symm ≪≫ₗ e.restrictScalars ℤ_[p] ≪≫ₗ
      TensorProduct.comm ℤ_[p] N ℚ_[p]).extendScalarsOfIsLocalization (nonZeroDivisors ℤ_[p]) ℚ_[p]
  have he' (y : M ⊗[ℤ_[p]] ℚ_[p]) :
      e' (TensorProduct.comm ℤ_[p] M ℚ_[p] y) = TensorProduct.comm ℤ_[p] N ℚ_[p] (e y) := by
    simp [e']
  obtain ⟨f⟩ := (_root_.Representation.nonempty_equiv_baseChange_iff_of_projective ρ σ ℚ_[p]).mp
    ⟨.mk e' fun g ↦ LinearMap.ext fun x ↦ by
      obtain ⟨y, rfl⟩ := (TensorProduct.comm ℤ_[p] M ℚ_[p]).surjective x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [baseChange_ofModule'_comm, he', he', map_smul, baseChange_ofModule'_comm]⟩
  exact ⟨(Representation.ofModule'AsModuleEquiv M).symm ≪≫ₗ
    Representation.asModuleLinearEquivOfEquiv f ≪≫ₗ Representation.ofModule'AsModuleEquiv N⟩

end

end TauCeti
