/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Adjoin
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# The functionals acting trivially on a comodule

Let `M` be a right comodule over a coalgebra `C`. The convolution algebra `C*` acts on `M` by
contracting the coaction. A functional acts as zero exactly when it vanishes on the coefficient
space of `M` (`TauCeti.Comodule.convolutionAction_eq_zero_iff`): the kernel of the action is the
annihilator of the coefficient space. So the algebra of endomorphisms of `M` coming from `C*` is
the quotient of `C*` by that annihilator, which over a field is the dual of the coefficient space.
In particular it has the dimension of the coefficient space
(`TauCeti.Comodule.finrank_range_convolutionAction`).

This is what turns a computation of the image of `C*` in the endomorphisms of `M`, such as the
double commutant theorem, into a computation of the coefficient space.

The coefficient space also contains the second factors of the coaction of `M`, if `M` is projective
over the base ring (`TauCeti.Comodule.coact_mem_range_lTensor_matrixCoefficientSubmodule`).

## Main declarations

* `TauCeti.Comodule.coact_mem_range_lTensor_matrixCoefficientSubmodule`: the coaction of `M` takes
  values in the tensor product of `M` with its coefficient space.
* `TauCeti.Comodule.convolutionAction_eq_zero_iff`: a functional acts as zero on a comodule,
  projective over the base ring, exactly when it vanishes on the coefficient space.
* `TauCeti.Comodule.finrank_range_convolutionAction`: over a field, the image of the convolution
  algebra in the endomorphisms of `M` has the dimension of the coefficient space of `M`.

## References

* M. Sweedler, *Hopf Algebras* (1969), Chapter II, rational modules.
-/

public section

namespace TauCeti.Comodule

section CommSemiring

variable {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- The coaction of a comodule `M`, projective over the base ring, takes values in the tensor
product of `M` with the coefficient space of `M`. -/
theorem coact_mem_range_lTensor_matrixCoefficientSubmodule [Module.Projective R M] (m : M) :
    coact (R := R) (C := C) m ∈ LinearMap.range
      ((matrixCoefficientSubmodule (R := R) (C := C) (M := M)).subtype.lTensor M) := by
  classical
  -- In the free module `M →₀ R`, of which `M` is a retract, the coordinates of the coaction are
  -- matrix coefficients.
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  obtain ⟨z, hz⟩ := (Finsupp.basisSingleOne.mem_range_lTensor_subtype_iff
    (matrixCoefficientSubmodule (R := R) (C := C) (M := M)) (s.rTensor C (coact m))).mpr
      fun i ↦ by
    convert matrixCoefficient_mem_submodule (R := R) (C := C)
      (Finsupp.basisSingleOne.coord i ∘ₗ s) m
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply, matrixCoefficient_def,
      ← LinearMap.rTensor_comp_apply, LinearMap.rTensor_def]
  refine ⟨(Finsupp.linearCombination R id).rTensor _ z, ?_⟩
  rw [LinearMap.lTensor_rTensor_comm, hz, ← LinearMap.rTensor_comp_apply, hs,
    LinearMap.rTensor_id_apply]

end CommSemiring

section CommRing

variable {R C M : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- A functional on a coalgebra acts as zero on a comodule `M`, projective over the base ring,
exactly when it vanishes on the coefficient space of `M`. -/
theorem convolutionAction_eq_zero_iff [Module.Projective R M] {f : WithConv (Module.Dual R C)} :
    convolutionAction (R := R) (C := C) (M := M) f = 0 ↔
      ∀ c ∈ matrixCoefficientSubmodule (R := R) (C := C) (M := M), f.ofConv c = 0 := by
  refine ⟨fun hf c hc ↦ ?_, fun hf ↦ LinearMap.ext fun m ↦ ?_⟩
  · induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨φ, m, rfl⟩ := (mem_matrixCoefficientSet_iff c).mp hc
      rw [LinearMap.apply_matrixCoefficient, coactComponent_apply, ← convolutionAction_apply, hf,
        LinearMap.zero_apply, map_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
  · refine (Module.forall_dual_apply_eq_zero_iff R _).mp fun φ ↦ ?_
    rw [convolutionAction_apply, ← coactComponent_apply, ← LinearMap.apply_matrixCoefficient]
    exact hf _ (matrixCoefficient_mem_submodule φ m)

end CommRing

section Field

variable {k C M : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup M] [Module k M] [Comodule k C M]

/-- Over a field, the image of the convolution algebra of a coalgebra in the endomorphisms of a
comodule `M` has the dimension of the coefficient space of `M`: it is the quotient of the dual of
the coalgebra by the annihilator of the coefficient space, hence the dual of that space. -/
theorem finrank_range_convolutionAction :
    Module.finrank k
        (LinearMap.range (convolutionAction (R := k) (C := C) (M := M)).toLinearMap) =
      Module.finrank k (matrixCoefficientSubmodule (R := k) (C := C) (M := M)) := by
  let P := matrixCoefficientSubmodule (R := k) (C := C) (M := M)
  let r : WithConv (Module.Dual k C) →ₗ[k] Module.Dual k P :=
    P.dualRestrict ∘ₗ (WithConv.linearEquiv k (Module.Dual k C)).toLinearMap
  have hr : Function.Surjective r :=
    Subspace.dualRestrict_surjective.comp (WithConv.linearEquiv k _).surjective
  have hker : LinearMap.ker (convolutionAction (R := k) (C := C) (M := M)).toLinearMap =
      LinearMap.ker r := by
    ext f
    rw [LinearMap.mem_ker, LinearMap.mem_ker, AlgHom.toLinearMap_apply,
      convolutionAction_eq_zero_iff]
    simp [r, P, LinearMap.ext_iff, Submodule.dualRestrict_apply]
  rw [← (LinearMap.quotKerEquivRange _).finrank_eq, ← Subspace.dual_finrank_eq (V := P),
    ← (r.quotKerEquivOfSurjective hr).finrank_eq]
  exact (Submodule.quotEquivOfEq _ _ hker).finrank_eq

end Field

end TauCeti.Comodule
