/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Bialgebra.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Separating families of functionals detect the coaction

Let `C` be a coalgebra over `R` and let `M` be a right `C`-comodule that is projective as an
`R`-module. A family of linear functionals on `C` that separates the elements of `C` determines the
coaction of a vector through the convolution action. This file proves the case that is used for
invariants and weights: `coact m = m ⊗ c` if and only if each functional `φ` of the family acts on
`m` by the scalar `φ c`.

For a bialgebra, `c = 1` and a family of algebra homomorphisms, this is a criterion for fixed
vectors: `coact m = m ⊗ 1` if and only if each point of the family fixes `m`. For example, let the
base be a field. Then a family of rational points that is schematically dense in an affine group
scheme, that is, a family that separates its regular functions, detects the invariants of a
representation. For a group scheme that is not reduced, density in the Zariski topology is not
sufficient.

## Main results

* `TauCeti.Comodule.coact_eq_tmul_iff_forall_convolutionAction_eq_smul`: the criterion for
  `coact m = m ⊗ c`.
* `TauCeti.Comodule.coact_eq_tmul_one_iff_forall_convolutionAction_eq`: the criterion for fixed
  vectors.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.Comodule

variable {R M ι : Type*} [CommSemiring R] [AddCommGroup M] [Module R M] [Module.Projective R M]

/-- Let `φ` be a family of linear functionals on a coalgebra `C` that separates the elements of `C`,
and let `M` be a comodule that is projective over the base ring. Then `coact m = m ⊗ c` if and only
if each functional `φ i` acts on `m` by the scalar `φ i c`. -/
theorem coact_eq_tmul_iff_forall_convolutionAction_eq_smul {C : Type*} [AddCommMonoid C]
    [Module R C] [Coalgebra R C] [Comodule R C M] {φ : ι → C →ₗ[R] R}
    (hφ : ∀ x, (∀ i, φ i x = 0) → x = 0) {m : M} {c : C} :
    coact (R := R) (C := C) m = m ⊗ₜ[R] c ↔
      ∀ i, convolutionAction (R := R) (C := C) (M := M) (toConv (φ i)) m = φ i c • m := by
  refine ⟨fun h i ↦ by rw [convolutionAction_apply, h, LinearMap.tensorComponent_tmul,
    ofConv_toConv], fun h ↦ sub_eq_zero.mp ?_⟩
  refine tensor_eq_zero_of_forall_tensorComponent_eq_zero φ hφ _ fun i ↦ ?_
  have hi := h i
  rw [convolutionAction_apply, ofConv_toConv] at hi
  rw [map_sub, hi, LinearMap.tensorComponent_tmul, sub_self]

/-- **Fixed vectors and a separating family of rational points.** Let `p` be a family of rational
points of a bialgebra `H` that separates the elements of `H`, and let `M` be a comodule that is
projective over the base ring. Then the coaction fixes a vector if and only if each point of the
family fixes it. -/
theorem coact_eq_tmul_one_iff_forall_convolutionAction_eq {H : Type*} [Semiring H]
    [Bialgebra R H] [Comodule R H M] {p : ι → WithConv (H →ₐ[R] R)}
    (hp : ∀ x, (∀ i, (p i).ofConv x = 0) → x = 0) {m : M} :
    coact (R := R) (C := H) m = m ⊗ₜ[R] (1 : H) ↔ ∀ i,
      convolutionAction (R := R) (C := H) (M := M) (toConv (p i).ofConv.toLinearMap) m = m := by
  rw [coact_eq_tmul_iff_forall_convolutionAction_eq_smul
    (φ := fun i ↦ (p i).ofConv.toLinearMap) hp]
  simp only [AlgHom.toLinearMap_apply, map_one, one_smul]

end TauCeti.Comodule
