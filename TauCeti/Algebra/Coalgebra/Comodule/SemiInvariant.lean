/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Basic

/-!
# Semi-invariant vectors of a comodule

Let `C` be a coalgebra over a commutative semiring `R`, let `f : C → D` be a linear map, and let `g`
be an element of `D`. A vector `m` of a comodule `V` with coaction `ρ` is semi-invariant when
`(id ⊗ f)(ρ m) = m ⊗ g`. If `f` is a morphism of coalgebras and `g` is group-like, this says that
`D` coacts on `m` through the character `g`.

## Main declarations

* `TauCeti.Comodule.semiInvariants`: the submodule of the semi-invariant vectors.
* `TauCeti.Comodule.map_mem_semiInvariants`: morphisms of comodules preserve semi-invariant vectors.
* `TauCeti.Comodule.mem_semiInvariants_of_map`: injective morphisms also reflect them, for flat `D`.
-/

public section

open TensorProduct

namespace TauCeti.Comodule

variable {R C D : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D]

section

variable (f : C →ₗ[R] D) (g : D) (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V]

/-- The semi-invariant vectors of a comodule `V`: the vectors `m` with `(id ⊗ f)(ρ m) = m ⊗ g`. -/
def semiInvariants : Submodule R V :=
  LinearMap.eqLocus (f.lTensor V ∘ₗ coact (R := R) (C := C) (M := V))
    ((TensorProduct.mk R V D).flip g)

end

variable {f : C →ₗ[R] D} {g : D} {V W : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V]
  [AddCommMonoid W] [Module R W] [Comodule R C W]

@[simp]
theorem mem_semiInvariants {m : V} :
    m ∈ semiInvariants f g V ↔ f.lTensor V (coact (R := R) (C := C) m) = m ⊗ₜ[R] g :=
  Iff.rfl

/-- A morphism of comodules takes semi-invariant vectors to semi-invariant vectors. -/
theorem map_mem_semiInvariants (i : Hom R C V W) {m : V} (hm : m ∈ semiInvariants f g V) :
    i m ∈ semiInvariants f g W :=
  i.lTensor_coact_apply_eq_tmul hm

/-- A vector is semi-invariant when its image under an injective morphism is semi-invariant. -/
theorem mem_semiInvariants_of_map [Module.Flat R D] {i : Hom R C V W}
    (hi : Function.Injective i.toLinearMap) {m : V} (hm : i m ∈ semiInvariants f g W) :
    m ∈ semiInvariants f g V := by
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := D) i.toLinearMap hi
  have hm' : f.lTensor W (i.toLinearMap.rTensor C (coact (R := R) (C := C) m)) = i m ⊗ₜ[R] g :=
    (congrArg _ (i.map_coact_apply m)).trans (mem_semiInvariants.1 hm)
  refine Eq.trans ?_ hm'
  exact LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor ..).trans
    (LinearMap.lTensor_comp_rTensor ..).symm) (coact (R := R) (C := C) m)

end TauCeti.Comodule
