/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Basic

/-!
# Semi-invariant vectors of a comodule

Let `C` be a coalgebra over a commutative semiring `R`, let `f : C → D` be a linear map, and let `g`
be an element of `D`. A vector `m` of a comodule `V` with coaction `ρ` is semi-invariant when
`(id ⊗ f)(ρ m) = m ⊗ g`. If `f` is a morphism of coalgebras and `g` is group-like, this says that
`D` coacts on `m` through the character `g`.

## Main declarations

* `LinearMap.semiInvariants`: the submodule of the semi-invariant vectors.
* `TauCeti.Comodule.Hom.map_mem_semiInvariants`: morphisms of comodules preserve semi-invariant
  vectors.
-/

public section

open TensorProduct

namespace LinearMap

open TauCeti TauCeti.Comodule

variable {R C D : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D]

section

variable (f : C →ₗ[R] D) (g : D) (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V]

/-- The semi-invariant vectors of a comodule `V`: the vectors `m` with `(id ⊗ f)(ρ m) = m ⊗ g`. -/
def semiInvariants : Submodule R V :=
  LinearMap.eqLocus (f.lTensor V ∘ₗ coact (R := R) (C := C) (M := V))
    ((TensorProduct.mk R V D).flip g)

end

variable {f : C →ₗ[R] D} {g : D} {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V]

@[simp]
theorem mem_semiInvariants {m : V} :
    m ∈ f.semiInvariants g V ↔ f.lTensor V (coact (R := R) (C := C) m) = m ⊗ₜ[R] g :=
  Iff.rfl

end LinearMap

namespace TauCeti.Comodule.Hom

variable {R C D : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] {f : C →ₗ[R] D} {g : D} {V W : Type*} [AddCommMonoid V]
  [Module R V] [Comodule R C V] [AddCommMonoid W] [Module R W] [Comodule R C W]

/-- A morphism of comodules takes semi-invariant vectors to semi-invariant vectors. -/
theorem map_mem_semiInvariants (i : Hom R C V W) {m : V} (hm : m ∈ f.semiInvariants g V) :
    i m ∈ f.semiInvariants g W :=
  LinearMap.mem_semiInvariants.mpr
    (i.lTensor_coact_apply_eq_tmul (LinearMap.mem_semiInvariants.mp hm))

end TauCeti.Comodule.Hom
