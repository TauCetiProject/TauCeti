/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Space
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Semi-invariant vectors of a comodule

Let `C` be a coalgebra over a commutative semiring `R`, let `f : C → D` be a linear map, and let `g`
be an element of `D`. A vector `m` of a comodule `V` with coaction `ρ` is semi-invariant when
`(id ⊗ f)(ρ m) = m ⊗ g`. If `f` is a morphism of coalgebras and `g` is group-like, this says that
`D` coacts on `m` through the character `g`.

## Main declarations

* `LinearMap.semiInvariants`: the submodule of the semi-invariant vectors.
* `LinearMap.semiInvariants_id` and `LinearMap.semiInvariants_corestrict`: the comparisons with
  group-like weight spaces before and after corestriction.
* `LinearMap.semiInvariants_one_corestrict`: along a morphism of coalgebras, the semi-invariant
  vectors for `g = 1` are the fixed vectors of the corestricted comodule.
* `LinearMap.mem_range_lTensor_subtype_semiInvariants_iff`: tensoring with a flat module commutes
  with taking semi-invariant vectors.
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

/-- For the identity linear map, semi-invariant vectors are the group-like weight space. -/
theorem semiInvariants_id (c : GroupLike R C) (V : Type*) [AddCommMonoid V] [Module R V]
    [Comodule R C V] :
    (LinearMap.id : C →ₗ[R] C).semiInvariants c.val V = c.weightSpace (M := V) := by
  ext m
  rw [mem_semiInvariants, GroupLike.mem_weightSpace, LinearMap.lTensor_id_apply]

/-- Along a coalgebra morphism, semi-invariant vectors of a group-like weight are the weight
space of the corestricted comodule. -/
theorem semiInvariants_corestrict [Coalgebra R D] (f : C →ₗc[R] D) (g : GroupLike R D)
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V] :
    letI : Comodule R D V := Comodule.Corestrict f
    f.toLinearMap.semiInvariants g.val V = g.weightSpace (M := V) := by
  let _ : Comodule R D V := Comodule.Corestrict f
  ext m
  rw [mem_semiInvariants, GroupLike.mem_weightSpace, Comodule.corestrict_coact,
    Comodule.corestrictCoact_eq_lTensor, LinearMap.comp_apply]

/-- Along a coalgebra morphism `f : C → D`, the semi-invariant vectors for the element `1` of `D`
are the fixed vectors of the corestricted comodule: the vectors `m` with `(id ⊗ f)(ρ m) = m ⊗ 1`. -/
theorem semiInvariants_one_corestrict [Coalgebra R D] [One D] (f : C →ₗc[R] D)
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V] :
    letI : Comodule R D V := Comodule.Corestrict f
    f.toLinearMap.semiInvariants 1 V = (Comodule.fixedSubcomodule R D V).toSubmodule := by
  let _ : Comodule R D V := Comodule.Corestrict f
  ext m
  rw [mem_semiInvariants, Subcomodule.mem_toSubmodule, Comodule.mem_fixedSubcomodule,
    Comodule.corestrict_coact, Comodule.corestrictCoact_eq_lTensor, LinearMap.comp_apply]

/-- Tensoring with a flat module commutes with taking semi-invariant vectors: an element `z` of
`N ⊗ V` lies in the image of `N ⊗ S`, for `S` the semi-invariant vectors of `V`, exactly when
applying `(id ⊗ f) ∘ ρ` to its second factor gives `z ⊗ g`. -/
theorem mem_range_lTensor_subtype_semiInvariants_iff {R C D N V : Type*} [CommRing R]
    [AddCommGroup C] [Module R C] [Coalgebra R C] [AddCommGroup D] [Module R D] [AddCommGroup N]
    [Module R N] [Module.Flat R N] [AddCommGroup V] [Module R V] [Comodule R C V]
    (f : C →ₗ[R] D) (g : D) {z : N ⊗[R] V} :
    z ∈ LinearMap.range ((f.semiInvariants g V).subtype.lTensor N) ↔
      (TensorProduct.assoc R N V D).symm
        ((f.lTensor V ∘ₗ coact (R := R) (C := C)).lTensor N z) = z ⊗ₜ[R] g := by
  have hS : f.semiInvariants g V = LinearMap.eqLocus (f.lTensor V ∘ₗ coact (R := R) (C := C))
      ((TensorProduct.mk R V D).flip g) := by
    ext m
    simp
  have hg : TensorProduct.assoc R N V D (z ⊗ₜ[R] g) =
      ((TensorProduct.mk R V D).flip g).lTensor N z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul n m => simp
  have hrange : LinearMap.range ((f.semiInvariants g V).subtype.lTensor N) =
      LinearMap.eqLocus ((f.lTensor V ∘ₗ coact (R := R) (C := C)).lTensor N)
        (((TensorProduct.mk R V D).flip g).lTensor N) := by
    rw [hS]
    exact (Module.Flat.eqLocus_lTensor_eq R N _ _).symm
  rw [hrange, LinearMap.mem_eqLocus, LinearEquiv.symm_apply_eq, hg]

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
