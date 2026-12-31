/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Space
import TauCeti.LinearAlgebra.TensorProduct.Basis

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
* `LinearMap.semiInvariants_id_one`: the semi-invariants of weight one for the identity map are the
  fixed vectors.
* `LinearMap.semiInvariants_corestrict_eq_comp`: the semi-invariants of a corestricted comodule.
* `LinearMap.semiInvariants_one_eq_fixedSubcomodule`: along a coalgebra morphism, the
  semi-invariants of weight one are the fixed vectors of the corestricted comodule.
* `Module.Basis.equivFun_symm_mem_semiInvariants_iff`: semi-invariance in terms of the coefficient
  matrix of a basis.
* `TauCeti.Comodule.Hom.map_mem_semiInvariants`: morphisms of comodules preserve semi-invariant
  vectors, and `TauCeti.Comodule.Hom.map_mem_semiInvariants_iff`: they reflect them if they
  stay injective after the tensor product with `D`.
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

/-- For the identity linear map, the semi-invariant vectors of weight one are the fixed vectors. -/
theorem semiInvariants_id_one [One C] (V : Type*) [AddCommMonoid V] [Module R V]
    [Comodule R C V] :
    (LinearMap.id : C →ₗ[R] C).semiInvariants 1 V = (fixedSubcomodule R C V).toSubmodule := by
  ext m
  rw [mem_semiInvariants, Subcomodule.mem_toSubmodule, mem_fixedSubcomodule,
    LinearMap.lTensor_id_apply]

/-- The semi-invariant vectors of a comodule corestricted along `φ` are the semi-invariant vectors
along the composite with `φ`. -/
theorem semiInvariants_corestrict_eq_comp {E : Type*} [AddCommMonoid E] [Module R E]
    [Coalgebra R D] (φ : C →ₗc[R] D) (h : D →ₗ[R] E) (e : E) (V : Type*) [AddCommMonoid V]
    [Module R V] [Comodule R C V] :
    letI : Comodule R D V := Comodule.Corestrict φ
    h.semiInvariants e V = (h ∘ₗ φ.toLinearMap).semiInvariants e V := by
  let _ : Comodule R D V := Comodule.Corestrict φ
  ext m
  rw [mem_semiInvariants, mem_semiInvariants, Comodule.corestrict_coact,
    Comodule.corestrictCoact_eq_lTensor, LinearMap.lTensor_comp, LinearMap.comp_apply,
    LinearMap.comp_apply]

/-- Along a coalgebra morphism, semi-invariant vectors of a group-like weight are the weight
space of the corestricted comodule. -/
theorem semiInvariants_corestrict [Coalgebra R D] (f : C →ₗc[R] D) (g : GroupLike R D)
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V] :
    letI : Comodule R D V := Comodule.Corestrict f
    f.toLinearMap.semiInvariants g.val V = g.weightSpace (M := V) := by
  let _ : Comodule R D V := Comodule.Corestrict f
  rw [← semiInvariants_id, semiInvariants_corestrict_eq_comp, LinearMap.id_comp]

/-- For a morphism of coalgebras `f`, the vectors which are semi-invariant along `f` of weight one
are the fixed vectors of the corestricted comodule. -/
theorem semiInvariants_one_eq_fixedSubcomodule [Coalgebra R D] [One D] (f : C →ₗc[R] D)
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V] :
    letI : Comodule R D V := Comodule.Corestrict f
    f.toLinearMap.semiInvariants 1 V = (fixedSubcomodule R D V).toSubmodule := by
  let _ : Comodule R D V := Comodule.Corestrict f
  rw [← semiInvariants_id_one, semiInvariants_corestrict_eq_comp, LinearMap.id_comp]

/-- In coordinates, a vector is semi-invariant of weight `g` along `f` exactly when the image under
`f` of the coefficient matrix takes its coordinate vector `x` to `x • g`. -/
theorem _root_.Module.Basis.equivFun_symm_mem_semiInvariants_iff {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R V) (x : ι → R) :
    b.equivFun.symm x ∈ f.semiInvariants g V ↔
      ∀ i, ∑ j, x j • f (coefficientMatrix (C := C) b i j) = x i • g := by
  classical
  rw [mem_semiInvariants, ← (TensorProduct.equivFinsuppOfBasisLeft b).injective.eq_iff,
    DFunLike.ext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [b.equivFinsuppOfBasisLeft_lTensor_apply, b.equivFinsuppOfBasisLeft_coact, map_sum,
    map_smul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, ← b.equivFun_apply,
    LinearEquiv.apply_symm_apply]

/-- Over a ring, the semi-invariants are the kernel of the difference between the
coaction followed by tensoring with `f` and the map sending `v` to `v ⊗ g`. -/
theorem semiInvariants_eq_ker {R C D : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    [Coalgebra R C] [AddCommGroup D] [Module R D] (f : C →ₗ[R] D) (g : D)
    (V : Type*) [AddCommGroup V] [Module R V] [Comodule R C V] :
    f.semiInvariants g V =
      ker (f.lTensor V ∘ₗ coact (R := R) (C := C) - (TensorProduct.mk R V D).flip g) :=
  eqLocus_eq_ker_sub _ _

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

/-- A morphism of comodules `i` reflects semi-invariant vectors of weight in `D` if it stays
injective after the tensor product with `D`, for example if it has a linear retraction. -/
theorem map_mem_semiInvariants_iff (i : Hom R C V W)
    (hi : Function.Injective (i.toLinearMap.rTensor D)) {m : V} :
    i m ∈ f.semiInvariants g W ↔ m ∈ f.semiInvariants g V := by
  refine ⟨fun hm ↦ LinearMap.mem_semiInvariants.mpr (hi ?_), i.map_mem_semiInvariants⟩
  have h := LinearMap.mem_semiInvariants.mp hm
  rwa [← i.map_coact_apply, ← LinearMap.rTensor_def, ← LinearMap.comp_apply (f.lTensor W),
    LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply] at h

end TauCeti.Comodule.Hom
