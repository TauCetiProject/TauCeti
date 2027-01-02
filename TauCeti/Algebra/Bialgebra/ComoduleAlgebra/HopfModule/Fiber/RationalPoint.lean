/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.StabilizerHopfIdeal
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Fiber.Projection

/-!
# The fibre of an equivariant module at a rational point

Let the affine group scheme `G = Spec H` act on `X = Spec A` over a commutative ring `R`, let
`q : A → R` be a point of `X` over the base, and let `M` be a relative Hopf module over `A`, that
is, a `G`-equivariant quasi-coherent module on `X`. The fibre of `M` at `q` is `M ⧸ (ker q) M`. It
is a representation of the stabilizer of `q`, and so of each group `S = Spec B` with a homomorphism
`S → G` to the stabilizer.

The file `TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Stabilizer` has the action of the
points of the stabilizer on the fibre `T ⊗[A] M` of a point with values in an algebra `T`. The
present file gives the fibre at a rational point as a comodule.

The fibre is described by the predicate `TauCeti.IsFiberProjection q π`, which says that the linear
map `π : M → V` identifies `V` with the fibre.

## Main definitions

* `TauCeti.IsRelativeHopfModule.fiberKerSubcomodule`: the submodule `(ker q) M`, as a subcomodule
  for a group which maps to the stabilizer of `q`.

## Main results

* `TauCeti.IsRelativeHopfModule.rTensor_coact_smul`: after projection to the fibre, the coaction is
  semilinear along the orbit map of `q`.
* `TauCeti.IsRelativeHopfModule.isFiberProjection_mkQ_fiberKerSubcomodule`: the quotient comodule by
  `(ker q) M` is the fibre.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace IsRelativeHopfModule

open Comodule (coact)
open ComoduleAlgebra (orbitAlgHom stabilizerHopfIdeal)

/-- **The projected coaction is semilinear along the orbit map.** If `A` acts on `V` through `q`, by
means of the linear map `π : M → V`, then the coaction of `a • m`, projected to `V ⊗[R] H`, is that
of `m` multiplied by the value of the orbit map at `a`. -/
theorem rTensor_coact_smul {R H A M V : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
    [Semiring A] [Algebra R A] [ComoduleAlgebra R H A] [AddCommMonoid M] [Module R M] [Module A M]
    [IsScalarTower R A M] [Comodule R H M] [IsRelativeHopfModule R H A M] [AddCommMonoid V]
    [Module R V] {q : A →ₐ[R] R} {π : M →ₗ[R] V} (hπ : ∀ (a : A) (m : M), π (a • m) = q a • π m)
    (a : A) (m : M) :
    π.rTensor H (coact (a • m)) =
      (LinearMap.mul R H (orbitAlgHom H q a)).lTensor V (π.rTensor H (coact m)) := by
  have key (x : A ⊗[R] H) (y : M ⊗[R] H) :
      π.rTensor H (tensorSMul R H A M x y) =
        LinearMap.lTensorHom V (LinearMap.mul R H (TensorProduct.lid R H
          (TensorProduct.map q.toLinearMap .id x))) (π.rTensor H y) := by
    induction x with
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul a h =>
      induction y with
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | tmul m h' => simp [hπ, TensorProduct.smul_tmul]
  rw [coact_smul_eq_tensorSMul, key, ComoduleAlgebra.orbitAlgHom_apply,
    Comodule.matrixCoefficient_def, LinearMap.coe_lTensorHom]

variable {R H A B M : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Comodule R H M]
  [IsRelativeHopfModule R H A M] [Ring B] [Bialgebra R B] {q : A →ₐ[R] R} {f : H →ₐc[R] B}

/-- The projection to the fibre kills the coaction of its kernel. -/
private theorem map_coact_eq_zero {V : Type*} [AddCommGroup V] [Module R V] {π : M →ₗ[R] V}
    (hπ : IsFiberProjection q π)
    (hf : (stabilizerHopfIdeal H q).toIdeal ≤ RingHom.ker (f : H →+* B))
    {m : M} (hm : m ∈ RingHom.ker (q : A →+* R) • (⊤ : Submodule A M)) :
    TensorProduct.map π (f.toCoalgHom : H →ₗ[R] B) (coact m) = 0 := by
  refine Submodule.smul_induction_on (p := fun m ↦
    TensorProduct.map π (f.toCoalgHom : H →ₗ[R] B) (coact m) = 0) hm (fun a ha m _ ↦ ?_)
      fun m m' hm hm' ↦ ?_
  · have h0 : f (orbitAlgHom H q a) = 0 := RingHom.mem_ker.mp <| hf <| by
      rw [ComoduleAlgebra.stabilizerHopfIdeal_toIdeal]
      exact Ideal.mem_map_of_mem _ ha
    have h (x : V ⊗[R] H) : (f.toCoalgHom : H →ₗ[R] B).lTensor V
        ((LinearMap.mul R H (orbitAlgHom H q a)).lTensor V x) = 0 := by
      induction x with
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | tmul v b => simp [h0]
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, rTensor_coact_smul hπ.map_smul, h]
  · rw [map_add, map_add, hm, hm', add_zero]

variable (M) in
/-- The submodule `(ker q) M` of a relative Hopf module `M`, as a subcomodule for a bialgebra `B`
with a morphism `f : H → B` that kills the ideal of the stabilizer of `q`. The quotient by it is the
fibre of `M` at `q`, as a representation of the group that maps to the stabilizer by `f`. -/
noncomputable def fiberKerSubcomodule
    (hf : (stabilizerHopfIdeal H q).toIdeal ≤ RingHom.ker (f : H →+* B)) :
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    Subcomodule R B M :=
  letI := Comodule.Corestrict (M := M) f.toCoalgHom
  { carrier := (RingHom.ker (q : A →+* R) • (⊤ : Submodule A M)).restrictScalars R
    coact_mem' m hm := by
      refine (rTensor_exact B (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) _).mp ?_
      rw [Comodule.corestrict_coact_apply, LinearMap.rTensor_def, TensorProduct.map_map,
        LinearMap.comp_id, LinearMap.id_comp]
      exact map_coact_eq_zero (isFiberProjection_mkQ M q) hf hm }

variable (hf : (stabilizerHopfIdeal H q).toIdeal ≤ RingHom.ker (f : H →+* B))

/-- The underlying submodule of `fiberKerSubcomodule` is `(ker q) M`. -/
@[simp]
theorem fiberKerSubcomodule_toSubmodule :
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    (fiberKerSubcomodule M hf).toSubmodule =
      (RingHom.ker (q : A →+* R) • (⊤ : Submodule A M)).restrictScalars R :=
  (rfl)

/-- The elements of `fiberKerSubcomodule` are those of `(ker q) M`. -/
@[simp]
theorem mem_fiberKerSubcomodule {m : M} :
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    m ∈ fiberKerSubcomodule M hf ↔ m ∈ RingHom.ker (q : A →+* R) • (⊤ : Submodule A M) := by
  let := Comodule.Corestrict (M := M) f.toCoalgHom
  rw [← Subcomodule.mem_toSubmodule, fiberKerSubcomodule_toSubmodule, Submodule.restrictScalars_mem]

/-- **The fibre at a rational point is a representation of the stabilizer.** The quotient of the
comodule `M` by the subcomodule `(ker q) M` is the fibre of `M` at `q`. -/
theorem isFiberProjection_mkQ_fiberKerSubcomodule :
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    IsFiberProjection q (fiberKerSubcomodule M hf).mkQ.toLinearMap :=
  letI := Comodule.Corestrict (M := M) f.toCoalgHom
  { surjective := by
      rw [Comodule.Hom.coe_toLinearMap]
      exact (fiberKerSubcomodule M hf).mkQ_surjective
    apply_eq_zero_iff m := by
      rw [Comodule.Hom.coe_toLinearMap, Subcomodule.mkQ_eq_zero_iff, mem_fiberKerSubcomodule] }

end IsRelativeHopfModule

end TauCeti
