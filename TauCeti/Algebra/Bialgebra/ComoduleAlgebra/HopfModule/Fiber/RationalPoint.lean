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

A linear map `π : M → V` which is surjective with kernel `(ker q) M` identifies `V` with the fibre.
The predicate `TauCeti.IsFiberMap q π` says this. It avoids the choice of a model: for a
representation `W`, the fibre of `M ⊗ W` is `V ⊗ W` (`TauCeti.IsFiberMap.rTensor`).

## Main definitions

* `TauCeti.IsFiberMap q π`: the linear map `π : M → V` identifies `V` with the fibre of `M` at `q`.
* `TauCeti.IsRelativeHopfModule.fiberSubcomodule`: the submodule `(ker q) M`, as a subcomodule for
  a group which maps to the stabilizer of `q`.

## Main results

* `TauCeti.IsFiberMap.rTensor`: the fibre of `M ⊗ W` is `V ⊗ W`.
* `TauCeti.IsRelativeHopfModule.isFiberMap_mkQ_fiberSubcomodule`: the quotient comodule by
  `(ker q) M` is the fibre.
-/

public section

open scoped TensorProduct

namespace TauCeti

section IsFiberMap

variable {R A M V : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [AddCommGroup V] [Module R V]

/-- A linear map `π : M → V` out of an `A`-module **identifies `V` with the fibre** of `M` at the
point `q : A → R` if it is surjective with kernel `(ker q) M`. So `V` is the base change of `M`
along `q`. This is a predicate on `q` itself, whereas `IsBaseChange` would need an `A`-algebra
structure on `R` and an `A`-module structure on `V` that come from `q`. -/
structure IsFiberMap (q : A →ₐ[R] R) (π : M →ₗ[R] V) : Prop where
  /-- The map to the fibre is surjective. -/
  surjective : Function.Surjective π
  /-- The kernel of the map to the fibre is `(ker q) M`. -/
  apply_eq_zero_iff (m : M) : π m = 0 ↔ m ∈ RingHom.ker (q : A →+* R) • (⊤ : Submodule A M)

variable {q : A →ₐ[R] R} {π : M →ₗ[R] V} [IsScalarTower R A M]

/-- The algebra `A` acts on the fibre at `q` through `q`. -/
theorem IsFiberMap.map_smul (hπ : IsFiberMap q π) (a : A) (m : M) : π (a • m) = q a • π m := by
  rw [← sub_eq_zero, ← _root_.map_smul, ← map_sub, hπ.apply_eq_zero_iff,
    ← algebraMap_smul A (q a) m, ← sub_smul]
  exact Submodule.smul_mem_smul (by simp [RingHom.mem_ker]) trivial

variable (M q) in
/-- The quotient `M ⧸ (ker q) M` is the fibre of `M` at `q`. -/
theorem isFiberMap_mkQ : IsFiberMap q
    ((RingHom.ker (q : A →+* R) • (⊤ : Submodule A M)).restrictScalars R).mkQ where
  surjective := Submodule.mkQ_surjective _
  apply_eq_zero_iff m := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]

variable (q) in
/-- The fibre of `A` at `q` is `R`. -/
theorem isFiberMap_toLinearMap : IsFiberMap q q.toLinearMap where
  surjective r := ⟨algebraMap R A r, q.commutes r⟩
  apply_eq_zero_iff a := by
    rw [smul_eq_mul, Ideal.mul_top]
    exact RingHom.mem_ker.symm

/-- The fibre at `q` of the `A`-module `M ⊗[R] W` is `V ⊗[R] W`, where `V` is the fibre of `M`. -/
theorem IsFiberMap.rTensor (hπ : IsFiberMap q π) (W : Type*) [AddCommGroup W] [Module R W] :
    IsFiberMap q (π.rTensor W) where
  surjective := LinearMap.rTensor_surjective W hπ.surjective
  apply_eq_zero_iff x := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := (rTensor_exact W (LinearMap.exact_subtype_ker_map π) hπ.surjective x).mp hx
      clear hx
      induction y with
      | add y y' hy hy' => exact map_add (π.ker.subtype.rTensor W) y y' ▸ add_mem hy hy'
      | tmul n w =>
        rw [LinearMap.rTensor_tmul, Submodule.subtype_apply]
        refine Submodule.smul_induction_on ((hπ.apply_eq_zero_iff n).mp n.property)
          (fun a ha m _ ↦ ?_) fun m m' hm hm' ↦ ?_
        · exact Submodule.smul_mem_smul (N := (⊤ : Submodule A (M ⊗[R] W))) ha
            (n := m ⊗ₜ[R] w) trivial
        · rw [TensorProduct.add_tmul]
          exact add_mem hm hm'
    · refine Submodule.smul_induction_on hx (fun a ha y _ ↦ ?_) fun x y hx hy ↦ ?_
      · have ha : q a = 0 := RingHom.mem_ker.mp ha
        induction y with
        | add y y' hy hy' => rw [smul_add, map_add, hy trivial, hy' trivial, add_zero]
        | tmul m w => simp [TensorProduct.smul_tmul', hπ.map_smul, ha]
      · rw [map_add, hx, hy, add_zero]

end IsFiberMap

namespace IsRelativeHopfModule

open Comodule (coact)
open ComoduleAlgebra (orbitAlgHom stabilizerHopfIdeal)

variable {R H A B M : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Comodule R H M]
  [IsRelativeHopfModule R H A M] [Ring B] [Bialgebra R B] {q : A →ₐ[R] R} {f : H →ₐc[R] B}

/-- After projection to the fibre, the coaction of `a • m` is the coaction of `m`, multiplied by the
value of the orbit map at `a`. -/
private theorem map_coact_smul {V : Type*} [AddCommGroup V] [Module R V] {π : M →ₗ[R] V}
    (hπ : IsFiberMap q π) (a : A) (m : M) :
    TensorProduct.map π (f.toCoalgHom : H →ₗ[R] B) (coact (a • m)) =
      LinearMap.lTensorHom V (LinearMap.mul R B (f (orbitAlgHom H q a)))
        (TensorProduct.map π (f.toCoalgHom : H →ₗ[R] B) (coact m)) := by
  have key (x : A ⊗[R] H) (y : M ⊗[R] H) :
      TensorProduct.map π (f.toCoalgHom : H →ₗ[R] B) (tensorSMul R H A M x y) =
        LinearMap.lTensorHom V (LinearMap.mul R B (f (TensorProduct.lid R H
          (TensorProduct.map q.toLinearMap .id x))))
            (TensorProduct.map π (f.toCoalgHom : H →ₗ[R] B) y) := by
    induction x with
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul a h =>
      induction y with
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | tmul m h' => simp [hπ.map_smul, TensorProduct.smul_tmul]
  rw [coact_smul_eq_tensorSMul, key, ComoduleAlgebra.orbitAlgHom_apply,
    Comodule.matrixCoefficient_def]

/-- The projection to the fibre kills the coaction of its kernel. -/
private theorem map_coact_eq_zero {V : Type*} [AddCommGroup V] [Module R V] {π : M →ₗ[R] V}
    (hπ : IsFiberMap q π) (hf : (stabilizerHopfIdeal H q).toIdeal ≤ RingHom.ker (f : H →+* B))
    {m : M} (hm : m ∈ RingHom.ker (q : A →+* R) • (⊤ : Submodule A M)) :
    TensorProduct.map π (f.toCoalgHom : H →ₗ[R] B) (coact m) = 0 := by
  refine Submodule.smul_induction_on (p := fun m ↦
    TensorProduct.map π (f.toCoalgHom : H →ₗ[R] B) (coact m) = 0) hm (fun a ha m _ ↦ ?_)
      fun m m' hm hm' ↦ ?_
  · have h0 : f (orbitAlgHom H q a) = 0 := hf <| by
      rw [ComoduleAlgebra.stabilizerHopfIdeal_toIdeal]
      exact Ideal.mem_map_of_mem _ ha
    rw [map_coact_smul hπ, h0, map_zero, map_zero, LinearMap.zero_apply]
  · rw [map_add, map_add, hm, hm', add_zero]

variable (M) in
/-- The submodule `(ker q) M` of a relative Hopf module `M`, as a subcomodule for a bialgebra `B`
with a morphism `f : H → B` that kills the ideal of the stabilizer of `q`. The quotient by it is the
fibre of `M` at `q`, as a representation of the group that maps to the stabilizer by `f`. -/
noncomputable def fiberSubcomodule
    (hf : (stabilizerHopfIdeal H q).toIdeal ≤ RingHom.ker (f : H →+* B)) :
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    Subcomodule R B M :=
  letI := Comodule.Corestrict (M := M) f.toCoalgHom
  { carrier := (RingHom.ker (q : A →+* R) • (⊤ : Submodule A M)).restrictScalars R
    coact_mem' m hm := by
      refine (rTensor_exact B (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) _).mp ?_
      rw [Comodule.corestrict_coact_apply, LinearMap.rTensor_def, TensorProduct.map_map,
        LinearMap.comp_id, LinearMap.id_comp]
      exact map_coact_eq_zero (isFiberMap_mkQ M q) hf hm }

variable (hf : (stabilizerHopfIdeal H q).toIdeal ≤ RingHom.ker (f : H →+* B))

/-- The underlying submodule of `fiberSubcomodule` is `(ker q) M`. -/
@[simp]
theorem fiberSubcomodule_toSubmodule :
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    (fiberSubcomodule M hf).toSubmodule =
      (RingHom.ker (q : A →+* R) • (⊤ : Submodule A M)).restrictScalars R :=
  (rfl)

/-- **The fibre at a rational point is a representation of the stabilizer.** The quotient of the
comodule `M` by the subcomodule `(ker q) M` is the fibre of `M` at `q`. -/
theorem isFiberMap_mkQ_fiberSubcomodule :
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    IsFiberMap q (fiberSubcomodule M hf).mkQ.toLinearMap :=
  isFiberMap_mkQ M q

end IsRelativeHopfModule

end TauCeti
