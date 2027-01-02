/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.IsTensorProduct
import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# The fibre of a module at a rational point

Let `A` be a commutative algebra over a commutative ring `R`, let `q : A → R` be a point of `Spec A`
over the base, and let `M` be an `A`-module. The fibre of `M` at `q` is `M ⧸ (ker q) M`. A linear
map `π : M → V` which is surjective with kernel `(ker q) M` identifies `V` with the fibre. The
predicate `TauCeti.IsFiberProjection q π` says this. It avoids the choice of a model: for an
`R`-module `W`, the fibre of `M ⊗ W` is `V ⊗ W` (`TauCeti.IsFiberProjection.rTensor`).

If `A` acts on `R` and on `V` through `q`, this says that `V` is the base change of `M` along `q`
(`TauCeti.isFiberProjection_iff_isBaseChange`).

## Main definitions

* `TauCeti.IsFiberProjection q π`: the linear map `π : M → V` identifies `V` with the fibre of `M`
  at `q`.

## Main results

* `TauCeti.isFiberProjection_mkQ`: the quotient `M ⧸ (ker q) M` is the fibre.
* `TauCeti.IsFiberProjection.rTensor`: the fibre of `M ⊗ W` is `V ⊗ W`.
* `TauCeti.IsFiberProjection.comp_subtype_smul_top`: for an element `e` with value `1` at `q`, the
  modules `M` and `e M` have the same fibre at `q`.
* `TauCeti.isFiberProjection_iff_isBaseChange`: comparison with `IsBaseChange`, which gives the
  universal property of the fibre.
-/

public section

open scoped TensorProduct Pointwise

namespace TauCeti

variable {R A M V : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [AddCommGroup V] [Module R V]

/-- A linear map `π : M → V` out of an `A`-module **identifies `V` with the fibre** of `M` at the
point `q : A → R` if it is surjective with kernel `(ker q) M`. So `V` is the base change of `M`
along `q`. This is a predicate on `q` itself, whereas `IsBaseChange` needs an `A`-algebra structure
on `R` and an `A`-module structure on `V` that come from `q`
(`TauCeti.isFiberProjection_iff_isBaseChange`). -/
structure IsFiberProjection (q : A →ₐ[R] R) (π : M →ₗ[R] V) : Prop where
  /-- The map to the fibre is surjective. -/
  surjective : Function.Surjective π
  /-- The kernel of the map to the fibre is `(ker q) M`. -/
  apply_eq_zero_iff (m : M) : π m = 0 ↔ m ∈ RingHom.ker (q : A →+* R) • (⊤ : Submodule A M)

variable {q : A →ₐ[R] R} {π : M →ₗ[R] V} [IsScalarTower R A M]

/-- The algebra `A` acts on the fibre at `q` through `q`. -/
theorem IsFiberProjection.map_smul (hπ : IsFiberProjection q π) (a : A) (m : M) :
    π (a • m) = q a • π m := by
  rw [← sub_eq_zero, ← _root_.map_smul, ← map_sub, hπ.apply_eq_zero_iff,
    ← algebraMap_smul A (q a) m, ← sub_smul]
  exact Submodule.smul_mem_smul (by simp [RingHom.mem_ker]) trivial

variable (M q) in
/-- The quotient `M ⧸ (ker q) M` is the fibre of `M` at `q`. -/
theorem isFiberProjection_mkQ : IsFiberProjection q
    ((RingHom.ker (q : A →+* R) • (⊤ : Submodule A M)).restrictScalars R).mkQ where
  surjective := Submodule.mkQ_surjective _
  apply_eq_zero_iff m := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]

variable (q) in
/-- The fibre of `A` at `q` is `R`. -/
theorem isFiberProjection_toLinearMap : IsFiberProjection q q.toLinearMap where
  surjective r := ⟨algebraMap R A r, q.commutes r⟩
  apply_eq_zero_iff a := by
    rw [smul_eq_mul, Ideal.mul_top]
    exact RingHom.mem_ker.symm

omit [IsScalarTower R A M] in
/-- **The fibre is a base change.** Let `A` act on `R` and on `V` through `q`. Then `π : M → V`
identifies `V` with the fibre of `M` at `q` if and only if it exhibits `V` as the base change of `M`
along `q : A → R`. So the universal property of the fibre and the uniqueness of its models are
`IsBaseChange.lift` and `IsBaseChange.equiv`. -/
theorem isFiberProjection_iff_isBaseChange (hπ : ∀ (a : A) (m : M), π (a • m) = q a • π m) :
    letI : Algebra A R := (q : A →+* R).toAlgebra
    letI : Module A V := .compHom V (q : A →+* R)
    haveI : IsScalarTower A R V := .of_algebraMap_smul fun _ _ ↦ rfl
    IsFiberProjection q π ↔
      IsBaseChange R ({ toFun := π, map_add' := π.map_add, map_smul' := hπ } : M →ₗ[A] V) := by
  let : Algebra A R := (q : A →+* R).toAlgebra
  let : Module A V := .compHom V (q : A →+* R)
  have : IsScalarTower A R V := .of_algebraMap_smul fun _ _ ↦ rfl
  have hA : algebraMap A R = (q : A →+* R) := RingHom.algebraMap_toAlgebra _
  let π' : M →ₗ[A] V := { toFun := π, map_add' := π.map_add, map_smul' := hπ }
  -- By construction, `π'` is the map `π`.
  have hπ' (m : M) : m ∈ LinearMap.ker π' ↔ π m = 0 := LinearMap.mem_ker
  rw [IsBaseChange.iff_of_surjective_algebraMap fun r ↦ ⟨algebraMap R A r, q.commutes r⟩, hA]
  exact ⟨fun h ↦ ⟨h.surjective, Submodule.ext fun m ↦ (hπ' m).trans (h.apply_eq_zero_iff m)⟩,
    fun h ↦ ⟨h.1, fun m ↦ (hπ' m).symm.trans (SetLike.ext_iff.mp h.2 m)⟩⟩

/-- The fibre at `q` of the `A`-module `M ⊗[R] W` is `V ⊗[R] W`, where `V` is the fibre of `M`. -/
theorem IsFiberProjection.rTensor (hπ : IsFiberProjection q π) (W : Type*) [AddCommGroup W]
    [Module R W] :
    IsFiberProjection q (π.rTensor W) := by
  let : Algebra A R := (q : A →+* R).toAlgebra
  let : Module A V := .compHom V (q : A →+* R)
  have : IsScalarTower A R V := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R A R := .of_algebraMap_eq fun r ↦ (q.commutes r).symm
  have : IsScalarTower R A V := .of_algebraMap_smul fun r v ↦ congrArg (· • v) (q.commutes r)
  have h := (IsBaseChange.iff_of_surjective_algebraMap
    (fun r ↦ ⟨algebraMap R A r, q.commutes r⟩) _).mp (isBaseChange_tensorProduct_map (R := R)
      (P := W) R ((isFiberProjection_iff_isBaseChange hπ.map_smul).mp hπ))
  -- The base change of `π` along `q`, tensored with `W`, is the map `π ⊗ W`.
  exact ⟨h.1, fun x ↦ LinearMap.mem_ker.symm.trans (SetLike.ext_iff.mp h.2 x)⟩

/-- **The fibre of `e M`.** Let `e` be an element of `A` with value `1` at `q`. Then `M` and its
submodule `e M` have the same fibre at `q`. For an idempotent `e`, this is the fibre of the direct
summand of `M` cut out by `e`. -/
theorem IsFiberProjection.comp_subtype_smul_top (hπ : IsFiberProjection q π) {e : A}
    (hq : q e = 1) :
    IsFiberProjection q (π ∘ₗ (e • (⊤ : Submodule A M)).subtype.restrictScalars R) := by
  let P : Submodule A M := e • ⊤
  let r : M →ₗ[A] P := smulTopRetraction e
  have hr (m : M) : π (r m) = π m := by
    rw [coe_smulTopRetraction_apply, hπ.map_smul, hq, one_smul]
  refine ⟨fun v ↦ (hπ.surjective v).imp' r fun m hm ↦ (hr m).trans hm, fun p ↦ ⟨fun hp ↦ ?_,
    fun hp ↦ (hπ.apply_eq_zero_iff p).mpr ?_⟩⟩
  · obtain ⟨m, -, hm⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp p.property
    obtain rfl : r m = p := Subtype.ext ((coe_smulTopRetraction_apply e m).trans hm)
    have h := Submodule.mem_map_of_mem (f := r) ((hπ.apply_eq_zero_iff m).mp ((hr m).symm.trans hp))
    rw [Submodule.map_smul''] at h
    exact Submodule.smul_mono le_rfl le_top h
  · have h := Submodule.mem_map_of_mem (f := P.subtype) hp
    rw [Submodule.map_smul''] at h
    exact Submodule.smul_mono le_rfl le_top h

end TauCeti
