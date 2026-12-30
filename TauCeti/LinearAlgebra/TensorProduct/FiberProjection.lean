/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Maps

/-!
# The fibre of a module at a rational point

Let `A` be a commutative algebra over a commutative ring `R`, let `q : A → R` be a point of `Spec A`
over the base, and let `M` be an `A`-module. The fibre of `M` at `q` is `M ⧸ (ker q) M`. A linear
map `π : M → V` which is surjective with kernel `(ker q) M` identifies `V` with the fibre. The
predicate `TauCeti.IsFiberProjection q π` says this. It avoids the choice of a model: for an
`R`-module `W`, the fibre of `M ⊗ W` is `V ⊗ W` (`TauCeti.IsFiberProjection.rTensor`).

The version for the base change to a quotient ring, with a module structure over that ring, is
`IsBaseChange.quotient_iff`.

## Main definitions

* `TauCeti.IsFiberProjection q π`: the linear map `π : M → V` identifies `V` with the fibre of `M`
  at `q`.
* `TauCeti.IsFiberProjection.lift`: a linear map out of `M` on which `A` acts through `q` descends
  to the fibre.
* `TauCeti.IsFiberProjection.equiv`: the isomorphism between two models of the fibre.

## Main results

* `TauCeti.isFiberProjection_mkQ`: the quotient `M ⧸ (ker q) M` is the fibre.
* `TauCeti.IsFiberProjection.rTensor`: the fibre of `M ⊗ W` is `V ⊗ W`.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R A M V : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [AddCommGroup V] [Module R V]

/-- A linear map `π : M → V` out of an `A`-module **identifies `V` with the fibre** of `M` at the
point `q : A → R` if it is surjective with kernel `(ker q) M`. So `V` is the base change of `M`
along `q`. This is a predicate on `q` itself, whereas `IsBaseChange` would need an `A`-algebra
structure on `R` and an `A`-module structure on `V` that come from `q`. -/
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

/-- The fibre at `q` of the `A`-module `M ⊗[R] W` is `V ⊗[R] W`, where `V` is the fibre of `M`. -/
theorem IsFiberProjection.rTensor (hπ : IsFiberProjection q π) (W : Type*) [AddCommGroup W]
    [Module R W] :
    IsFiberProjection q (π.rTensor W) where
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

/-! ### The universal property -/

section Lift

variable {P V' : Type*} [AddCommGroup P] [Module R P] [AddCommGroup V'] [Module R V']
  {π' : M →ₗ[R] V'}

omit [IsScalarTower R A M] in
/-- Two linear maps out of the fibre are equal if they agree after composition with the projection
to the fibre. -/
theorem IsFiberProjection.hom_ext (hπ : IsFiberProjection q π) {f g : V →ₗ[R] P}
    (h : f ∘ₗ π = g ∘ₗ π) : f = g :=
  (LinearMap.cancel_right hπ.surjective).mp h

omit [IsScalarTower R A M] in
/-- **The universal property of the fibre.** A linear map `φ` out of `M` on which `A` acts through
`q` descends to the fibre. -/
noncomputable def IsFiberProjection.lift (hπ : IsFiberProjection q π) (φ : M →ₗ[R] P)
    (hφ : ∀ (a : A) (m : M), φ (a • m) = q a • φ m) : V →ₗ[R] P :=
  π.liftOfSurjective hπ.surjective ⟨φ, fun m hm ↦ by
    refine Submodule.smul_induction_on ((hπ.apply_eq_zero_iff m).mp hm) (fun a ha m _ ↦ ?_)
      fun m m' hm hm' ↦ add_mem hm hm'
    rw [LinearMap.mem_ker, hφ, show q a = 0 from RingHom.mem_ker.mp ha, zero_smul]⟩

omit [IsScalarTower R A M] in
/-- The descended map is `φ` after composition with the projection to the fibre. -/
@[simp]
theorem IsFiberProjection.lift_apply (hπ : IsFiberProjection q π) (φ : M →ₗ[R] P)
    (hφ : ∀ (a : A) (m : M), φ (a • m) = q a • φ m) (m : M) : hπ.lift φ hφ (π m) = φ m :=
  LinearMap.equivOfSurjective_apply hπ.surjective _

/-- **The fibre is unique**: two models of the fibre of `M` at `q` are isomorphic, compatibly with
the projections from `M`. -/
noncomputable def IsFiberProjection.equiv (hπ : IsFiberProjection q π)
    (hπ' : IsFiberProjection q π') : V ≃ₗ[R] V' :=
  .ofLinearMap (hπ.lift π' hπ'.map_smul) (hπ'.lift π hπ.map_smul)
    (hπ'.hom_ext <| by ext; simp) (hπ.hom_ext <| by ext; simp)

/-- The isomorphism between two models of the fibre is compatible with the projections. -/
@[simp]
theorem IsFiberProjection.equiv_apply (hπ : IsFiberProjection q π) (hπ' : IsFiberProjection q π')
    (m : M) : hπ.equiv hπ' (π m) = π' m := by
  simp [IsFiberProjection.equiv]

/-- The inverse of the isomorphism between two models exchanges the models. -/
@[simp]
theorem IsFiberProjection.equiv_symm (hπ : IsFiberProjection q π) (hπ' : IsFiberProjection q π') :
    (hπ.equiv hπ').symm = hπ'.equiv hπ :=
  (rfl)

end Lift

end TauCeti
