/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Line

/-!
# Determinant lines of surjective linear maps

The determinant line `det f = det (ker f) ⊗ (det (coker f))^*` of a surjective linear map `f` is
the determinant line of its kernel (`LinearMap.detLineEquivOfSurjective`): the cokernel is zero,
and the dual of its determinant line is identified with the ring through evaluation at the empty
exterior product. An orientation of a surjective operator, such as the linearized operator along a
regular solution of an elliptic problem, is therefore an orientation of its kernel. This file
records how this identification interacts with the transports of determinant lines.

* `LinearMap.detLineEquivOfSurjective_apply`: the identification is the contraction of the dual
  factor with the exterior product of any family of the right length in the cokernel.
* `LinearMap.detLineEquivOfSurjective_detLineCongrKerCoker`: an isomorphism of determinant lines
  induced by isomorphisms of kernels and cokernels (`LinearMap.detLineCongrKerCoker`) is, read
  through the identifications, the isomorphism of the determinant lines of the kernels.
* `LinearMap.detLineEquivOfSurjective_detLineCongrOfEq`: the same for the identification of the
  determinant lines of equal maps. The transport along a commuting square is treated by
  `LinearMap.detLineEquivOfSurjective_detLineCongr` in `TauCeti.LinearAlgebra.Determinant.Line`.
* `LinearMap.kerEquivDetLine`: the kernel of a surjective map is identified with its determinant
  line when it has rank one, since a module of rank one is its own determinant line
  (`TauCeti.detLineEquivOfFinrankEqOne`). So a nonzero kernel vector of such a map, for instance the
  infinitesimal translation along a rigid trajectory, orients the map.

These are the surjective counterparts of `LinearMap.detLineEquivOfBijective_detLineCongrKerCoker`.
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti

variable {R : Type*} [CommRing R] {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W]

/-- A module of rank one is its own determinant line: the vector `v` goes to the exterior product
of the one-term family `v`. -/
def detLineEquivOfFinrankEqOne (h : finrank R V = 1) : V ≃ₗ[R] detLine R V :=
  (exteriorPower.oneEquiv R V).symm.trans (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· V) h.symm))

/-- In the exterior algebra, the element of the determinant line of a module of rank one given by
`v` is the exterior product of the one-term family `v`. -/
theorem coe_detLineEquivOfFinrankEqOne (h : finrank R V = 1) (v : V) :
    (detLineEquivOfFinrankEqOne h v : ExteriorAlgebra R V) =
      ExteriorAlgebra.ιMulti R 1 fun _ ↦ v := by
  simp [detLineEquivOfFinrankEqOne, exteriorPower.oneEquiv_symm_apply]

/-- Isomorphisms of modules of rank one are their own maps of determinant lines. -/
@[simp]
theorem detLineCongr_detLineEquivOfFinrankEqOne (hV : finrank R V = 1) (hW : finrank R W = 1)
    (e : V ≃ₗ[R] W) (v : V) :
    e.detLineCongr (detLineEquivOfFinrankEqOne hV v) = detLineEquivOfFinrankEqOne hW (e v) :=
  Subtype.ext ((LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti e
    (coe_detLineEquivOfFinrankEqOne hV v)).trans (coe_detLineEquivOfFinrankEqOne hW (e v)).symm)

end TauCeti

namespace LinearMap

variable {R : Type*} [CommRing R] [Nontrivial R] {M N M' N' : Type*} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N']
  [Module R N'] {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}

/-- **The identification of the determinant line of a surjective map with that of its kernel** is
the contraction of the dual factor with the exterior product of any family `w` of
`dim (coker f) = 0` vectors of the cokernel. -/
theorem detLineEquivOfSurjective_apply (hf : Function.Surjective f)
    (w : Fin (finrank R (N ⧸ range f)) → N ⧸ range f) (y : f.detLine) :
    detLineEquivOfSurjective hf y =
      TensorProduct.rid R _ ((Dual.eval R _ (exteriorPower.ιMulti R _ w)).lTensor _ y) := by
  induction y using TensorProduct.inductionOn with
  | tmul x φ => simp [detLineEquivOfSurjective_tmul_ιMulti hf x φ w]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- **Isomorphisms of kernels and cokernels, for surjective maps.** Read through the
identifications of the determinant lines of the surjective maps `f` and `g` with those of their
kernels, the isomorphism of determinant lines induced by isomorphisms `e₁` of kernels and `e₂` of
cokernels is the isomorphism of the determinant lines of the kernels induced by `e₁`. -/
theorem detLineEquivOfSurjective_detLineCongrKerCoker (hf : Function.Surjective f)
    (hg : Function.Surjective g) (e₁ : ker f ≃ₗ[R] ker g)
    (e₂ : (N ⧸ range f) ≃ₗ[R] (N' ⧸ range g)) (x : f.detLine) :
    detLineEquivOfSurjective hg (detLineCongrKerCoker e₁ e₂ x) =
      e₁.detLineCongr (detLineEquivOfSurjective hf x) := by
  have hcoker := finrank_quotient_range_eq_zero_of_surjective hg
  let w : Fin (finrank R (N' ⧸ range g)) → N' ⧸ range g := fun i ↦ (Fin.cast hcoker i).elim0
  induction x using TensorProduct.inductionOn with
  | tmul a φ =>
    rw [detLineCongrKerCoker_tmul, detLineEquivOfSurjective_tmul_ιMulti hg _ _ w,
      detLineEquivOfSurjective_tmul_ιMulti hf _ _ (e₂.symm ∘ w ∘ Fin.cast e₂.finrank_eq),
      map_smul]
    simp [Function.comp_def]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **Equal surjective maps.** Read through the identifications of the determinant lines of the
equal surjective maps `f = g` with those of their kernels, the identification of their
determinant lines is the isomorphism of the determinant lines of their equal kernels. -/
theorem detLineEquivOfSurjective_detLineCongrOfEq {g : M →ₗ[R] N} (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : f = g) (x : f.detLine) :
    detLineEquivOfSurjective hg (detLineCongrOfEq h x) =
      (LinearEquiv.ofEq _ _ (congrArg ker h)).detLineCongr (detLineEquivOfSurjective hf x) := by
  subst h
  rw [detLineCongrOfEq_rfl, LinearEquiv.refl_apply, LinearEquiv.ofEq_rfl,
    LinearEquiv.detLineCongr_refl, LinearEquiv.refl_apply]

/-- The inverse form of `LinearMap.detLineEquivOfSurjective_detLineCongrOfEq`: the identification
of the determinant lines of equal surjective maps carries the element given by `a ∈ det (ker f)`
to the element given by `a` transported to the equal kernel. -/
theorem detLineCongrOfEq_detLineEquivOfSurjective_symm {g : M →ₗ[R] N}
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f = g)
    (a : TauCeti.detLine R (ker f)) :
    detLineCongrOfEq h ((detLineEquivOfSurjective hf).symm a) =
      (detLineEquivOfSurjective hg).symm
        ((LinearEquiv.ofEq _ _ (congrArg ker h)).detLineCongr a) := by
  rw [LinearEquiv.eq_symm_apply, detLineEquivOfSurjective_detLineCongrOfEq hf hg,
    LinearEquiv.apply_symm_apply]

/-- **The kernel of a surjective map, if of rank one, is its determinant line.** The vector `x` goes
to the element of the determinant line given by the one-term exterior product of `x`. -/
def kerEquivDetLine (hf : Function.Surjective f) (h : finrank R (ker f) = 1) :
    ker f ≃ₗ[R] f.detLine :=
  (TauCeti.detLineEquivOfFinrankEqOne h).trans (detLineEquivOfSurjective hf).symm

/-- The element of the determinant line given by a kernel vector `x`, read through
`LinearMap.detLineEquivOfSurjective`. -/
theorem kerEquivDetLine_apply (hf : Function.Surjective f) (h : finrank R (ker f) = 1)
    (x : ker f) : kerEquivDetLine hf h x =
      (detLineEquivOfSurjective hf).symm (TauCeti.detLineEquivOfFinrankEqOne h x) :=
  (rfl)

end LinearMap
