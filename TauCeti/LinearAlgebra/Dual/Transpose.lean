/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Transposition into a reflexive module

If `N` is reflexive, every linear map from the dual of `N` to the dual of `M` is the transpose
of a unique map from `M` to `N`. The equivalence `LinearMap.dualMapEquiv` recovers this map
by evaluating the given functionals at each vector of `M`.

If `M` is reflexive and the linear functionals on `N` separate points, then each retraction of the
transpose of `f : M → N` is the transpose of a section of `f`
(`LinearMap.exists_dualMap_eq_of_comp_dualMap_eq_id`).

For arbitrary modules, transposition commutes with scalar multiplication
(`LinearMap.dualMap_smul`), and the transpose of a map with a left inverse is surjective, so that
its cokernel is trivial (`LinearMap.subsingleton_quotient_range_dualMap_of_comp_eq_id`). A linear
map out of a projective module is bijective exactly when it and its transpose are surjective
(`LinearMap.bijective_iff_surjective_and_dualMap_surjective`).
-/

public section

open Module

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Transposition commutes with scalar multiplication. -/
@[simp]
theorem dualMap_smul (r : R) (f : M →ₗ[R] N) : (r • f).dualMap = r • f.dualMap :=
  map_smul Dual.transpose r f

/-- A linear map out of a projective module is bijective exactly when it and its dual are
surjective. -/
theorem bijective_iff_surjective_and_dualMap_surjective [Projective R M] (f : M →ₗ[R] N) :
    Function.Bijective f ↔ Function.Surjective f ∧ Function.Surjective f.dualMap := by
  refine ⟨fun h ↦ ⟨h.2, (LinearEquiv.ofBijective f h).dualMap.surjective⟩,
    fun ⟨h, h'⟩ ↦ ⟨fun m m' hm ↦ eval_apply_injective R (ext fun φ ↦ ?_), h⟩⟩
  obtain ⟨ψ, rfl⟩ := h' φ
  rw [Dual.eval_apply, Dual.eval_apply, dualMap_apply, dualMap_apply, hm]

variable [IsReflexive R N]

/-- Transposition is a linear equivalence when the target is reflexive. -/
noncomputable def dualMapEquiv : (M →ₗ[R] N) ≃ₗ[R] (Dual R N →ₗ[R] Dual R M) :=
  ((LinearEquiv.refl R M).arrowCongr (evalEquiv R N)).trans lflip

/-- The forward equivalence sends a linear map to its dual map. -/
@[simp]
theorem dualMapEquiv_apply (f : M →ₗ[R] N) : dualMapEquiv f = f.dualMap := by
  ext φ x
  simp [dualMapEquiv]

/-- The inverse recovers the vector of `N` representing the functional `φ ↦ g φ x`. -/
theorem dualMapEquiv_symm_apply (g : Dual R N →ₗ[R] Dual R M) (x : M) :
    dualMapEquiv.symm g x = (evalEquiv R N).symm (g.flip x) := by
  simp [dualMapEquiv]

/-- Pairing the recovered vector with `φ` evaluates `g φ` at the original vector. -/
@[simp]
theorem apply_dualMapEquiv_symm_apply (g : Dual R N →ₗ[R] Dual R M) (x : M) (φ : Dual R N) :
    φ (dualMapEquiv.symm g x) = g φ x := by
  simp [dualMapEquiv_symm_apply]

/-- Inverse transposition recovers a linear map from its dual. -/
@[simp]
theorem dualMapEquiv_symm_dualMap (f : M →ₗ[R] N) : dualMapEquiv.symm f.dualMap = f := by
  rw [← dualMapEquiv_apply, LinearEquiv.symm_apply_apply]

/-- The dual of the map recovered by inverse transposition is the original map of duals. -/
@[simp]
theorem dualMap_dualMapEquiv_symm (g : Dual R N →ₗ[R] Dual R M) :
    (dualMapEquiv.symm g).dualMap = g := by
  rw [← dualMapEquiv_apply, LinearEquiv.apply_symm_apply]

omit [IsReflexive R N] in
/-- A retraction `p` of the transpose of a linear map `f : M → N` is the transpose of a section `s`
of `f`, if `M` is reflexive and the linear functionals on `N` separate points. -/
theorem exists_dualMap_eq_of_comp_dualMap_eq_id [IsReflexive R M]
    (hN : Function.Injective (Dual.eval R N)) (f : M →ₗ[R] N)
    (p : Dual R M →ₗ[R] Dual R N) (hp : p ∘ₗ f.dualMap = id) :
    ∃ s : N →ₗ[R] M, s.dualMap = p ∧ f ∘ₗ s = id := by
  refine ⟨dualMapEquiv.symm p, dualMap_dualMapEquiv_symm p, ext fun n ↦ hN (ext fun g ↦ ?_)⟩
  rw [Dual.eval_apply, Dual.eval_apply, comp_apply, ← dualMap_apply, apply_dualMapEquiv_symm_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun hp g) n

/-- If a linear map `d` has a left inverse, then the cokernel of its transpose is trivial. -/
theorem subsingleton_quotient_range_dualMap_of_comp_eq_id {R M N : Type*} [CommRing R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {d : M →ₗ[R] N} {r : N →ₗ[R] M}
    (hr : r ∘ₗ d = id) : Subsingleton (Dual R M ⧸ range d.dualMap) :=
  Submodule.Quotient.subsingleton_iff.mpr <| range_eq_top.mpr <|
    surjective_of_comp_eq_id r.dualMap d.dualMap <| by
      rw [dualMap_comp_dualMap, hr, dualMap_id]

end LinearMap
