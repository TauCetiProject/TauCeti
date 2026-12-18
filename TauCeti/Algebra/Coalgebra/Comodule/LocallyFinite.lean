/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.LinearAlgebra.End.AdicLocallyFinite
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Local finiteness of point actions on comodules

Every point of a coalgebra `C` acts on the scalar extension of a comodule by a locally finite
endomorphism, `TauCeti.Comodule.isLocallyFinite_endOfPoint`: the orbit of `1 ⊗ v` consists of
values of the coaction of `v`, which involves only finitely many vectors. No hypothesis on `C` is
needed for this, and neither subcomodules nor the covering of a comodule by its finite
subcomodules enter.

## Main declarations

* `TauCeti.Comodule.isLocallyFinite_endOfPoint`: a point acts on the scalar extension of a
  comodule by a locally finite endomorphism.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w x

namespace Comodule

variable {R : Type u} [CommSemiring R] {C : Type v} [Semiring C] [Algebra R C] [Coalgebra R C]
  {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M]
  {A : Type x} [CommSemiring A] [Algebra R A]

/-- A point acts on the scalar extension of a comodule by a locally finite endomorphism: the
orbit of `a ⊗ v` lies in the scalar extension of any finitely generated submodule `N` of the
comodule for which the coaction of `v` lies in the image of `N ⊗ C`. -/
theorem isLocallyFinite_endOfPoint (g : C →ₐ[R] A) :
    Module.End.IsLocallyFinite (endOfPoint M g) ⊥ := by
  refine Module.End.isLocallyFinite_iff.2 fun n z ↦ ?_
  suffices h : ∃ P : Submodule A (A ⊗[R] M), P.FG ∧ ∀ k : ℕ, (endOfPoint M g ^ k) z ∈ P from
    h.imp fun P hP ↦ ⟨hP.1, fun k ↦ Submodule.mem_sup_left (hP.2 k)⟩
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨P, hP, hxP⟩ := hx
    obtain ⟨Q, hQ, hyQ⟩ := hy
    exact ⟨P ⊔ Q, hP.sup hQ, fun k ↦ by
      rw [map_add]
      exact add_mem (Submodule.mem_sup_left (hxP k)) (Submodule.mem_sup_right (hyQ k))⟩
  | tmul a v =>
    obtain ⟨N, hN, hv⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
      {coact (R := R) (C := C) v} (Set.finite_singleton _)
    obtain ⟨t, ht⟩ := hv rfl
    refine ⟨LinearMap.range (N.subtype.baseChange A),
      Module.Finite.iff_fg.1 (Module.Finite.range _), fun k ↦ ?_⟩
    -- The `k`-th vector of the orbit of `1 ⊗ v` is the coaction of `v` evaluated at a linear map.
    obtain ⟨φ, hφ⟩ := exists_pow_endOfPoint_one_tmul_eq g v k
    rw [TensorProduct.tmul_eq_smul_one_tmul a v, map_smul, hφ, ← ht]
    refine Submodule.smul_mem _ a ⟨TensorProduct.comm R N A (φ.lTensor N t), ?_⟩
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_comm, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]

end Comodule

end TauCeti
