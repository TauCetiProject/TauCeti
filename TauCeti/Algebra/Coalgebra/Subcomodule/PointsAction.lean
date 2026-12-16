/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.PointSeparation

/-!
# Local finiteness of point actions, and point actions on finite subcomodules

Every point of a coalgebra `C` acts on the scalar extension of a comodule by a locally finite
endomorphism, `TauCeti.Comodule.isLocallyFinite_endOfPoint`: the orbit of `1 ⊗ v` consists of
values of the coaction of `v`, which involves only finitely many vectors. No hypothesis on `C` is
needed for this.

Over a coalgebra `C` that is projective as an `R`-module, every comodule is the directed union of
its finite subcomodules. This file uses the scalar-extension form of that covering,
`TauCeti.Subcomodule.exists_finite_subcomodule_subset_range`, to reduce bijectivity,
semisimplicity and local unipotence of a point action `TauCeti.Comodule.endOfPoint` to finite
subcomodules.

## Main declarations

* `TauCeti.Comodule.isLocallyFinite_endOfPoint`: a point acts on the scalar extension of a
  comodule by a locally finite endomorphism.
* `TauCeti.Comodule.bijective_endOfPoint_of_forall_finite`: bijectivity on all finite
  subcomodules gives bijectivity on the comodule, for a flat value algebra.
* `TauCeti.Comodule.isSemisimple_endOfPoint_of_forall_finite`: semisimplicity on all finite
  subcomodules gives semisimplicity on the comodule.
* `TauCeti.Comodule.exists_pow_endOfPoint_sub_one_apply_eq_zero_of_forall_finite`: a point acting
  unipotently on all finite subcomodules acts locally unipotently on the comodule.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.3, for the covering by finite
  subcomodules.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w x

namespace Comodule

section LocallyFinite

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
    have ha : a ⊗ₜ[R] v = a • (1 ⊗ₜ[R] v : A ⊗[R] M) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ha, map_smul, hφ, ← ht]
    refine Submodule.smul_mem _ a ?_
    clear ht
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simpa only [map_add] using add_mem hx hy
    | tmul m c => exact ⟨φ c ⊗ₜ[R] m, by simp⟩

end LocallyFinite

variable {R : Type u} [CommSemiring R] {C : Type v} [Semiring C] [Algebra R C] [Coalgebra R C]
  [Module.Projective R C]
  {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M]
  {A : Type x} [CommSemiring A] [Algebra R A]

/-- If a point acts bijectively on the scalar extension of every finite subcomodule, it acts
bijectively on the scalar extension of the whole comodule. This uses that the finite subcomodules
cover the comodule (the coalgebra is projective) and that their scalar extensions embed (the
value algebra is flat). -/
theorem bijective_endOfPoint_of_forall_finite [Module.Flat R A] (g : C →ₐ[R] A)
    (h : ∀ N : Subcomodule R C M, Module.Finite R N.toSubmodule →
      Function.Bijective (endOfPoint N g)) :
    Function.Bijective (endOfPoint M g) := by
  have hι (N : Subcomodule R C M) :
      Function.Injective ((Subcomodule.subtype N).toLinearMap.baseChange A) :=
    N.baseChange_subtype_injective A
  have hnat (N : Subcomodule R C M) (z : A ⊗[R] N) :
      endOfPoint M g ((Subcomodule.subtype N).toLinearMap.baseChange A z) =
        (Subcomodule.subtype N).toLinearMap.baseChange A (endOfPoint N g z) :=
    (LinearMap.congr_fun (baseChange_comp_endOfPoint (Subcomodule.subtype N) g) z).symm
  refine ⟨fun y₁ y₂ hy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨N, hN, hy₁₂⟩ := Subcomodule.exists_finite_subcomodule_subset_range (C := C) {y₁, y₂}
      (Set.toFinite _)
    obtain ⟨z₂, rfl⟩ := hy₁₂ (Set.mem_insert_of_mem y₁ rfl)
    obtain ⟨z₁, rfl⟩ := hy₁₂ (Set.mem_insert _ _)
    rw [hnat, hnat] at hy
    rw [(h N hN).injective (hι N hy)]
  · obtain ⟨N, hN, hy⟩ := Subcomodule.exists_finite_subcomodule_subset_range (C := C) {y}
      (Set.finite_singleton y)
    obtain ⟨z, rfl⟩ := hy (Set.mem_singleton y)
    obtain ⟨w, rfl⟩ := (h N hN).surjective z
    exact ⟨_, hnat N w⟩

end Comodule

namespace Comodule

variable {R : Type u} [CommSemiring R] {C : Type v} [Semiring C] [Algebra R C] [Coalgebra R C]
  [Module.Projective R C]
  {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M]
  {A : Type x} [CommRing A] [Algebra R A]

/-- If a point acts semisimply on the scalar extension of every finite subcomodule, it acts
semisimply on the scalar extension of the whole comodule. -/
theorem isSemisimple_endOfPoint_of_forall_finite (g : C →ₐ[R] A)
    (h : ∀ N : Subcomodule R C M, Module.Finite R N.toSubmodule →
      Module.End.IsSemisimple (endOfPoint N g)) :
    Module.End.IsSemisimple (endOfPoint M g) :=
  Module.End.isSemisimple_of_forall_exists_isSemisimple_restrict fun z ↦ by
    obtain ⟨N, hN, hz⟩ := Subcomodule.exists_finite_subcomodule_subset_range (C := C) {z}
      (Set.finite_singleton z)
    -- The scalar extension of `N` maps onto a stable submodule, on which the action is the
    -- image of that on the scalar extension of `N`.
    have hstable : LinearMap.range ((Subcomodule.subtype N).toLinearMap.baseChange A) ∈
        Module.End.invtSubmodule (endOfPoint M g) := by
      rw [N.range_baseChange_subtype_toLinearMap A]
      exact (Module.End.mem_invtSubmodule_iff_mapsTo _).2 (N.endOfPoint_mapsTo_baseChange g)
    exact ⟨_, hstable, hz rfl, (h N hN).of_surjective (LinearMap.rangeRestrict _)
      (LinearMap.surjective_rangeRestrict _) (LinearMap.ext fun y ↦ Subtype.ext
        (LinearMap.congr_fun (baseChange_comp_endOfPoint (Subcomodule.subtype N) g) y))⟩

/-- If a point acts unipotently on the scalar extension of every finite subcomodule, it acts
locally unipotently on the scalar extension of the whole comodule. -/
theorem exists_pow_endOfPoint_sub_one_apply_eq_zero_of_forall_finite (g : C →ₐ[R] A)
    (h : ∀ N : Subcomodule R C M, Module.Finite R N.toSubmodule →
      IsNilpotent (endOfPoint N g - 1)) (z : A ⊗[R] M) :
    ∃ n : ℕ, ((endOfPoint M g - 1) ^ n) z = 0 := by
  obtain ⟨N, hN, hz⟩ := Subcomodule.exists_finite_subcomodule_subset_range (C := C) {z}
    (Set.finite_singleton z)
  obtain ⟨y, rfl⟩ := hz rfl
  obtain ⟨n, hn⟩ := h N hN
  refine ⟨n, ?_⟩
  rw [← Module.End.map_pow_sub_one_apply (u := endOfPoint N g) _
    (fun x ↦ LinearMap.congr_fun (baseChange_comp_endOfPoint (Subcomodule.subtype N) g) x) n y,
    hn, LinearMap.zero_apply, map_zero]

end Comodule

end TauCeti
