/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.LinearAlgebra.End.AdicLocallyFinite
public import TauCeti.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.End.Basic

/-!
# Point actions on finite subcomodules

Over a coalgebra `C` that is projective as an `R`-module, every comodule is the directed union of
its finite subcomodules. This file uses the scalar-extension form of that covering,
`TauCeti.Subcomodule.exists_finite_subcomodule_subset_range`, to reduce bijectivity of a point
action `TauCeti.Comodule.endOfPoint` to finite subcomodules. The same covering shows that every
point acts by a locally finite endomorphism, and reduces semisimplicity and local unipotence of
the action to finite subcomodules.

## Main declarations

* `TauCeti.Comodule.bijective_endOfPoint_of_forall_finite`: bijectivity on all finite
  subcomodules gives bijectivity on the comodule, for a flat value algebra.
* `TauCeti.Comodule.isLocallyFinite_endOfPoint`: a point acts on the scalar extension of a
  comodule by a locally finite endomorphism.
* `TauCeti.Comodule.isSemisimple_endOfPoint_of_forall_finite`: semisimplicity on all finite
  subcomodules gives semisimplicity on the comodule, for a flat value algebra.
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

/-- A point acts on the scalar extension of a comodule over a projective coalgebra by a locally
finite endomorphism: every vector lies in the scalar extension of a finite subcomodule, which is
finitely generated and stable under the point. -/
theorem isLocallyFinite_endOfPoint (g : C →ₐ[R] A) :
    Module.End.IsLocallyFinite (endOfPoint M g) ⊥ :=
  Module.End.isLocallyFinite_of_forall_exists_fg_le_comap fun n z ↦ by
    obtain ⟨N, hN, hz⟩ := Subcomodule.exists_finite_subcomodule_subset_range (C := C) {z}
      (Set.finite_singleton z)
    have : Module.Finite R N := Module.Finite.equiv N.toSubmoduleEquiv.symm
    refine ⟨LinearMap.range ((Subcomodule.subtype N).toLinearMap.baseChange A),
      Module.Finite.iff_fg.1 (Module.Finite.range _), hz rfl, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact Submodule.mem_sup_left ⟨endOfPoint N g y,
      LinearMap.congr_fun (baseChange_comp_endOfPoint (Subcomodule.subtype N) g) y⟩

end Comodule

namespace Comodule

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Algebra R C] [Coalgebra R C]
  [Module.Projective R C]
  {M : Type w} [AddCommGroup M] [Module R M] [Comodule R C M]
  {A : Type x} [CommRing A] [Algebra R A]

/-- If a point acts semisimply on the scalar extension of every finite subcomodule, it acts
semisimply on the scalar extension of the whole comodule, for a flat value algebra. -/
theorem isSemisimple_endOfPoint_of_forall_finite [Module.Flat R A] (g : C →ₐ[R] A)
    (h : ∀ N : Subcomodule R C M, Module.Finite R N.toSubmodule →
      Module.End.IsSemisimple (endOfPoint N g)) :
    Module.End.IsSemisimple (endOfPoint M g) :=
  Module.End.isSemisimple_of_forall_exists_isSemisimple_restrict fun z ↦ by
    obtain ⟨N, hN, hz⟩ := Subcomodule.exists_finite_subcomodule_subset_range (C := C) {z}
      (Set.finite_singleton z)
    have hnat := baseChange_comp_endOfPoint (Subcomodule.subtype N) g
    -- The scalar extension of `N` embeds as a stable submodule, on which the action is that on
    -- the scalar extension of `N`.
    refine ⟨LinearMap.range ((Subcomodule.subtype N).toLinearMap.baseChange A),
      (Module.End.mem_invtSubmodule _).2 ?_, hz rfl, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨endOfPoint N g y, LinearMap.congr_fun hnat y⟩
    · exact ((LinearEquiv.ofInjective _ (N.baseChange_subtype_injective A)).isSemisimple_iff
        (endOfPoint N g) _
        (LinearMap.ext fun y ↦ Subtype.ext (LinearMap.congr_fun hnat y))).1 (h N hN)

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
