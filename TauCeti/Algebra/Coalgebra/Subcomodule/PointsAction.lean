/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import TauCeti.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.PointSeparation
import TauCeti.LinearAlgebra.Eigenspace.Intertwining

/-!
# Point actions on finite subcomodules

Over a coalgebra `C` that is projective as an `R`-module, every comodule is the directed union of
its finite subcomodules. This file uses the scalar-extension form of that covering,
`TauCeti.Subcomodule.exists_finite_subcomodule_subset_range`, to reduce bijectivity,
semisimplicity and local unipotence of a point action `TauCeti.Comodule.endOfPoint`, and the
location of its eigenvalues, to finite subcomodules.

## Main declarations

* `TauCeti.Comodule.bijective_endOfPoint_of_forall_finite`: bijectivity on all finite
  subcomodules gives bijectivity on the comodule, for a flat value algebra.
* `TauCeti.Comodule.isSemisimple_endOfPoint_of_forall_finite`: semisimplicity on all finite
  subcomodules gives semisimplicity on the comodule.
* `TauCeti.Comodule.exists_pow_endOfPoint_sub_one_apply_eq_zero_of_forall_finite`: a point acting
  unipotently on all finite subcomodules acts locally unipotently on the comodule.
* `TauCeti.Comodule.biSup_maxGenEigenspace_endOfPoint_eq_top_of_forall_finite`: the generalized
  eigenspaces of a point for its eigenvalues on the finite subcomodules span the comodule.
* `TauCeti.Comodule.exists_finite_subcomodule_hasEigenvalue_endOfPoint`: an eigenvalue of a
  point on a comodule, with values in a flat algebra, is an eigenvalue on a finite subcomodule.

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
      Function.Injective ((Subcomodule.subtype N).toLinearMap.baseChange A) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (Subcomodule.subtype_injective N)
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
      rw [LinearMap.range_baseChange, Subcomodule.range_subtype_toLinearMap]
      exact (Module.End.mem_invtSubmodule_iff_mapsTo _).2 (N.endOfPoint_mapsTo_baseChange g)
    have hmaps := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1 hstable
    have hcomm : LinearMap.rangeRestrict ((Subcomodule.subtype N).toLinearMap.baseChange A) ∘ₗ
        endOfPoint N g = (endOfPoint M g).restrict hmaps ∘ₗ
          LinearMap.rangeRestrict ((Subcomodule.subtype N).toLinearMap.baseChange A) :=
      LinearMap.ext fun y ↦ Subtype.ext <| by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.codRestrict_apply,
          LinearMap.coe_restrict_apply, LinearMap.codRestrict_apply]
        exact LinearMap.congr_fun (baseChange_comp_endOfPoint (Subcomodule.subtype N) g) y
    exact ⟨_, hstable, hz rfl,
      (h N hN).of_surjective _ (LinearMap.surjective_rangeRestrict _) hcomm⟩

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

/-- **Eigenvalues are found on finite subcomodules.** An eigenvalue of a point on a comodule `M`,
with values in a flat algebra, is an eigenvalue of this point on a finite subcomodule of `M`. -/
theorem exists_finite_subcomodule_hasEigenvalue_endOfPoint [Module.Flat R A] (g : C →ₐ[R] A) {μ : A}
    (hμ : Module.End.HasEigenvalue (endOfPoint M g) μ) :
    ∃ N : Subcomodule R C M, Module.Finite R N.toSubmodule ∧
      Module.End.HasEigenvalue (endOfPoint N g) μ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨N, hN, hvN⟩ := Subcomodule.exists_finite_subcomodule_subset_range (C := C) {v}
    (Set.finite_singleton v)
  obtain ⟨w, rfl⟩ := hvN rfl
  have hinj : Function.Injective (N.subtype.toLinearMap.baseChange A) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := A) _ N.subtype_injective
  refine ⟨N, hN, Module.End.hasEigenvalue_of_hasEigenvector (x := w)
    ⟨Module.End.mem_eigenspace_iff.mpr (hinj ?_), fun h ↦ hv.2 (by rw [h, map_zero])⟩⟩
  rw [map_smul, ← hv.apply_eq_smul]
  exact LinearMap.congr_fun (baseChange_comp_endOfPoint N.subtype g) w

end Comodule

namespace Comodule

variable {k : Type u} [Field k] {C : Type v} [Semiring C] [Algebra k C] [Coalgebra k C]
  [Module.Flat k C]
  {M : Type w} [AddCommGroup M] [Module k M] [Comodule k C M]
  {Ω : Type x} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]

/-- If a set `S` contains the eigenvalues of a point, with values in an algebraically closed field,
on every finite-dimensional subcomodule, then the scalar extension of the whole comodule is the sum
of the maximal generalized eigenspaces of the point for the scalars in `S`. -/
theorem biSup_maxGenEigenspace_endOfPoint_eq_top_of_forall_finite (g : C →ₐ[k] Ω) {S : Set Ω}
    (h : ∀ N : Subcomodule k C M, Module.Finite k N.toSubmodule →
      ∀ μ, Module.End.HasEigenvalue (endOfPoint N g) μ → μ ∈ S) :
    ⨆ μ ∈ S, Module.End.maxGenEigenspace (endOfPoint M g) μ = ⊤ := by
  -- As a vector space over `k`, the coalgebra `C` is projective.
  let _ : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨N, hN, hz⟩ := Subcomodule.exists_finite_subcomodule_subset_range (C := C) {z}
    (Set.finite_singleton z)
  have : Module.Finite k N := hN
  exact Module.End.range_le_biSup_maxGenEigenspace_of_comp_eq
    (baseChange_comp_endOfPoint (Subcomodule.subtype N) g).symm (h N hN) (hz rfl)

end Comodule

end TauCeti
