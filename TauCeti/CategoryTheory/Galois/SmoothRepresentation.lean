/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Galois.Topology
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# Finite smooth representations of fundamental groups factor through Galois objects

Let `F` be a fibre functor on a Galois category, so that `Aut F` is its fundamental group. A smooth
representation `ρ` of `Aut F` on a finite module is trivialized by a pointed Galois object `X`: two
automorphisms of `F` with the same effect on the point of `X` act in the same way
(`CategoryTheory.PreGaloisCategory.exists_pointedGaloisObject_apply_eq_of_isSmooth`). Indeed the
automorphisms acting trivially form a neighbourhood of `1`, as the module is finite and the
stabilizers are open, and the stabilizers of the points of pointed Galois objects form a basis of
neighbourhoods of `1` (Mathlib's `CategoryTheory.PreGaloisCategory.nhds_one_has_basis_stabilizers`).
-/

public section

open CategoryTheory

universe w

namespace CategoryTheory.PreGaloisCategory

variable {C : Type*} [Category* C] [GaloisCategory C] (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]

/-- A smooth representation of the fundamental group `Aut F` on a finite module is trivialized by a
pointed Galois object `X`: two automorphisms of `F` with the same effect on the point of `X` act in
the same way. -/
theorem exists_pointedGaloisObject_apply_eq_of_isSmooth {A V : Type*} [Semiring A]
    [AddCommMonoid V] [Module A V] [Finite V] (ρ : Representation A (Aut F) V) [ρ.IsSmooth] :
    ∃ X : PointedGaloisObject F, ∀ σ τ : Aut F, σ • X.pt = τ • X.pt → ∀ v : V, ρ σ v = ρ τ v := by
  -- The automorphisms acting trivially on `V` are a neighbourhood of `1`.
  have hN : (⋂ v : V, (ρ.stabilizer v : Set (Aut F))) ∈ nhds (1 : Aut F) :=
    (isOpen_iInter_of_finite fun v ↦ Representation.IsSmooth.isOpen_stabilizer v).mem_nhds
      (Set.mem_iInter.2 fun v ↦ one_mem _)
  obtain ⟨X, -, hX⟩ := (nhds_one_has_basis_stabilizers F).mem_iff.1 hN
  refine ⟨X, fun σ τ h v ↦ ?_⟩
  have h₁ : ρ (τ⁻¹ * σ) v = v := Representation.mem_stabilizer.1 <| Set.mem_iInter.1
    (hX (a := τ⁻¹ * σ) (by
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul])) v
  rw [map_mul, mul_apply_eq_comp] at h₁
  rw [← ρ.self_inv_apply τ (ρ σ v), h₁]

end CategoryTheory.PreGaloisCategory
