/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Galois.Topology
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# Finitely generated smooth representations of fundamental groups factor through Galois objects

Let `F` be a fibre functor on a Galois category, so that `Aut F` is its fundamental group. A smooth
representation `ρ` of `Aut F` on a finitely generated module is trivialized by a pointed Galois
object `X`: two automorphisms of `F` with the same effect on the point of `X` act in the same way
(`CategoryTheory.PreGaloisCategory.exists_pointedGaloisObject_apply_eq_of_isSmooth`). Indeed some
open subgroup acts trivially, namely the one fixing a finite generating set
(`Representation.IsSmooth.exists_isOpen_forall_le_stabilizer`), and the stabilizers of the points
of pointed Galois objects form a basis of neighbourhoods of `1` (Mathlib's
`CategoryTheory.PreGaloisCategory.nhds_one_has_basis_stabilizers`).
-/

public section

open CategoryTheory

universe w

namespace CategoryTheory.PreGaloisCategory

variable {C : Type*} [Category* C] [GaloisCategory C] (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]

/-- A smooth representation of the fundamental group `Aut F` on a finitely generated module is
trivialized by a pointed Galois object `X`: two automorphisms of `F` with the same effect on the
point of `X` act in the same way. -/
theorem exists_pointedGaloisObject_apply_eq_of_isSmooth {A V : Type*} [Semiring A]
    [AddCommMonoid V] [Module A V] [Module.Finite A V] (ρ : Representation A (Aut F) V)
    [ρ.IsSmooth] :
    ∃ X : PointedGaloisObject F, ∀ σ τ : Aut F, σ • X.pt = τ • X.pt → ∀ v : V, ρ σ v = ρ τ v := by
  -- An open subgroup `U` fixes every vector, and it contains the stabilizer of a pointed Galois
  -- object.
  obtain ⟨U, hU, hUV⟩ := Representation.IsSmooth.exists_isOpen_forall_le_stabilizer (ρ := ρ)
  obtain ⟨X, -, hX⟩ := (nhds_one_has_basis_stabilizers F).mem_iff.1 (hU.mem_nhds U.one_mem)
  refine ⟨X, fun σ τ h v ↦ ?_⟩
  have h₁ : ρ (τ⁻¹ * σ) v = v := Representation.mem_stabilizer.1 <| hUV v <| hX (a := τ⁻¹ * σ) (by
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul])
  rw [map_mul, mul_apply_eq_comp] at h₁
  rw [← ρ.self_inv_apply τ (ρ σ v), h₁]

end CategoryTheory.PreGaloisCategory
