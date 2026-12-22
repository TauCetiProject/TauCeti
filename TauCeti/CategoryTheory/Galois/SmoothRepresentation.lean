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
(`CategoryTheory.PreGaloisCategory.exists_pointedGaloisObject_apply_eq_of_isSmooth`). Indeed the
automorphisms acting trivially are those fixing a finite generating set, so they form a
neighbourhood of `1` as the stabilizers are open, and the stabilizers of the points of pointed
Galois objects form a basis of neighbourhoods of `1` (Mathlib's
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
  -- The automorphisms fixing a finite generating set of `V` are a neighbourhood of `1`.
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := V)
  have hN : (⋂ v ∈ (s : Set V), (ρ.stabilizer v : Set (Aut F))) ∈ nhds (1 : Aut F) :=
    (s.finite_toSet.isOpen_biInter fun v _ ↦ Representation.IsSmooth.isOpen_stabilizer v).mem_nhds
      (Set.mem_iInter₂.2 fun v _ ↦ one_mem _)
  obtain ⟨X, -, hX⟩ := (nhds_one_has_basis_stabilizers F).mem_iff.1 hN
  refine ⟨X, fun σ τ h v ↦ ?_⟩
  -- Fixing the generators, `τ⁻¹ * σ` fixes their span, which is all of `V`.
  have hσ : τ⁻¹ * σ ∈ ⨅ w ∈ Submodule.span A (s : Set V), ρ.stabilizer w := by
    rw [Representation.biInf_stabilizer_span]
    simpa [Subgroup.mem_iInf] using hX (a := τ⁻¹ * σ) (by
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul])
  have h₁ : ρ (τ⁻¹ * σ) v = v := Representation.mem_stabilizer.1 <|
    Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hσ v) (hs ▸ Submodule.mem_top)
  rw [map_mul, mul_apply_eq_comp] at h₁
  rw [← ρ.self_inv_apply τ (ρ σ v), h₁]

end CategoryTheory.PreGaloisCategory
