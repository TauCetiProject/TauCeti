/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
public import TauCeti.LinearAlgebra.Basis.RangeSpan

/-!
# Double duality in basis coordinates

The span over a coefficient subring of an ambient basis is reflexive for a perfect Hermitian
pairing. This version does not require the ambient ring to be a field and applies to lattices
in finite adelic vector spaces.
-/

public section

namespace LinearMap

open Module

/-- The coefficient-ring span of an ambient basis equals its double dual for a Hermitian form
that represents every linear functional. -/
theorem dualSubmodule_dualSubmodule_span_basis
    {R A M ι : Type*} [CommSemiring R] [CommSemiring A] [StarRing A] [Algebra R A]
    [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
    {B : M →ₗ⋆[A] M →ₗ[A] A}
    (hstar : ∀ r : R, star (algebraMap R A r) ∈ (1 : Submodule R A))
    (hB : ∀ x y, star (B x y) = B y x) (hperf : Function.Surjective B) (b : Basis ι A M) :
    B.dualSubmodule hstar (B.dualSubmodule hstar (Submodule.span R (Set.range b))) =
      Submodule.span R (Set.range b) := by
  have flip {x y : M} (h : B x y ∈ (1 : Submodule R A)) :
      B y x ∈ (1 : Submodule R A) := by
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp h
    rw [← hB, ← hr]
    exact hstar r
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦
    mem_dualSubmodule.mpr fun y hy ↦ flip (mem_dualSubmodule.mp hy x hx)
  apply (b.mem_span_range_iff_forall_repr_mem x).mpr
  intro j
  obtain ⟨y, hy⟩ := hperf (b.coord j)
  have hy' : y ∈ B.dualSubmodule hstar (Submodule.span R (Set.range b)) :=
    mem_dualSubmodule.mpr fun z hz ↦ Submodule.mem_one.mpr (by
      rw [hy, Basis.coord_apply]
      exact (b.mem_span_range_iff_forall_repr_mem z).mp hz j)
  have h := flip (mem_dualSubmodule.mp hx y hy')
  rwa [hy, Basis.coord_apply, Submodule.mem_one] at h

end LinearMap
