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

The span over a coefficient subring of an ambient basis is reflexive for a perfect
`ε`-Hermitian pairing. This version does not require the ambient ring to be a field and applies
to lattices in finite adelic vector spaces.
-/

public section

namespace LinearMap

open Module

/-- The coefficient-ring span of an ambient basis equals its double dual for an `ε`-Hermitian
form that represents every linear functional. -/
theorem dualSubmodule_dualSubmodule_span_basis
    {R A M ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
    {σ : A →+* A} {B : M →ₛₗ[σ] M →ₗ[A] A}
    (hσ : ∀ r : R, σ (algebraMap R A r) ∈ (1 : Submodule R A))
    {ε : ℤˣ} (hB : ∀ x y, B y x = ε • σ (B x y))
    (hperf : Function.Surjective B) (b : Basis ι A M) :
    B.dualSubmodule hσ (B.dualSubmodule hσ (Submodule.span R (Set.range b))) =
      Submodule.span R (Set.range b) := by
  let := Module.addCommMonoidToAddCommGroup A (M := M)
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦
    (mem_dualSubmodule_iff_flip hB).mpr fun y hy ↦ mem_dualSubmodule.mp hy x hx
  apply (b.mem_span_range_iff_forall_repr_mem x).mpr
  intro j
  obtain ⟨y, hy⟩ := hperf (b.coord j)
  have hy' : y ∈ B.dualSubmodule hσ (Submodule.span R (Set.range b)) :=
    mem_dualSubmodule.mpr fun z hz ↦ Submodule.mem_one.mpr (by
      rw [hy, Basis.coord_apply]
      exact (b.mem_span_range_iff_forall_repr_mem z).mp hz j)
  have h := (mem_dualSubmodule_iff_flip hB).mp hx y hy'
  rwa [hy, Basis.coord_apply, Submodule.mem_one] at h

end LinearMap
