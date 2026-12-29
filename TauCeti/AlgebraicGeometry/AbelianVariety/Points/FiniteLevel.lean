/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import Mathlib.FieldTheory.Normal.Defs

/-!
# Points of an abelian variety over a normal extension are defined at a finite level

Let `A` be an abelian variety over a field `K` and `Ω` a normal extension of `K`. A point of `A`
over `Ω` has finitely many coordinates, so it comes from a finite normal subextension `M` of
`Ω / K`. An automorphism of `Ω` over `K` acts on such a point through its restriction to `M`. So
statements about the Galois action on `A(Ω)` reduce to finite normal extensions.

## Main results

* `AbelianVariety.Points.exists_finiteDimensional_normal_map_val_eq`: every point over `Ω` comes
  from a finite normal subextension.
* `AbelianVariety.Points.map_map_val_eq_map_val_map_restrictNormal`: the action on such a point is
  that of the restricted automorphism.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3 and §6.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety.Points

universe u

variable {K : Type u} [Field K] {A : AbelianVariety K} {Ω : Type u} [Field Ω] [Algebra K Ω]

/-- An automorphism `σ` of `Ω` over `K` acts on the points of `A` over a normal subextension `M`
through its restriction to `M`. -/
theorem map_map_val_eq_map_val_map_restrictNormal (σ : Ω ≃ₐ[K] Ω) (M : IntermediateField K Ω)
    [Normal K M] (Q : A.Points M) :
    map σ.toAlgHom (map M.val Q) = map M.val (map (σ.restrictNormal M).toAlgHom Q) := by
  rw [map_map, map_map]
  exact map_congr (fun x ↦ (AlgEquiv.restrictNormal_commutes σ M x).symm) Q

/-- **Points over a normal extension are defined over a finite normal subextension.** If `Ω` is a
normal extension of `K`, every point of `A` over `Ω` is the image of a point over an intermediate
field `M` that is finite and normal over `K`. -/
theorem exists_finiteDimensional_normal_map_val_eq [Normal K Ω] (P : A.Points Ω) :
    ∃ M : IntermediateField K Ω, FiniteDimensional K M ∧ Normal K M ∧
      ∃ Q : A.Points M, map M.val Q = P := by
  obtain ⟨M, hM, hM', y, hy⟩ :=
    A.toOver.exists_finiteDimensional_normal_specOverMap_val_comp_eq P.toMul
  exact ⟨M, hM, hM', .ofMul y, Additive.toMul.injective ((toMul_map _ _).trans hy)⟩

end TauCeti.AlgebraicGeometry.AbelianVariety.Points
