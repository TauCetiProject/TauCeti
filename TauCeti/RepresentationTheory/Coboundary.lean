/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Invariants
import TauCeti.LinearAlgebra.Dimension.LinearMap

/-!
# The coboundary linear map of a representation

For a representation `ρ : Representation R Γ T` of a monoid `Γ`, this file defines the `R`-linear
coboundary map `Representation.coboundary : T →ₗ[R] Γ → T`, `x ↦ (fun g ↦ ρ g x - x)`, relates
its kernel to `ρ.invariants` and its values to Mathlib's `groupCohomology.d₀₁ (Rep.of ρ)`, and
derives the torsion-modulo-coboundaries criterion
`Representation.exists_coboundary_eq_smul_of_finrank_eq` from
`LinearMap.exists_smul_mem_range_of_injective_of_finrank_eq`.

## Provenance

`Representation.exists_coboundary_eq_smul_of_finrank_eq` is adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/BlochKato.lean`
(`New.Period.IsPotentiallyCrystalline.exists_coboundary_eq_smul`).
-/

public section

namespace Representation

section Basic

variable {R Γ T : Type*} [Semiring R] [Monoid Γ] [AddCommGroup T] [Module R T]

/-- The `R`-linear coboundary map `x ↦ (fun g ↦ ρ g x - x)` associated to a representation
`ρ : Representation R Γ T`. -/
def coboundary (ρ : Representation R Γ T) : T →ₗ[R] Γ → T where
  toFun x g := ρ g x - x
  map_add' x y := funext fun g ↦ by simp only [map_add, Pi.add_apply]; abel
  map_smul' r x := funext fun g ↦ by simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_sub]

/-- Evaluating `ρ.coboundary` on `x : T` and `g : Γ`. -/
@[simp]
theorem coboundary_apply (ρ : Representation R Γ T) (x : T) (g : Γ) :
    ρ.coboundary x g = ρ g x - x := by
  rfl

/-- An element `x : T` has zero coboundary if and only if it is fixed by every `g : Γ`. -/
@[simp]
theorem coboundary_eq_zero_iff (ρ : Representation R Γ T) (x : T) :
    ρ.coboundary x = 0 ↔ ∀ g : Γ, ρ g x = x := by
  simp only [funext_iff, coboundary_apply, Pi.zero_apply, sub_eq_zero]

/-- `ρ.coboundary` is injective if and only if `0` is the only `Γ`-invariant element of `T`. -/
theorem coboundary_injective_iff (ρ : Representation R Γ T) :
    Function.Injective ρ.coboundary ↔ ∀ x : T, (∀ g : Γ, ρ g x = x) → x = 0 := by
  simp only [injective_iff_map_eq_zero, coboundary_eq_zero_iff]

end Basic

/-- The kernel of `ρ.coboundary` is the submodule of `Γ`-invariants `ρ.invariants`. -/
@[simp]
theorem ker_coboundary {R Γ T : Type*} [CommRing R] [Group Γ] [AddCommGroup T] [Module R T]
    (ρ : Representation R Γ T) :
    LinearMap.ker ρ.coboundary = ρ.invariants := by
  ext x
  simp [LinearMap.mem_ker, mem_invariants]

/-- For a group representation over a commutative ring, `ρ.coboundary` coincides with Mathlib's
degree-0 group cohomology differential `groupCohomology.d₀₁ (Rep.of ρ)`. -/
theorem coboundary_eq_d₀₁_hom.{u} {R Γ T : Type u} [CommRing R] [Group Γ] [AddCommGroup T]
    [Module R T] (ρ : Representation R Γ T) :
    ρ.coboundary = (groupCohomology.d₀₁ (Rep.of ρ)).hom := by
  ext x g
  rw [coboundary_apply, groupCohomology.d₀₁_hom_apply, Rep.of_ρ]

/-- If `Z ≤ (Γ → T)` is a finite `R`-submodule containing all coboundaries of `ρ`,
`ρ.coboundary` is injective, and `finrank R Z = finrank R T`, then every `c ∈ Z` is torsion modulo
coboundaries: there exist `t ≠ 0` in `R` and `x : T` such that `ρ.coboundary x = t • c`. -/
theorem exists_coboundary_eq_smul_of_finrank_eq {Γ R T : Type*} [Monoid Γ] [CommRing R]
    [IsDomain R] [AddCommGroup T] [Module R T]
    (ρ : Representation R Γ T) (hinj : Function.Injective ρ.coboundary)
    {Z : Submodule R (Γ → T)} [Module.Finite R Z]
    (hcob : ∀ x : T, ρ.coboundary x ∈ Z)
    (hrank : Module.finrank R Z = Module.finrank R T)
    {c : Γ → T} (hc : c ∈ Z) :
    ∃ t ≠ (0 : R), ∃ x : T, ρ.coboundary x = t • c := by
  let d : T →ₗ[R] Z := ρ.coboundary.codRestrict Z hcob
  have hd : Function.Injective d := fun x y hxy ↦ hinj (congrArg Subtype.val hxy)
  obtain ⟨t, ht, x, hx⟩ :=
    LinearMap.exists_smul_mem_range_of_injective_of_finrank_eq d hd hrank ⟨c, hc⟩
  exact ⟨t, ht, x, congrArg Subtype.val hx⟩

end Representation
