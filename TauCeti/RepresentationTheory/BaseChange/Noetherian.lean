/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange

/-!
# Invariants on a Noetherian module under flat scalar extension

Let `ρ` be a representation of a group `G` over a commutative ring `R` on a Noetherian `R`-module
`V`, and let `A` be a flat commutative `R`-algebra. Then the comparison map
`A ⊗_R V^G → (A ⊗_R V)^G` (`Representation.invariantsBaseChangeMap`) is bijective, with no
finiteness assumption on `G`. This covers the invariants of a profinite inertia group acting on a
finite free module over a Noetherian coefficient ring, which is neither finitely generated as a
group nor of invertible order.

The reason is that finitely many group elements already cut out the invariants. The differences
`ρ g - 1` span a submodule of `End_R V`, which is a Noetherian module, so that span is spanned by
the differences at finitely many elements `t ∈ T`, and a vector fixed by every `t ∈ T` is killed by
every `ρ g - 1`. So `Representation.invariantsBaseChangeMap_bijective_of_finite` applies.

## Main results

* `Representation.exists_finset_mem_invariants_iff`: on a Noetherian module the invariants are the
  vectors fixed by finitely many elements of the group.
* `Representation.invariantsBaseChangeMap_bijective_of_isNoetherian`: the comparison map is
  bijective for flat coefficients and a Noetherian module.
* `Representation.finrank_invariants_baseChange`: for a flat faithful `R`-algebra `A` without zero
  divisors, for example the fraction field of a domain `R`, the rank of `(A ⊗_R V)^G` is the rank
  of `V^G`.
-/

public section

open TensorProduct

namespace Representation

variable {G R A V : Type*} [Group G] [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup V] [Module R V] [IsNoetherian R V]

/-- **Finitely many elements cut out the invariants on a Noetherian module.** There is a finite
set `T` of group elements such that a vector is invariant exactly when every element of `T` fixes
it. -/
theorem exists_finset_mem_invariants_iff (ρ : Representation R G V) :
    ∃ T : Finset G, ∀ v, v ∈ ρ.invariants ↔ ∀ t ∈ T, ρ t v = v := by
  classical
  let φ : G → Module.End R V := fun g ↦ ρ g - 1
  -- The span of the differences `ρ g - 1` in the Noetherian module `End_R V` is spanned by
  -- finitely many of them.
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range φ)).1
    (IsNoetherian.noetherian (R := R) _)
  rw [← Set.image_univ] at hs
  obtain ⟨T, -, rfl⟩ := Finset.subset_set_image_iff.1 hs
  refine ⟨T, fun v ↦ ⟨fun hv t _ ↦ hv t, fun hv g ↦ ?_⟩⟩
  have hle : Submodule.span R (Set.range φ) ≤ LinearMap.ker (LinearMap.applyₗ v) := by
    rw [hspan, Finset.coe_image, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    simp [φ, hv t ht]
  simpa [φ, sub_eq_zero] using hle (Submodule.subset_span ⟨g, rfl⟩)

/-- **Flat scalar extension commutes with invariants on a Noetherian module.** For a flat
extension of commutative rings, the invariant comparison map `A ⊗_R V^G → (A ⊗_R V)^G` of a
representation on a Noetherian module is bijective, whatever the group. -/
theorem invariantsBaseChangeMap_bijective_of_isNoetherian [Module.Flat R A]
    (ρ : Representation R G V) : Function.Bijective (ρ.invariantsBaseChangeMap (A := A)) := by
  obtain ⟨T, hT⟩ := ρ.exists_finset_mem_invariants_iff
  exact ρ.invariantsBaseChangeMap_bijective_of_finite T.finite_toSet fun v ↦ (hT v).2

/-- For a representation of any group `G` on a Noetherian `R`-module `V` and a flat faithful
`R`-algebra `A` without zero divisors, the rank of `(A ⊗_R V)^G` over `A` is the rank of `V^G` over
`R`. The main case is the fraction field `A` of a domain `R`. -/
theorem finrank_invariants_baseChange [Module.Flat R A] [NoZeroDivisors A] [FaithfulSMul R A]
    (ρ : Representation R G V) :
    Module.finrank A (baseChange A ρ).invariants = Module.finrank R ρ.invariants :=
  (LinearEquiv.ofBijective _
    (ρ.invariantsBaseChangeMap_bijective_of_isNoetherian (A := A))).finrank_eq.symm.trans
      (TensorProduct.isBaseChange R ρ.invariants A).finrank_eq

end Representation
