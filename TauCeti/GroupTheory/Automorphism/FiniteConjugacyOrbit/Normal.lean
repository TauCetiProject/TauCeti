/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit

/-!
# Restrictions to normal subgroups have finite conjugacy orbits

Let `N` be a normal subgroup of a group `P`, contained in a subgroup `Γ`, and let `ρ` be a
homomorphism defined on `Γ`. For `γ ∈ Γ`, the pullback of `ρ|_N` along conjugation by `γ` is
`n ↦ ρ(γ n γ⁻¹) = ρ(γ) ρ(n) ρ(γ)⁻¹`, the conjugate of `ρ|_N` by `ρ(γ)`. So the image of `Γ` in
the automorphism group of `N` fixes the conjugacy class of `ρ|_N`, and the class has finite orbit
under every group of automorphisms of `N` in which this image has finite index. When `Γ` has
finite index in `P`, this applies to the image of `P` acting on `N` by conjugation.

The motivating application is the point-pushing restriction theorem. Take `P = PMod(g, n + 1)`
and `N` its point-pushing subgroup. Combined with the Birman exact sequence, which identifies `N`
with `π₁(Σ_{g,n})` and the conjugation action with the mapping class group action (not proved
here), the last statement shows that the restriction to `π₁(Σ_{g,n})` of a representation of a
finite-index subgroup of `PMod(g, n + 1)` containing the point-pushing subgroup is MCG-finite.

## Main results

* `TauCeti.conjNormal_smul_conjugacyClass_comp_inclusion`: conjugation by `γ ∈ Γ` fixes the class
  of `ρ|_N`.
* `TauCeti.orbit_map_conjNormal_conjugacyClass_comp_inclusion`: the orbit under the image of `Γ`
  is a single class.
* `TauCeti.hasFiniteConjugacyOrbitUnder_comp_inclusion`: finiteness under every group of
  automorphisms in which the image of `Γ` has finite index.
* `TauCeti.hasFiniteConjugacyOrbitUnder_range_conjNormal_comp_inclusion`: finiteness under the
  conjugation action of `P` when `Γ` has finite index.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Proposition 2.1.2 (the point-pushing restriction theorem).
-/

public section

namespace TauCeti

open MonoidHom _root_.MulAction

variable {P K : Type*} [Group P] [Group K] {N Γ : Subgroup P} [N.Normal]

/-- Conjugation by an element `γ` of `Γ` fixes the conjugacy class of the restriction to `N` of a
homomorphism `ρ` on `Γ`: the intertwiner is `ρ(γ)`. -/
theorem conjNormal_smul_conjugacyClass_comp_inclusion (hN : N ≤ Γ) (ρ : Γ →* K) (γ : Γ) :
    MulAut.conjNormal (H := N) (γ : P) • (ρ.comp (Subgroup.inclusion hN)).conjugacyClass =
      (ρ.comp (Subgroup.inclusion hN)).conjugacyClass := by
  rw [ConjugacyClass.smul_conjugacyClass, conjugacyClass_eq_iff]
  refine ⟨ρ γ⁻¹, ?_⟩
  ext n
  have hconj : Subgroup.inclusion hN ((MulAut.conjNormal (H := N) (γ : P)).symm n) =
      γ⁻¹ * Subgroup.inclusion hN n * γ :=
    Subtype.ext (by simp)
  simp [hconj, mul_assoc]

/-- The image of `Γ` in the automorphisms of `N` fixes the class of `ρ|_N`. -/
theorem map_conjNormal_le_stabilizer_comp_inclusion (hN : N ≤ Γ) (ρ : Γ →* K) :
    Γ.map (MulAut.conjNormal : P →* MulAut N) ≤
      stabilizer (MulAut N) (ρ.comp (Subgroup.inclusion hN)).conjugacyClass := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact conjNormal_smul_conjugacyClass_comp_inclusion hN ρ ⟨γ, hγ⟩

/-- The orbit of the class of `ρ|_N` under the image of `Γ` is a single class. -/
theorem orbit_map_conjNormal_conjugacyClass_comp_inclusion (hN : N ≤ Γ) (ρ : Γ →* K) :
    orbit (Γ.map (MulAut.conjNormal : P →* MulAut N))
        (ρ.comp (Subgroup.inclusion hN)).conjugacyClass =
      {(ρ.comp (Subgroup.inclusion hN)).conjugacyClass} := by
  ext c
  constructor
  · rintro ⟨φ, rfl⟩
    exact Set.mem_singleton_iff.2 <| (Subgroup.smul_def φ _).trans
      (map_conjNormal_le_stabilizer_comp_inclusion hN ρ φ.property)
  · rintro rfl
    exact mem_orbit_self _

/-- **Restrictions to normal subgroups.** The class of `ρ|_N` has finite orbit under every group
`H` of automorphisms of `N` in which the image of `Γ` has finite relative index. -/
theorem hasFiniteConjugacyOrbitUnder_comp_inclusion (hN : N ≤ Γ) (ρ : Γ →* K)
    {H : Subgroup (MulAut N)}
    (hH : (Γ.map (MulAut.conjNormal : P →* MulAut N)).IsFiniteRelIndex H) :
    HasFiniteConjugacyOrbitUnder H (ρ.comp (Subgroup.inclusion hN)) := by
  refine HasFiniteConjugacyOrbitUnder.of_finiteRelIndex ?_ hH
  rw [hasFiniteConjugacyOrbitUnder_iff_finiteIndex, Subgroup.finiteIndex_iff, index_stabilizer,
    orbit_map_conjNormal_conjugacyClass_comp_inclusion hN ρ, Set.ncard_singleton]
  exact one_ne_zero

/-- **Restriction along a finite-index subgroup.** If `Γ` has finite index in `P`, the class of
`ρ|_N` has finite orbit under the conjugation action of `P` on `N`. Through the Birman exact
sequence (not proved here), this gives the point-pushing restriction theorem. -/
theorem hasFiniteConjugacyOrbitUnder_range_conjNormal_comp_inclusion (hN : N ≤ Γ) (ρ : Γ →* K)
    [Γ.FiniteIndex] :
    HasFiniteConjugacyOrbitUnder (MulAut.conjNormal : P →* MulAut N).range
      (ρ.comp (Subgroup.inclusion hN)) := by
  refine hasFiniteConjugacyOrbitUnder_comp_inclusion hN ρ ?_
  rw [MonoidHom.range_eq_map]
  exact (Subgroup.isFiniteRelIndex_top_iff.mpr inferInstance).map _

end TauCeti
