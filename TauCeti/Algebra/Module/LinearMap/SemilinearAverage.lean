/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.Module.LinearMap.SemilinearConj

/-!
# Averaging a section over a finite group that acts semilinearly

Let a finite group `G` act on a commutative ring `R` by ring automorphisms, and semilinearly on
`R`-modules `M` and `N`. If the order of `G` is invertible in `R`, then an equivariant `R`-linear
map `p : M → N` with an `R`-linear section has an equivariant `R`-linear section: the average over
`G` of the semilinear conjugates of the given section. This is the semilinear form of the averaging
step in Maschke's theorem. Mathlib's version is for actions that are linear over the base ring.

## Main results

* `LinearMap.exists_equivariant_section_of_section`: an equivariant map with a linear section has
  an equivariant linear section.
* `LinearMap.exists_equivariant_section_of_surjective`: an equivariant surjection onto a projective
  module has an equivariant linear section.

## References

* J.-P. Serre, *Linear Representations of Finite Groups* (1977), Chapter 1, Maschke's theorem.
-/

public section

namespace LinearMap

variable {G R M N : Type*} [Group G] [Finite G] [CommRing R] [MulSemiringAction G R]
  [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulDistribClass G R M]
  [AddCommGroup N] [Module R N] [DistribMulAction G N] [SMulDistribClass G R N]

/-- Let a finite group `G` with invertible order in `R` act semilinearly on `M` and `N`. An
equivariant linear map `p : M → N` with a linear section `s` has an equivariant linear section. -/
theorem exists_equivariant_section_of_section (hG : IsUnit (Nat.card G : R)) {p : M →ₗ[R] N}
    (hp : ∀ (g : G) (x : M), p (g • x) = g • p x) {s : N →ₗ[R] M} (hs : p ∘ₗ s = .id) :
    ∃ t : N →ₗ[R] M, p ∘ₗ t = .id ∧ ∀ (g : G) (y : N), t (g • y) = g • t y := by
  have := Fintype.ofFinite G
  obtain ⟨u, hu⟩ := hG
  -- The action fixes the order of `G`, hence also its inverse.
  have hinv (g : G) : g • (↑u⁻¹ : R) = ↑u⁻¹ := by
    have h : g • (u : R) = u := by
      rw [hu]
      exact map_natCast (MulSemiringAction.toRingHom G R g) _
    refine u.isUnit.mul_left_cancel ?_
    nth_rw 1 [← h]
    rw [← smul_mul', u.mul_inv, smul_one]
  refine ⟨(↑u⁻¹ : R) • ∑ g : G, s.semilinearConj g, ext fun y ↦ ?_, fun g y ↦ ?_⟩
  · have h (g : G) : p (g • s (g⁻¹ • y)) = y := by
      rw [hp, ← comp_apply, hs, id_apply, smul_inv_smul]
    simp only [comp_apply, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum,
      semilinearConj_apply, h, Finset.sum_const, Finset.card_univ, id_apply]
    rw [← Nat.cast_smul_eq_nsmul R, ← Nat.card_eq_fintype_card, ← hu, smul_smul, u.inv_mul,
      one_smul]
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_distrib_smul, hinv, Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun h ↦ by simp [mul_smul]

/-- Let a finite group `G` with invertible order in `R` act semilinearly on `M` and `N`, with `N`
projective over `R`. An equivariant linear surjection `p : M → N` has an equivariant linear
section. Over a field, every `N` is projective. -/
theorem exists_equivariant_section_of_surjective [Module.Projective R N]
    (hG : IsUnit (Nat.card G : R)) {p : M →ₗ[R] N} (hp : ∀ (g : G) (x : M), p (g • x) = g • p x)
    (hsurj : Function.Surjective p) :
    ∃ t : N →ₗ[R] M, p ∘ₗ t = .id ∧ ∀ (g : G) (y : N), t (g • y) = g • t y :=
  have ⟨_, hs⟩ := Module.projective_lifting_property p .id hsurj
  exists_equivariant_section_of_section hG hp hs

end LinearMap
