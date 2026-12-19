/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Algebra.Module.LinearMap.Semilinear.Conj

import TauCeti.Algebra.BigOperators.Finset.Average

/-!
# Maschke's theorem for semilinear representations

Let a finite group `G` act on a commutative ring `R` by ring automorphisms, and semilinearly on
`R`-modules. Suppose that the order of `G` is invertible in `R`. The average over `G` of the
semilinear conjugates of a linear map `f` is an equivariant linear map. If `f` is a projection onto
an invariant submodule `W`, then the average is a projection onto `W` too. So an invariant submodule
with a linear complement has an invariant complement. In particular, a semilinear representation
over a field in which the order of `G` is not zero is completely reducible. Mathlib's version of
Maschke's theorem is for actions that are linear over the base ring.

## Main definitions

* `LinearMap.semilinearAverage`: the average of the semilinear conjugates of a linear map.

## Main results

* `LinearMap.semilinearAverage_zero`, `LinearMap.semilinearAverage_add`: the average is additive.
* `LinearMap.semilinearAverage_smul`: the average is equivariant.
* `LinearMap.IsProj.semilinearAverage`: the average of a projection onto an invariant submodule is
  a projection onto that submodule.
* `LinearMap.semilinearAverage_eq_self_iff`: a linear map is its own average exactly when it is
  equivariant.
* `Submodule.exists_isCompl_forall_smul_mem`: if every submodule of `M` has a complement, for
  example over a field, then an invariant submodule has an invariant complement.
* `LinearMap.exists_equivariant_section_of_section`: an equivariant map with a linear section has
  an equivariant linear section.

The construction and the proof adapt `LinearMap.equivariantProjection` and
`MonoidAlgebra.Submodule.exists_isCompl` from Mathlib to semilinear actions.

## References

* Mathlib, `Mathlib/RepresentationTheory/Maschke.lean`.
* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview* (2005),
  Lemma 4.2.3.
-/

public section

namespace LinearMap

section Average

variable (G : Type*) {R M N : Type*} [Group G] [Fintype G] [CommSemiring R] [MulSemiringAction G R]
  [Invertible (Fintype.card G : R)]
  [AddCommMonoid M] [Module R M] [DistribMulAction G M] [SMulDistribClass G R M]
  [AddCommMonoid N] [Module R N] [DistribMulAction G N] [SMulDistribClass G R N]

/-- The average `⅟|G| • ∑ g, g • f (g⁻¹ • ·)` of the semilinear conjugates of a linear map. -/
def semilinearAverage (f : M →ₗ[R] N) : M →ₗ[R] N :=
  ⅟(Fintype.card G : R) • ∑ g : G, f.semilinearConj g

/-- The value of the average of the semilinear conjugates of a linear map. -/
@[simp]
theorem semilinearAverage_apply (f : M →ₗ[R] N) (x : M) :
    f.semilinearAverage G x = ⅟(Fintype.card G : R) • ∑ g : G, g • f (g⁻¹ • x) := by
  simp [semilinearAverage]

/-- The average of the semilinear conjugates of the zero map is zero. -/
@[simp]
theorem semilinearAverage_zero : (0 : M →ₗ[R] N).semilinearAverage G = 0 :=
  ext fun x ↦ by simp

/-- The average of the semilinear conjugates is additive. -/
@[simp]
theorem semilinearAverage_add (f f' : M →ₗ[R] N) :
    (f + f').semilinearAverage G = f.semilinearAverage G + f'.semilinearAverage G :=
  ext fun x ↦ by simp [Finset.sum_add_distrib]

variable {G}

/-- The average of the semilinear conjugates of a linear map is equivariant. -/
theorem semilinearAverage_smul (f : M →ₗ[R] N) (g : G) (x : M) :
    f.semilinearAverage G (g • x) = g • f.semilinearAverage G x := by
  -- The action fixes the order of `G`, hence also its inverse.
  have hinv : g • ⅟(Fintype.card G : R) = ⅟(Fintype.card G : R) := by
    refine (invOf_eq_left_inv ?_).symm
    have hcard : g • (Fintype.card G : R) = Fintype.card G :=
      map_natCast (MulSemiringAction.toRingHom G R g) _
    nth_rw 2 [← hcard]
    rw [← smul_mul', invOf_mul_self, smul_one]
  rw [semilinearAverage_apply, semilinearAverage_apply, smul_distrib_smul, hinv]
  refine congrArg _ ?_
  rw [Finset.smul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun h ↦ by simp [mul_smul]

/-- A linear map is equal to the average of its semilinear conjugates exactly when it is
equivariant. -/
theorem semilinearAverage_eq_self_iff {f : M →ₗ[R] N} :
    f.semilinearAverage G = f ↔ ∀ (g : G) (x : M), f (g • x) = g • f x := by
  refine ⟨fun h g x ↦ by simpa only [h] using f.semilinearAverage_smul g x,
    fun hf ↦ ext fun x ↦ ?_⟩
  have h (g : G) : g • f (g⁻¹ • x) = f x := by rw [← hf, smul_inv_smul]
  simp only [semilinearAverage_apply, h, Fintype.invOf_card_smul_sum_const]

/-- The average of an average is the same average. -/
@[simp]
theorem semilinearAverage_semilinearAverage (f : M →ₗ[R] N) :
    (f.semilinearAverage G).semilinearAverage G = f.semilinearAverage G :=
  semilinearAverage_eq_self_iff.2 f.semilinearAverage_smul

/-- The average of a projection onto an invariant submodule is a projection onto that submodule. -/
theorem IsProj.semilinearAverage {W : Submodule R M} (hW : ∀ (g : G), ∀ w ∈ W, g • w ∈ W)
    {f : M →ₗ[R] M} (hf : IsProj W f) : IsProj W (f.semilinearAverage G) where
  map_mem x := by
    rw [semilinearAverage_apply]
    exact W.smul_mem _ (W.sum_mem fun g _ ↦ hW g _ (hf.map_mem _))
  map_id x hx := by
    have h (g : G) : g • f (g⁻¹ • x) = x := by rw [hf.map_id _ (hW _ _ hx), smul_inv_smul]
    simp only [semilinearAverage_apply, h, Fintype.invOf_card_smul_sum_const]

/-- Let a finite group `G` with invertible order in `R` act semilinearly on `M` and `N`. An
equivariant linear map `p : M → N` with a linear section has an equivariant linear section. -/
theorem exists_equivariant_section_of_section {p : M →ₗ[R] N}
    (hp : ∀ (g : G) (x : M), p (g • x) = g • p x) {s : N →ₗ[R] M} (hs : p ∘ₗ s = .id) :
    ∃ t : N →ₗ[R] M, p ∘ₗ t = .id ∧ ∀ (g : G) (y : N), t (g • y) = g • t y := by
  refine ⟨s.semilinearAverage G, ext fun y ↦ ?_, s.semilinearAverage_smul⟩
  have h (g : G) : p (g • s (g⁻¹ • y)) = y := by
    rw [hp, ← comp_apply, hs, id_apply, smul_inv_smul]
  simp only [comp_apply, semilinearAverage_apply, map_smul, map_sum, h,
    Fintype.invOf_card_smul_sum_const, id_apply]

end Average

end LinearMap

/-- **Maschke's theorem for semilinear representations.** Let a finite group `G` with invertible
order in `R` act semilinearly on `M`. If every submodule of `M` has a complement, for instance if
`R` is a field, then every invariant submodule of `M` has an invariant complement. -/
theorem Submodule.exists_isCompl_forall_smul_mem {G R M : Type*} [Group G] [Fintype G] [CommRing R]
    [MulSemiringAction G R] [Invertible (Fintype.card G : R)] [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulDistribClass G R M] [ComplementedLattice (Submodule R M)]
    {W : Submodule R M} (hW : ∀ (g : G), ∀ w ∈ W, g • w ∈ W) :
    ∃ W' : Submodule R M, IsCompl W W' ∧ ∀ (g : G), ∀ w ∈ W', g • w ∈ W' := by
  obtain ⟨W₀, h₀⟩ := exists_isCompl W
  have hproj : LinearMap.IsProj W (W.projection W₀ h₀) :=
    ⟨fun x ↦ Submodule.projection_apply_mem h₀ x,
      fun x hx ↦ Submodule.projection_apply_left h₀ ⟨x, hx⟩⟩
  refine ⟨LinearMap.ker ((W.projection W₀ h₀).semilinearAverage G),
    (hproj.semilinearAverage hW).isCompl, fun g w hw ↦ ?_⟩
  rw [LinearMap.mem_ker] at hw ⊢
  rw [LinearMap.semilinearAverage_smul, hw, smul_zero]
