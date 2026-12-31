/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Automorphism
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector

/-!
# The differential of an automorphism which is the identity on a maximal torus

Let `T` be a split maximal torus of an affine group `G`, and let `σ` be an automorphism of `G` which
is the identity on `T` (`TauCeti.SplitMaximalTorus.fixingAut`). The differential of `σ` preserves
the weight spaces of `T` on `Lie G`. If `G` is reductive over a field of characteristic zero, then
the differential is the identity on `Lie T`, and it multiplies each root space by a unit, since the
root spaces are lines.

## Main results

* `TauCeti.SplitMaximalTorus.dualCotangentMap_mem_adjointWeightSpace_of_mem_fixingAut`: the
  differential preserves the weight spaces, over any base ring over which the cotangent space of `G`
  at the identity is projective.
* `TauCeti.SplitMaximalTorus.dualCotangentMap_eq_self_of_mem_fixingAut`: it is the identity on
  `Lie T`.
* `TauCeti.SplitMaximalTorus.exists_units_dualCotangentMap_eq_smul`: it multiplies each weight space
  of nonzero weight by a unit.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1 and Theorem 23.25.
-/

public section

open CategoryTheory Module

namespace TauCeti.SplitMaximalTorus

universe u

section CommRing

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ} {T : SplitMaximalTorus R H r}

/-- The differential of an automorphism which is the identity on `T` preserves the weight spaces
of `T`. -/
theorem dualCotangentMap_mem_adjointWeightSpace_of_mem_fixingAut {σ : Aut H} (hσ : σ ∈ T.fixingAut)
    {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)} {x : Dual R (Bialgebra.CotangentSpace R H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom α) :
    Derivation.dualCotangentMap σ.asIso.hom.hom x ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom α := by
  have h := BialgHom.dualCotangentMap_mem_adjointWeightSpace σ.asIso.hom.hom _ α hx
  rwa [T.mem_fixingAut_iff_coordinateMap_comp_eq.mp hσ] at h

end CommRing

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
  {T : SplitMaximalTorus k H r} {σ : Aut H}

variable [CharZero k] (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
include hH

/-- The differential of an automorphism which is the identity on `T` is the identity on the weight
space of weight zero, which is `Lie T`. -/
theorem dualCotangentMap_eq_self_of_mem_fixingAut (hσ : σ ∈ T.fixingAut)
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1) :
    Derivation.dualCotangentMap σ.asIso.hom.hom x = x := by
  obtain ⟨c, rfl⟩ := (T.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH).mp hx
  rw [BialgHom.dualCotangentMap_tangentVector, T.mem_fixingAut_iff_coordinateMap_comp_eq.mp hσ]

/-- An automorphism which is the identity on `T` multiplies each root space by a unit. -/
theorem exists_units_dualCotangentMap_eq_smul (hσ : σ ∈ T.fixingAut)
    {α : ULift.{u} (Fin r) →₀ ℤ} (hα : α ≠ 0) :
    ∃ c : kˣ, ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd α),
      Derivation.dualCotangentMap σ.asIso.hom.hom x = c • x := by
  by_cases h : Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd α) = ⊥
  · refine ⟨1, fun x hx ↦ ?_⟩
    rw [h, Submodule.mem_bot] at hx
    rw [hx, map_zero, smul_zero]
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨c, hc⟩ := T.exists_smul_eq_of_mem_adjointWeightSpace hH hα hx hx₀
    (dualCotangentMap_mem_adjointWeightSpace_of_mem_fixingAut hσ hx)
  have hc₀ : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, eq_comm] at hc
    exact hx₀ ((map_eq_zero_iff _ (BialgHom.dualCotangentMap_injective_of_surjective _
      (ConcreteCategory.bijective_of_isIso σ.asIso.hom).2)).mp hc)
  refine ⟨.mk0 c hc₀, fun y hy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := T.exists_smul_eq_of_mem_adjointWeightSpace hH hα hx hx₀ hy
  rw [map_smul, ← hc, Units.smul_def, Units.val_mk0, smul_comm]

end TauCeti.SplitMaximalTorus
