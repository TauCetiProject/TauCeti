/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Automorphism
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Tangent.Vector
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Dimension.FinrankOne

/-!
# The differential of an automorphism which is the identity on a maximal torus

Let `T` be a split maximal torus of a reductive group `G`, and let `σ` be an automorphism of `G`
which is the identity on `T` (`TauCeti.SplitMaximalTorus.fixingAut`). The differential of `σ`
preserves the weight spaces of `T` on `Lie G`
(`TauCeti.SplitMaximalTorus.dualCotangentMap_mem_adjointWeightSpace_of_mem_fixingAut`). Over a field
of characteristic zero, it is the identity on `Lie T`, and it multiplies each root space by a unit,
since the root spaces are lines.

## Main results

* `TauCeti.SplitMaximalTorus.dualCotangentMap_eq_self_of_mem_fixingAut`: the differential is
  the identity on `Lie T`.
* `TauCeti.SplitMaximalTorus.exists_units_dualCotangentMap_eq_smul`: it multiplies each weight space
  of nonzero weight by a unit.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1 and Theorem 23.25.
-/

public section

open CategoryTheory Module

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
  {T : SplitMaximalTorus k H r} {σ : Aut H} [CharZero k]
  (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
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
  -- The differential restricts to an automorphism of the root space, which is a line.
  let e := (Derivation.adjointWeightSpaceEquiv (M := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
    (_root_.CommHopfAlgCat.ofIso σ.asIso) T.coordinateMap.hom (.ofAdd α)).trans
      (.ofEq _ _ (by rw [CommHopfAlgCat.coe_ofIso,
        T.mem_fixingAut_iff_coordinateMap_comp_eq.mp hσ]))
  obtain ⟨c, hc⟩ := e.exists_eq_smulOfUnit_of_finrank_eq_one (T.finrank_adjointWeightSpace_eq_one hH
    ((Derivation.mem_nontrivialAdjointWeights ..).mpr ⟨fun h₁ ↦ hα (ofAdd_eq_one.mp h₁), h⟩))
  refine ⟨c, fun x hx ↦ ?_⟩
  have hx := congrArg Subtype.val (LinearEquiv.congr_fun hc ⟨x, hx⟩)
  rwa [LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Derivation.coe_adjointWeightSpaceEquiv_apply, CommHopfAlgCat.coe_ofIso,
    LinearEquiv.smulOfUnit_apply, Submodule.coe_smul, ← Units.smul_def] at hx

end TauCeti.SplitMaximalTorus
