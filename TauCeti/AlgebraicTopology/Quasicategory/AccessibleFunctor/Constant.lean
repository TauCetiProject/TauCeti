/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.WeaklyContractible

/-!
# Constant functors are accessible

Every functor from a point to a quasicategory preserves colimits of weakly contractible
shape. Indeed, every diagram of such shape in a point is final. A constant functor
therefore preserves filtered colimits at every infinite cardinal.
-/

public section

open CategoryTheory Limits Simplicial

universe w u

namespace SSet

variable {T C D K : SSet.{u}}

/-- Over a terminal simplicial set the comma construction recovers the indexing shape. -/
theorem comma.isIso_π_of_isTerminal (p : K ⟶ T) (ht : IsTerminal T) (x : T _⦋0⦌) :
    IsIso (comma.π p x) := by
  have := isIso_of_isTerminal (coslice.isTerminal (const x : Δ[0] ⟶ T) ht) ht
    (coslice.π (const x : Δ[0] ⟶ T))
  exact (comma.isPullback p x).isIso_fst_of_isIso

/-- A map to a point is final exactly when the source is weakly contractible. -/
theorem isFinal_iff_isWeaklyContractible_of_isTerminal (p : K ⟶ T) (ht : IsTerminal T) :
    IsFinal p ↔ IsWeaklyContractible K := by
  rw [isFinal_iff]
  have := comma.isIso_π_of_isTerminal p ht
  constructor
  · intro h
    let x := yonedaEquiv (ht.from Δ[0])
    have := h x
    exact .of_iso (asIso (comma.π p x))
  · exact fun _ x ↦ .of_iso (asIso (comma.π p x)).symm

variable [Quasicategory D]

/-- Any functor from a point preserves colimits of weakly contractible shape. -/
theorem isColimit_map_of_isTerminal_of_isWeaklyContractible (F : T ⟶ D)
    (ht : IsTerminal T) [IsWeaklyContractible K] {p : K ⟶ T} {q : K ⟶ D}
    (h : 𝟙 K ≫ p ≫ F = q) (c : (coslice p) _⦋0⦌) :
    coslice.IsColimit q ((coslice.map (𝟙 K) F h).app _ c) := by
  have := kanComplex_of_isTerminal ht
  have hf := (isFinal_iff_isWeaklyContractible_of_isTerminal p ht).2 inferInstance
  exact (isTerminalVertex_of_isTerminal ht _).isColimit_map_of_isFinal hf rfl F h

variable {κ : Cardinal.{w}}

/-- Functors from a point preserve all small filtered colimits at an infinite cardinal. -/
theorem PreservesCardinalFilteredColimits.of_isTerminal_source (F : T ⟶ D)
    (ht : IsTerminal T) (hκ : Cardinal.aleph0 ≤ κ) :
    PreservesCardinalFilteredColimits F κ where
  isColimit_map K _ _ _ _ h c _ := by
    have : IsWeaklyContractible K := IsCardinalFiltered.isWeaklyContractible hκ
    exact isColimit_map_of_isTerminal_of_isWeaklyContractible F ht h c

/-- A constant functor to a quasicategory preserves all small filtered colimits
at an infinite cardinal. -/
theorem preservesCardinalFilteredColimits_const (x : D _⦋0⦌) (hκ : Cardinal.aleph0 ≤ κ) :
    PreservesCardinalFilteredColimits (const x : C ⟶ D) κ := by
  let p : C ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have := PreservesCardinalFilteredColimits.of_isTerminal (κ := κ) p stdSimplex.isTerminalObj₀
  have := PreservesCardinalFilteredColimits.of_isTerminal_source
    (const x : Δ[0] ⟶ D) stdSimplex.isTerminalObj₀ hκ
  simpa using PreservesCardinalFilteredColimits.comp (κ := κ) p (const x : Δ[0] ⟶ D)

/-- Every constant functor to a quasicategory is accessible. -/
theorem isAccessibleFunctor_const (x : D _⦋0⦌) : IsAccessibleFunctor.{w} (const x : C ⟶ D) :=
  have := preservesCardinalFilteredColimits_const (C := C) (κ := Cardinal.aleph0.{w}) x le_rfl
  PreservesCardinalFilteredColimits.isAccessibleFunctor _ Cardinal.aleph0

/-- Every functor from a point to a quasicategory is accessible. -/
theorem IsAccessibleFunctor.of_isTerminal_source (F : T ⟶ D) (ht : IsTerminal T) :
    IsAccessibleFunctor.{w} F :=
  have := PreservesCardinalFilteredColimits.of_isTerminal_source
    (κ := Cardinal.aleph0.{w}) F ht le_rfl
  PreservesCardinalFilteredColimits.isAccessibleFunctor _ Cardinal.aleph0

end SSet
