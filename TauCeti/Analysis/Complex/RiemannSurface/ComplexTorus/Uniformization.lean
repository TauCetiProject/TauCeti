/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Genus
public import TauCeti.Geometry.Manifold.Algebra.Quotient
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.LatticeQuotient
import TauCeti.Analysis.Complex.RiemannSurface.Differential.AbelJacobi

/-!
# Riemann surfaces of genus one are the complex tori `ℂ ⧸ Λ`

A compact connected Riemann surface of genus one is biholomorphic to the quotient of `ℂ` by the
lattice of periods of a nonzero holomorphic one-form
(`TauCeti.RiemannSurface.exists_zlattice_nonempty_diffeomorph_of_genus_eq_one`). There the torus is
the orbit space of translation by the lattice. Function theory and Cauchy–Riemann operators on a
torus are written on the coset space `ℂ ⧸ Λ` of an additive subgroup `Λ`. This file states the
classification for that form, with its converse: a compact connected Riemann surface has genus one
exactly when it is biholomorphic to `ℂ ⧸ Λ` for a full lattice `Λ`.

## Main results

* `TauCeti.RiemannSurface.genus_eq_one_iff_exists_addSubgroup_nonempty_diffeomorph`: genus one is
  equivalent to being biholomorphic to some `ℂ ⧸ Λ`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §21.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.RiemannSurface

/-- **Uniformization in genus one.** A compact connected Riemann surface has genus one exactly when
it is biholomorphic to the complex torus `ℂ ⧸ Λ` of a full lattice `Λ ⊂ ℂ`. -/
theorem genus_eq_one_iff_exists_addSubgroup_nonempty_diffeomorph {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X] :
    genus X = 1 ↔ ∃ (Λ : AddSubgroup ℂ) (_ : DiscreteTopology Λ)
      (_ : IsZLattice ℝ Λ.toIntSubmodule), Nonempty (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ (ℂ ⧸ Λ)) := by
  constructor
  · intro h
    obtain ⟨L, _, hL, ⟨e⟩⟩ := exists_zlattice_nonempty_diffeomorph_of_genus_eq_one h
    -- `L` and `L.toAddSubgroup` have the same elements by definition, hence the same subspace
    -- topology.
    have : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
    refine ⟨L.toAddSubgroup, ‹_›, ?_, ⟨e.trans (L.orbitRelQuotientDiffeomorphQuotient _)⟩⟩
    -- `rw` cannot transport `hL`: the `DiscreteTopology` instance argument depends on the lattice.
    convert hL using 1
    exact Submodule.toAddSubgroup_toIntSubmodule L
  · rintro ⟨Λ, _, _, ⟨e⟩⟩
    -- Compare Euler characteristics through a copy of `X` in `Type`, the universe of `ℂ ⧸ Λ`.
    obtain ⟨X₀, _, _, _, _, _, _, hχ₀, ⟨φ⟩⟩ := exists_eulerChar_eq_nonempty_diffeomorph X
    refine genus_eq_of_eulerChar_eq ?_
    rw [← hχ₀, (φ.trans e).toHomeomorph.eulerChar_eq, AddSubgroup.eulerChar_quotient]
    norm_num

end TauCeti.RiemannSurface
