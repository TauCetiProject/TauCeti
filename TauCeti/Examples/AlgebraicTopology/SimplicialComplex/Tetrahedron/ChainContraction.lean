/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Chain.Contraction

/-!
# The chain contraction of a free triangle of the tetrahedron

In the solid tetrahedron on the ordered vertex set `Fin 4`, the triangle `σ = {0, 1, 2}` is a free
face of `τ = {0, 1, 2, 3}`. The general construction of
`PreAbstractSimplicialComplex.IsFreePair.chainRetraction` gives, over every ring, a chain map
`p = id - ∂ h - h ∂` of the ordered simplicial chains, where `h [σ] = ε [τ]` with `ε` the
coefficient of `[σ]` in `∂ [τ]`. It kills the coefficients of `[σ]` and `[τ]`, fixes every chain
supported on the remaining faces, and `h ∘ h = 0`.
-/

public section

open PreAbstractSimplicialComplex TauCeti

namespace TauCeti.TetrahedronChainContraction

/-- The solid tetrahedron: the full simplex on `Fin 4`. -/
abbrev tetrahedron : _root_.AbstractSimplicialComplex (Fin 4) := ⊤

/-- The triangle `{0, 1, 2}` is a free face of the tetrahedron. -/
theorem isFreePair :
    IsFreePair tetrahedron.toPreAbstractSimplicialComplex {0, 1, 2} Finset.univ where
  lower_mem := TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp)
  upper_mem := TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp)
  lower_ssubset_upper := by decide
  eq_lower_or_eq_upper ω hω := by
    clear hω
    revert ω
    decide

variable (R : Type) [Ring R]

/-- The contraction kills the triangle `{0, 1, 2}` in degree `2`. -/
theorem chainRetraction_apply_triangle (c : OrderedSimplicialChain tetrahedron R 2)
    (d : _root_.AbstractSimplicialComplex.RealizationCell tetrahedron 2)
    (hd : d.val.val = {0, 1, 2}) : isFreePair.chainRetraction R 2 c d = 0 :=
  isFreePair.chainRetraction_apply_lower R c d hd

/-- The contraction kills the tetrahedron in degree `3`. -/
theorem chainRetraction_apply_tetrahedron (c : OrderedSimplicialChain tetrahedron R 3)
    (e : _root_.AbstractSimplicialComplex.RealizationCell tetrahedron 3)
    (he : e.val.val = Finset.univ) : isFreePair.chainRetraction R 3 c e = 0 :=
  isFreePair.chainRetraction_apply_upper R c e he

/-- A `2`-chain without the triangle `{0, 1, 2}` is fixed by the contraction. -/
theorem chainRetraction_eq_self_two {c : OrderedSimplicialChain tetrahedron R 2}
    (hc : ∀ d : _root_.AbstractSimplicialComplex.RealizationCell tetrahedron 2,
      d.val.val = {0, 1, 2} → c d = 0) :
    isFreePair.chainRetraction R 2 c = c :=
  isFreePair.chainRetraction_eq_self R fun d hd => hd.elim (hc d) fun hτ => by
    have := congrArg Finset.card hτ
    rw [d.property] at this
    simp at this

/-- In degrees `2` and `3` the contraction commutes with the boundary. -/
theorem boundary_comp_chainRetraction_three :
    OrderedSimplicialChain.boundary R 2 ∘ₗ isFreePair.chainRetraction R 3 =
      isFreePair.chainRetraction R 2 ∘ₗ OrderedSimplicialChain.boundary R 2 :=
  isFreePair.boundary_comp_chainRetraction R 2

/-- The chain homotopy squares to zero. -/
theorem chainHomotopy_comp_chainHomotopy_two :
    isFreePair.chainHomotopy R 3 ∘ₗ isFreePair.chainHomotopy R 2 = 0 :=
  isFreePair.chainHomotopy_comp_chainHomotopy R 2

end TauCeti.TetrahedronChainContraction
