/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
public import Mathlib.NumberTheory.HeckeRing.Defs
import TauCeti.NumberTheory.HeckeRing.Commensurated

/-!
# Hecke triples for integral points

Two smooth models of the same affine group over a nonarchimedean local field
give compact open subgroups of its group of points. This permits Hecke operators
between the two levels. For a single reductive model it gives the Hecke pair
at a hyperspecial level used in the Satake relation.

The local field assumption matters even for a split group. Over the Laurent
series field `ℂ((t))`, let `U = GL₂(ℂ[[t]])` and `g = diag(t, 1)`. Every element
of `U ∩ gUg⁻¹` has upper right entry divisible by `t`. The upper unitriangular
matrices with distinct constant upper right entries thus give infinitely many
cosets in `U`, so `g` does not commensurate `U`.
-/

public section

open ValuativeRel

namespace TauCeti.IntegralModel

universe u

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

namespace SmoothModel

/-- The integral points of two smooth models of the same generic fibre form a
Hecke triple with the whole group of rational points. -/
instance isHeckeTriple_integralPoints (M N : SmoothModel 𝒪[k] k H) :
    IsHeckeTriple ⊤ M.integralPoints N.integralPoints :=
  have hc (M : SmoothModel 𝒪[k] k H) : IsCompact (M.integralPoints : Set (WithConv (H →ₐ[k] k))) :=
    M.coe_integralPointsCompactOpenSubgroup ▸ M.integralPointsCompactOpenSubgroup.isCompact
  have ho (M : SmoothModel 𝒪[k] k H) : IsOpen (M.integralPoints : Set (WithConv (H →ₐ[k] k))) :=
    M.coe_integralPointsCompactOpenSubgroup ▸ M.integralPointsCompactOpenSubgroup.isOpen
  .top_of_isCompact_of_isOpen_of_isCompact_of_isOpen (hc M) (ho M) (hc N) (ho N)

end SmoothModel

/-- Two hyperspecial subgroups of the same group of rational points form a
Hecke triple, independently of the models certifying hyperspeciality. -/
theorem IsHyperspecialSubgroup.isHeckeTriple {P Q : Subgroup (WithConv (H →ₐ[k] k))}
    (hP : IsHyperspecialSubgroup 𝒪[k] P) (hQ : IsHyperspecialSubgroup 𝒪[k] Q) :
    IsHeckeTriple ⊤ P Q := by
  obtain ⟨M, -, rfl⟩ := (isHyperspecialSubgroup_iff _ _).mp hP
  obtain ⟨N, -, rfl⟩ := (isHyperspecialSubgroup_iff _ _).mp hQ
  infer_instance

end TauCeti.IntegralModel
