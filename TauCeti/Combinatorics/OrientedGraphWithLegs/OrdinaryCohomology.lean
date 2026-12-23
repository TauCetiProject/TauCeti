/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Combinatorics.OrientedGraphWithLegs.Defs

/-!
# Ordinary cohomology of oriented graphs with legs

The ordinary cochains of an `OrientedGraphWithLegs` are all functions on the vertices or on the
relatively compact edges. The `OrientedGraphWithLegs.coboundary` uses `LinearMap.funLeft` to take
the difference of the two endpoint evaluations. Its kernel is `OrientedGraphWithLegs.H0`, and the
quotient by its range is `OrientedGraphWithLegs.H1`. Neither construction requires local finiteness.
The coboundary commutes with additive maps of coefficients (`OrientedGraphWithLegs.coboundary_map`).

See Colmez, Dospinescu and Nizioł, *Cohomologie des courbes analytiques p-adiques*, §§1.1–1.2.
-/

public section

namespace TauCeti

namespace OrientedGraphWithLegs

variable (G : OrientedGraphWithLegs)

section

variable (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]

/-- The ordinary coboundary on `M`-valued vertex cochains takes the value at the end of each
relatively compact edge minus the value at its origin. -/
def coboundary : (G.Vertex → M) →ₗ[R] (G.compactEdges → M) :=
  LinearMap.funLeft R M G.tgt - LinearMap.funLeft R M G.src

/-- On a relatively compact edge `e`, the coboundary of `c` is `c (G.tgt e) - c (G.src e)`. -/
@[simp]
theorem coboundary_apply (c : G.Vertex → M) (e : G.compactEdges) :
    G.coboundary R M c e = c (G.tgt e) - c (G.src e) := by
  rfl

/-- Degree-zero cohomology with coefficients in `M` is the kernel of the coboundary. -/
abbrev H0 := LinearMap.ker (G.coboundary R M)

/-- A vertex cochain lies in `H0` exactly when it has equal values at the endpoints of
every relatively compact edge. -/
@[simp high]
theorem mem_H0_iff {c : G.Vertex → M} :
    c ∈ G.H0 R M ↔ ∀ e : G.compactEdges, c (G.tgt e) = c (G.src e) := by
  simp only [LinearMap.mem_ker, funext_iff, coboundary_apply, Pi.zero_apply, sub_eq_zero]

/-- A cochain on the relatively compact edges is a coboundary exactly when it is the
difference of the values of a vertex potential at the endpoints. -/
@[simp high]
theorem mem_range_coboundary_iff {c : G.compactEdges → M} :
    c ∈ (G.coboundary R M).range ↔
      ∃ φ : G.Vertex → M, ∀ e : G.compactEdges, φ (G.tgt e) - φ (G.src e) = c e := by
  simp only [LinearMap.mem_range, funext_iff, coboundary_apply]

/-- The coboundary commutes with additive maps of coefficients. -/
theorem coboundary_map {N F : Type*} [AddCommGroup N] [Module R N] [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (c : G.Vertex → M) :
    G.coboundary R N (f ∘ c) = f ∘ G.coboundary R M c := by
  ext e
  simp

/-- Coboundaries are carried to coboundaries by additive maps of coefficients. -/
theorem comp_mem_range_coboundary {N F : Type*} [AddCommGroup N] [Module R N] [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) {c : G.compactEdges → M}
    (hc : c ∈ (G.coboundary R M).range) : f ∘ c ∈ (G.coboundary R N).range := by
  obtain ⟨φ, rfl⟩ := LinearMap.mem_range.mp hc
  exact ⟨f ∘ φ, G.coboundary_map R M f φ⟩

end

section

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- Degree-one cohomology with coefficients in `M` is the module of cochains on the relatively
compact edges modulo the range of the coboundary. -/
abbrev H1 : Type _ :=
  (G.compactEdges → M) ⧸ (G.coboundary R M).range

/-- A cochain represents zero in `H1` exactly when it is the difference of the values of a
vertex potential at the endpoints of every relatively compact edge. -/
theorem mk_eq_zero_iff {c : G.compactEdges → M} :
    Submodule.Quotient.mk c = (0 : G.H1 R M) ↔
      ∃ φ : G.Vertex → M, ∀ e : G.compactEdges, φ (G.tgt e) - φ (G.src e) = c e :=
  (Submodule.Quotient.mk_eq_zero _).trans (G.mem_range_coboundary_iff R M)

end

end OrientedGraphWithLegs

end TauCeti
