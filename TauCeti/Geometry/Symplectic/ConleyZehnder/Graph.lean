/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.ConleyZehnder.Crossing
public import TauCeti.Geometry.Symplectic.Lagrangian.Crossing

import TauCeti.LinearAlgebra.QuadraticForm.Isometry

/-!
# The crossing forms of the graph of a path of linear symplectic maps

Let `(V, ω)` be a symplectic vector space. The graph `{(u, Ψ u)}` of a linear map `Ψ` preserving
`ω` is a Lagrangian subspace of the twisted product `(V × V, ω ⊖ ω)`
(`TauCeti.SymplecticForm.IsSymplectomorphism.isLagrangian_graph`), framed by
`u ↦ (u, Ψ u)`, and it meets the diagonal `Δ` in the fixed vectors of `Ψ`. So a path `Ψ` of linear
symplectic maps has a path of Lagrangian graphs, whose crossings with the diagonal are the
crossings of `Ψ`: the times at which `Ψ t` has the eigenvalue `1`.

This file compares the two crossing forms at such a time. In the frame `u ↦ (u, Ψ u)`, with
velocity `u ↦ (0, Ψ' u)`, the crossing form of the graph relative to the diagonal
(`TauCeti.SymplecticForm.lagrangianCrossingForm`) is

`(ω ⊖ ω) ((u, Ψ u), (0, Ψ' u)) = ω (u, 0) - ω (Ψ u, Ψ' u) = ω (Ψ' u, u)`

at a fixed vector `u` of `Ψ`: it is the crossing form `TauCeti.SymplecticForm.crossingForm` of `Ψ`
that computes the Conley–Zehnder index
(`TauCeti.SymplecticForm.lagrangianCrossingFormGraphIsometryEquiv`). This holds for every linear map
`Ψ` and velocity `Ψ'`, symplectic or not. With the crossing form formula
`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_crossingForm_add_finsum`, the Conley–Zehnder index
of a path with regular crossings is minus the Robbin–Salamon count of the crossings of its graph
with the diagonal of `(V × V, ω ⊖ ω)`
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_lagrangianCrossingForm_graph_add_finsum`):

`CZ(Ψ) = -((sign Γ(Gr Ψ, Δ, 0) + sign Γ(Gr Ψ, Δ, 1)) / 2 + ∑ᶠ t ∈ (0, 1), sign Γ(Gr Ψ, Δ, t))`.

On `ℝ²ⁿ` with the form `x ⬝ᵥ J y` of `Matrix.J`, used to normalize the index, the twisted product
`ω ⊖ ω` is the form `(-ω₀) ⊕ ω₀` of Robbin and Salamon for `ω₀ = -ω = Σ dxᵢ ∧ dyᵢ`, and the
formula reads `CZ(Ψ) = -μ(Gr Ψ, Δ)` in their notation.

## Main definitions

* `TauCeti.SymplecticForm.lagrangianCrossingFormGraphIsometryEquiv`: the crossing form of the
  graph of `Ψ` relative to the diagonal is the crossing form of `Ψ`.

## Main results

* `TauCeti.SymplecticForm.isIsotropic_range_id_prod`: the frame `u ↦ (u, Ψ u)` of the graph of a
  linear symplectic map has isotropic image, so its crossing forms do not depend on the frame.
* `TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_lagrangianCrossingForm_graph_add_finsum`:
  the Conley–Zehnder index is minus the crossing count of the graph relative to the diagonal.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844,
  Section 4 (the Conley–Zehnder index as the Maslov index of the graph relative to the diagonal).
-/

public section

noncomputable section

open Module Set
open scoped unitInterval

namespace TauCeti.SymplecticForm

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (ω : SymplecticForm V)

/-- The image of the frame `u ↦ (u, Ψ u)` of the graph of a linear map `Ψ` preserving `ω` is
isotropic for the twisted product `ω ⊖ ω`, so the crossing forms of the graph do not depend on the
frame (`TauCeti.SymplecticForm.lagrangianCrossingFormFrameChange`). -/
theorem isIsotropic_range_id_prod {Ψ : V →ₗ[ℝ] V} (hΨ : ∀ u v, ω (Ψ u) (Ψ v) = ω u v) :
    (twistedProd ω ω).IsIsotropic (LinearMap.range (LinearMap.id.prod Ψ)) := by
  rw [← LinearMap.graph_eq_range_prod, isIsotropic_graph_iff]
  exact hΨ

/-- **The crossing form of the graph.** In the twisted product `(V × V, ω ⊖ ω)`, the crossing form
of the frame `u ↦ (u, Ψ u)` with velocity `u ↦ (0, Ψ' u)`, relative to the diagonal, is the
crossing form `v ↦ ω (Ψ' v, v)` of `Ψ` and `Ψ'` on the fixed vectors of `Ψ`. -/
def lagrangianCrossingFormGraphIsometryEquiv (Ψ Ψ' : V →ₗ[ℝ] V) :
    ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
      (LinearMap.id.prod Ψ) ((0 : V →ₗ[ℝ] V).prod Ψ')).IsometryEquiv (ω.crossingForm Ψ Ψ') where
  -- The frame sends `u` into the diagonal exactly when `Ψ u = u`.
  toLinearEquiv := LinearEquiv.ofEq _ _ (by ext; simp [LinearMap.mem_graph_iff, eq_comm])
  map_app' u := by
    have hu : Ψ u = u := by
      have h := Submodule.mem_comap.1 u.property
      rw [LinearMap.mem_graph_iff] at h
      simpa using h
    simp [hu, ← ω.neg_eq (Ψ' u)]

@[simp]
theorem coe_lagrangianCrossingFormGraphIsometryEquiv_apply (Ψ Ψ' : V →ₗ[ℝ] V)
    (u : (LinearMap.id : V →ₗ[ℝ] V).graph.comap (LinearMap.id.prod Ψ)) :
    (ω.lagrangianCrossingFormGraphIsometryEquiv Ψ Ψ' u : V) = u :=
  (rfl)

/-- The crossing forms of the graph relative to the diagonal and of `Ψ` have the same signature. -/
theorem sigPos_sub_sigNeg_lagrangianCrossingForm_graph (Ψ Ψ' : V →ₗ[ℝ] V) :
    (sigPos ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
        (LinearMap.id.prod Ψ) ((0 : V →ₗ[ℝ] V).prod Ψ')) : ℤ) -
        sigNeg ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
          (LinearMap.id.prod Ψ) ((0 : V →ₗ[ℝ] V).prod Ψ')) =
      (sigPos (ω.crossingForm Ψ Ψ') : ℤ) - sigNeg (ω.crossingForm Ψ Ψ') := by
  have h : QuadraticMap.Equivalent _ _ := ⟨ω.lagrangianCrossingFormGraphIsometryEquiv Ψ Ψ'⟩
  rw [h.sigPos_eq, h.sigNeg_eq]

end Algebra

section Path

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

/-- **The Conley–Zehnder index is minus the crossing count of the graph.** Let `Ψ` be a path of
linear maps of `(V, ω)` preserving `ω`, read on `[0, 1]` as a function `f`. Suppose that at every
crossing `t ∈ [0, 1]`, where `f t` has the eigenvalue `1`, `f` has derivative `f' t` within `[0, 1]`
and the crossing form of the graph of `f` relative to the diagonal of `(V × V, ω ⊖ ω)`, read in the
frame `u ↦ (u, f t u)` with velocity `u ↦ (0, f' t u)`, is nondegenerate. Then the Conley–Zehnder
index of `Ψ` is minus the sum of the signatures of these crossing forms, the crossings at the
endpoints counting one half. -/
theorem conleyZehnderIndex_eq_neg_lagrangianCrossingForm_graph_add_finsum {A B : V →L[ℝ] V}
    (Ψ : Path A B) (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) {f f' : ℝ → V →L[ℝ] V}
    (hf : ∀ t : I, Ψ t = f t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, End.HasEigenvalue (f t : V →ₗ[ℝ] V) 1 →
      HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, End.HasEigenvalue (f t : V →ₗ[ℝ] V) 1 →
      ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
        (LinearMap.id.prod (f t : V →ₗ[ℝ] V))
        ((0 : V →ₗ[ℝ] V).prod (f' t : V →ₗ[ℝ] V))).Nondegenerate) :
    ω.conleyZehnderIndex Ψ hΨ =
      -((((sigPos ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
              (LinearMap.id.prod (f 0 : V →ₗ[ℝ] V))
              ((0 : V →ₗ[ℝ] V).prod (f' 0 : V →ₗ[ℝ] V))) : ℤ) -
            sigNeg ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
              (LinearMap.id.prod (f 0 : V →ₗ[ℝ] V))
              ((0 : V →ₗ[ℝ] V).prod (f' 0 : V →ₗ[ℝ] V))) +
          ((sigPos ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
              (LinearMap.id.prod (f 1 : V →ₗ[ℝ] V))
              ((0 : V →ₗ[ℝ] V).prod (f' 1 : V →ₗ[ℝ] V))) : ℤ) -
            sigNeg ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
              (LinearMap.id.prod (f 1 : V →ₗ[ℝ] V))
              ((0 : V →ₗ[ℝ] V).prod (f' 1 : V →ₗ[ℝ] V)))) : ℤ) : ℝ) / 2 +
        ((∑ᶠ t ∈ Ioo (0 : ℝ) 1,
          ((sigPos ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
              (LinearMap.id.prod (f t : V →ₗ[ℝ] V))
              ((0 : V →ₗ[ℝ] V).prod (f' t : V →ₗ[ℝ] V))) : ℤ) -
            sigNeg ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
              (LinearMap.id.prod (f t : V →ₗ[ℝ] V))
              ((0 : V →ₗ[ℝ] V).prod (f' t : V →ₗ[ℝ] V)))) : ℤ) : ℝ)) := by
  simp only [sigPos_sub_sigNeg_lagrangianCrossingForm_graph]
  exact ω.conleyZehnderIndex_eq_neg_crossingForm_add_finsum Ψ hΨ hf hd fun t ht h ↦
    (ω.lagrangianCrossingFormGraphIsometryEquiv _ _).nondegenerate_iff.1 (hreg t ht h)

end Path

end TauCeti.SymplecticForm
