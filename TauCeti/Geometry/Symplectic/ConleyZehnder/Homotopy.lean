/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.ConleyZehnder

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The Conley–Zehnder index along a homotopy with moving endpoints

Let `(V, ω)` be a finite-dimensional symplectic vector space and `F : [0, 1] × [0, 1] → Sp(V, ω)`
a continuous square of linear symplectic maps. Read `F (s, t)` as a family, indexed by `s`, of
paths in `t`. Its four edges are paths of linear symplectic maps: `γ₀ = F (0, ·)` and
`γ₁ = F (1, ·)`, and the paths `α = F (·, 0)` and `β = F (·, 1)` of their starting and end points.
Homotopy invariance of the Conley–Zehnder index
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_of_homotopy`) keeps the endpoints fixed; when they
move, the index changes by the indices of the endpoint paths:

`CZ(γ₀) + CZ(β) = CZ(α) + CZ(γ₁)`

(`TauCeti.SymplecticForm.conleyZehnderIndex_add_conleyZehnderIndex_eq_add`). The two sides are
the indices of the two ways round the boundary of the square from `F (0, 0)` to `F (1, 1)`, which
are homotopic relative to their endpoints because the square is simply connected; catenation
(`TauCeti.SymplecticForm.conleyZehnderIndex_trans`) splits each of them.

The main case is a family of paths from the identity, `α` constant: the index of `γ₁` is that of
`γ₀` plus the index of the path `β` of their end points
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_add_of_forall_eq_one`). For the propagators
`γ_s = Ψ_s` of a family of linearized Hamiltonian equations, this reduces the change of the index
of the family to the index of the path `s ↦ Ψ_s(1)` of return maps, which the crossing form formula
`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_crossingForm_add_finsum` computes.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844,
  Section 2 (homotopy and catenation of the Maslov index).
-/

public section

open scoped unitInterval

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

/-- **The Conley–Zehnder index along a homotopy with moving endpoints.** Let `F` be a continuous
map from the square `[0, 1] × [0, 1]` to linear maps of `V` preserving `ω`, with edges the paths
`γ₀ = F (0, ·)`, `γ₁ = F (1, ·)`, `α = F (·, 0)` and `β = F (·, 1)`. Then
`CZ(γ₀) + CZ(β) = CZ(α) + CZ(γ₁)`: the two ways round the boundary of the square have the same
index. -/
theorem conleyZehnderIndex_add_conleyZehnderIndex_eq_add {A₀ B₀ A₁ B₁ : V →L[ℝ] V}
    (γ₀ : Path A₀ B₀) (γ₁ : Path A₁ B₁) (α : Path A₀ A₁) (β : Path B₀ B₁)
    (F : C(I × I, V →L[ℝ] V)) (hF : ∀ p u v, ω (F p u) (F p v) = ω u v)
    (h₀ : ∀ t, F (0, t) = γ₀ t) (h₁ : ∀ t, F (1, t) = γ₁ t) (hα : ∀ s, F (s, 0) = α s)
    (hβ : ∀ s, F (s, 1) = β s) :
    ω.conleyZehnderIndex γ₀ (fun t ↦ h₀ t ▸ hF (0, t)) +
        ω.conleyZehnderIndex β (fun s ↦ hβ s ▸ hF (s, 1)) =
      ω.conleyZehnderIndex α (fun s ↦ hα s ▸ hF (s, 0)) +
        ω.conleyZehnderIndex γ₁ (fun t ↦ h₁ t ▸ hF (1, t)) := by
  -- Reduce to the edges of the square, read off `F` along the edge paths of `I × I`.
  obtain rfl : A₀ = F (0, 0) := by simpa using (h₀ 0).symm
  obtain rfl : B₀ = F (0, 1) := by simpa using (h₀ 1).symm
  obtain rfl : A₁ = F (1, 0) := by simpa using (h₁ 0).symm
  obtain rfl : B₁ = F (1, 1) := by simpa using (h₁ 1).symm
  obtain rfl : γ₀ = ((Path.refl 0).prod Path.id).map F.continuous :=
    Path.ext (funext fun t ↦ (h₀ t).symm)
  obtain rfl : γ₁ = ((Path.refl 1).prod Path.id).map F.continuous :=
    Path.ext (funext fun t ↦ (h₁ t).symm)
  obtain rfl : α = (Path.id.prod (Path.refl 0)).map F.continuous :=
    Path.ext (funext fun s ↦ (hα s).symm)
  obtain rfl : β = (Path.id.prod (Path.refl 1)).map F.continuous :=
    Path.ext (funext fun s ↦ (hβ s).symm)
  -- The two ways round the boundary of the square are homotopic, since the square is simply
  -- connected, and so are their images under `F`, through maps preserving `ω`.
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic
    (((Path.refl 0).prod Path.id).trans (Path.id.prod (Path.refl 1)))
    ((Path.id.prod (Path.refl 0)).trans ((Path.refl 1).prod Path.id))
  rw [← conleyZehnderIndex_trans, ← conleyZehnderIndex_trans]
  calc _ = ω.conleyZehnderIndex _ fun p ↦ hF _ :=
        ω.conleyZehnderIndex_congr _ _ _ fun t ↦ by rw [Path.map_trans]
    _ = ω.conleyZehnderIndex _ fun p ↦ hF _ :=
        ω.conleyZehnderIndex_eq_of_homotopy (H.map F) fun p ↦ hF _
    _ = _ := ω.conleyZehnderIndex_congr _ _ _ fun t ↦ by rw [Path.map_trans]

/-- **The Conley–Zehnder index along a family of paths from the identity.** Let `F` be a
continuous map from the square `[0, 1] × [0, 1]` to linear maps of `V` preserving `ω`, with
`F (s, 0) = 1` for every `s`. Then the index of the path `γ₁ = F (1, ·)` is the index of
`γ₀ = F (0, ·)` plus the index of the path `β = F (·, 1)` of their end points. -/
theorem conleyZehnderIndex_eq_add_of_forall_eq_one {B₀ B₁ : V →L[ℝ] V} (γ₀ : Path 1 B₀)
    (γ₁ : Path 1 B₁) (β : Path B₀ B₁) (F : C(I × I, V →L[ℝ] V))
    (hF : ∀ p u v, ω (F p u) (F p v) = ω u v) (h₀ : ∀ t, F (0, t) = γ₀ t)
    (h₁ : ∀ t, F (1, t) = γ₁ t) (hβ : ∀ s, F (s, 1) = β s) (hone : ∀ s, F (s, 0) = 1) :
    ω.conleyZehnderIndex γ₁ (fun t ↦ h₁ t ▸ hF (1, t)) =
      ω.conleyZehnderIndex γ₀ (fun t ↦ h₀ t ▸ hF (0, t)) +
        ω.conleyZehnderIndex β (fun s ↦ hβ s ▸ hF (s, 1)) := by
  rw [ω.conleyZehnderIndex_add_conleyZehnderIndex_eq_add γ₀ γ₁ (Path.refl 1) β F hF h₀ h₁ hone hβ,
    conleyZehnderIndex_refl, zero_add]

end TauCeti.SymplecticForm
