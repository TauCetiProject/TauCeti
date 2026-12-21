/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.Geometry.Symplectic.Lagrangian.Constructions

/-!
# Graphs over a Lagrangian splitting

Let `ω` be a symplectic form on a real vector space `V`, and `L`, `W` subspaces of `V`. A linear
map `R : L → W` has the bilinear form `(x, y) ↦ ω(x, R y)` on `L`
(`TauCeti.SymplecticForm.graphForm`). When `V = L ⊕ W` with `L` Lagrangian and `W` isotropic,
the graph `{x + R x | x ∈ L}` of `R` is Lagrangian exactly when this form is symmetric
(`TauCeti.SymplecticForm.isLagrangian_range_iff_isSymm`). On `L + W`, `ω` only pairs `L` with `W`,
`ω(x + w, x' + w') = ω(x, w') - ω(x', w)` (`TauCeti.SymplecticForm.apply_add_apply_add_eq_sub`),
so `ω` restricted to the graph is
`ω(x + R x, y + R y) = ω(x, R y) - ω(y, R x)`
(`TauCeti.SymplecticForm.apply_add_apply_add_eq_graphForm_sub`). No finite dimension is needed.
The proof reads `ω` on `L × W` through the splitting `L × W ≃ V`, where the graph of `R` is a graph
in a product, and applies `TauCeti.SymplecticForm.isLagrangian_graph_iff_of_pairing`.

## Main definitions

* `TauCeti.SymplecticForm.graphForm`: the bilinear form `(x, y) ↦ ω(x, R y)` of `R : L → W`.

## Main results

* `TauCeti.SymplecticForm.graphForm_add`, `graphForm_neg`, `graphForm_sub`, `graphForm_smul`: the
  form of `R` is linear in `R`.
* `TauCeti.SymplecticForm.apply_add_apply_add_eq_sub`: `ω` on `L + W` for `L`, `W` isotropic.
* `TauCeti.SymplecticForm.apply_add_apply_add_eq_graphForm_sub`: `ω` on the graph of `R` is the
  antisymmetrization of the form of `R`.
* `TauCeti.SymplecticForm.isLagrangian_range_iff_isSymm`: the graph of `R` over a Lagrangian `L`
  with an isotropic complement `W` is Lagrangian exactly when the form of `R` is symmetric.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 2.3 (Lagrangian subspaces as graphs of symmetric maps).
-/

public section

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (ω : SymplecticForm V) {L W : Submodule ℝ V}

/-- The bilinear form `(x, y) ↦ ω(x, R y)` on `L` of a linear map `R : L → W` between subspaces
of a symplectic vector space. When `L` and `W` are complementary Lagrangian subspaces, the graph
`{x + R x}` of `R` is Lagrangian exactly when this form is symmetric
(`TauCeti.SymplecticForm.isLagrangian_range_iff_isSymm`). -/
def graphForm (R : L →ₗ[ℝ] W) : LinearMap.BilinForm ℝ L :=
  ω.toBilinForm.compl₁₂ L.subtype (W.subtype ∘ₗ R)

@[simp]
theorem graphForm_apply (R : L →ₗ[ℝ] W) (x y : L) : ω.graphForm R x y = ω x (R y) :=
  (rfl)

@[simp]
theorem graphForm_zero : ω.graphForm (0 : L →ₗ[ℝ] W) = 0 := by
  ext x y
  simp [graphForm]

@[simp]
theorem graphForm_add (R R' : L →ₗ[ℝ] W) :
    ω.graphForm (R + R') = ω.graphForm R + ω.graphForm R' := by
  ext x y
  simp [graphForm]

@[simp]
theorem graphForm_neg (R : L →ₗ[ℝ] W) : ω.graphForm (-R) = -ω.graphForm R := by
  ext x y
  simp [graphForm]

@[simp]
theorem graphForm_sub (R R' : L →ₗ[ℝ] W) :
    ω.graphForm (R - R') = ω.graphForm R - ω.graphForm R' := by
  ext x y
  simp [graphForm]

@[simp]
theorem graphForm_smul (c : ℝ) (R : L →ₗ[ℝ] W) : ω.graphForm (c • R) = c • ω.graphForm R := by
  ext x y
  simp [graphForm]

variable {ω}

/-- On `L + W` with `L` and `W` isotropic, `ω` only pairs `L` with `W`:
`ω(x + w, x' + w') = ω(x, w') - ω(x', w)`. -/
theorem apply_add_apply_add_eq_sub (hL : ω.IsIsotropic L) (hW : ω.IsIsotropic W) (x x' : L)
    (w w' : W) : ω ((x : V) + w) ((x' : V) + w') = ω x w' - ω x' w := by
  have h₁ : ω x x' = 0 := isIsotropic_iff.1 hL _ x.property _ x'.property
  have h₂ : ω w w' = 0 := isIsotropic_iff.1 hW _ w.property _ w'.property
  have h₃ : ω w x' = -ω x' w := (ω.neg_eq _ _).symm
  simp only [map_add, LinearMap.add_apply] at h₁ h₂ h₃ ⊢
  linear_combination h₁ + h₂ + h₃

/-- On the graph of `R : L → W`, for `L` and `W` isotropic, `ω` is the antisymmetrization of the
form of `R`: `ω(x + R x, y + R y) = ω(x, R y) - ω(y, R x)`. -/
theorem apply_add_apply_add_eq_graphForm_sub (hL : ω.IsIsotropic L) (hW : ω.IsIsotropic W)
    (R : L →ₗ[ℝ] W) (x y : L) :
    ω ((x : V) + R x) ((y : V) + R y) = ω.graphForm R x y - ω.graphForm R y x :=
  apply_add_apply_add_eq_sub hL hW x y (R x) (R y)

/-- **Lagrangian graphs over a splitting.** Let `L` be a Lagrangian subspace with an isotropic
complement `W`. The graph `{x + R x}` of a linear map `R : L → W` is Lagrangian exactly when the
form `ω(·, R ·)` of `R` is symmetric. -/
theorem isLagrangian_range_iff_isSymm (hL : ω.IsLagrangian L) (hW : ω.IsIsotropic W)
    (hLW : IsCompl L W) (R : L →ₗ[ℝ] W) :
    ω.IsLagrangian (LinearMap.range (L.subtype + W.subtype ∘ₗ R)) ↔ (ω.graphForm R).IsSymm := by
  -- Through the splitting `e : L × W ≃ V`, the range is the image of the graph of `R` in `L × W`,
  -- and `ω` is read on `L × W` as the pairing `ω(x, d)` of `L` with `W`.
  let e := Submodule.prodEquivOfIsCompl L W hLW
  have hrange : LinearMap.range (L.subtype + W.subtype ∘ₗ R) = R.graph.map e.toLinearMap := by
    rw [LinearMap.graph_eq_range_prod, ← LinearMap.range_comp]
    exact congrArg LinearMap.range (LinearMap.ext fun x ↦ by simp [e])
  have hω (p q : L × W) :
      ω.transport e.symm p q = ω (p.1 : V) (q.2 : V) - ω (q.1 : V) (p.2 : V) := by
    simp only [transport_apply, LinearEquiv.symm_symm, e, Submodule.coe_prodEquivOfIsCompl']
    exact apply_add_apply_add_eq_sub hL.isIsotropic hW p.1 q.1 p.2 q.2
  have hmap := isLagrangian_map_transport_iff (ω := ω.transport e.symm) (e := e) (L := R.graph)
  rw [transport_transport_symm] at hmap
  rw [hrange, hmap, isLagrangian_graph_iff_of_pairing _ (fun (d : W) (x : L) ↦ ω x d) hω R,
    LinearMap.BilinForm.isSymm_def]
  simp only [graphForm_apply]
  exact ⟨fun h x y ↦ (h x y).symm, fun h x y ↦ (h x y).symm⟩

end TauCeti.SymplecticForm
