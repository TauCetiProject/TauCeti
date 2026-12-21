/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Basic

/-!
# Graphs over a Lagrangian splitting

Let `ω` be a symplectic form on a real vector space `V`, and `L`, `W` subspaces of `V`. A linear
map `R : L → W` has the bilinear form `(x, y) ↦ ω(x, R y)` on `L`
(`TauCeti.SymplecticForm.graphForm`). When `V = L ⊕ W` with `L` Lagrangian and `W` isotropic,
the graph `{x + R x | x ∈ L}` of `R` is Lagrangian exactly when this form is symmetric
(`TauCeti.SymplecticForm.isLagrangian_range_iff_isSymm`): `ω` restricted to the graph is
`ω(x + R x, y + R y) = ω(x, R y) - ω(y, R x)`. No finite dimension is needed.

## Main definitions

* `TauCeti.SymplecticForm.graphForm`: the bilinear form `(x, y) ↦ ω(x, R y)` of `R : L → W`.

## Main results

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

theorem graphForm_sub (R R' : L →ₗ[ℝ] W) :
    ω.graphForm (R - R') = ω.graphForm R - ω.graphForm R' := by
  ext x y
  simp [graphForm]

variable {ω}

/-- On the graph of `R : L → W`, for `L` and `W` isotropic, `ω` is the antisymmetrization of the
form of `R`: `ω(x + R x, y + R y) = ω(x, R y) - ω(y, R x)`. -/
private theorem apply_add_apply_add (hL : ω.IsIsotropic L) (hW : ω.IsIsotropic W)
    (R : L →ₗ[ℝ] W) (x y : L) :
    ω ((x : V) + R x) ((y : V) + R y) = ω.graphForm R x y - ω.graphForm R y x := by
  have h₁ : ω x y = 0 := isIsotropic_iff.1 hL _ x.property _ y.property
  have h₂ : ω (R x) (R y) = 0 := isIsotropic_iff.1 hW _ (R x).property _ (R y).property
  have h₃ : ω (R x) y = -ω y (R x) := (ω.neg_eq _ _).symm
  simp only [map_add, LinearMap.add_apply, graphForm_apply] at h₁ h₂ h₃ ⊢
  linear_combination h₁ + h₂ + h₃

/-- **Lagrangian graphs over a splitting.** Let `L` be a Lagrangian subspace with an isotropic
complement `W`. The graph `{x + R x}` of a linear map `R : L → W` is Lagrangian exactly when the
form `ω(·, R ·)` of `R` is symmetric. -/
theorem isLagrangian_range_iff_isSymm (hL : ω.IsLagrangian L) (hW : ω.IsIsotropic W)
    (hLW : IsCompl L W) (R : L →ₗ[ℝ] W) :
    ω.IsLagrangian (LinearMap.range (L.subtype + W.subtype ∘ₗ R)) ↔ (ω.graphForm R).IsSymm := by
  have hiso : ω.IsIsotropic (LinearMap.range (L.subtype + W.subtype ∘ₗ R)) ↔
      (ω.graphForm R).IsSymm := by
    simp only [isIsotropic_iff, LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      LinearMap.add_apply, Submodule.subtype_apply, LinearMap.coe_comp, Function.comp_apply,
      apply_add_apply_add hL.isIsotropic hW, sub_eq_zero, LinearMap.BilinForm.isSymm_def]
  refine ⟨fun h ↦ hiso.1 h.isIsotropic, fun hR ↦
    isLagrangian_iff.2 ⟨hiso.2 hR, isCoisotropic_iff.2 fun v hv ↦ ?_⟩⟩
  -- Split `v = a + c` along `L ⊕ W`. Then `c - R a ∈ W` is `ω`-orthogonal to `L`, so it lies in
  -- `L^ω = L`, hence in `L ∩ W = 0`, and `v = a + R a` is on the graph.
  obtain ⟨a, c, rfl⟩ : ∃ (a : L) (c : W), (a : V) + c = v :=
    ⟨_, ⟨_, Submodule.projection_apply_mem hLW.symm v⟩,
      Submodule.projection_add_projection_eq_self hLW v⟩
  have hd : ((c - R a : W) : V) ∈ L := by
    refine isCoisotropic_iff.1 hL.isCoisotropic _ (mem_orthogonal_iff.2 fun y hy ↦ ?_)
    have h₁ : ω ((y : V) + R ⟨y, hy⟩) ((a : V) + c) = 0 :=
      mem_orthogonal_iff.1 hv _ ⟨⟨y, hy⟩, rfl⟩
    have h₂ : ω ((y : V) + R ⟨y, hy⟩) ((a : V) + R a) = 0 :=
      isIsotropic_iff.1 (hiso.2 hR) _ ⟨⟨y, hy⟩, rfl⟩ _ ⟨a, rfl⟩
    have h₃ : ω (R ⟨y, hy⟩) c = 0 := isIsotropic_iff.1 hW _ (R _).property _ c.property
    have h₄ : ω (R ⟨y, hy⟩) (R a) = 0 := isIsotropic_iff.1 hW _ (R _).property _ (R a).property
    simp only [map_add, map_sub, LinearMap.add_apply, Submodule.coe_sub] at h₁ h₂ h₃ h₄ ⊢
    linear_combination h₁ - h₂ - h₃ + h₄
  have hc : c = R a := sub_eq_zero.1 <|
    Subtype.ext ((Submodule.disjoint_def.1 hLW.disjoint) _ hd (c - R a).property)
  exact ⟨a, by simp [hc]⟩

end TauCeti.SymplecticForm
